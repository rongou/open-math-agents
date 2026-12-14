import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Seven further prime factors after 3^4 and 5^b

Authors: Ethan

For b ≥ 2, the proper divisors of 2025 yield every sum between 23 and 1703.
The size bound makes each successive new prime small enough to lift this
interval to the central interval for the larger number. The only low gaps are
2, 7, 11 and 22. A tail with seven distinct primes has an odd exponent under
the bound. This eliminates 7 by parity. The factor 121 in the divisor sum
eliminates 11 and 22. It remains to rule out a divisor sum of exactly 2n + 2.

For a prefix with value m and divisor sum s, the next prime p lies above
s / (2m - s) when at least two primes remain. We test increasing odd bases
until either the product is too large or the limiting abundancy is too small.
For the last prime, exponent one forces (2m-s)p = s-2. Higher exponents force
p = floor(s/(2m-s)) + 1 and p divides s-2. Each finite search is checked by
kernel reduction. Smaller previously checked blocks keep memory use bounded.
-/

-- This section reuses the divisor interval and prime-power lemmas from the cited merged proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L18-L35 (via LTS Wiki)
namespace OddWeirdSubproblems

open Finset

abbrev Coordinates := List (ℕ × ℕ)

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e + p ^ (e + 1)

theorem powerSum_eq_sum (p e : ℕ) : powerSum p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => rw [powerSum, sum_range_succ, ih]

def number (fs : Coordinates) : ℕ := (fs.map fun (p, e) => p ^ e).prod

def divisorSum (fs : Coordinates) : ℕ := (fs.map fun (p, e) => powerSum p e).prod

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L143-L180 (via LTS Wiki)
def PrimeCoordinates (xs : Coordinates) : Prop :=
  (∀ x ∈ xs, x.1.Prime) ∧ xs.Pairwise (fun x y => x.1 < y.1)

theorem number_cons (x : ℕ × ℕ) (xs : Coordinates) :
    number (x :: xs) = x.1 ^ x.2 * number xs := rfl

theorem number_append (xs ys : Coordinates) : number (xs ++ ys) = number xs * number ys := by
  simp [number, List.prod_append]

theorem divisorSum_append (xs ys : Coordinates) :
    divisorSum (xs ++ ys) = divisorSum xs * divisorSum ys := by
  simp [divisorSum, List.prod_append]

theorem number_pos {xs : Coordinates} (h : ∀ x ∈ xs, Nat.Prime x.1) : 0 < number xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [number_cons]
    exact Nat.mul_pos (pow_pos (h x (by simp)).pos _)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem divisorSum_eq {xs : Coordinates} (hs : PrimeCoordinates xs) :
    divisorSum xs = ∑ d ∈ (number xs).divisors, d := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨hp, hlt⟩ := hs
    obtain ⟨horder, htail⟩ := List.pairwise_cons.mp hlt
    have hp' : ∀ y ∈ xs, Nat.Prime y.1 := fun y hy => hp y (List.mem_cons_of_mem _ hy)
    have hcop : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ (hp x (by simp)) (hp' y hy) (horder y hy).ne
    rw [number_cons, hcop.sum_divisors_mul, ← ih ⟨hp', htail⟩,
      ← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow (hp x (by simp))]
    change powerSum x.1 x.2 * divisorSum xs = _
    rw [powerSum_eq_sum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L326-L348 (via LTS Wiki)
def tightlySorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: as => decide (a < b) && tightlySorted (b :: as)

theorem tightlySorted_pairwise {ds : List ℕ} (h : tightlySorted ds = true) :
    ds.Pairwise (· < ·) := by
  induction ds with
  | nil => exact .nil
  | cons a ds ih =>
    cases ds with
    | nil => exact .cons (by simp) .nil
    | cons b ds =>
      simp only [tightlySorted, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      refine .cons ?_ hpw
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

theorem tightlySorted_nodup {ds : List ℕ} (h : tightlySorted ds = true) : ds.Nodup :=
  (tightlySorted_pairwise h).imp Nat.ne_of_lt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L783-L794 (via LTS Wiki)
theorem subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ} (hv : v ∉ D)
    (hcover : ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x)
    (htouch : a + v ≤ b + 1) :
    ∀ x, a ≤ x → x ≤ b + v → ∃ t ⊆ insert v D, ∑ d ∈ t, d = x := by
  intro x ha hb
  by_cases hx : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x ha hx
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    refine ⟨insert v t, Finset.insert_subset_insert _ ht, ?_⟩
    rw [Finset.sum_insert (fun h => hv (ht h)), hs]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L1484-L1572 (via LTS Wiki)
def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

theorem testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

theorem cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

theorem cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d
      simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

theorem cover_mono {D E : Finset ℕ} {a b : ℕ} (hDE : D ⊆ E)
    (h : Covered D a b) : Covered E a b := by
  intro x hx hy
  obtain ⟨t, ht, hs⟩ := h x hx hy
  exact ⟨t, ht.trans hDE, hs⟩

def divisorListOk (n : ℕ) (ds : List ℕ) : Bool :=
  tightlySorted ds && ds.all (fun d => decide (d ∣ n ∧ d < n))

theorem divisorListOk_sound {n : ℕ} {ds : List ℕ} (h : divisorListOk n ds = true) :
    ds.Nodup ∧ ds.toFinset ⊆ n.properDivisors := by
  simp only [divisorListOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨tightlySorted_nodup h.1, fun d hd => Nat.mem_properDivisors.mpr (h.2 d (List.mem_toFinset.mp hd))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L1582-L1584 (via LTS Wiki)
theorem sum_toFinset_of_nodup {ds : List ℕ} (h : ds.Nodup) :
    ∑ d ∈ ds.toFinset, d = ds.sum := by
  simpa using List.sum_toFinset (fun x : ℕ => x) h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2328-L2516 (via LTS Wiki)
def PrefixGapBound : ℕ → List ℕ → Prop
  | _, [] => True
  | G, d :: ds => d ≤ G ∧ PrefixGapBound (G + d) ds

theorem PrefixGapBound.scale {G : ℕ} {ds : List ℕ} (h : PrefixGapBound G ds) (v : ℕ) :
    PrefixGapBound (v * G) (ds.map (v * ·)) := by
  induction ds generalizing G with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨hd, hs⟩ := h
    exact ⟨Nat.mul_le_mul_left v hd, by simpa only [Nat.mul_add] using ih hs⟩

private theorem growIntervalOk_of_prefixGapBound {C T G : ℕ} {ws : List ℕ}
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    growIntervalOk C (T - C) ws = true := by
  induction ws generalizing T G with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨hw, htail⟩ := hgap
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    rw [show T - C + w = T + w - C by omega]
    exact ih htail (by omega)

theorem cover_of_fresh_prefixGapBound {D : Finset ℕ} {ws : List ℕ} {C T G : ℕ}
    (hcover : Covered D C (T - C)) (hnd : ws.Nodup) (hfresh : Disjoint D ws.toFinset)
    (hgap : PrefixGapBound G ws) (hwidth : G + 2 * C ≤ T + 1) :
    Covered (D ∪ ws.toFinset) C (T + ws.sum - C) := by
  have hnodup : (D.toList ++ ws).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨Finset.nodup_toList _, hnd, ?_⟩
    intro d hd d' hd' h
    subst d'
    exact (Finset.disjoint_left.mp hfresh) (Finset.mem_toList.mp hd) (List.mem_toFinset.mpr hd')
  have hg := cover_of_growIntervalOk hnodup (by simpa using hcover)
    (growIntervalOk_of_prefixGapBound hgap hwidth)
  simpa only [List.toFinset_append, Finset.toList_toFinset, show T - C + ws.sum = T + ws.sum - C by omega]
    using hg

private theorem sumDivisors_coprime_prime_power {u p : ℕ} (hp : p.Prime) (hpu : ¬ p ∣ u)
    (b : ℕ) : (∑ d ∈ (u * p ^ b).divisors, d) =
      (∑ d ∈ u.divisors, d) * ∑ j ∈ range (b + 1), p ^ j := by
  rw [((hp.coprime_iff_not_dvd.mpr hpu).symm.pow_right b).sum_divisors_mul,
    Nat.sum_divisors_prime_pow hp]

private theorem sumProperDivisors_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) =
      (∑ d ∈ (u * p ^ a).properDivisors, d) + p ^ (a + 1) * (∑ d ∈ u.properDivisors, d) + u * p ^ a := by
  let hsum := sumDivisors_coprime_prime_power hp hpu
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      (∑ d ∈ (u * p ^ a).divisors, d) + (∑ d ∈ u.divisors, d) * p ^ (a + 1) := by
    rw [hsum, hsum, sum_range_succ, Nat.mul_add]
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)), Nat.add_mul,
    mul_comm (∑ d ∈ u.properDivisors, d)] at h
  omega

theorem cover_raise_coprime_prime_power {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let n := u * p ^ (a + 1)
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m n v T U hcover hscaled hlast
  let ws := ds.map (v * ·)
  have hv : 0 < v := pow_pos hp.pos _
  have hm : 0 < m := Nat.mul_pos hu (pow_pos hp.pos _)
  have hn : n = m * p := by simp only [n, m, pow_succ, mul_assoc]
  have hvnot : ¬ v ∣ m := by
    intro hvm
    apply hpu
    apply (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos a)).mp
    simpa only [v, m, pow_succ, mul_comm p, mul_comm u] using hvm
  have hval {d : ℕ} (hd : d ∈ ws.toFinset) : ∃ e ∈ u.properDivisors, d = v * e := by
    obtain ⟨e, he, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hd)
    exact ⟨e, hds ▸ List.mem_toFinset.mpr he, heq.symm⟩
  have hfresh : Disjoint m.properDivisors ws.toFinset := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := hval hd'
    exact hvnot ((dvd_mul_right v e).trans (Nat.mem_properDivisors.mp hd).1)
  have hws : ws.Nodup := hnd.map (mul_right_injective₀ hv.ne')
  have hsum : ws.sum = v * U := by
    unfold U
    rw [← hds, sum_toFinset_of_nodup hnd]
    simpa only [List.map_id, ws, id_eq] using List.sum_map_mul_left ds id v
  have hc := cover_of_fresh_prefixGapBound hcover hws hfresh (hgap.scale v) hscaled
  rw [hsum] at hc
  have hnot : m ∉ m.properDivisors ∪ ws.toFinset := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact Nat.self_notMem_properDivisors h
    · obtain ⟨e, _, he⟩ := hval h
      exact hvnot ⟨e, he⟩
  have hmore := subsetSumIntervalInsert hnot hc (by omega : C + m ≤ T + v * U - C + 1)
  have hsub : insert m (m.properDivisors ∪ ws.toFinset) ⊆ n.properDivisors := by
    have hmlt : m < n := by
      rw [hn]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    have hmdvd : m ∣ n := hn ▸ dvd_mul_right m p
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_properDivisors.mpr ⟨hmdvd, hmlt⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact Nat.mem_properDivisors.mpr
        ⟨(Nat.mem_properDivisors.mp hd).1.trans hmdvd, (Nat.mem_properDivisors.mp hd).2.trans hmlt⟩
    · obtain ⟨e, he, rfl⟩ := hval hd
      obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp he
      change v * e ∈ (u * v).properDivisors
      rw [mul_comm u v]
      exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left v hdvd, Nat.mul_lt_mul_of_pos_left hlt hv⟩
  have htotal : (∑ d ∈ n.properDivisors, d) = T + v * U + m :=
    sumProperDivisors_raise_coprime_prime_power (a := a) hp hpu
  rw [htotal, show T + v * U + m - C = T + v * U - C + m by omega]
  exact cover_mono hsub hmore

private theorem mul_sumProperDivisors_le_raise_coprime_prime_power {u p a : ℕ}
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    p * (∑ d ∈ (u * p ^ a).properDivisors, d) ≤ (∑ d ∈ (u * p ^ (a + 1)).properDivisors, d) := by
  have h : (∑ d ∈ (u * p ^ (a + 1)).divisors, d) =
      p * (∑ d ∈ (u * p ^ a).divisors, d) + ∑ d ∈ u.divisors, d := by
    rw [sumDivisors_coprime_prime_power hp hpu (a + 1), sumDivisors_coprime_prime_power hp hpu a,
      geom_sum_succ, Nat.mul_add, Nat.mul_one, mul_left_comm]
  have hm : u * p ^ (a + 1) = p * (u * p ^ a) := by
    rw [pow_succ]
    ac_rfl
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ (a + 1)),
    Nat.sum_divisors_eq_sum_properDivisors_add_self (n := u * p ^ a), Nat.mul_add] at h
  conv at h =>
    lhs
    arg 2
    rw [hm]
  omega

theorem cover_raise_coprime_prime_power_add {u p a C G : ℕ} {ds : List ℕ}
    (hu : 0 < u) (hp : p.Prime) (hpu : ¬ p ∣ u) (hC : 0 < C) (hnd : ds.Nodup)
    (hds : ds.toFinset = u.properDivisors) (hgap : PrefixGapBound G ds) :
    let m := u * p ^ a
    let v := p ^ (a + 1)
    let T := ∑ d ∈ m.properDivisors, d
    let U := ∑ d ∈ u.properDivisors, d
    Covered m.properDivisors C (T - C) →
    v * G + 2 * C ≤ T + 1 →
    m + 2 * C ≤ T + v * U + 1 →
    ∀ j : ℕ, let n := u * p ^ (a + j)
      Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C) := by
  intro m v T U hcover hscaled hlast j
  let M (b : ℕ) := u * p ^ b
  let V (b : ℕ) := p ^ (b + 1)
  let S (b : ℕ) := ∑ d ∈ (M b).properDivisors, d
  have hpush {x y : ℕ} (h : x + 2 * C ≤ y + 1) :
      p * x + 2 * C ≤ p * y + 1 := by
    have hm := Nat.mul_le_mul_left p (show x + (2 * C - 1) ≤ y by omega)
    rw [Nat.mul_add] at hm
    have hl := Nat.le_mul_of_pos_left (2 * C - 1) hp.pos
    omega
  have hstep (b : ℕ) (hc : Covered (M b).properDivisors C (S b - C))
      (hs : V b * G + 2 * C ≤ S b + 1) (hl : M b + 2 * C ≤ S b + V b * U + 1) :
      Covered (M (b + 1)).properDivisors C (S (b + 1) - C) ∧
      V (b + 1) * G + 2 * C ≤ S (b + 1) + 1 ∧
      M (b + 1) + 2 * C ≤ S (b + 1) + V (b + 1) * U + 1 := by
    have hM : M (b + 1) = p * M b := by
      unfold M
      rw [pow_succ]
      ac_rfl
    have hV : V (b + 1) = p * V b := by simp only [V, pow_succ']
    have hS : p * S b ≤ S (b + 1) := mul_sumProperDivisors_le_raise_coprime_prime_power hp hpu
    refine ⟨cover_raise_coprime_prime_power (a := b) hu hp hpu hnd hds hgap hc hs hl, ?_, ?_⟩
    · rw [hV, mul_assoc]
      exact (hpush hs).trans (Nat.add_le_add_right hS 1)
    · rw [hM, hV, mul_assoc p (V b) U]
      have hh := hpush hl
      rw [Nat.mul_add] at hh
      exact hh.trans (Nat.add_le_add_right (Nat.add_le_add_right hS _) 1)
  have hall (i : ℕ) : Covered (M (a + i)).properDivisors C (S (a + i) - C) ∧
      V (a + i) * G + 2 * C ≤ S (a + i) + 1 ∧
      M (a + i) + 2 * C ≤ S (a + i) + V (a + i) * U + 1 := by
    induction i with
    | zero => exact ⟨hcover, hscaled, hlast⟩
    | succ i ih => exact hstep (a + i) ih.1 ih.2.1 ih.2.2
  exact (hall j).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2524-L2525 (via LTS Wiki)
def GapUpTo (n g : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ g + ∑ x ∈ n.properDivisors.filter (· < d), x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2531-L2561 (via LTS Wiki)
private theorem sum_filtered_toFinset_eq_listSum {ds : List ℕ} (hnd : ds.Nodup) (d : ℕ) :
    (∑ x ∈ ds.toFinset.filter (· < d), x) = (ds.filter (fun x => decide (x < d))).sum := by
  rw [← sum_toFinset_of_nodup (hnd.filter (fun x => decide (x < d))), List.toFinset_filter]
  simp

private theorem prefixGapBound_of_sortedLT {ds : List ℕ} {g : ℕ} (hs : ds.SortedLT)
    (hg : ∀ d ∈ ds, d ≤ g + (ds.filter (fun x => decide (x < d))).sum) :
    PrefixGapBound g ds := by
  induction ds generalizing g with
  | nil => trivial
  | cons w ds ih =>
    obtain ⟨hsmall, htail⟩ := List.pairwise_cons.mp hs.pairwise
    refine ⟨?_, ih htail.sortedLT ?_⟩
    · have hnil : ds.filter (fun d => decide (d < w)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro d hd
        simpa only [decide_eq_true_eq] using not_lt_of_gt (hsmall d hd)
      have hw := hg w List.mem_cons_self
      simpa [List.filter_cons, hnil] using hw
    · intro d hd
      have hh := hg d (List.mem_cons_of_mem _ hd)
      simpa [List.filter_cons, hsmall d hd, Nat.add_assoc] using hh

theorem GapUpTo.prefixGapBound_sort {n g : ℕ} (hg : GapUpTo n g) :
    PrefixGapBound g n.properDivisors.sort := by
  let ds := n.properDivisors.sort
  have hd : ds.toFinset = n.properDivisors := Finset.sort_toFinset _ _
  apply prefixGapBound_of_sortedLT (Finset.sortedLT_sort n.properDivisors)
  intro d hmem
  rw [← sum_filtered_toFinset_eq_listSum (Finset.sort_nodup _ _) d, hd]
  exact hg d (hd ▸ List.mem_toFinset.mpr hmem)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2569-L2652 (via LTS Wiki)
def HasSubsetSum (D : Finset ℕ) (x : ℕ) : Prop := ∃ t ⊆ D, ∑ d ∈ t, d = x

def DenseLowSums (D : Finset ℕ) (C G : ℕ) : Prop :=
  ∀ j, j + G ≤ C → ∃ x, j ≤ x ∧ x < j + G ∧ HasSubsetSum D x

theorem DenseLowSums.mono {D E : Finset ℕ} {C G : ℕ} (h : DenseLowSums D C G)
    (hsub : D ⊆ E) : DenseLowSums E C G := by
  intro j hj
  obtain ⟨x, hx, hy, t, ht, hs⟩ := h j hj
  exact ⟨x, hx, hy, t, ht.trans hsub, hs⟩

theorem gapUpTo_of_central_and_low {n C G : ℕ}
    (hG : 0 < G) (hC : 2 * C ≤ ∑ d ∈ n.properDivisors, d)
    (hcovered : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hlow : DenseLowSums n.properDivisors C G) : GapUpTo n G := by
  intro d hd
  let D := n.properDivisors
  let T := ∑ v ∈ D, v
  let S := ∑ v ∈ D.filter (· < d), v
  change d ≤ G + S
  by_contra! hgap
  have hdT : d ≤ T := single_le_sum (f := fun x : ℕ => x) (fun _ _ => Nat.zero_le _) hd
  have hC' : 2 * C ≤ T := hC
  have hgap' : S + G < d := by omega
  obtain ⟨x, hx, hx', t, hsub, hsum⟩ : ∃ x, S < x ∧ x ≤ S + G ∧ HasSubsetSum D x := by
    by_cases hS : S < C
    · by_cases hspace : S + 1 + G ≤ C
      · obtain ⟨x, hx, hx', hp⟩ := hlow (S + 1) hspace
        exact ⟨x, by omega, by omega, hp⟩
      · have hc := hcovered C le_rfl (by omega : C ≤ T - C)
        exact ⟨C, hS, by omega, hc⟩
    · by_cases hS' : S < T - C
      · have hc := hcovered (S + 1) (by omega) (by omega : S + 1 ≤ T - C)
        exact ⟨S + 1, by omega, by omega, hc⟩
      · let j := T - (S + G)
        have hj : j + G ≤ C := by dsimp [j]; omega
        obtain ⟨z, hz, hz', t, ht, hs⟩ := hlow j hj
        have ht' := sum_sdiff (f := fun v : ℕ => v) ht
        change (∑ v ∈ D \ t, v) + (∑ v ∈ t, v) = T at ht'
        refine ⟨T - z, ?_, ?_, D \ t, sdiff_subset, ?_⟩
        · dsimp [j] at hz'
          omega
        · dsimp [j] at hz
          omega
        · omega
  have hsmall : t ⊆ D.filter (· < d) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨hsub hv, ?_⟩
    have hle : v ≤ ∑ k ∈ t, k := single_le_sum (f := fun k : ℕ => k) (fun _ _ => Nat.zero_le _) hv
    omega
  have hle : (∑ v ∈ t, v) ≤ S := sum_le_sum_of_subset hsmall
  omega

private def spreadLowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | g + 1, bits => bits ||| (spreadLowBits g bits >>> 1)

private theorem spreadLowBits_sound {g bits j : ℕ}
    (h : (spreadLowBits g bits).testBit j = true) :
    ∃ i < g, bits.testBit (j + i) = true := by
  induction g generalizing j with
  | zero => simp [spreadLowBits] at h
  | succ g ih =>
    simp only [spreadLowBits, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨0, Nat.zero_lt_succ _, by simpa using h⟩
    · obtain ⟨i, hi, hbit⟩ := ih h
      refine ⟨i + 1, by omega, ?_⟩
      rw [show j + (i + 1) = 1 + j + i by omega]
      exact hbit

def lowDensityOk (ds : List ℕ) (C G : ℕ) : Bool :=
  let mask := 2 ^ (C + 1 - G) - 1
  decide ((spreadLowBits G (subsetBits ds) &&& mask) = mask)

theorem lowDensityOk_sound {ds : List ℕ} {C G : ℕ} (hn : ds.Nodup)
    (h : lowDensityOk ds C G = true) : DenseLowSums ds.toFinset C G := by
  intro j hj
  simp only [lowDensityOk, decide_eq_true_eq] at h
  have hbit := congrArg (fun bits : ℕ => bits.testBit j) h
  have hj' : j < C + 1 - G := by omega
  simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj', Bool.and_true] at hbit
  obtain ⟨i, hi, hsum⟩ := spreadLowBits_sound hbit
  exact ⟨j + i, by omega, by omega, testBit_subsetBits hn hsum⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2695-L2800 (via LTS Wiki)
theorem cover_of_fresh_finset_steps {D E : Finset ℕ} {C T : ℕ}
    (hcover : Covered D C (T - C)) (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (T + (∑ x ∈ E, x) - C) := by
  induction E using Finset.induction_on_max with
  | empty => simpa using hcover
  | insert d E hlt ih =>
    have hnd : d ∉ E := fun hd => (lt_irrefl d) (hlt d hd)
    have hfilter (x : ℕ) (hx : x ≤ d) : (insert d E).filter (· < x) = E.filter (· < x) := by
      rw [Finset.filter_insert, if_neg (not_lt_of_ge hx)]
    have hc := ih (hdis.mono_right (Finset.subset_insert _ _)) (fun x hx => by
      have h := hstep x (Finset.mem_insert_of_mem hx)
      rwa [hfilter x (hlt x hx).le] at h)
    have hb := hstep d (Finset.mem_insert_self _ _)
    rw [hfilter d le_rfl, Finset.filter_true_of_mem hlt] at hb
    have hnot : d ∉ D ∪ E := by
      have hdD : d ∉ D := fun hd =>
        (Finset.disjoint_left.mp hdis) hd (Finset.mem_insert_self _ _)
      simp [hdD, hnd]
    have hc' := subsetSumIntervalInsert hnot hc (by omega : C + d ≤ T + (∑ x ∈ E, x) - C + 1)
    rw [Finset.sum_insert hnd, Finset.union_insert]
    rw [show T + (d + ∑ x ∈ E, x) - C = T + (∑ x ∈ E, x) - C + d by omega]
    exact hc'

theorem cover_raise_existing_prime {u q a C G : ℕ}
    (hu : 0 < u) (hq : q.Prime) (hqu : ¬ q ∣ u) (ha : 0 < a) :
    let n := u * q ^ a
    let T := ∑ d ∈ n.properDivisors, d
    GapUpTo n G → Covered n.properDivisors C (T - C) →
    q * G + 2 * C ≤ (∑ d ∈ u.divisors, d) + 1 →
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  intro n T hgap hcover hbound
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hn : 0 < n := Nat.mul_pos hu (pow_pos hq.pos a)
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors := by
    exact (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hqn : q ∣ n := by
    have hqa : q ∣ q ^ a := by
      simpa only [pow_one] using pow_dvd_pow q ha
    exact dvd_mul_of_dvd_right hqa u
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ a := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha
    have hult : u < n := by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (dvd_mul_right u (q ^ a)), (Nat.le_of_dvd hu hdu).trans_lt hult⟩
  have hstep (d : ℕ) (hd : d ∈ E) :
      d + 2 * C ≤ T + (∑ x ∈ E.filter (· < d), x) + 1 := by
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    change _ ≤ q * G + q * (∑ x ∈ D.filter (· < w), x) at hgw
    rw [← hIsum] at hgw
    change _ ≤ T + (∑ x ∈ E.filter (· < q * w), x) at htot
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  change Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) at hf
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/52e3fdaecce645d8b24db8195a8a4bb7842e14e8/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H2.lean#L2808-L2812 (via LTS Wiki)
theorem properDivisorSubsetOfDvd {n m : ℕ} (hm : 0 < m) (h : n ∣ m) :
    n.properDivisors ⊆ m.properDivisors := by
  intro d hd
  obtain ⟨hdvd, hdlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdvd.trans h, hdlt.trans_le (Nat.le_of_dvd hm h)⟩

end OddWeirdSubproblems

namespace OddWeirdSubproblems

open Finset

def seedSix : List ℕ := [1,3,5,9,15,25,27,45,75,81,135,225,405,675]

theorem seed_valid : seedSix.Nodup ∧ seedSix.toFinset ⊆ Nat.properDivisors 2025 :=
  divisorListOk_sound (by decide)

theorem sigma2025 : (∑ d ∈ Nat.divisors 2025, d) = 3751 := by
  have h := divisorSum_eq (xs := [(3,4), (5,2)]) (by
    simp [PrimeCoordinates]
    decide)
  exact h.symm.trans (by decide)

def CentralSix (n : ℕ) : Prop :=
  Covered n.properDivisors 23 ((∑ d ∈ n.properDivisors, d) - 23)

set_option maxRecDepth 10000 in
theorem core_cover : CentralSix 2025 := by
  have h := sigma2025
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  unfold CentralSix
  rw [show (∑ d ∈ Nat.properDivisors 2025, d) - 23 = 1703 by omega]
  exact cover_mono seed_valid.2 (cover_of_bitIntervalOk seed_valid.1 (by decide +kernel))

theorem enough_sum {n : ℕ} (hn : 0 < n) (hd : 2025 ∣ n) :
    3 * n ≤ 4 * ∑ d ∈ n.properDivisors, d := by
  have h := Nat.abundancyIndex_le_of_dvd hn.ne' hd
  rw [Nat.abundancyIndex, Nat.abundancyIndex, sigma2025, Nat.sum_divisors_eq_sum_properDivisors_add_self,
      div_le_div_iff₀ (by norm_num) (by positivity)] at h
  norm_cast at h
  omega

theorem small_gap_six {n : ℕ} (hn : 0 < n) (hd : 2025 ∣ n) (hc : CentralSix n) :
    GapUpTo n 2 := by
  have h := enough_sum hn hd
  have hn' := Nat.le_of_dvd hn hd
  exact gapUpTo_of_central_and_low (by decide) (by omega) hc
    ((lowDensityOk_sound (C := 23) (G := 2) seed_valid.1 (by decide +kernel)).mono
      (seed_valid.2.trans (properDivisorSubsetOfDvd hn hd)))

theorem seed_multiple (e : ℕ) (he : 2 ≤ e) : 2025 ∣ 81 * 5 ^ e :=
  mul_dvd_mul_left 81 (pow_dvd_pow 5 he)

theorem cover_fives (e : ℕ) (he : 2 ≤ e) : CentralSix (81 * 5 ^ e) := by
  induction e, he using Nat.le_induction with
  | base => exact core_cover
  | succ e he ih =>
    have hgap := small_gap_six (by positivity) (seed_multiple e he) ih
    have hsum : (∑ d ∈ Nat.divisors 81, d) = 121 := by
      rw [show 81 = 3^4 by decide, Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3)]
      decide
    rw [pow_succ, ← Nat.mul_assoc]
    exact cover_raise_existing_prime (u := 81) (q := 5) (a := e) (by decide) (by decide)
      (by decide) (by omega) hgap ih (by rw [hsum]; decide)

theorem fresh_cover_six {n q : ℕ} (a : ℕ) (hn : 0 < n) (hd : 2025 ∣ n)
    (hc : CentralSix n) (hq : q.Prime) (hf : ¬ q ∣ n) (hb : 4*q ≤ n) :
    CentralSix (n * q^a) := by
  have gap := (small_gap_six hn hd hc).prefixGapBound_sort
  have h := enough_sum hn hd
  have hn' := Nat.le_of_dvd hn hd
  have hmul := Nat.le_mul_of_pos_left (∑ d ∈ n.properDivisors, d) hq.pos
  have hlift := cover_raise_coprime_prime_power_add (a := 0) (C := 23)
    hn hq hf (by decide) (Finset.sort_nodup _ _) (Finset.sort_toFinset _ _) gap
  simp only [pow_zero, mul_one, zero_add, pow_one] at hlift
  exact hlift hc (by omega) (by omega) a

def tailSix (xs : Coordinates) (c : ℕ) : Prop :=
  xs.foldr (fun x rest cutoff =>
    cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) c

theorem tail_lower {xs : Coordinates} {c : ℕ} (ht : tailSix xs c) :
    c ^ xs.length ≤ number xs := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨hx, _, hp, _, he, hs⟩ := ht
    rw [List.length_cons, pow_succ', number_cons]
    exact Nat.mul_le_mul (hx.trans (Nat.le_self_pow (by omega) _))
      ((Nat.pow_le_pow_left (show c ≤ x.1+2 by omega) _).trans (ih hs))

theorem tail_size (p u r : ℕ) (hr : r ≤ 6) (hu : 2025 * 43 ^ (6-r) ≤ u)
    (hb : u * p^(r+1) < 10^21) : 4*p ≤ u := by
  by_contra! h
  let v := 2025 * 43 ^ (6-r)
  have hv : v ≤ u := hu
  have hlow : 10^21 ≤ v * (v/4)^(r+1) := by
    unfold v
    interval_cases r <;> decide
  exact hb.not_ge (hlow.trans (Nat.mul_le_mul hv (Nat.pow_le_pow_left (by omega) _)))

theorem tail_cover_six {xs : Coordinates} {n c : ℕ} (hc : 43 ≤ c) (ht : tailSix xs c)
    (hr : xs.length ≤ 7) (hl : 2025 * 43 ^ (7-xs.length) ≤ n)
    (hd : 2025 ∣ n) (hcov : CentralSix n) (hcop : n.Coprime (number xs))
    (hv : PrimeCoordinates xs) (hb : n * number xs < 10^21) :
    CentralSix (n * number xs) := by
  induction xs generalizing n c with
  | nil => simpa [number] using hcov
  | cons x xs ih =>
    obtain ⟨hx, _, hp, _, he, hs⟩ := ht
    obtain ⟨hfirst, hrest⟩ := List.pairwise_cons.mp hv.2
    have hp' : ∀ y ∈ xs, y.1.Prime := fun y hy => hv.1 y (List.mem_cons_of_mem _ hy)
    have hcop' : (x.1 ^ x.2).Coprime (number xs) := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro m hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hm
      exact Nat.coprime_pow_primes _ _ hp (hp' y hy) (hfirst y hy).ne
    rw [number_cons] at hcop hb ⊢
    rw [← Nat.mul_assoc] at hb ⊢
    rw [Nat.coprime_mul_iff_right] at hcop
    have hf : ¬x.1 ∣ n := hp.coprime_iff_not_dvd.mp
      (hcop.1.symm.of_dvd_left (dvd_pow_self _ (by omega)))
    simp only [List.length_cons] at hr hl
    rw [show 7 - (xs.length + 1) = 6 - xs.length by omega] at hl
    have hx' : x.1 ≤ x.1^x.2 := Nat.le_self_pow (by omega) _
    have hb' : 4 * x.1 ≤ n := by
      apply tail_size _ _ xs.length (by omega) hl
      rw [pow_succ', ← Nat.mul_assoc]
      exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left n hx')
        ((Nat.pow_le_pow_left (Nat.le_add_right x.1 2) _).trans (tail_lower hs))) hb
    have hl' : 2025 * 43 ^ (7-xs.length) ≤ n * x.1 ^ x.2 := by
      rw [show 7-xs.length = 6-xs.length+1 by omega, pow_succ, ← Nat.mul_assoc]
      exact Nat.mul_le_mul hl ((hc.trans hx).trans hx')
    exact ih (by omega) hs (by omega) hl' (dvd_mul_of_dvd_left hd _)
      (fresh_cover_six _ (by omega) hd hcov hp hf hb')
      (Nat.coprime_mul_iff_left.mpr ⟨hcop.2, hcop'⟩) ⟨hp', hrest⟩ hb

end OddWeirdSubproblems

namespace OddWeirdSubproblems
open Finset

theorem only_tiny_gaps {n : ℕ} (hw : n.Weird) (hd : 2025 ∣ n) (hc : CentralSix n) :
    let x := (∑ d ∈ n.properDivisors, d) - n
    x = 2 ∨ x = 7 ∨ x = 11 ∨ x = 22 := by
  intro x
  have hn := hw.1.pos
  have hn' := Nat.le_of_dvd hn hd
  have ha : n < ∑ i ∈ n.properDivisors, i := hw.1
  by_contra hg
  apply hw.2
  have hs : HasSubsetSum n.properDivisors x := by
    by_cases hx : x < 23
    · have h : ∀ i : Fin 23, (i.val = 2 ∨ i.val = 7 ∨ i.val = 11 ∨ i.val = 22) ∨
          (subsetBits seedSix).testBit i.val = true := by decide +kernel
      obtain ⟨t, ht, ht'⟩ := testBit_subsetBits seed_valid.1
        ((h ⟨x,hx⟩).resolve_left hg)
      exact ⟨t, ht.trans (seed_valid.2.trans (properDivisorSubsetOfDvd hn hd)), ht'⟩
    exact hc x (by omega) (by unfold x; omega)
  obtain ⟨t, ht, hsum⟩ := hs
  refine ⟨hn, n.properDivisors \ t, sdiff_subset, ?_⟩
  have hf := sum_sdiff (f := fun d : ℕ => d) ht
  unfold x at hsum
  omega

theorem even_sigma_tail {xs : Coordinates} {c : ℕ} (ht : tailSix xs c)
    (ho : ¬2 ∣ divisorSum xs) : c^(2*xs.length) ≤ number xs := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨hx, _, hp, hodd, he, hs⟩ := ht
    change ¬2 ∣ powerSum x.1 x.2 * divisorSum xs at ho
    have h2 : 2 ≤ x.2 := by
      by_contra! hh
      have ha : x.2 = 1 := by omega
      apply ho
      apply dvd_mul_of_dvd_left
      rw [ha, powerSum, powerSum, pow_one]
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k+1, by omega⟩
    rw [List.length_cons, Nat.mul_add, Nat.mul_one, add_comm, pow_add, number_cons]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hp.pos h2))
      ((Nat.pow_le_pow_left (show c ≤ x.1 + 2 by omega) _).trans
        (ih hs (fun h => ho (dvd_mul_of_dvd_right h _))))

theorem tail_avoids {xs : Coordinates} {c p : ℕ} (hp : p.Prime) (hlt : p < c)
    (ht : tailSix xs c) : p.Coprime (number xs) := by
  induction xs generalizing c with
  | nil => exact Nat.coprime_one_right _
  | cons x xs ih =>
    obtain ⟨hx, _, hq, _, _, hs⟩ := ht
    rw [number_cons, Nat.coprime_mul_iff_right]
    exact ⟨(Nat.coprime_primes hp hq |>.mpr (hlt.trans_le hx).ne).pow_right _,
      ih (by omega) hs⟩

theorem exact_excess {xs : Coordinates} {b : ℕ} (hb : 2 ≤ b) (ht : tailSix xs 43)
    (hl : xs.length = 7) (hv : PrimeCoordinates ((3,4) :: (5,b) :: xs))
    (hsize : 81 * 5^b * number xs < 10^21)
    (hw : (81 * 5^b * number xs).Weird) :
    121 * powerSum 5 b * divisorSum xs = 2 * (81 * 5^b * number xs) + 2 := by
  let n := 81 * 5^b * number xs
  have hvalid : PrimeCoordinates xs :=
    ⟨fun x hx => hv.1 x (by simp [hx]), (List.pairwise_cons.mp (List.pairwise_cons.mp hv.2).2).2⟩
  have hcop : (81 * 5^b).Coprime (number xs) := Nat.coprime_mul_iff_left.mpr
    ⟨(tail_avoids (by decide : Nat.Prime 3) (by decide : 3 < 43) ht).pow_left 4,
     (tail_avoids (by decide : Nat.Prime 5) (by decide : 5 < 43) ht).pow_left b⟩
  have hc := tail_cover_six le_rfl ht (by omega)
    (by rw [hl]; exact Nat.le_of_dvd (by positivity) (seed_multiple b hb))
    (seed_multiple b hb) (cover_fives b hb) hcop hvalid hsize
  have hgap := only_tiny_gaps hw (dvd_mul_of_dvd_left (seed_multiple b hb) _) hc
  have hs := divisorSum_eq hv
  change 121 * (powerSum 5 b * divisorSum xs) =
    ∑ d ∈ (81 * (5 ^ b * number xs)).divisors, d at hs
  rw [← mul_assoc, ← mul_assoc, Nat.sum_divisors_eq_sum_properDivisors_add_self] at hs
  have h11 : ¬11 ∣ n := by
    apply (show Nat.Prime 11 by decide).coprime_iff_not_dvd.mp
    exact Nat.coprime_mul_iff_right.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨by decide, (by decide : Nat.Coprime 11 5).pow_right b⟩,
      tail_avoids (by decide) (by decide : 11 < 43) ht⟩
  have heven : 2 ∣ divisorSum xs := by
    by_contra hh
    have hh' := even_sigma_tail ht hh
    rw [hl] at hh'
    have hm := Nat.le_mul_of_pos_left (number xs) (by positivity : 0 < 81 * 5 ^ b)
    norm_num at hh'
    omega
  have h2 := dvd_mul_of_dvd_right heven (121 * powerSum 5 b)
  have h121 : 121 ∣ 121 * powerSum 5 b * divisorSum xs :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  dsimp only at hgap
  unfold n at h11
  omega

end OddWeirdSubproblems

-- Exhausting the fuel always returns false, so a short search cannot certify a branch.
namespace OddWeirdSubproblems

def rejectLast (m s c : ℕ) : Bool :=
  let d := 2*m-s
  let q := s/d+1
  (s-2) % d != 0 && (decide (q < c) || decide (10^21 ≤ m*q^2) || (s-2) % q != 0)

def scanPowers (next : ℕ → ℕ → ℕ → Bool) (m s q r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, v, t =>
    decide (10^21 ≤ m*v*q^r) ||
      ((Nat.gcd m t != 1 || next (m*v) (s*t) (q+2)) &&
      scanPowers next m s q r fuel (v*q) (t+v*q))

def scanBases (next : ℕ → ℕ → ℕ → Bool) (m s r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel+1, q =>
    decide (10^21 ≤ m*q^(r+1)) || decide (s*q^(r+1) ≤ 2*m*(q-1)^(r+1)) ||
      ((Nat.gcd q 304250263527210 != 1 || s % q == 0 ||
        scanPowers next m s q r 6 q (q+1)) &&
      scanBases next m s r fuel (q+2))

abbrev SixKey := ℕ × ℕ × ℕ × ℕ

def scanSix (cuts : List SixKey) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, m, s, c => decide (2*m ≤ s) || rejectLast m s c
  | r+2, m, s, c =>
    let a := max c (s / (2*m-s) + 1)
    decide (2*m ≤ s) || (decide (3 ≤ r+2) && decide ((r+2,m,s,c) ∈ cuts)) ||
      scanBases (scanSix cuts (r+1)) m s (r+1) 630 (a + (1-a%2))

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem ps_ge (p e : ℕ) : p ^ e ≤ powerSum p e := by
  cases e with
  | zero => exact le_rfl
  | succ e => rw [powerSum]; omega

theorem ps_gt {p e : ℕ} (hp : 0 < p) (he : 0 < e) : p ^ e < powerSum p e := by
  cases e with
  | zero => omega
  | succ e =>
    have h := (pow_pos hp e).trans_le (ps_ge p e)
    rw [powerSum]
    omega

theorem ps_formula (p e : ℕ) :
    p * powerSum p e + 1 = p ^ e * p + powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, pow_succ]
    nlinarith only [ih]

theorem ps_upper {p z : ℕ} (e : ℕ) (_hz : 2 ≤ z) (hle : z ≤ p) :
    powerSum p e * (z-1) ≤ p ^ e * z := by
  have h' := Nat.mul_le_mul_right (powerSum p e - p^e) hle
  rw [Nat.mul_sub, Nat.mul_sub] at h'
  have hz' := Nat.mul_le_mul_left z (ps_ge p e)
  have hp' := Nat.mul_le_mul_left p (ps_ge p e)
  rw [Nat.mul_sub, Nat.mul_one, mul_comm (powerSum p e) z, mul_comm (p^e)]
  have hf := ps_formula p e
  rw [mul_comm (p^e) p] at hf
  omega

theorem tail_upper_six {xs : Coordinates} {c z : ℕ} (ht : tailSix xs c) (hz : 2 ≤ z)
    (hle : z ≤ c) : divisorSum xs * (z-1) ^ xs.length ≤ number xs * z ^ xs.length := by
  induction xs generalizing c with
  | nil => exact le_rfl
  | cons x xs ih =>
    obtain ⟨hx, _, _, _, _, hs⟩ := ht
    change powerSum x.1 x.2 * divisorSum xs * (z-1) ^ (xs.length+1) ≤
      x.1 ^ x.2 * number xs * z ^ (xs.length+1)
    rw [pow_succ', pow_succ' z, mul_mul_mul_comm, mul_mul_mul_comm (x.1 ^ x.2)]
    exact Nat.mul_le_mul (ps_upper _ hz (hle.trans hx)) (ih hs (by omega))

theorem tail_sigma_gt {xs : Coordinates} {c : ℕ} (ht : tailSix xs c)
    (hl : 0 < xs.length) : number xs < divisorSum xs := by
  induction xs generalizing c with
  | nil => simp at hl
  | cons x xs ih =>
    obtain ⟨hx, _, hp, _, he, hs⟩ := ht
    have h : number xs ≤ divisorSum xs := by
      by_cases hlen : 0 < xs.length
      · exact (ih hs hlen).le
      have hnil : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      exact le_rfl
    have hn : 0 < number xs := lt_of_lt_of_le (pow_pos (by omega : 0 < x.1+2) _) (tail_lower hs)
    exact (Nat.mul_lt_mul_of_pos_right (ps_gt hp.pos he) hn).trans_le (Nat.mul_le_mul_left _ h)

theorem prefix_short {xs : Coordinates} {m s c : ℕ} (ht : tailSix xs c)
    (hl : 0 < xs.length) (hs : 2 < s)
    (heq : s * divisorSum xs = 2 * (m * number xs) + 2) : s < 2*m := by
  by_contra! h
  have hle := Nat.mul_le_mul_left s (show number xs + 1 ≤ divisorSum xs from tail_sigma_gt ht hl)
  rw [Nat.mul_add, Nat.mul_one] at hle
  rw [← mul_assoc] at heq
  have hbound := Nat.mul_le_mul_right (number xs) h
  omega

theorem next_base_bound {p e m s : ℕ} (hp : 0 < p) (he : 0 < e)
    (hl : s * powerSum p e < 2 * (m * p^e)) : s < p * (2*m-s) := by
  cases e with
  | zero => omega
  | succ e =>
    rw [powerSum, pow_succ] at hl
    have hv := Nat.mul_le_mul_left s (ps_ge p e)
    have h : (s + p*s) * p^e < (p*(2*m)) * p^e := by
      nlinarith only [hl, hv]
    have h' := (Nat.mul_lt_mul_right (pow_pos hp e)).mp h
    rw [Nat.mul_sub]
    omega

theorem range_bound {xs : Coordinates} {m s p z : ℕ} (ht : tailSix xs p)
    (hz : 2 ≤ z) (hzp : z ≤ p)
    (heq : s * divisorSum xs = 2 * (m * number xs) + 2) :
    2*m*(z-1)^xs.length < s*z^xs.length := by
  have h0 : 0 < (z-1)^xs.length := pow_pos (by omega) _
  have hu := Nat.mul_le_mul_left s (tail_upper_six ht hz hzp)
  by_contra! h
  have h' := Nat.mul_le_mul_right (number xs) h
  have hlt := Nat.mul_lt_mul_of_pos_right
    (show 2 * (m * number xs) < s * divisorSum xs by omega) h0
  nlinarith only [hu, h', hlt]

theorem reject_last_sound {m s c p e : ℕ} (hc : c ≤ p) (hp : 2 < p) (he : 0 < e)
    (hs : 2 < s) (hsm : s < 2*m) (hb : m*p^e < 10^21)
    (heq : s * powerSum p e = 2 * (m * p^e) + 2)
    (htest : rejectLast m s c = true) : False := by
  let d := 2*m-s
  have hd : 0 < d := by unfold d; omega
  have heqd : d + s = 2*m := by unfold d; omega
  simp only [rejectLast, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    bne_iff_ne] at htest
  by_cases h1 : e = 1
  · subst e
    rw [powerSum, powerSum, pow_one] at heq
    have hl : s - 2 = d * p := by
      have hm : s = d * p + 2 := by nlinarith only [heq, congrArg (· * p) heqd]
      omega
    exact htest.1 (Nat.mod_eq_zero_of_dvd ⟨p, hl⟩)
  have hlower : s < p * d := by
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ e by omega)
    rw [show 2+a = a+1+1 by omega, powerSum, powerSum, pow_succ p (a+1)] at heq
    have hpos : 0 < powerSum p a := (pow_pos (by omega : 0 < p) a).trans_le (ps_ge p a)
    have hbig := Nat.le_mul_of_pos_right s hpos
    have hlt : s * p^(a+1) < (p*d) * p^(a+1) := by
      nlinarith only [hs, heq, hbig, congrArg (fun x => x * p * p^(a+1)) heqd]
    exact (Nat.mul_lt_mul_right (pow_pos (by omega : 0 < p) _)).mp hlt
  have hupper : (p-1)*d ≤ s := by
    have hu := ps_upper (p := p) e (by omega : 2 ≤ p) le_rfl
    have hmul := Nat.mul_le_mul_left s hu
    have hi := Nat.mul_le_mul_right (p-1) heq.ge
    have h' : (p-1)*d*p^e ≤ s*p^e := by
      have hpos := Nat.zero_le (2*(p-1))
      have haux : (p-1)*d + (p-1)*s = (p-1)*(2*m) := by rw [← Nat.mul_add, heqd]
      have haux2 : (p-1)*s + s = p*s := by rw [← Nat.succ_mul, show (p-1).succ = p by omega]
      nlinarith only [hmul, hi, hpos, congrArg (· * p^e) haux, congrArg (· * p^e) haux2]
    exact (Nat.mul_le_mul_right_iff (pow_pos (by omega : 0 < p) e)).mp h'
  have heqp : s / d + 1 = p := by
    rw [Nat.div_eq_of_lt_le hupper (by rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]; exact hlower)]
    omega
  have hdiv : p ∣ s-2 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hps : powerSum p (i+1) = p * powerSum p i + 1 := by
      rw [powerSum, pow_succ, ps_formula]
      ac_rfl
    rw [hps, pow_succ] at heq
    have hh : s + p * (s * powerSum p i) = 2 + p * (2 * m * p^i) := by nlinarith only [heq]
    have he' : s-2 = p * (2 * m * p^i) - p * (s * powerSum p i) := by omega
    rw [he']
    exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  have hb' := (Nat.mul_le_mul_left m (Nat.pow_le_pow_right (by omega : 0 < p)
      (by omega : 2 ≤ e))).trans_lt hb
  unfold d at heqp
  rw [heqp] at htest
  rcases htest.2 with (h | h) | h
  · omega
  · omega
  · exact h (Nat.mod_eq_zero_of_dvd hdiv)

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem sieve_six {p : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) :
    Nat.gcd p 304250263527210 = 1 := by
  change p.Coprime (2*3*5*7*11*13*17*19*23*29*31*37*41)
  simp only [Nat.coprime_mul_iff_right]
  repeat' first | constructor | exact Nat.coprime_of_lt_prime (by decide) (by omega) hp

theorem scanPowers_pass {next : ℕ → ℕ → ℕ → Bool} {m s p r e : ℕ}
    (hp : 0 < p) (hb : m*p^e*p^r < 10^21)
    (hcop : m.Coprime (powerSum p e)) {fuel a : ℕ} (ha : a ≤ e)
    (ht : scanPowers next m s p r fuel (p^a) (powerSum p a) = true) :
    next (m*p^e) (s*powerSum p e) (p+2) = true := by
  induction fuel generalizing a with
  | zero => simp [scanPowers] at ht
  | succ fuel ih =>
    rw [scanPowers] at ht
    have hba := (Nat.mul_le_mul_right (p^r)
      (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp ha))).trans_lt hb
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ht
    have hh := ht.resolve_left hba.not_ge
    rcases ha.eq_or_lt with rfl | hl
    · exact hh.1.resolve_left (by simpa using hcop.gcd_eq_one)
    · apply ih (a := a+1) hl
      rw [powerSum, pow_succ]
      exact hh.2

theorem scanBases_pass {next : ℕ → ℕ → ℕ → Bool} {m s p r e : ℕ}
    (hp : p.Prime) (ho : Odd p) (h43 : 43 ≤ p) (he : 0 < e)
    (hb : m*p^e*p^r < 10^21)
    (hup : ∀ z, 2 ≤ z → z ≤ p → 2*m*(z-1)^(r+1) < s*z^(r+1))
    (hcop : m.Coprime (powerSum p e)) (hns : ¬ p ∣ s)
    {fuel q : ℕ} (hq : 2 ≤ q) (hodd : Odd q) (hle : q ≤ p)
    (ht : scanBases next m s r fuel q = true) :
    next (m*p^e) (s*powerSum p e) (p+2) = true := by
  induction fuel generalizing q with
  | zero => simp [scanBases] at ht
  | succ fuel ih =>
    have hba : m*q^(r+1) < 10^21 := by
      rw [pow_succ', ← Nat.mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul_left m (hle.trans (Nat.le_self_pow he.ne' _)))
        (Nat.pow_le_pow_left hle r)).trans_lt hb
    rw [scanBases] at ht
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      beq_iff_eq] at ht
    have hh := ht.resolve_left (not_or.mpr ⟨hba.not_ge, (hup q hq hle).not_ge⟩)
    rcases hle.eq_or_lt with rfl | hl
    · have ht' := hh.1.resolve_left (not_or.mpr ⟨not_not.mpr (sieve_six hp h43),
        fun h => hns (Nat.dvd_of_mod_eq_zero h)⟩)
      apply scanPowers_pass hp.pos hb hcop (a := 1) (fuel := 6) he
      simpa [powerSum, Nat.add_comm 1 q] using ht'
    · apply ih (q := q+2) (by omega) _ _ hh.2
      · obtain ⟨k, hk⟩ := hodd
        exact ⟨k+1, by omega⟩
      · obtain ⟨j, hj⟩ := hodd
        obtain ⟨k, hk⟩ := ho
        omega

end OddWeirdSubproblems

namespace OddWeirdSubproblems

def SixDone (key : SixKey) : Prop :=
  let (r,m,s,c) := key
  ∀ xs : Coordinates, tailSix xs c → xs.length = r → 43 ≤ c → 2 < s →
    m * number xs < 10^21 →
    (m * number xs).Coprime (s * divisorSum xs) →
    s * divisorSum xs = 2 * (m * number xs) + 2 → False

def SixChecked (cuts : List SixKey) : Prop := ∀ k ∈ cuts, SixDone k

theorem SixChecked.nil : SixChecked [] := by simp [SixChecked]

theorem SixChecked.cons {k : SixKey} {cuts : List SixKey} (hk : SixDone k)
    (hs : SixChecked cuts) : SixChecked (k :: cuts) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact hk
  · exact hs _ h

theorem scanSix_sound {cuts : List SixKey} {r m s c : ℕ} (hcuts : SixChecked cuts)
    (htest : scanSix cuts r m s c = true) : SixDone (r,m,s,c) := by
  induction r generalizing m s c with
  | zero => simp [scanSix] at htest
  | succ r ih =>
    intro xs ht hl hc hs hb hcop heq
    have hsm := prefix_short ht (by omega) hs heq
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      obtain ⟨p,e⟩ := x
      have ht' := ht
      obtain ⟨hp, hp2, hprime, hodd, he, htail⟩ := ht'
      change c ≤ p at hp
      change 2 < p at hp2
      change p.Prime at hprime
      change Odd p at hodd
      change 0 < e at he
      change tailSix xs (p+2) at htail
      have hlen : xs.length = r := Nat.succ.inj hl
      change m * (p^e * number xs) < 10^21 at hb
      change (m * (p^e * number xs)).Coprime (s * (powerSum p e * divisorSum xs)) at hcop
      change s * (powerSum p e * divisorSum xs) = 2 * (m * (p^e * number xs)) + 2 at heq
      cases r with
      | zero =>
        have hnil := List.length_eq_zero_iff.mp hlen
        subst xs
        simp only [scanSix, Bool.or_eq_true, decide_eq_true_eq] at htest
        change m * (p^e * 1) < 10^21 at hb
        change s * (powerSum p e * 1) = 2 * (m * (p^e * 1)) + 2 at heq
        simp only [mul_one] at hb heq
        exact reject_last_sound hp hp2 he hs hsm hb heq (htest.resolve_left hsm.not_ge)
      | succ r =>
        simp only [scanSix, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htest
        rcases htest with (h | ⟨_, h⟩) | h
        · exact hsm.not_ge h
        · exact hcuts _ h ((p,e) :: xs) ht hl hc hs hb hcop heq
        have hupper (z : ℕ) (hz : 2 ≤ z) (hzp : z ≤ p) :
            2*m*(z-1)^(r+1+1) < s*z^(r+1+1) := by
          have ht' : tailSix ((p,e) :: xs) p := ⟨le_rfl, hp2, hprime, hodd, he, htail⟩
          have hh := range_bound ht' hz hzp (s := s) (m := m) heq
          rw [hl] at hh
          exact hh
        have hm : m.Coprime (powerSum p e) :=
          (hcop.of_dvd_left (dvd_mul_right _ _)).of_dvd_right
            (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
        have hns : ¬ p ∣ s := hprime.coprime_iff_not_dvd.mp
          ((hcop.of_dvd_left (dvd_mul_of_dvd_right
            (dvd_mul_of_dvd_left (dvd_pow_self p he.ne') _) _)).of_dvd_right (dvd_mul_right _ _))
        rw [← Nat.mul_assoc] at hb
        rw [← Nat.mul_assoc s, ← Nat.mul_assoc m] at hcop heq
        have hb' : m*p^e*p^(r+1) < 10^21 := by
          rw [← hlen]
          exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_add_right p 2) _).trans
            (tail_lower htail))).trans_lt hb
        have hs' := lt_of_lt_of_le hs (Nat.le_mul_of_pos_right s
          ((pow_pos hprime.pos e).trans_le (ps_ge p e)))
        have hsmall := prefix_short htail (by omega) hs' heq
        have hh := next_base_bound hprime.pos he hsmall
        have hd := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*m-s)).mpr hh
        let a := max c (s/(2*m-s)+1)
        have ha : 2 ≤ a := le_trans (by omega : 2 ≤ c) (le_max_left _ _)
        have hap : a ≤ p := max_le hp hd
        have hstart : a + (1-a%2) ≤ p := by
          obtain ⟨k, hk⟩ := hodd
          omega
        have ho : Odd (a+(1-a%2)) := ⟨a/2, by omega⟩
        have hpass := scanBases_pass hprime hodd (hc.trans hp) he hb' hupper hm hns
          (q := a+(1-a%2)) (by omega) ho hstart h
        exact ih hpass xs htail hlen (by omega) hs' hb hcop heq

end OddWeirdSubproblems

-- Each key records the number of remaining primes, the prefix, its divisor sum and the next cutoff.
namespace OddWeirdSubproblems

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest0 : scanSix [] 3 999654349725 1992148417952 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest1 : scanSix [] 3 1089175634775 2167926219536 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest2 : scanSix [] 3 1536782060025 3046815227456 105 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest3 : scanSix [] 3 1447260774975 2871037425872 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest4 : scanSix [(3,999654349725,1992148417952,69), (3,1089175634775,2167926219536,75), (3,1536782060025,3046815227456,105), (3,1447260774975,2871037425872,99)] 4 14920214175 29296300264 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest5 : scanSix [] 3 1196307664425 2377725531104 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest6 : scanSix [(3,1196307664425,2377725531104,75)] 4 16387776225 32131426096 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest7 : scanSix [] 4 17855338275 34966551928 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest8 : scanSix [(4,14920214175,29296300264,63), (4,16387776225,32131426096,69), (4,17855338275,34966551928,75)] 5 244593675 472520972 55 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest9 : scanSix [] 3 25978913325 51491087296 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest10 : scanSix [] 3 1793968521525 3557755801952 73 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest11 : scanSix [] 3 34519925925 68190899392 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest12 : scanSix [] 3 2818890033525 5574258112544 91 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest13 : scanSix [] 3 2451626491725 4851991239392 85 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest14 : scanSix [] 3 36655179075 72365852416 105 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest15 : scanSix [(3,25978913325,51491087296,75), (3,1793968521525,3557755801952,73), (3,34519925925,68190899392,99), (3,2818890033525,5574258112544,91), (3,2451626491725,4851991239392,85), (3,36655179075,72365852416,105)] 4 355875525 695825504 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest16 : scanSix [] 3 2671175132775 5280108113456 85 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest17 : scanSix [] 3 37611262575 74207743456 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest18 : scanSix [(3,2671175132775,5280108113456,85), (3,37611262575,74207743456,99)] 4 387744975 757221872 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest19 : scanSix [] 4 26775649575 52319938264 73 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest20 : scanSix [(4,355875525,695825504,69), (4,387744975,757221872,75), (4,26775649575,52319938264,73)] 5 5311575 10232728 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest21 : scanSix [] 3 940777369425 1874441677856 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest22 : scanSix [] 3 1250074038825 2482368708512 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest23 : scanSix [] 3 1327398206175 2634350466176 105 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest24 : scanSix [(3,940777369425,1874441677856,75), (3,1250074038825,2482368708512,99), (3,1327398206175,2634350466176,105)] 4 12887361225 25330292944 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest25 : scanSix [] 3 1362020967675 2701401241616 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest26 : scanSix [] 3 1446269687325 2866793154368 105 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest27 : scanSix [(3,1362020967675,2701401241616,99), (3,1446269687325,2866793154368,105)] 4 14041453275 27565318792 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest28 : scanSix [(4,12887361225,25330292944,69), (4,14041453275,27565318792,75)] 5 192348675 372504308 49 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest29 : scanSix [] 3 1238802702525 2463918109664 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest30 : scanSix [] 3 1349740257975 2681322648752 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest31 : scanSix [(3,1238802702525,2463918109664,69), (3,1349740257975,2681322648752,75)] 4 18489592575 36234089848 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest32 : scanSix [] 3 1482501594825 2940805485728 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest33 : scanSix [(3,1482501594825,2940805485728,75)] 4 20308241025 39740614672 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest34 : scanSix [(4,18489592575,36234089848,63), (4,20308241025,39740614672,69)] 5 303108075 584420804 61 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest35 : scanSix [] 3 41310731025 81389137984 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest36 : scanSix [(3,41310731025,81389137984,99)] 4 425883825 830501408 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest37 : scanSix [] 4 29409320025 57383158096 73 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest38 : scanSix [(4,425883825,830501408,75), (4,29409320025,57383158096,73)] 5 5834025 11222992 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest39 : scanSix [] 5 438945075 843869972 73 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest40 : scanSix [(5,244593675,472520972,55), (5,5311575,10232728,63), (5,192348675,372504308,49), (5,303108075,584420804,61), (5,5834025,11222992,69), (5,438945075,843869972,73)] 6 87075 165044 45 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest41 : scanSix [] 4 23247775575 45276100408 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest42 : scanSix [(4,23247775575,45276100408,69)] 5 346981725 665825006 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest43 : scanSix [] 5 19800711225 38027199133 61 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest44 : scanSix [(5,346981725,665825006,63), (5,19800711225,38027199133,61)] 6 5688225 10739113 55 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest45 : scanSix [] 5 299706075 575688476 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest46 : scanSix [] 5 12565289025 24238178041 55 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest47 : scanSix [(5,299706075,575688476,69), (5,12565289025,24238178041,55)] 6 4473225 8466007 49 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest48 : scanSix [] 5 429990525 823502042 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest49 : scanSix [(5,429990525,823502042,63)] 6 7049025 13282291 61 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest50 : scanSix [] 6 123525 232562 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest51 : scanSix [(6,87075,165044,45), (6,5688225,10739113,55), (6,4473225,8466007,49), (6,7049025,13282291,61), (6,123525,232562,63)] 7 2025 3751 43 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest52 : scanSix [] 3 862998148125 1717970723392 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest53 : scanSix [] 3 916379476875 1823152604416 105 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest54 : scanSix [] 3 1129904791875 2243880128512 129 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest55 : scanSix [] 3 1343430106875 2664607652608 153 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest56 : scanSix [] 3 1396811435625 2769789533632 159 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest57 : scanSix [(3,862998148125,1717970723392,99), (3,916379476875,1823152604416,105), (3,1129904791875,2243880128512,129), (3,1343430106875,2664607652608,153), (3,1396811435625,2769789533632,159)] 4 8896888125 17530313504 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest58 : scanSix [] 3 940281564375 1869556375456 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest59 : scanSix [] 3 998443310625 1984019010688 105 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest60 : scanSix [] 3 1231090295625 2441869551616 129 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest61 : scanSix [(3,940281564375,1869556375456,99), (3,998443310625,1984019010688,105), (3,1231090295625,2441869551616,129)] 4 9693624375 19077105872 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest62 : scanSix [] 4 12880569375 25264275344 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest63 : scanSix [(4,8896888125,17530313504,69), (4,9693624375,19077105872,75), (4,12880569375,25264275344,99)] 5 132789375 257798728 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest64 : scanSix [] 3 1032768275625 2050481185984 99 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest65 : scanSix [] 3 1096650849375 2176020850432 105 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest66 : scanSix [(3,1032768275625,2050481185984,99), (3,1096650849375,2176020850432,105)] 4 10647095625 20923277408 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest67 : scanSix [(4,10647095625,20923277408,75)] 5 145850625 282746992 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest68 : scanSix [] 5 158911875 307695256 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest69 : scanSix [] 5 7577701875 14723633804 61 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest70 : scanSix [] 5 6114841875 11904479972 55 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest71 : scanSix [(5,132789375,257798728,63), (5,145850625,282746992,69), (5,158911875,307695256,75), (5,7577701875,14723633804,61), (5,6114841875,11904479972,55)] 6 2176875 4158044 45 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest72 : scanSix [] 5 8674543125 16774494506 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest73 : scanSix [(5,8674543125,16774494506,63)] 6 142205625 270556363 55 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest74 : scanSix [] 4 15104019375 29482799984 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest75 : scanSix [(4,15104019375,29482799984,75)] 5 206904375 398416216 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest76 : scanSix [(5,206904375,398416216,69)] 6 3088125 5859062 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest77 : scanSix [] 5 10749763125 20746938542 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest78 : scanSix [(5,10749763125,20746938542,63)] 6 176225625 334628041 61 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest79 : scanSix [] 6 111830625 213288757 49 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest80 : scanSix [(6,2176875,4158044,45), (6,142205625,270556363,55), (6,3088125,5859062,63), (6,176225625,334628041,61), (6,111830625,213288757,49)] 7 50625 94501 43 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest81 : scanSix [] 4 242340609375 477074205872 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest82 : scanSix [] 4 222422203125 438392513504 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest83 : scanSix [(4,242340609375,477074205872,75), (4,222422203125,438392513504,69)] 5 3319734375 6446948728 63 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest84 : scanSix [] 4 266177390625 523242677408 75 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest85 : scanSix [(4,266177390625,523242677408,75)] 5 3646265625 7070846992 69 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest86 : scanSix [(5,3319734375,6446948728,63), (5,3646265625,7070846992,69)] 6 54421875 103983044 45 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest87 : scanSix [(6,54421875,103983044,45)] 7 1265625 2363251 43 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest88 : scanSix [] 7 31640625 59082001 43 = true := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem blockTest89 : scanSix [] 7 791015625 1477050751 43 = true := by decide +kernel

end OddWeirdSubproblems

-- Supply proofs for all subtrees skipped by a block, in dependency order.
namespace OddWeirdSubproblems

theorem blockDone0 : SixDone (3,999654349725,1992148417952,69) :=
  scanSix_sound SixChecked.nil blockTest0

theorem blockDone1 : SixDone (3,1089175634775,2167926219536,75) :=
  scanSix_sound SixChecked.nil blockTest1

theorem blockDone2 : SixDone (3,1536782060025,3046815227456,105) :=
  scanSix_sound SixChecked.nil blockTest2

theorem blockDone3 : SixDone (3,1447260774975,2871037425872,99) :=
  scanSix_sound SixChecked.nil blockTest3

theorem blockDone4 : SixDone (4,14920214175,29296300264,63) :=
  scanSix_sound (SixChecked.cons blockDone0 (SixChecked.cons blockDone1 (SixChecked.cons blockDone2 (SixChecked.cons blockDone3 SixChecked.nil)))) blockTest4

theorem blockDone5 : SixDone (3,1196307664425,2377725531104,75) :=
  scanSix_sound SixChecked.nil blockTest5

theorem blockDone6 : SixDone (4,16387776225,32131426096,69) :=
  scanSix_sound (SixChecked.cons blockDone5 SixChecked.nil) blockTest6

theorem blockDone7 : SixDone (4,17855338275,34966551928,75) :=
  scanSix_sound SixChecked.nil blockTest7

theorem blockDone8 : SixDone (5,244593675,472520972,55) :=
  scanSix_sound (SixChecked.cons blockDone4 (SixChecked.cons blockDone6 (SixChecked.cons blockDone7 SixChecked.nil))) blockTest8

theorem blockDone9 : SixDone (3,25978913325,51491087296,75) :=
  scanSix_sound SixChecked.nil blockTest9

theorem blockDone10 : SixDone (3,1793968521525,3557755801952,73) :=
  scanSix_sound SixChecked.nil blockTest10

theorem blockDone11 : SixDone (3,34519925925,68190899392,99) :=
  scanSix_sound SixChecked.nil blockTest11

theorem blockDone12 : SixDone (3,2818890033525,5574258112544,91) :=
  scanSix_sound SixChecked.nil blockTest12

theorem blockDone13 : SixDone (3,2451626491725,4851991239392,85) :=
  scanSix_sound SixChecked.nil blockTest13

theorem blockDone14 : SixDone (3,36655179075,72365852416,105) :=
  scanSix_sound SixChecked.nil blockTest14

theorem blockDone15 : SixDone (4,355875525,695825504,69) :=
  scanSix_sound (SixChecked.cons blockDone9 (SixChecked.cons blockDone10 (SixChecked.cons blockDone11 (SixChecked.cons blockDone12 (SixChecked.cons blockDone13 (SixChecked.cons blockDone14 SixChecked.nil)))))) blockTest15

theorem blockDone16 : SixDone (3,2671175132775,5280108113456,85) :=
  scanSix_sound SixChecked.nil blockTest16

theorem blockDone17 : SixDone (3,37611262575,74207743456,99) :=
  scanSix_sound SixChecked.nil blockTest17

theorem blockDone18 : SixDone (4,387744975,757221872,75) :=
  scanSix_sound (SixChecked.cons blockDone16 (SixChecked.cons blockDone17 SixChecked.nil)) blockTest18

theorem blockDone19 : SixDone (4,26775649575,52319938264,73) :=
  scanSix_sound SixChecked.nil blockTest19

theorem blockDone20 : SixDone (5,5311575,10232728,63) :=
  scanSix_sound (SixChecked.cons blockDone15 (SixChecked.cons blockDone18 (SixChecked.cons blockDone19 SixChecked.nil))) blockTest20

theorem blockDone21 : SixDone (3,940777369425,1874441677856,75) :=
  scanSix_sound SixChecked.nil blockTest21

theorem blockDone22 : SixDone (3,1250074038825,2482368708512,99) :=
  scanSix_sound SixChecked.nil blockTest22

theorem blockDone23 : SixDone (3,1327398206175,2634350466176,105) :=
  scanSix_sound SixChecked.nil blockTest23

theorem blockDone24 : SixDone (4,12887361225,25330292944,69) :=
  scanSix_sound (SixChecked.cons blockDone21 (SixChecked.cons blockDone22 (SixChecked.cons blockDone23 SixChecked.nil))) blockTest24

theorem blockDone25 : SixDone (3,1362020967675,2701401241616,99) :=
  scanSix_sound SixChecked.nil blockTest25

theorem blockDone26 : SixDone (3,1446269687325,2866793154368,105) :=
  scanSix_sound SixChecked.nil blockTest26

theorem blockDone27 : SixDone (4,14041453275,27565318792,75) :=
  scanSix_sound (SixChecked.cons blockDone25 (SixChecked.cons blockDone26 SixChecked.nil)) blockTest27

theorem blockDone28 : SixDone (5,192348675,372504308,49) :=
  scanSix_sound (SixChecked.cons blockDone24 (SixChecked.cons blockDone27 SixChecked.nil)) blockTest28

theorem blockDone29 : SixDone (3,1238802702525,2463918109664,69) :=
  scanSix_sound SixChecked.nil blockTest29

theorem blockDone30 : SixDone (3,1349740257975,2681322648752,75) :=
  scanSix_sound SixChecked.nil blockTest30

theorem blockDone31 : SixDone (4,18489592575,36234089848,63) :=
  scanSix_sound (SixChecked.cons blockDone29 (SixChecked.cons blockDone30 SixChecked.nil)) blockTest31

theorem blockDone32 : SixDone (3,1482501594825,2940805485728,75) :=
  scanSix_sound SixChecked.nil blockTest32

theorem blockDone33 : SixDone (4,20308241025,39740614672,69) :=
  scanSix_sound (SixChecked.cons blockDone32 SixChecked.nil) blockTest33

theorem blockDone34 : SixDone (5,303108075,584420804,61) :=
  scanSix_sound (SixChecked.cons blockDone31 (SixChecked.cons blockDone33 SixChecked.nil)) blockTest34

theorem blockDone35 : SixDone (3,41310731025,81389137984,99) :=
  scanSix_sound SixChecked.nil blockTest35

theorem blockDone36 : SixDone (4,425883825,830501408,75) :=
  scanSix_sound (SixChecked.cons blockDone35 SixChecked.nil) blockTest36

theorem blockDone37 : SixDone (4,29409320025,57383158096,73) :=
  scanSix_sound SixChecked.nil blockTest37

theorem blockDone38 : SixDone (5,5834025,11222992,69) :=
  scanSix_sound (SixChecked.cons blockDone36 (SixChecked.cons blockDone37 SixChecked.nil)) blockTest38

theorem blockDone39 : SixDone (5,438945075,843869972,73) :=
  scanSix_sound SixChecked.nil blockTest39

theorem blockDone40 : SixDone (6,87075,165044,45) :=
  scanSix_sound (SixChecked.cons blockDone8 (SixChecked.cons blockDone20 (SixChecked.cons blockDone28 (SixChecked.cons blockDone34 (SixChecked.cons blockDone38 (SixChecked.cons blockDone39 SixChecked.nil)))))) blockTest40

theorem blockDone41 : SixDone (4,23247775575,45276100408,69) :=
  scanSix_sound SixChecked.nil blockTest41

theorem blockDone42 : SixDone (5,346981725,665825006,63) :=
  scanSix_sound (SixChecked.cons blockDone41 SixChecked.nil) blockTest42

theorem blockDone43 : SixDone (5,19800711225,38027199133,61) :=
  scanSix_sound SixChecked.nil blockTest43

theorem blockDone44 : SixDone (6,5688225,10739113,55) :=
  scanSix_sound (SixChecked.cons blockDone42 (SixChecked.cons blockDone43 SixChecked.nil)) blockTest44

theorem blockDone45 : SixDone (5,299706075,575688476,69) :=
  scanSix_sound SixChecked.nil blockTest45

theorem blockDone46 : SixDone (5,12565289025,24238178041,55) :=
  scanSix_sound SixChecked.nil blockTest46

theorem blockDone47 : SixDone (6,4473225,8466007,49) :=
  scanSix_sound (SixChecked.cons blockDone45 (SixChecked.cons blockDone46 SixChecked.nil)) blockTest47

theorem blockDone48 : SixDone (5,429990525,823502042,63) :=
  scanSix_sound SixChecked.nil blockTest48

theorem blockDone49 : SixDone (6,7049025,13282291,61) :=
  scanSix_sound (SixChecked.cons blockDone48 SixChecked.nil) blockTest49

theorem blockDone50 : SixDone (6,123525,232562,63) :=
  scanSix_sound SixChecked.nil blockTest50

theorem blockDone51 : SixDone (7,2025,3751,43) :=
  scanSix_sound (SixChecked.cons blockDone40 (SixChecked.cons blockDone44 (SixChecked.cons blockDone47 (SixChecked.cons blockDone49 (SixChecked.cons blockDone50 SixChecked.nil))))) blockTest51

theorem blockDone52 : SixDone (3,862998148125,1717970723392,99) :=
  scanSix_sound SixChecked.nil blockTest52

theorem blockDone53 : SixDone (3,916379476875,1823152604416,105) :=
  scanSix_sound SixChecked.nil blockTest53

theorem blockDone54 : SixDone (3,1129904791875,2243880128512,129) :=
  scanSix_sound SixChecked.nil blockTest54

theorem blockDone55 : SixDone (3,1343430106875,2664607652608,153) :=
  scanSix_sound SixChecked.nil blockTest55

theorem blockDone56 : SixDone (3,1396811435625,2769789533632,159) :=
  scanSix_sound SixChecked.nil blockTest56

theorem blockDone57 : SixDone (4,8896888125,17530313504,69) :=
  scanSix_sound (SixChecked.cons blockDone52 (SixChecked.cons blockDone53 (SixChecked.cons blockDone54 (SixChecked.cons blockDone55 (SixChecked.cons blockDone56 SixChecked.nil))))) blockTest57

theorem blockDone58 : SixDone (3,940281564375,1869556375456,99) :=
  scanSix_sound SixChecked.nil blockTest58

theorem blockDone59 : SixDone (3,998443310625,1984019010688,105) :=
  scanSix_sound SixChecked.nil blockTest59

theorem blockDone60 : SixDone (3,1231090295625,2441869551616,129) :=
  scanSix_sound SixChecked.nil blockTest60

theorem blockDone61 : SixDone (4,9693624375,19077105872,75) :=
  scanSix_sound (SixChecked.cons blockDone58 (SixChecked.cons blockDone59 (SixChecked.cons blockDone60 SixChecked.nil))) blockTest61

theorem blockDone62 : SixDone (4,12880569375,25264275344,99) :=
  scanSix_sound SixChecked.nil blockTest62

theorem blockDone63 : SixDone (5,132789375,257798728,63) :=
  scanSix_sound (SixChecked.cons blockDone57 (SixChecked.cons blockDone61 (SixChecked.cons blockDone62 SixChecked.nil))) blockTest63

theorem blockDone64 : SixDone (3,1032768275625,2050481185984,99) :=
  scanSix_sound SixChecked.nil blockTest64

theorem blockDone65 : SixDone (3,1096650849375,2176020850432,105) :=
  scanSix_sound SixChecked.nil blockTest65

theorem blockDone66 : SixDone (4,10647095625,20923277408,75) :=
  scanSix_sound (SixChecked.cons blockDone64 (SixChecked.cons blockDone65 SixChecked.nil)) blockTest66

theorem blockDone67 : SixDone (5,145850625,282746992,69) :=
  scanSix_sound (SixChecked.cons blockDone66 SixChecked.nil) blockTest67

theorem blockDone68 : SixDone (5,158911875,307695256,75) :=
  scanSix_sound SixChecked.nil blockTest68

theorem blockDone69 : SixDone (5,7577701875,14723633804,61) :=
  scanSix_sound SixChecked.nil blockTest69

theorem blockDone70 : SixDone (5,6114841875,11904479972,55) :=
  scanSix_sound SixChecked.nil blockTest70

theorem blockDone71 : SixDone (6,2176875,4158044,45) :=
  scanSix_sound (SixChecked.cons blockDone63 (SixChecked.cons blockDone67 (SixChecked.cons blockDone68 (SixChecked.cons blockDone69 (SixChecked.cons blockDone70 SixChecked.nil))))) blockTest71

theorem blockDone72 : SixDone (5,8674543125,16774494506,63) :=
  scanSix_sound SixChecked.nil blockTest72

theorem blockDone73 : SixDone (6,142205625,270556363,55) :=
  scanSix_sound (SixChecked.cons blockDone72 SixChecked.nil) blockTest73

theorem blockDone74 : SixDone (4,15104019375,29482799984,75) :=
  scanSix_sound SixChecked.nil blockTest74

theorem blockDone75 : SixDone (5,206904375,398416216,69) :=
  scanSix_sound (SixChecked.cons blockDone74 SixChecked.nil) blockTest75

theorem blockDone76 : SixDone (6,3088125,5859062,63) :=
  scanSix_sound (SixChecked.cons blockDone75 SixChecked.nil) blockTest76

theorem blockDone77 : SixDone (5,10749763125,20746938542,63) :=
  scanSix_sound SixChecked.nil blockTest77

theorem blockDone78 : SixDone (6,176225625,334628041,61) :=
  scanSix_sound (SixChecked.cons blockDone77 SixChecked.nil) blockTest78

theorem blockDone79 : SixDone (6,111830625,213288757,49) :=
  scanSix_sound SixChecked.nil blockTest79

theorem blockDone80 : SixDone (7,50625,94501,43) :=
  scanSix_sound (SixChecked.cons blockDone71 (SixChecked.cons blockDone73 (SixChecked.cons blockDone76 (SixChecked.cons blockDone78 (SixChecked.cons blockDone79 SixChecked.nil))))) blockTest80

theorem blockDone81 : SixDone (4,242340609375,477074205872,75) :=
  scanSix_sound SixChecked.nil blockTest81

theorem blockDone82 : SixDone (4,222422203125,438392513504,69) :=
  scanSix_sound SixChecked.nil blockTest82

theorem blockDone83 : SixDone (5,3319734375,6446948728,63) :=
  scanSix_sound (SixChecked.cons blockDone81 (SixChecked.cons blockDone82 SixChecked.nil)) blockTest83

theorem blockDone84 : SixDone (4,266177390625,523242677408,75) :=
  scanSix_sound SixChecked.nil blockTest84

theorem blockDone85 : SixDone (5,3646265625,7070846992,69) :=
  scanSix_sound (SixChecked.cons blockDone84 SixChecked.nil) blockTest85

theorem blockDone86 : SixDone (6,54421875,103983044,45) :=
  scanSix_sound (SixChecked.cons blockDone83 (SixChecked.cons blockDone85 SixChecked.nil)) blockTest86

theorem blockDone87 : SixDone (7,1265625,2363251,43) :=
  scanSix_sound (SixChecked.cons blockDone86 SixChecked.nil) blockTest87

theorem blockDone88 : SixDone (7,31640625,59082001,43) :=
  scanSix_sound SixChecked.nil blockTest88

theorem blockDone89 : SixDone (7,791015625,1477050751,43) :=
  scanSix_sound SixChecked.nil blockTest89

theorem closePower2 : SixDone (7, 81*5^2, 121*powerSum 5 2, 43) := blockDone51
theorem closePower4 : SixDone (7, 81*5^4, 121*powerSum 5 4, 43) := blockDone80
theorem closePower6 : SixDone (7, 81*5^6, 121*powerSum 5 6, 43) := blockDone87
theorem closePower8 : SixDone (7, 81*5^8, 121*powerSum 5 8, 43) := blockDone88
theorem closePower10 : SixDone (7, 81*5^10, 121*powerSum 5 10, 43) := blockDone89

end OddWeirdSubproblems

namespace OddWeirdSubproblems

theorem settle_seven {b : ℕ} {xs : Coordinates} (hb : 2 ≤ b)
    (ht : tailSix xs 43) (hl : xs.length = 7)
    (hsize : 81 * 5^b * number xs < 10^21)
    (heq : 121 * powerSum 5 b * divisorSum xs = 2 * (81 * 5^b * number xs) + 2) : False := by
  have hn2 : (81 * 5^b * number xs).Coprime 2 :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr
      ⟨by decide, (by decide : Nat.Coprime 5 2).pow_left b⟩,
      (tail_avoids (by decide : Nat.Prime 2) (by decide : 2 < 43) ht).symm⟩
  have hcop : (81 * 5^b * number xs).Coprime (121 * powerSum 5 b * divisorSum xs) := by
    rw [heq, Nat.coprime_mul_right_add_right]
    exact hn2
  have h3 : Nat.Coprime 3 (powerSum 5 b) :=
    (hcop.of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 81) _) _)).of_dvd_right
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have hmax : b ≤ 10 := by
    by_contra! h
    have hlow := tail_lower ht
    rw [hl] at hlow
    have hle := Nat.mul_le_mul (Nat.mul_le_mul_left 81
      (Nat.pow_le_pow_right (by decide : 0 < 5) (show 11 ≤ b from h))) hlow
    exact hsize.not_ge (le_trans (by decide) hle)
  have hchecked : SixDone (7, 81*5^b, 121*powerSum 5 b, 43) := by
    interval_cases b
    · exact closePower2
    · exact absurd h3 (by decide)
    · exact closePower4
    · exact absurd h3 (by decide)
    · exact closePower6
    · exact absurd h3 (by decide)
    · exact closePower8
    · exact absurd h3 (by decide)
    · exact closePower10
  have hs := (pow_pos (by decide : 0 < 5) b).trans_le (ps_ge 5 b)
  exact hchecked xs ht hl le_rfl (by omega) hsize hcop heq

end OddWeirdSubproblems

open OddWeirdSubproblems

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H3_R3_H3_R1_H1_R1_H2_R1.H3 := by
  intro xs ys hslot hprime n hbound hweird _
  obtain ⟨hf, ht, hl⟩ := hslot
  obtain ⟨⟨p,a⟩, rest, h3, hr, rfl⟩ := List.forall₂_cons_left_iff.mp hf
  obtain ⟨⟨q,b⟩, tail, h5, he, rfl⟩ := List.forall₂_cons_left_iff.mp hr
  have hnil := List.forall₂_nil_left_iff.mp he
  have hp : 3 = p := h3.2.1
  have ha : 4 = a := h3.2.2.2 rfl
  have hq : 5 = q := h5.2.1
  have hb : 2 ≤ b := h5.2.2.1
  subst tail p a q
  change 81 * (5 ^ b * number ys) < 10^21 at hbound
  change (81 * (5 ^ b * number ys)).Weird at hweird
  rw [← mul_assoc] at hbound hweird
  exact settle_seven hb ht hl hbound (exact_excess hb ht hl hprime hbound hweird)
