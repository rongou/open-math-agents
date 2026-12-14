import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1
import Mathlib

namespace GrimmBounded

-- These three general certificate lemmas use the proof in the accepted parent
-- reduction, whose corresponding helpers are private.

/-- A divisor of a product of prime powers occurs in the list of products obtained by
lowering the exponents. -/
private theorem mem_prime_power_products (pe : List (ℕ × ℕ)) (d : ℕ)
    (hp : ∀ x ∈ pe, x.1.Prime)
    (hd : d ∣ (pe.map fun x => x.1 ^ x.2).prod) :
    d ∈ pe.foldr (fun x ds =>
      (List.range (x.2 + 1)).flatMap fun e => ds.map (fun a => x.1 ^ e * a)) [1] := by
  induction pe generalizing d with
  | nil => simpa using hd
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    obtain ⟨e, he, rfl⟩ := (Nat.dvd_prime_pow (hp x (by simp))).mp ha
    refine List.mem_flatMap.mpr ⟨e, List.mem_range.mpr (by omega), ?_⟩
    exact List.mem_map.mpr ⟨b, ih b (by
      intro y hy
      exact hp y (List.mem_cons_of_mem x hy)) hb, rfl⟩

/-- Taking a sufficiently high power of the lcm accounts for every small-prime exponent
that can occur in a smooth number below the given bound. -/
private theorem smooth_dvd_lcm_pow (m k bound : ℕ) (hm : m ∈ Nat.smoothNumbers (k + 1))
    (hb : m ≤ bound) :
    m ∣ ((Finset.Ico 1 (k + 1)).lcm id) ^ Nat.log 2 bound := by
  let L := (Finset.Ico 1 (k + 1)).lcm id
  have hL : L ≠ 0 := by
    simp [L, Finset.lcm_eq_zero_iff]
  rw [← Nat.factorization_le_iff_dvd hm.1 (pow_ne_zero _ hL)]
  intro p
  rw [Nat.factorization_pow]
  change m.factorization p ≤ Nat.log 2 bound * L.factorization p
  by_cases hp0 : m.factorization p = 0
  · simp [hp0]
  have hpp : p.Prime := by
    by_contra h
    exact hp0 (Nat.factorization_eq_zero_of_not_prime m h)
  have hpk : p < k + 1 := Nat.mem_smoothNumbers'.mp hm p hpp
    (Nat.dvd_of_factorization_pos hp0)
  have hpL : p ∣ L := Finset.dvd_lcm (f := id) (Finset.mem_Ico.mpr ⟨hpp.one_le, hpk⟩)
  have hpLf : 1 ≤ L.factorization p := (hpp.pow_dvd_iff_le_factorization hL).mp (by
    simpa using hpL)
  have hp_pow : 2 ^ m.factorization p ≤ bound :=
    (Nat.pow_le_pow_left hpp.two_le _).trans
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm.1) (Nat.ordProj_dvd m p)).trans hb)
  have hexp := Nat.le_log_of_pow_le (by decide : 1 < 2) hp_pow
  exact hexp.trans (by simpa using Nat.mul_le_mul_left (Nat.log 2 bound) hpLf)

private theorem smooth_count_le_range_count (n k start width M : ℕ)
    (hstart : start ≤ n) (hwidth : n + k ≤ start + width)
    (hdiv : ∀ i : Fin k, n + i ∈ Nat.smoothNumbers (k + 1) → n + i ∣ M) :
    (Finset.univ.filter (fun i : Fin k => n + i ∈ Nat.smoothNumbers (k + 1))).card ≤
      (List.range width).countP (fun i => M % (start + i) == 0) := by
  let pred := fun i => M % (start + i) == 0
  change _ ≤ (List.range width).countP pred
  have hr : (List.range width).toFinset = Finset.range width := by
    ext i
    simp
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter pred), List.toFinset_filter, hr]
  apply Finset.card_le_card_of_injOn (fun i : Fin k => n + i.1 - start)
  · intro i hi
    have his := (Finset.mem_filter.mp hi).2
    have hik := i.2
    have heq : start + (n + i.1 - start) = n + i.1 := by omega
    simp [pred, heq, Nat.mod_eq_zero_of_dvd (hdiv i his), show n + i.1 - start < width by omega]
  · intro i _ j _ hij
    change n + i.1 - start = n + j.1 - start at hij
    exact Fin.ext (by omega)

private theorem certified_window (n k : ℕ) (hkn : k < n)
    (hle : n ≤ (Finset.Ico 1 k).lcm id)
    (hdvd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, (n + i).Composite)
    (twoExponent : ℕ) (oddPowers : List (ℕ × ℕ))
    (M C : ℕ)
    (hM : M = ((Finset.Ico 1 (k + 1)).lcm id) ^ Nat.log 2 ((Finset.Ico 1 k).lcm id + k))
    (hC : C = Nat.primeCounting k)
    (hL : 2 ^ twoExponent * (oddPowers.map fun x => x.1 ^ x.2).prod =
      (Finset.Ico 1 k).lcm id)
    (hprimes : ∀ x ∈ oddPowers, x.1.Prime)
    (hcheck :
      let ds := oddPowers.foldr (fun x ds =>
        (List.range (x.2 + 1)).flatMap fun e => ds.map (fun a => x.1 ^ e * a)) [1]
      ∀ e : Fin (twoExponent + 1), ds.all (fun odd =>
        let d := 2 ^ e.val * odd
        let start := d - (k - 1)
        if (List.range (2 * k - 1)).countP (fun i => M % (start + i) == 0) ≤ C then true
        else (List.range k).all (fun j =>
          let x := d - j
          if k < x then
            decide ((List.range k).countP (fun i => M % (x + i) == 0) ≤ C) ||
              (List.range k).any (fun i => decide (Nat.Prime (x + i)))
          else true)) = true) :
    (Finset.univ.filter (fun i : Fin k => n + i ∈ Nat.smoothNumbers (k + 1))).card ≤
      Nat.primeCounting k := by
  let ds := oddPowers.foldr (fun x ds =>
    (List.range (x.2 + 1)).flatMap fun e => ds.map (fun a => x.1 ^ e * a)) [1]
  let count := fun start width =>
    (List.range width).countP (fun i => M % (start + i) == 0)
  let covered := fun d =>
    if count (d - (k - 1)) (2 * k - 1) ≤ C then true
    else (List.range k).all (fun j =>
      let x := d - j
      if k < x then decide (count x k ≤ C) ||
        (List.range k).any (fun i => decide (Nat.Prime (x + i))) else true)
  change ∀ e : Fin (twoExponent + 1), ds.all (fun d => covered (2 ^ e.val * d)) = true at hcheck
  obtain ⟨j, hj⟩ := hdvd
  have hfactor : n + j.val ∣ 2 ^ twoExponent * (oddPowers.map fun x => x.1 ^ x.2).prod := by
    rw [hL]
    exact hj
  obtain ⟨a, d, ha, hd, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hfactor
  obtain ⟨e, he, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ha
  have hanchor : n + j.val = 2 ^ e * d := by simpa only [ha] using heq
  have hmem : d ∈ ds := mem_prime_power_products oddPowers d hprimes hd
  have hcovered : covered (n + j.val) = true := by
    rw [hanchor]
    exact List.all_eq_true.mp (hcheck ⟨e, by omega⟩) _ hmem
  have hdiv : ∀ i : Fin k, n + i ∈ Nat.smoothNumbers (k + 1) → n + i ∣ M := by
    intro i hi
    rw [hM]
    exact smooth_dvd_lcm_pow (n + i) k _ hi (by have := i.2; omega)
  rw [← hC]
  have hjlt := j.2
  let start := n + j.val - (k - 1)
  by_cases hwide : count start (2 * k - 1) ≤ C
  · exact (smooth_count_le_range_count n k start (2 * k - 1) M (by dsimp [start]; omega)
      (by dsimp [start]; omega) hdiv).trans hwide
  have hall : (List.range k).all (fun j' =>
      let x := n + j.val - j'
      if k < x then decide (count x k ≤ C) ||
        (List.range k).any (fun i => decide (Nat.Prime (x + i))) else true) = true := by
    simpa only [covered, show ¬ count (n + j.val - (k - 1)) (2 * k - 1) ≤ C from hwide,
      if_false] using hcovered
  have h := List.all_eq_true.mp hall _ (List.mem_range.mpr hjlt)
  simp only [show n + j.val - j.val = n by omega, hkn, if_true, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hcount | hprime
  · exact (smooth_count_le_range_count n k n k M le_rfl le_rfl hdiv).trans hcount
  · obtain ⟨i, hi, hpi⟩ := List.any_eq_true.mp hprime
    exact False.elim ((hcomp ⟨i, List.mem_range.mp hi⟩).2 (of_decide_eq_true hpi))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 12000 in
theorem small_k_15_to_20 (n k : ℕ) (hkLow : 15 ≤ k) (hkLimit : k ≤ 20) (hkn : k < n)
    (hle : n ≤ (Finset.Ico 1 k).lcm id)
    (hdvd : ∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id)
    (hcomp : ∀ i : Fin k, (n + i).Composite) :
    (Finset.univ.filter (fun i : Fin k => n + i ∈ Nat.smoothNumbers (k + 1))).card ≤
      Nat.primeCounting k := by
  interval_cases k
  · apply certified_window n 15 hkn hle hdvd hcomp 3 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
      10501671000078875486953174308167535041101376011514170586047820502924464542822957056000000000000000000 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    dsimp only
    intro e
    fin_cases e <;> decide +kernel
  · apply certified_window n 16 hkn hle hdvd hcomp 3 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
      2752950042644676735651852925840270305814479113162370734108919857918630833113781254488064000000000000000000 6
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    dsimp only
    intro e
    fin_cases e <;> decide +kernel
  · apply certified_window n 17 hkn hle hdvd hcomp 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
      474345091070365449608713851918221986278171138306343944868511476687780974149654332635955125009933609602118920165130240000000000000000000 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    dsimp only
    intro e
    fin_cases e <;> decide +kernel
  · apply certified_window n 18 hkn hle hdvd hcomp 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
      10689475387258323840718726386517629440387465398706575971786559916051509929737455755614464108035645240787775227712898906911289285559779223142400000000000000000000000 7
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    dsimp only
    intro e
    fin_cases e <;> decide +kernel
  · apply certified_window n 19 hkn hle hdvd hcomp 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1)]
      2756063462027337872302733944291637279607072449865422796854210855690954980141252000111159941410210726031588145223013796063082856677305913285952854079135756233736151734681600000000000000000000000 8
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    dsimp only
    intro e
    fin_cases e <;> decide +kernel
  · apply certified_window n 20 hkn hle hdvd hcomp 4 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1)]
      8094044700707142845897621228841483375125934883475199477361096225697942663833017061553842340697282458405182431956635597345358083840821746848518398903935632378476549278043355419485406523080892047425536000000000000000000000000000 8
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    dsimp only
    intro e
    fin_cases e <;> decide +kernel

end GrimmBounded

/-!
A kernel-checked divisor certificate proves the smooth-number bound for
15 ≤ k ≤ 20. Each interval with an LCM divisor is covered by a window of length
2*k-1. A sparse covering window certifies the whole interval; otherwise the
certificate examines each possible start and finds either a small smooth count
or a prime. Every smooth number under consideration divides a checked power
of the LCM of 1 through k, so divisibility provides a safe upper bound on counts.

For larger k, an anchor n+j dividing the LCM is either the LCM itself (so n
lies within k-1 of the upper endpoint) or is a proper divisor with an integer
quotient at least two. The residual hypotheses ask for the two resulting
families of intervals.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1

/-- The remaining windows anchored at the LCM itself. Their starts are
determined by the anchor's position in the interval. -/
def H1 : Prop :=
  ∀ n k : ℕ, 21 ≤ k → k < 2 ^ 38 → k < n →
    ∀ j : Fin k, n + j.val = (Finset.Ico 1 k).lcm id →
      k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
      (∀ i : Fin k, (n + i).Composite) →
      (Finset.univ.filter (fun i : Fin k => (n + i) ∈ Nat.smoothNumbers (k + 1))).card ≤
        Nat.primeCounting k

/-- The remaining windows anchored at a proper LCM divisor. The quotient
parametrizes the possible anchor values and is at least two. -/
def H2 : Prop :=
  ∀ n k : ℕ, 21 ≤ k → k < 2 ^ 38 → k < n →
    ∀ (j : Fin k) (q : ℕ), 2 ≤ q → (n + j.val) * q = (Finset.Ico 1 k).lcm id →
      k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
      (∀ i : Fin k, (n + i).Composite) →
      (Finset.univ.filter (fun i : Fin k => (n + i) ∈ Nat.smoothNumbers (k + 1))).card ≤
        Nat.primeCounting k

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1.H2 := by
  intro hfull hproper n k hklo hkhi hkn hnL hanchor hlog hcomp
  by_cases hsmall : k ≤ 20
  · exact GrimmBounded.small_k_15_to_20 n k hklo hsmall hkn hnL hanchor hcomp
  · obtain ⟨j, q, hq⟩ := hanchor
    have hk21 : 21 ≤ k := by omega
    have hq0 : q ≠ 0 := by
      intro hz
      simp only [hz, mul_zero] at hq
      omega
    by_cases hone : q = 1
    · exact hfull n k hk21 hkhi hkn j (by simpa only [hone, mul_one] using hq.symm) hlog hcomp
    · exact hproper n k hk21 hkhi hkn j q (by omega) hq.symm hlog hcomp

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1

