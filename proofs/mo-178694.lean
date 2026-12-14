import OMAStatements.S_mo_178694
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
The survivor choices give their binomial total by Vandermonde's identity.
Preserving full donors and then concentrating the remainder gives a common
packed state. Its common mass contracts the distance between distributions.
-/

open scoped BigOperators

namespace OMA.S_mo_178694.UrnMix

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private noncomputable def advance (K : V → V → ℝ) (v : V → ℝ) (y : V) : ℝ :=
  ∑ x, v x * K x y

private def delta (x y : V) : ℝ := if y = x then 1 else 0

private theorem prob_delta (x : V) : prob (delta x) := by
  refine ⟨fun y => ?_, by simp [delta]⟩
  simp only [delta]
  split_ifs <;> norm_num

omit [DecidableEq V] in
private theorem prob_advance {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {p : V → ℝ} (hp : prob p) : prob (advance K p) := by
  refine ⟨fun y => Finset.sum_nonneg (fun x _ => mul_nonneg (hp.1 x) ((hK x).1 y)), ?_⟩
  unfold advance
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, fun x => (hK x).2, mul_one, hp.2]

omit [DecidableEq V] in
private theorem prob_iterate {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {p : V → ℝ} (hp : prob p) (n : ℕ) : prob ((advance K)^[n] p) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact prob_advance hK ih

omit [DecidableEq V] in
private theorem advance_adjoint (K : V → V → ℝ) (v f : V → ℝ) :
    (∑ y, advance K v y * f y) = ∑ x, v x * step K f x := by
  unfold advance step
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

omit [DecidableEq V] in
private theorem advance_iterate_adjoint (K : V → V → ℝ) (n : ℕ) (v f : V → ℝ) :
    (∑ y, (advance K)^[n] v y * f y) = ∑ x, v x * (step K)^[n] f x := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply' (advance K), Function.iterate_succ_apply (step K),
      advance_adjoint, ih]

private theorem advance_power (K : V → V → ℝ) (n : ℕ) (v : V → ℝ) :
    advance (power K n) v = (advance K)^[n] v := by
  funext y
  have h := advance_iterate_adjoint K n v (delta y)
  have he : (∑ z, (advance K)^[n] v z * delta y z) = (advance K)^[n] v y := by
    simp [delta, mul_ite]
  rw [he] at h
  exact h.symm

private theorem power_row (K : V → V → ℝ) (n : ℕ) (s : V) :
    power K n s = (advance K)^[n] (delta s) := by
  rw [← advance_power]
  funext y
  simp [advance, delta, ite_mul]

private theorem power_prob {K : V → V → ℝ} (hK : ∀ x, prob (K x)) (n : ℕ) (s : V) :
    prob (power K n s) := by
  rw [power_row]
  exact prob_iterate hK (prob_delta s) n

private theorem power_succ_left (K : V → V → ℝ) (n : ℕ) (s a : V) :
    power K (n+1) s a = ∑ t, K s t * power K n t a := by
  unfold power
  rw [Function.iterate_succ_apply']
  rfl

omit [DecidableEq V] in
private noncomputable def variation (p q : V → ℝ) : ℝ := ∑ x, |p x - q x|

omit [DecidableEq V] in
private theorem variation_nonneg (p q : V → ℝ) : 0 ≤ variation p q :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

omit [DecidableEq V] in
private theorem eq_of_variation_zero {p q : V → ℝ} (h : variation p q = 0) : p = q := by
  funext x
  have hx := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => abs_nonneg (p y - q y))).mp
    h x (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_eq_zero.mp hx)

omit [DecidableEq V] in
private theorem variation_le_two {p q : V → ℝ} (hp : prob p) (hq : prob q) :
    variation p q ≤ 2 := by
  calc
    variation p q ≤ ∑ x, (p x + q x) := Finset.sum_le_sum fun x _ => by
      simpa only [abs_of_nonneg (hp.1 x), abs_of_nonneg (hq.1 x)] using abs_sub (p x) (q x)
    _ = 2 := by rw [Finset.sum_add_distrib, hp.2, hq.2]; norm_num

omit [DecidableEq V] in
private theorem prob_le_one {p : V → ℝ} (hp : prob p) (x : V) : p x ≤ 1 :=
  (Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)).trans_eq hp.2

/-- A common mass at one state contracts the sum of absolute differences. -/
private theorem advance_contraction {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {a : V} {b : ℝ} (hm : ∀ x, b ≤ K x a) {p q : V → ℝ}
    (hp : prob p) (hq : prob q) :
    variation (advance K p) (advance K q) ≤ (1-b) * variation p q := by
  let R (x y : V) : ℝ := K x y - b * delta a y
  have hR (x y : V) : 0 ≤ R x y := by
    by_cases h : y = a
    · subst y
      simpa [R, delta] using sub_nonneg.mpr (hm x)
    · simpa [R, delta, h] using (hK x).1 y
  have hmass (x : V) : ∑ y, R x y = 1-b := by
    simp only [R, Finset.sum_sub_distrib, ← Finset.mul_sum, (hK x).2, (prob_delta a).2, mul_one]
  have hz : ∑ x, (p x-q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have he (y : V) :
      advance K p y - advance K q y = ∑ x, (p x-q x) * R x y := by
    calc
      _ = ∑ x, (p x-q x) * K x y := by simp only [advance, sub_mul, Finset.sum_sub_distrib]
      _ = _ := by simp only [R, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  calc
    variation (advance K p) (advance K q) = ∑ y, |∑ x, (p x-q x) * R x y| := by
      simp only [variation, he]
    _ ≤ ∑ y, ∑ x, |p x-q x| * R x y := by
      apply Finset.sum_le_sum
      intro y _
      simpa only [abs_mul, fun x => abs_of_nonneg (hR x y)] using
        Finset.abs_sum_le_sum_abs (fun x => (p x-q x) * R x y) Finset.univ
    _ = (1-b) * variation p q := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hmass, ← Finset.sum_mul, variation, mul_comm]

private theorem eq_zero_of_contraction {b d : ℝ} (hb : 0 < b) (hd : 0 ≤ d)
    (h : d ≤ (1-b)*d) : d = 0 := by
  apply le_antisymm _ hd
  by_contra! hpos
  nlinarith only [h, mul_pos hb hpos]

private theorem stationary_of_minorization {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {m : ℕ} {a : V} {b : ℝ} (hb : 0 < b) (hm : ∀ x, b ≤ power K m x a) :
    ∃ p, stationary K p ∧ (∀ q, stationary K q → q = p) := by
  let P := power K m
  let M := advance P
  have hP : ∀ x, prob (P x) := power_prob hK m
  have hM : M = (advance K)^[m] := funext (advance_power K m)
  have hnonempty : (stdSimplex ℝ V).Nonempty := ⟨delta a, prob_delta a⟩
  have hcont : Continuous (fun v => variation (M v) v) := by
    unfold variation M advance
    fun_prop
  obtain ⟨p, hp, hmin⟩ := (isCompact_stdSimplex ℝ V).exists_isMinOn hnonempty hcont.continuousOn
  have hp' : prob p := hp
  have hMp := prob_advance hP hp'
  have hfix : M p = p := by
    apply eq_of_variation_zero
    apply eq_zero_of_contraction hb (variation_nonneg _ _)
    exact ((isMinOn_iff.mp hmin) (M p) hMp).trans (advance_contraction hP hm hMp hp')
  have huniq {q : V → ℝ} (hq : prob q) (hqfix : M q = q) : q = p := by
    have h := advance_contraction hP hm hq hp'
    change variation (M q) (M p) ≤ _ at h
    rw [hqfix, hfix] at h
    exact eq_of_variation_zero (eq_zero_of_contraction hb (variation_nonneg _ _) h)
  have hcomm : M (advance K p) = advance K (M p) := by
    rw [hM, ← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have hstat : advance K p = p :=
    huniq (prob_advance hK hp') (by rw [hcomm, hfix])
  refine ⟨p, ⟨hp', congrFun hstat⟩, ?_⟩
  intro q hq
  apply huniq hq.1
  rw [hM]
  exact Function.iterate_fixed (funext hq.2) m

omit [DecidableEq V] in
private theorem expectation_difference {p q f : V → ℝ} {D : ℝ}
    (hp : prob p) (hq : prob q) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ D) :
    |(∑ x, p x * f x) - ∑ x, q x * f x| ≤ (D/2) * variation p q := by
  have hz : ∑ x, (p x-q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp.2, hq.2, sub_self]
  have he : (∑ x, p x * f x) - ∑ x, q x * f x = ∑ x, (p x-q x) * (f x-D/2) := calc
    _ = ∑ x, (p x-q x) * f x := by simp only [sub_mul, Finset.sum_sub_distrib]
    _ = _ := by simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hz, zero_mul, sub_zero]
  rw [he]
  calc
    _ ≤ ∑ x, |(p x-q x) * (f x-D/2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, |p x-q x| * (D/2) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith only [(hf x).1, (hf x).2]
    _ = _ := by rw [← Finset.sum_mul, variation, mul_comm]

private theorem mixing_bound {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {m : ℕ} {a : V} {b : ℝ} (hm : ∀ x, b ≤ power K m x a)
    {p f : V → ℝ} (hp : stationary K p) {D : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ D)
    (s : V) (t r : ℕ) :
    |(step K)^[m*t+r] f s - ∑ x, p x * f x| ≤ (1-b)^t * D := by
  let P := power K m
  let M := advance P
  have hP : ∀ x, prob (P x) := power_prob hK m
  have hM : M = (advance K)^[m] := funext (advance_power K m)
  have hfix : M p = p := by
    rw [hM]
    exact Function.iterate_fixed (funext hp.2) m
  have hcoef : 0 ≤ 1-b := sub_nonneg.mpr ((hm a).trans (prob_le_one (hP a) a))
  let v := (advance K)^[r] (delta s)
  have hv : prob v := prob_iterate hK (prob_delta s) r
  have hvar : ∀ j, variation (M^[j] v) p ≤ (1-b)^j * 2 := by
    intro j
    induction j with
    | zero => simpa using variation_le_two hv hp.1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      calc
        _ ≤ (1-b) * variation (M^[j] v) p := by
          have h := advance_contraction hP hm (prob_iterate hP hv j) hp.1
          change variation (M (M^[j] v)) (M p) ≤ _ at h
          rwa [hfix] at h
        _ ≤ (1-b) * ((1-b)^j * 2) := mul_le_mul_of_nonneg_left ih hcoef
        _ = _ := by rw [pow_succ', mul_assoc]
  have he : (advance K)^[m*t+r] (delta s) = M^[t] v := by
    rw [Function.iterate_add_apply, Function.iterate_mul, ← hM]
  have havg : (∑ x, (M^[t] v) x * f x) = (step K)^[m*t+r] f s := by
    rw [← he, advance_iterate_adjoint]
    simp [delta, ite_mul]
  rw [← havg]
  calc
    _ ≤ (D/2) * variation (M^[t] v) p := expectation_difference (prob_iterate hP hv t) hp.1 hf
    _ ≤ (D/2) * ((1-b)^t * 2) := mul_le_mul_of_nonneg_left (hvar t)
      (div_nonneg ((hf s).1.trans (hf s).2) (by norm_num))
    _ = _ := by ring

open Filter in
private theorem mixing_tendsto {K : V → V → ℝ} (hK : ∀ x, prob (K x))
    {m : ℕ} (hm₀ : 0 < m) {a : V} {b : ℝ} (hb : 0 < b) (hm : ∀ x, b ≤ power K m x a)
    {p f : V → ℝ} (hp : stationary K p) {D : ℝ} (hf : ∀ x, 0 ≤ f x ∧ f x ≤ D) (s : V) :
    Tendsto (fun j : ℕ => (step K)^[j] f s) atTop (nhds (∑ x, p x * f x)) := by
  have hcoef : 0 ≤ 1-b := sub_nonneg.mpr ((hm a).trans (prob_le_one (power_prob hK m a) a))
  have hlim : Tendsto (fun j : ℕ => (1-b)^(j/m) * D) atTop (nhds 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hcoef (by linarith only [hb])).comp
      (Nat.tendsto_div_const_atTop hm₀.ne')
    simpa only [zero_mul, Function.comp_apply] using ht.mul_const D
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hlim
  rw [Real.dist_eq]
  simpa only [Nat.div_add_mod] using mixing_bound hK hm hp hf s (j/m) (j%m)

end OMA.S_mo_178694.UrnMix

namespace OMA.S_mo_178694

open Multiset

private theorem mem_configurations {n C : ℕ} {s : Multiset ℕ} :
    s ∈ configurations n C ↔ s.card = n ∧ ∀ a ∈ s, a ≤ C := by
  induction n generalizing s with
  | zero =>
    simp only [configurations, Finset.mem_singleton, card_eq_zero]
    exact ⟨fun h => ⟨h, by simp [h]⟩, And.left⟩
  | succ n ih =>
    constructor
    · intro hs
      rw [configurations, Finset.mem_biUnion] at hs
      obtain ⟨a, ha, hi⟩ := hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hc, hcap⟩ := ih.mp ht
      refine ⟨by simp [hc], ?_⟩
      intro b hb
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · exact Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      · exact hcap b hb
    · rintro ⟨hc, hcap⟩
      obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero
        (show s ≠ 0 by intro h; simp [h] at hc)
      obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
      rw [configurations, Finset.mem_biUnion]
      refine ⟨a, Finset.mem_range.mpr (Nat.lt_succ_of_le (hcap a (mem_cons_self _ _))),
        Finset.mem_image.mpr ⟨t, ih.mpr ⟨by simpa using hc, ?_⟩, rfl⟩⟩
      exact fun b hb => hcap b (mem_cons_of_mem hb)

private theorem state_spec {N C B : ℕ} (s : State N C B) :
    s.val.card = N+1 ∧ (∀ a ∈ s.val, a ≤ C) ∧ s.val.sum = B := by
  have hs := Finset.mem_filter.mp s.property
  exact ⟨(mem_configurations.mp hs.1).1, (mem_configurations.mp hs.1).2, hs.2⟩

private def stateOf {N C B : ℕ} (s : Multiset ℕ) (hcard : s.card = N+1)
    (hcap : ∀ a ∈ s, a ≤ C) (hsum : s.sum = B) : State N C B :=
  ⟨s, Finset.mem_filter.mpr ⟨mem_configurations.mpr ⟨hcard, hcap⟩, hsum⟩⟩

private theorem sum_cons_configurations (n C R j : ℕ) (hj : j ≤ C)
    (f : Multiset ℕ → ℕ) :
    (∑ k ∈ (configurations (n+1) C).filter (fun k => k.sum = R),
      if j ∈ k then f (k.erase j) else 0) =
    if j ≤ R then
      ∑ k ∈ (configurations n C).filter (fun k => k.sum = R-j), f k
    else 0 := by
  classical
  by_cases hR : j ≤ R
  · rw [if_pos hR, ← Finset.sum_filter]
    have he :
        ((configurations (n+1) C).filter (fun k => k.sum = R)).filter (fun k => j ∈ k) =
        ((configurations n C).filter (fun k => k.sum = R-j)).image (j ::ₘ ·) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_image, mem_configurations]
      constructor
      · rintro ⟨⟨⟨hc, hcap⟩, hs⟩, hjk⟩
        have hk := cons_erase hjk
        have hsum : j + (k.erase j).sum = R := by simpa only [← sum_cons, hk] using hs
        exact ⟨k.erase j, ⟨⟨by
          have := card_erase_add_one hjk
          omega, fun a ha => hcap a (mem_of_mem_erase ha)⟩, by omega⟩, hk⟩
      · rintro ⟨k, ⟨⟨hc, hcap⟩, hs⟩, rfl⟩
        refine ⟨⟨⟨by simp [hc], ?_⟩, by simp only [sum_cons, hs]; omega⟩, mem_cons_self _ _⟩
        intro a ha
        rcases mem_cons.mp ha with rfl | ha
        · exact hj
        · exact hcap a ha
    rw [he, Finset.sum_image]
    · simp only [erase_cons_head]
    · intro s _ t _ h
      simpa only [erase_cons_head] using congrArg (fun k : Multiset ℕ => k.erase j) h
  · rw [if_neg hR]
    apply Finset.sum_eq_zero
    intro k hk
    have hsum := (Finset.mem_filter.mp hk).2
    apply if_neg
    intro hm
    have he := congrArg Multiset.sum (cons_erase hm)
    simp only [sum_cons, hsum] at he
    omega

private theorem sum_ways {C : ℕ} (as : List ℕ) (hcap : ∀ a ∈ as, a ≤ C) (R : ℕ) :
    (∑ k ∈ (configurations as.length C).filter (fun k => k.sum = R), ways as k) =
      as.sum.choose R := by
  classical
  induction as generalizing R with
  | nil =>
    cases R <;> simp [configurations, ways]
  | cons a as ih =>
    simp only [List.length_cons, List.sum_cons, ways]
    -- The Vandermonde reindexing follows Joshua Copeland (Erdos1079.erdos_1079.lean).
    rw [Finset.sum_comm, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm (j : ℕ) (hj : j ∈ Finset.range (a+1)) :
        (∑ k ∈ (configurations (as.length+1) C).filter (fun k => k.sum = R),
          if j ∈ k then a.choose j * ways as (k.erase j) else 0) =
        if j ≤ R then a.choose j * as.sum.choose (R-j) else 0 := by
      have hjC := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (hcap a (by simp))
      rw [sum_cons_configurations _ _ _ _ hjC (fun k => a.choose j * ways as k)]
      split_ifs with h
      · rw [← Finset.mul_sum, ih (fun b hb => hcap b (by simp [hb]))]
      · rfl
    rw [Finset.sum_congr rfl hterm]
    calc
      _ = ∑ j ∈ Finset.range (a+1) ∪ Finset.range (R+1),
            if j ≤ R then a.choose j * as.sum.choose (R-j) else 0 := by
        apply Finset.sum_subset Finset.subset_union_left
        intro j _ hj
        simp [Nat.choose_eq_zero_of_lt (show a < j by simpa using hj)]
      _ = _ := by
        symm
        calc
          (∑ j ∈ Finset.range (R+1), a.choose j * as.sum.choose (R-j)) =
              ∑ j ∈ Finset.range (R+1),
                if j ≤ R then a.choose j * as.sum.choose (R-j) else 0 := by
                  apply Finset.sum_congr rfl
                  intro j hj
                  simp [Nat.le_of_lt_succ (Finset.mem_range.mp hj)]
          _ = _ := by
            apply Finset.sum_subset Finset.subset_union_right
            intro j _ hj
            simp [show ¬ j ≤ R by simpa using hj]

private theorem minimum_cons_donors {N C B : ℕ} (s : State N C B) :
    minimum s.val ::ₘ (donors s.val : Multiset ℕ) = s.val := by
  have he := Multiset.sort_eq (s := s.val) (r := (· ≤ ·))
  cases h : s.val.sort (· ≤ ·) with
  | nil =>
    rw [h] at he
    change (0 : Multiset ℕ) = s.val at he
    have hc : (0 : Multiset ℕ).card = N+1 := by rw [he]; exact (state_spec s).1
    simp at hc
  | cons a as =>
    rw [h] at he
    simp only [minimum, donors, h, List.headD_cons, List.tail_cons]
    exact he

private theorem donor_spec {N C B : ℕ} (s : State N C B) :
    (donors s.val).length = N ∧ (∀ a ∈ donors s.val, a ≤ C) ∧
      (donors s.val).sum = B - minimum s.val := by
  have he := minimum_cons_donors s
  obtain ⟨hc, hcap, hsum⟩ := state_spec s
  refine ⟨?_, ?_, ?_⟩
  · have hh := congrArg Multiset.card he
    simpa only [card_cons, coe_card, hc, Nat.add_right_cancel_iff] using hh
  · intro a ha
    apply hcap a
    rw [← he]
    exact mem_cons_of_mem (Multiset.mem_coe.mpr ha)
  · have hh := congrArg Multiset.sum he
    simp only [sum_cons, sum_coe, hsum] at hh
    omega

private theorem minimum_mem {N C B : ℕ} (s : State N C B) :
    minimum s.val ∈ s.val := by
  exact Eq.mp (congrArg (fun t => minimum s.val ∈ t) (minimum_cons_donors s)) (mem_cons_self _ _)

private theorem total_eq {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) :
    total s = (B-minimum s.val).choose (B-C) := by
  obtain ⟨hlen, hcap, hsum⟩ := donor_spec s
  unfold total
  change (∑ t ∈ (states N C B).attach,
    if C ∈ t.val then ways (donors s.val) (t.val.erase C) else 0) = _
  calc
    _ = ∑ t ∈ states N C B, if C ∈ t then ways (donors s.val) (t.erase C) else 0 :=
      Finset.sum_attach (states N C B) (fun t => if C ∈ t then ways (donors s.val) (t.erase C) else 0)
    _ = _ := by
      unfold states
      rw [sum_cons_configurations _ _ _ _ le_rfl (ways (donors s.val)), if_pos hCB]
      simpa only [hlen, hsum] using sum_ways (donors s.val) hcap (B-C)

private theorem kernel_prob {N C B : ℕ} (hCB : C ≤ B) (s : State N C B) :
    UrnMix.prob (kernel s) := by
  have hmin := (state_spec s).2.1 _ (minimum_mem s)
  have ht : 0 < total s := by
    rw [total_eq hCB]
    exact Nat.choose_pos (by omega)
  refine ⟨fun t => by unfold kernel; positivity, ?_⟩
  simp only [kernel, ← Finset.sum_div, ← Nat.cast_sum]
  exact div_self (by exact_mod_cast ht.ne')

private theorem kernel_of_lt {N C B : ℕ} (hBC : B < C) (s t : State N C B) :
    kernel s t = 0 := by
  have h : C ∉ t.val := by
    intro hm
    have he := congrArg Multiset.sum (cons_erase hm)
    simp only [sum_cons, (state_spec t).2.2] at he
    omega
  simp [kernel, weight, h]

private theorem minimum_le_member {N C B : ℕ} (s : State N C B) {a : ℕ}
    (ha : a ∈ s.val) : minimum s.val ≤ a := by
  have hm := (Multiset.mem_sort (r := (· ≤ ·))).mpr ha
  have hp := Multiset.pairwise_sort (s := s.val) (r := (· ≤ ·))
  cases h : s.val.sort (· ≤ ·) with
  | nil => simp [h] at hm
  | cons b bs =>
    simp only [h, List.mem_cons] at hm
    simp only [h, List.pairwise_cons] at hp
    simp only [minimum, h, List.headD_cons]
    rcases hm with rfl | hm
    · exact le_rfl
    · exact hp.1 _ hm

private theorem minimum_lt_capacity {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N*C)
    (s : State N C B) : minimum s.val < C := by
  obtain ⟨hc, hcap, hsum⟩ := state_spec s
  have hm := hcap _ (minimum_mem s)
  by_contra! h
  have he : s.val = replicate (N+1) C := by
    apply Multiset.eq_replicate.mpr
    exact ⟨hc, fun a ha => le_antisymm (hcap a ha) (h.trans (minimum_le_member s ha))⟩
  rw [he, sum_replicate] at hsum
  change (N+1)*C = B at hsum
  rw [Nat.add_mul, one_mul] at hsum
  omega

private theorem count_full_bound {N C B : ℕ} (hC : 0 < C) (s : State N C B) :
    s.val.count C ≤ B/C := by
  have h := sum_filter_add_sum_filter_not (s := s.val) (· = C)
  rw [filter_eq', sum_replicate, (state_spec s).2.2] at h
  change s.val.count C * C + _ = B at h
  exact (Nat.le_div_iff_mul_le hC).mpr (by omega)

private theorem donors_split_full {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N*C)
    (s : State N C B) :
    ∃ rest, (donors s.val).Perm (List.replicate (s.val.count C) C ++ rest) := by
  have hmin := minimum_lt_capacity hC hB s
  have hcount : (donors s.val : Multiset ℕ).count C = s.val.count C := by
    simpa only [count_cons_of_ne (ne_of_gt hmin)] using
      congrArg (Multiset.count C) (minimum_cons_donors s)
  obtain ⟨rest, hr⟩ := Quotient.exists_rep
    ((donors s.val : Multiset ℕ).filter (fun a => ¬ a = C))
  change (rest : Multiset ℕ) = _ at hr
  refine ⟨rest, Multiset.coe_eq_coe.mp ?_⟩
  symm
  change (List.replicate (s.val.count C) C : Multiset ℕ) + (rest : Multiset ℕ) =
    (donors s.val : Multiset ℕ)
  rw [coe_replicate, hr, ← hcount, ← filter_eq']
  exact filter_add_not (p := fun a : ℕ => a = C) _

private theorem ways_pos_of_pairs {as ks : List ℕ}
    (h : List.Forall₂ (fun a k => k ≤ a) as ks) :
    0 < ways as (ks : Multiset ℕ) := by
  induction h with
  | nil => simp [ways]
  | @cons a k as ks hak _ ih =>
    rw [ways]
    have hk : k ∈ Finset.range (a+1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hak)
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hk)
    change 0 < if k ∈ k ::ₘ (ks : Multiset ℕ) then
      a.choose k * ways as ((k ::ₘ (ks : Multiset ℕ)).erase k) else 0
    simpa only [mem_cons_self, if_pos, erase_cons_head] using Nat.mul_pos (Nat.choose_pos hak) ih

private theorem pairs_capacity {as ks : List ℕ}
    (h : List.Forall₂ (fun a k => k ≤ a) as ks) {C : ℕ}
    (hcap : ∀ a ∈ as, a ≤ C) : ∀ k ∈ ks, k ≤ C := by
  induction h with
  | nil => simp
  | @cons a k as ks hak _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hak.trans (hcap a (by simp))
    · exact ih (fun b hb => hcap b (List.mem_cons_of_mem _ hb)) j hj

private theorem exists_kept_list (as : List ℕ) (R : ℕ) (hR : R ≤ as.sum) :
    ∃ ks, ks.sum = R ∧ List.Forall₂ (fun a k => k ≤ a) as ks := by
  induction as generalizing R with
  | nil =>
    have h0 : R = 0 := Nat.eq_zero_of_le_zero hR
    exact ⟨[], h0.symm, .nil⟩
  | cons a as ih =>
    let k := min a R
    have hk : R-k ≤ as.sum := by
      simp only [List.sum_cons] at hR
      by_cases ha : a ≤ R
      · simp only [k, min_eq_left ha]
        omega
      · simp [k, min_eq_right (by omega : R ≤ a)]
    obtain ⟨ks, hsum, hpair⟩ := ih (R-k) hk
    exact ⟨k::ks, by rw [List.sum_cons, hsum, Nat.add_sub_of_le (min_le_right a R)],
      .cons (min_le_left a R) hpair⟩

private theorem zero_pairs (as : List ℕ) :
    List.Forall₂ (fun a k => k ≤ a) as (List.replicate as.length 0) := by
  induction as with
  | nil => exact .nil
  | cons a as ih =>
    rw [List.length_cons, List.replicate_succ]
    exact .cons (Nat.zero_le a) ih

private theorem kernel_lower_of_weight {N C B : ℕ} (hCB : C ≤ B)
    {s t : State N C B} (hw : 0 < weight s t) : (1 : ℝ)/2^B ≤ kernel s t := by
  have ht : total s ≤ 2^B := by
    rw [total_eq hCB]
    exact (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le B _))
  have htpos : 0 < total s :=
    hw.trans_le (Finset.single_le_sum (f := weight s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  have htpos' : 0 < (total s : ℝ) := by exact_mod_cast htpos
  calc
    _ ≤ (1 : ℝ)/total s := one_div_le_one_div_of_le htpos' (by exact_mod_cast ht)
    _ ≤ kernel s t := div_le_div_of_nonneg_right (by exact_mod_cast hw) htpos'.le

private theorem step_of_kept_list {N C B : ℕ} (hCB : C ≤ B)
    (s : State N C B) {as ks : List ℕ} (hp : (donors s.val).Perm as)
    (hk : List.Forall₂ (fun a k => k ≤ a) as ks) (hsum : ks.sum = B-C) :
    ∃ t : State N C B, t.val = C ::ₘ (ks : Multiset ℕ) ∧ (1 : ℝ)/2^B ≤ kernel s t := by
  obtain ⟨ks', hk', hp'⟩ := List.perm_comp_forall₂ hp hk
  have he : (ks' : Multiset ℕ) = ks := Multiset.coe_eq_coe.mpr hp'
  obtain ⟨hlen, hcap, _⟩ := donor_spec s
  have hcard : (C ::ₘ (ks' : Multiset ℕ)).card = N+1 := by
    rw [card_cons, coe_card, ← hk'.length_eq, hlen]
  have hcap' (a : ℕ) (ha : a ∈ C ::ₘ (ks' : Multiset ℕ)) : a ≤ C := by
    rcases mem_cons.mp ha with rfl | ha
    · exact le_rfl
    · exact pairs_capacity hk' hcap a (mem_coe.mp ha)
  have hsum' : (C ::ₘ (ks' : Multiset ℕ)).sum = B := by
    rw [he, sum_cons, sum_coe, hsum, Nat.add_sub_of_le hCB]
  let t : State N C B := stateOf (C ::ₘ (ks' : Multiset ℕ)) hcard hcap' hsum'
  refine ⟨t, congrArg (C ::ₘ ·) he, kernel_lower_of_weight hCB ?_⟩
  simpa only [weight, t, stateOf, mem_cons_self, if_pos, erase_cons_head] using ways_pos_of_pairs hk'

private theorem packed_state {N C B : ℕ} (hC : 0 < C) (hB : B ≤ N*C) :
    ∃ a : State N C B, a.val = packed N C B := by
  have hdiv : B/C ≤ N := Nat.div_le_of_le_mul (by rwa [Nat.mul_comm])
  refine ⟨stateOf (packed N C B) ?_ ?_ ?_, rfl⟩
  · simp only [packed, card_add, card_cons, card_replicate]
    omega
  · intro a ha
    simp only [packed, mem_add, mem_cons] at ha
    rcases ha with ha | rfl | ha
    · exact (eq_of_mem_replicate ha).le
    · exact (Nat.mod_lt B hC).le
    · simp [eq_of_mem_replicate ha]
  · simpa [packed, nsmul_eq_mul, Nat.mul_comm C (B/C), Nat.add_comm] using Nat.div_add_mod B C

private theorem count_packed {N C B : ℕ} (hC : 0 < C) :
    (packed N C B).count C = B/C := by
  simp [packed, count_add, count_cons_of_ne (ne_of_gt (Nat.mod_lt B hC)),
    count_replicate, hC.ne]

private theorem step_increases_full {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N*C)
    (s : State N C B) (hs : s.val.count C < B/C) :
    ∃ t : State N C B, s.val.count C < t.val.count C ∧ (1 : ℝ)/2^B ≤ kernel s t := by
  let l := s.val.count C
  obtain ⟨rest, hp⟩ := donors_split_full hC hB s
  have hmul : l*C + C ≤ B := by
    simpa only [Nat.succ_mul] using (Nat.le_div_iff_mul_le hC).mp (Nat.succ_le_of_lt hs)
  have hrest := hp.sum_eq
  simp only [List.sum_append, List.sum_replicate, (donor_spec s).2.2] at hrest
  change B - minimum s.val = l*C + rest.sum at hrest
  have hmin := (minimum_lt_capacity hC hB s).le
  obtain ⟨ks, hsum, hk⟩ := exists_kept_list rest (B-C-l*C) (by omega)
  obtain ⟨t, ht, hK⟩ := step_of_kept_list hCB s hp
    (List.rel_append (List.forall₂_refl (List.replicate l C)) hk)
    (by
      simp only [List.sum_append, List.sum_replicate, hsum]
      change l*C + (B-C-l*C) = B-C
      omega)
  refine ⟨t, ?_, hK⟩
  rw [ht]
  change l < (C ::ₘ ((List.replicate l C : Multiset ℕ) + (ks : Multiset ℕ))).count C
  rw [count_cons_self, count_add, coe_replicate, count_replicate_self]
  omega

private theorem step_to_packed {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N*C)
    (s a : State N C B) (ha : a.val = packed N C B) (hs : s.val.count C = B/C) :
    (1 : ℝ)/2^B ≤ kernel s a := by
  let q := B/C
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hC).mpr (by simpa using hCB)
  have hqs : q-1+1 = q := Nat.sub_add_cancel hq
  obtain ⟨rest, hp⟩ := donors_split_full hC hB s
  rw [hs] at hp
  have hlen : rest.length = N-q := by
    have he := hp.length_eq
    simp only [(donor_spec s).1, List.length_append, List.length_replicate] at he
    omega
  have hrep : List.replicate q C = List.replicate (q-1) C ++ [C] := by
    nth_rw 1 [← hqs]
    exact List.replicate_succ'
  have hk : List.Forall₂ (fun a k => k ≤ a) (List.replicate q C ++ rest)
      (List.replicate (q-1) C ++ (B%C :: List.replicate (N-q) 0)) := by
    rw [hrep, List.append_assoc, List.singleton_append, ← hlen]
    exact List.rel_append (List.forall₂_refl _) (.cons (Nat.mod_lt B hC).le (zero_pairs rest))
  have hsum : (List.replicate (q-1) C ++ (B%C :: List.replicate (N-q) 0)).sum = B-C := by
    simp only [List.sum_append, List.sum_cons, List.sum_replicate, nsmul_zero, add_zero]
    change (q-1)*C + B%C = B-C
    have h1 : (q-1)*C + C = q*C := by
      simpa only [Nat.add_mul, one_mul] using congrArg (· * C) hqs
    have h2 : q*C + B%C = B := by
      simpa only [q, Nat.mul_comm C (B/C)] using Nat.div_add_mod B C
    omega
  obtain ⟨t, ht, hK⟩ := step_of_kept_list hCB s hp hk hsum
  have hta : t = a := by
    apply Subtype.ext
    rw [ht, ha]
    unfold packed
    change C ::ₘ ((List.replicate (q-1) C : Multiset ℕ) +
      (B%C ::ₘ (List.replicate (N-q) 0 : Multiset ℕ))) = _
    simp only [coe_replicate, ← cons_add, ← Multiset.replicate_succ, hqs, q]
  rwa [hta] at hK

private theorem packed_minorization {N C B : ℕ} (hC : 0 < C) (hCB : C ≤ B) (hB : B ≤ N*C)
    (a : State N C B) (ha : a.val = packed N C B) :
    ∀ s, blockMass C B ≤ UrnMix.power kernel (B/C+1) s a := by
  let ε : ℝ := 1/2^B
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hrows (s : State N C B) := kernel_prob hCB s
  have hfull : a.val.count C = B/C := ha ▸ count_packed hC
  suffices h : ∀ (n : ℕ) (s : State N C B),
      (s = a ∨ B/C+1 ≤ n+s.val.count C) → ε^n ≤ UrnMix.power kernel n s a by
    exact fun s => h _ s (Or.inr (Nat.le_add_right _ _))
  intro n
  induction n with
  | zero =>
    intro s hs
    rcases hs with rfl | hs
    · simp [UrnMix.power]
    · have := count_full_bound hC s
      omega
  | succ n ih =>
    intro s hs
    have ht : ∃ t : State N C B, ε ≤ kernel s t ∧
        (t = a ∨ B/C+1 ≤ n+t.val.count C) := by
      by_cases he : s.val.count C = B/C
      · exact ⟨a, step_to_packed hC hCB hB s a ha he, Or.inl rfl⟩
      · have hlt := lt_of_le_of_ne (count_full_bound hC s) he
        obtain ⟨t, hlt', ht⟩ := step_increases_full hC hCB hB s hlt
        refine ⟨t, ht, Or.inr ?_⟩
        rcases hs with h | h
        · exact (he (by simpa only [h] using hfull)).elim
        · omega
    obtain ⟨t, ht, htn⟩ := ht
    rw [UrnMix.power_succ_left, pow_succ']
    refine (mul_le_mul ht (ih t htn) (pow_nonneg hε _) ((hrows s).1 t)).trans ?_
    exact Finset.single_le_sum
      (fun u _ => mul_nonneg ((hrows s).1 u) ((UrnMix.power_prob hrows n u).1 a)) (Finset.mem_univ t)

private theorem kernel_no_full {N C B : ℕ} (s t : State N C B) (h : C ∉ t.val) :
    kernel s t = 0 := by
  simp [kernel, weight, h]

private theorem stationary_certifies {N C B : ℕ} {p : State N C B → ℝ}
    (hp : UrnMix.stationary kernel p) (h : ℕ) (L U : ℝ)
    (hb : ∀ s : State N C B, C ∈ s.val →
      L ≤ (UrnMix.step kernel)^[h] (fun z => (minimum z.val : ℝ)) s ∧
      (UrnMix.step kernel)^[h] (fun z => (minimum z.val : ℝ)) s ≤ U) :
    L ≤ ∑ z, p z * minimum z.val ∧ (∑ z, p z * minimum z.val) ≤ U := by
  let f (z : State N C B) : ℝ := minimum z.val
  have hzero (s : State N C B) (hs : C ∉ s.val) : p s = 0 := by
    rw [← hp.2 s]
    simp [fun x => kernel_no_full x s hs]
  have hfix : UrnMix.advance kernel p = p := funext hp.2
  have haven := UrnMix.advance_iterate_adjoint kernel h p f
  rw [Function.iterate_fixed hfix] at haven
  change L ≤ ∑ z, p z * f z ∧ (∑ z, p z * f z) ≤ U
  rw [haven]
  constructor
  · calc
      L = ∑ s, p s * L := by rw [← Finset.sum_mul, hp.1.2, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : C ∈ s.val
        · exact mul_le_mul_of_nonneg_left (hb s hs).1 (hp.1.1 s)
        · simp [hzero s hs]
  · calc
      _ ≤ ∑ s, p s * U := by
        apply Finset.sum_le_sum
        intro s _
        by_cases hs : C ∈ s.val
        · exact mul_le_mul_of_nonneg_left (hb s hs).2 (hp.1.1 s)
        · simp [hzero s hs]
      _ = U := by rw [← Finset.sum_mul, hp.1.2, one_mul]

end OMA.S_mo_178694

open OMA.S_mo_178694 in
theorem OMA.solution : type_of% @OMA.S_mo_178694.main := by
  refine ⟨fun _ _ _ h s t => OMA.S_mo_178694.kernel_of_lt h s t, ?_⟩
  intro N C B hC hCB hB
  have hrows (s : State N C B) := OMA.S_mo_178694.kernel_prob hCB s
  obtain ⟨a, ha⟩ := OMA.S_mo_178694.packed_state hC hB
  have hmass := OMA.S_mo_178694.packed_minorization hC hCB hB a ha
  refine ⟨fun s => ⟨OMA.S_mo_178694.total_eq hCB s, hrows s⟩, ⟨a, ha, hmass⟩, ?_⟩
  have hpos : 0 < blockMass C B := by
    unfold blockMass
    positivity
  obtain ⟨p, hp, hu⟩ := UrnMix.stationary_of_minorization hrows hpos hmass
  have hf (s : State N C B) : 0 ≤ (minimum s.val : ℝ) ∧ (minimum s.val : ℝ) ≤ C := by
    refine ⟨by positivity, ?_⟩
    exact_mod_cast (OMA.S_mo_178694.state_spec s).2.1 _ (OMA.S_mo_178694.minimum_mem s)
  exact ⟨p, hp, hu, UrnMix.mixing_bound hrows hmass hp hf,
    UrnMix.mixing_tendsto hrows (Nat.succ_pos _) hpos hmass hp hf,
    OMA.S_mo_178694.stationary_certifies hp⟩
