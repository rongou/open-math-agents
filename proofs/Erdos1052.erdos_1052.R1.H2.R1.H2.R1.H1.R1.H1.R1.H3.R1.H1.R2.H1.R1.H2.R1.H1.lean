import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1


namespace Erdos1052SizeFour.TerminalBounds

theorem odd_prime_factor {m : ℕ} (hmo : Odd m) (hm1 : m ≠ 1) :
    ∃ r k : ℕ, r.Prime ∧ r ≠ 2 ∧ m = r * k ∧ 1 ≤ k := by
  have hm0 : 0 < m := hmo.pos
  refine ⟨m.minFac, m / m.minFac, Nat.minFac_prime hm1, fun h => ?_, ?_, ?_⟩
  · have := Nat.minFac_dvd m
    rw [h] at this
    exact (Nat.not_even_iff_odd.mpr hmo) (even_iff_two_dvd.mpr this)
  · exact (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  · exact Nat.div_pos (Nat.minFac_le hm0) (Nat.minFac_pos m)

-- p + 1 = 2 * c * (2^e * m) with m odd, for an odd prime p and an odd c ∣ p + 1.
theorem split_odd {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hc : Nat.Coprime 2 c) (hd : c ∣ p + 1) :
    ∃ e m : ℕ, Odd m ∧ p + 1 = 2 * c * (2 ^ e * m) := by
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  obtain ⟨j, hj⟩ : 2 * c ∣ p + 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h2 hd
  have hj0 : j ≠ 0 := by
    rintro rfl
    omega
  obtain ⟨e, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hj0
  exact ⟨e, m, hmo, hj⟩

theorem parent_floor {p q bound small : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : Nat.Coprime 2 q) (hd : q ∣ p + 1) (hsq : ¬ q * q ∣ p + 1)
    (hbound : bound + 1 ≤ 2 * q * small)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ p + 1 → small ≤ r)
    (hpure : ∀ e, p + 1 = 2 * q * 2 ^ e → bound ≤ p) : bound ≤ p := by
  obtain ⟨e, m, hm, heq⟩ := split_odd hp hp2 hc hd
  by_cases hm1 : m = 1
  · exact hpure e (by simpa [hm1] using heq)
  obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hm hm1
  have hrd : r ∣ p + 1 := ⟨2 * q * 2 ^ e * k, by rw [heq]; ring⟩
  have hrq : r ≠ q := by
    rintro rfl
    exact hsq ⟨2 * 2 ^ e * k, by rw [heq]; ring⟩
  have hrs := hother r hr hr2 hrq hrd
  have hmul : small ≤ 2 ^ e * (r * k) :=
    hrs.trans ((Nat.le_mul_of_pos_right r hk).trans (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow))
  have hcmp := hbound.trans (Nat.mul_le_mul_left (2 * q) hmul)
  omega

theorem pure_parent_19 {p e : ℕ} (hp : p.Prime)
    (h37 : p ≠ 37) (h151 : p ≠ 151) (h607 : p ≠ 607)
    (heq : p + 1 = 2 * 19 * 2 ^ e) : 67753 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 11 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 11 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> first
    | exact h37 (by decide)
    | exact h151 (by decide)
    | exact h607 (by decide)
    | norm_num at hp

theorem pure_parent_7927 {p e : ℕ} (hp : p.Prime)
    (heq : p + 1 = 2 * 7927 * 2 ^ e) : 49955953 ≤ p := by
  by_contra hlt
  have hpow : 2 ^ e < 2 ^ 12 := by
    generalize 2 ^ e = x at heq
    norm_num
    omega
  have he : e < 12 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hpow
  obtain rfl : p = 2 * 7927 * 2 ^ e - 1 := by omega
  clear heq hlt
  interval_cases e <;> norm_num at hp

end Erdos1052SizeFour.TerminalBounds

namespace Erdos1052SizeFour.PathEnvelope

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem generic_antitone {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    generic q ≤ generic p := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold generic
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem fold_max_le {xs : List ℚ} {a bound : ℚ} (ha : a ≤ bound)
    (hx : ∀ x ∈ xs, x ≤ bound) : xs.foldl max a ≤ bound := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hx x (by simp))) (fun y hy => hx y (by simp [hy]))

theorem init_le_fold_max (xs : List ℚ) (a : ℚ) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

theorem mem_le_fold_max {xs : List ℚ} {x : ℚ} (hx : x ∈ xs) (a : ℚ) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (le_max_right a x).trans (init_le_fold_max ys (max a x))
    · exact ih h (max a y)

private def weight (children : ℕ → List ℕ) (tail : ℕ → ℕ) : ℕ → ℕ → ℚ
  | 0, c => generic c
  | d + 1, c => (1 + 1 / (c : ℚ)) *
    ((children c).map (weight children tail d)).foldl max (generic (tail c))

variable {children : ℕ → List ℕ} {tail : ℕ → ℕ}

theorem weight_bounds
    (hchildren : ∀ c, 2 ≤ c → ∀ p ∈ children c, 2 * c ≤ p + 1)
    (htail : ∀ c, 2 ≤ c → 2 * c ≤ tail c + 1)
    (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ weight children tail d c ∧
      weight children tail d c ≤ generic c := by
  induction d generalizing c with
  | zero => exact ⟨one_add_le_B hc, le_rfl⟩
  | succ d ih =>
    have ht := htail c hc
    have hbase : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
    change _ ≤ (1 + 1 / (c : ℚ)) *
      ((children c).map (weight children tail d)).foldl max (generic (tail c)) ∧
      (1 + 1 / (c : ℚ)) *
      ((children c).map (weight children tail d)).foldl max (generic (tail c)) ≤ _
    constructor
    · apply le_mul_of_one_le_right hbase
      refine le_trans ?_ (init_le_fold_max _ _)
      have htc : (2 : ℚ) ≤ tail c := by exact_mod_cast (show 2 ≤ tail c by omega)
      unfold generic
      rw [le_div_iff₀ (by linarith)]
      linarith
    · let bound := ((children c).map generic).foldl max (generic (tail c))
      have hfun (p : ℕ) (hp : p ∈ children c) : weight children tail d p ≤ generic p :=
        (ih (by have := hchildren c hc p hp; omega)).2
      have hf : ((children c).map (weight children tail d)).foldl max (generic (tail c)) ≤ bound := by
        apply fold_max_le (init_le_fold_max _ _)
        intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hfun p hp).trans (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _)
      refine (mul_le_mul_of_nonneg_left hf hbase).trans ?_
      have hpos : 0 < 1 + 1 / (c : ℚ) := by positivity
      change (1 + 1 / (c : ℚ)) * bound ≤ generic c
      rw [mul_comm, ← le_div_iff₀ hpos]
      change ((children c).map generic).foldl max (generic (tail c)) ≤ _
      apply fold_max_le
      · exact (le_div_iff₀ hpos).mpr (by simpa [mul_comm, generic] using B_step hc ht)
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (le_div_iff₀ hpos).mpr
          (by simpa [mul_comm, generic] using B_step hc (hchildren c hc p hp))

theorem weight_step_of_child {c p d : ℕ} (hp : p ∈ children c) :
    (1 + 1 / (c : ℚ)) * weight children tail d p ≤ weight children tail (d + 1) c := by
  exact mul_le_mul_of_nonneg_left
    (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _) (by positivity)

theorem weight_step_of_tail {c p d : ℕ} (ht : 2 ≤ tail c) (hp : tail c ≤ p) :
    (1 + 1 / (c : ℚ)) * generic p ≤ weight children tail (d + 1) c := by
  exact mul_le_mul_of_nonneg_left
    ((generic_antitone ht hp).trans (init_le_fold_max _ _)) (by positivity)

theorem weight_antitone_succ
    (hchildren : ∀ c, 2 ≤ c → ∀ p ∈ children c, 2 * c ≤ p + 1)
    (htail : ∀ c, 2 ≤ c → 2 * c ≤ tail c + 1)
    (d : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    weight children tail (d + 1) c ≤ weight children tail d c := by
  induction d generalizing c with
  | zero => exact (weight_bounds hchildren htail 1 hc).2
  | succ d ih =>
    simp only [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine fold_max_le (init_le_fold_max _ _) fun x hx => ?_
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hcp := hchildren c hc p hp
    exact (ih (by omega : 2 ≤ p)).trans (mem_le_fold_max (List.mem_map.mpr ⟨p, hp, rfl⟩) _)

end Erdos1052SizeFour.PathEnvelope

namespace Erdos1052SizeFour.FourthCertificate

private def trialDivisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 73, 79,
   83, 113, 127, 131, 137, 149, 173, 193, 199, 211, 257, 281, 383, 499, 547, 673,
   827, 829, 1087, 1151, 1951, 2017]

private def passesTrial (p : ℕ) : Bool := trialDivisors.all fun d => p % d != 0

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

private def pathWeight : ℕ → ℕ → ℚ
  | 0, p => generic p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (pathWeight depth)
    (1 + 1 / (p : ℚ)) * bounds.foldl max (generic (512 * p - 1))

end Erdos1052SizeFour.FourthCertificate

open scoped BigOperators

namespace Erdos1052SizeFour.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

private def generic (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

theorem spacing {u p q j k : ℕ} (hp : p + 1 = 2 ^ j * u)
    (hq : q + 1 = 2 ^ k * u) (hp3 : (p + 1) % 3 = 2)
    (hq3 : (q + 1) % 3 = 2) (hlt : p < q) : 4 * (p + 1) ≤ q + 1 := by
  have hjk : j < k := by
    by_contra hn
    have hh : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    have hh' := Nat.mul_le_mul_right u hh
    omega
  have hgap : j + 2 ≤ k := by
    by_contra hn
    have he : k = j + 1 := by omega
    rw [he, pow_succ] at hq
    have hdouble : q + 1 = 2 * (p + 1) := by rw [hq, hp]; ring
    omega
  have hh : 2 ^ (j + 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hgap
  calc
    4 * (p + 1) = 2 ^ (j + 2) * u := by rw [hp, pow_add]; ring
    _ ≤ 2 ^ k * u := Nat.mul_le_mul_right u hh
    _ = q + 1 := hq.symm

theorem head_tail (Q H : Finset ℕ) (β : ℕ → ℚ) (X : ℕ)
    (hX : 4 ≤ X) (hβ1 : ∀ p ∈ Q ∪ H, 1 ≤ β p)
    (hβG : ∀ p ∈ Q, β p ≤ generic p)
    (hhead : ∀ p ∈ Q, p + 1 < X → p ∈ H)
    (hspace : ∀ p ∈ Q, ∀ q ∈ Q, p < q → 4 * (p + 1) ≤ q + 1) :
    ∏ p ∈ Q, β p ≤ (∏ p ∈ H, β p) *
      (3 * (X : ℚ) / (3 * (X : ℚ) - 8)) := by
  classical
  let small := Q.filter (fun p => p + 1 < X)
  let large := Q.filter (fun p => ¬ p + 1 < X)
  have hsplit : (∏ p ∈ small, β p) * (∏ p ∈ large, β p) = ∏ p ∈ Q, β p :=
    Finset.prod_filter_mul_prod_filter_not Q (fun p => p + 1 < X) β
  have hs : small ⊆ H := fun p hp => hhead p (Finset.mem_filter.mp hp).1
    (Finset.mem_filter.mp hp).2
  have hsmall : ∏ p ∈ small, β p ≤ ∏ p ∈ H, β p :=
    Finset.prod_le_prod_of_subset_of_one_le hs
      (fun p hp => (zero_le_one.trans (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1))))
      (fun p hp _ => hβ1 p (Finset.mem_union_right _ hp))
  have hlarge : ∏ p ∈ large, β p ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
    refine (Finset.prod_le_prod (g := generic)
      (fun p hp => zero_le_one.trans (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)))
      (fun p hp => hβG p (Finset.mem_filter.mp hp).1)).trans ?_
    exact quad_tail large.card large X rfl hX
      (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp q hq => hspace p (Finset.mem_filter.mp hp).1 q (Finset.mem_filter.mp hq).1)
  rw [← hsplit]
  exact mul_le_mul hsmall hlarge
    (Finset.prod_nonneg fun p hp => zero_le_one.trans
      (hβ1 p (Finset.mem_union_left _ (Finset.mem_filter.mp hp).1)))
    (Finset.prod_nonneg fun p hp => zero_le_one.trans
      (hβ1 p (Finset.mem_union_right _ hp)))

theorem of_fibers (L : Finset ℕ) (f : ℕ → ℕ) (β : ℕ → ℚ) (w : ℕ → ℚ) (D : ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p)
    (hw : ∀ u ∈ L.image f, 0 ≤ w u)
    (hfiber : ∀ u ∈ L.image f, ∏ p ∈ L.filter (fun p => f p = u), β p ≤ 1 + w u)
    (hbudget : ∑ u ∈ L.image f, w u ≤ D) (hD : D < 1) :
    ∏ p ∈ L, β p ≤ 1 / (1 - D) := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := L.image f)
    (fun p hp => Finset.mem_image_of_mem f hp)]
  refine (Finset.prod_le_prod
    (fun u _ => Finset.prod_nonneg fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    hfiber).trans ?_
  have hprod := one_sub_sum_mul_prod_le (L.image f) w hw
  have hnonneg : 0 ≤ ∏ u ∈ L.image f, (1 + w u) :=
    Finset.prod_nonneg fun u hu => by linarith [hw u hu]
  rw [le_div_iff₀ (by linarith)]
  have hfactor : 1 - D ≤ 1 - ∑ u ∈ L.image f, w u := by linarith
  calc
    (∏ u ∈ L.image f, (1 + w u)) * (1 - D) ≤
        (1 - ∑ u ∈ L.image f, w u) * ∏ u ∈ L.image f, (1 + w u) := by
      rw [mul_comm (∏ u ∈ L.image f, (1 + w u))]
      exact mul_le_mul_of_nonneg_right hfactor hnonneg
    _ ≤ 1 := hprod

end Erdos1052SizeFour.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeFour.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem composite_mass (N U : Finset ℕ) (hN : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ u ∉ N ∧
      ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) :
    ∑ u ∈ U, 1 / (u : ℚ) ≤ (∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1)) -
      1 - ∑ p ∈ N, 1 / (p : ℚ) := by
  classical
  have h1N : 1 ∉ N := fun h => Nat.not_prime_one (hN 1 h)
  have h1U : 1 ∉ U := fun h => (hU 1 h).2.1 rfl
  have hd : Disjoint N U := Finset.disjoint_left.mpr fun p hp hu => (hU p hu).2.2.1 hp
  have hs := smooth_recip N hN (insert 1 (N ∪ U)) (fun u hu => by
    rcases Finset.mem_insert.mp hu with he | hu
    · subst u
      exact ⟨one_ne_zero, fun p hp hdiv => False.elim (hp.ne_one (Nat.dvd_one.mp hdiv))⟩
    rcases Finset.mem_union.mp hu with hn | hu
    · exact ⟨(hN u hn).ne_zero, fun p hp hdiv => by
        have he := (Nat.prime_dvd_prime_iff_eq hp (hN u hn)).mp hdiv
        simpa [he] using hn⟩
    · exact ⟨(hU u hu).1, (hU u hu).2.2.2⟩)
  have h1union : 1 ∉ N ∪ U := by simp [h1N, h1U]
  rw [Finset.sum_insert h1union, Finset.sum_union hd] at hs
  simp only [Nat.cast_one, div_one] at hs
  linarith

theorem weight_sum_le (N U : Finset ℕ) (w : ℕ → ℚ) (C : ℚ)
    (hC : 0 ≤ C) (hN : ∀ p ∈ N, p.Prime)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N)
    (hNw : ∀ p ∈ N, 0 ≤ w p)
    (hUw : ∀ u ∈ U, u ∉ N → w u ≤ C * (1 / (u : ℚ))) :
    ∑ u ∈ U, w u ≤ (∑ p ∈ N, w p) +
      C * ((∏ p ∈ N, (p : ℚ) / ((p : ℚ) - 1)) - 1 - ∑ p ∈ N, 1 / (p : ℚ)) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not U (fun u => u ∈ N) w]
  apply add_le_add
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => (Finset.mem_filter.mp hu).2)
      (fun u hu _ => hNw u hu)
  · have ht := composite_mass N (U.filter (fun u => u ∉ N)) hN (fun u hu => by
      obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hu
      exact ⟨(hU u hmem).1, (hU u hmem).2.1, hnot, (hU u hmem).2.2⟩)
    calc
      (∑ u ∈ U with u ∉ N, w u) ≤ ∑ u ∈ U with u ∉ N, C * (1 / (u : ℚ)) :=
        Finset.sum_le_sum fun u hu => hUw u (Finset.mem_filter.mp hu).1 (Finset.mem_filter.mp hu).2
      _ = C * (∑ u ∈ U with u ∉ N, 1 / (u : ℚ)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hC

end Erdos1052SizeFour.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeFour.HigherCertificate

private def scale : ℕ := 1000000000

end Erdos1052SizeFour.HigherCertificate

namespace Erdos1052SizeFour.HigherCertificate

open FourthCertificate

private def precision : ℕ := 100000000000000000000

private def divUp (n d : ℕ) : ℕ := (n + d - 1) / d

theorem le_divUp_mul (n d : ℕ) (hd : 0 < d) : n ≤ divUp n d * d := by
  unfold divUp
  have h1 := Nat.div_add_mod (n + d - 1) d
  have h2 := Nat.mod_lt (n + d - 1) hd
  rw [Nat.mul_comm] at h1
  omega

theorem le_divUp (n d : ℕ) (hd : 0 < d) : (n : ℚ) / d ≤ divUp n d := by
  apply (div_le_iff₀ (by exact_mod_cast hd)).mpr
  exact_mod_cast le_divUp_mul n d hd

private def roundedGeneric (p : ℕ) : ℕ := precision + divUp (2 * precision) (p-1)

private def roundedProduct (l : List ℕ) : ℕ :=
  l.foldl (fun a b => divUp (a*b) precision) precision

theorem generic_round {p : ℕ} (hp : 2 ≤ p) :
    (precision : ℚ) * generic p ≤ roundedGeneric p := by
  have hdiv := le_divUp (2 * precision) (p-1) (by omega)
  have hq : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have he : (precision : ℚ) * generic p = precision + (2 * (precision : ℚ)) / ((p : ℚ) - 1) := by
    unfold generic
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith
    field_simp [hd]
    ring
  rw [he, roundedGeneric, Nat.cast_add]
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at hdiv
  linarith

theorem fold_max_round (l : List ℕ) (f : ℕ → ℚ) (g : ℕ → ℕ) (a : ℚ) (b : ℕ)
    (hab : (precision : ℚ) * a ≤ b)
    (hf : ∀ p ∈ l, (precision : ℚ) * f p ≤ g p) :
    (precision : ℚ) * (l.map f).foldl max a ≤ (l.map g).foldl max b := by
  induction l generalizing a b with
  | nil => exact hab
  | cons p l ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    · rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity)]
      exact max_le_max hab (hf p (by simp))
    · exact fun q hq => hf q (List.mem_cons_of_mem _ hq)

theorem rounded_product_aux (L : List ℕ) (f : ℕ → ℚ) (g : ℕ → ℕ) (a : ℚ) (b : ℕ)
    (ha : 0 ≤ a) (hab : (precision : ℚ) * a ≤ b)
    (hf : ∀ p ∈ L, 0 ≤ f p ∧ (precision : ℚ) * f p ≤ g p) :
    (precision : ℚ) * (a * (L.map f).prod) ≤
      (L.map g).foldl (fun a b => divUp (a*b) precision) b := by
  induction L generalizing a b with
  | nil => simpa using hab
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, List.foldl_cons]
    rw [← mul_assoc a]
    obtain ⟨hfn,hfr⟩ := hf p (by simp)
    apply ih (a * f p) (divUp (b * g p) precision) (mul_nonneg ha hfn) _ (fun q hq => hf q (List.mem_cons_of_mem _ hq))
    have hdiv := le_divUp (b * g p) precision (by decide)
    push_cast at hdiv
    refine le_trans ?_ hdiv
    have hprec : 0 < (precision : ℚ) := by decide
    apply (le_div_iff₀ hprec).mpr
    calc
      _ = ((precision : ℚ) * a) * ((precision : ℚ) * f p) := by ring
      _ ≤ _ := mul_le_mul hab hfr (by positivity) (by positivity)

end Erdos1052SizeFour.HigherCertificate

namespace Erdos1052SizeFour.SimplePath

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open Erdos1052SizeFour.PathEnvelope

private def trialDivisors : List ℕ := 181 :: 233 :: FourthCertificate.trialDivisors

private def passesTrial (p : ℕ) : Bool := trialDivisors.all fun d => p % d != 0

theorem trial_of_prime {p : ℕ} (hp : p.Prime) (h : 2017 < p) :
    passesTrial p = true := by
  unfold passesTrial
  apply List.all_eq_true.mpr
  intro d hd
  have hsmall : trialDivisors.all (fun x => decide (2 ≤ x ∧ x ≤ 2017)) = true := by decide
  have hs : decide (2 ≤ d ∧ d ≤ 2017) = true := List.all_eq_true.mp hsmall d hd
  obtain ⟨hd2, hdl⟩ := of_decide_eq_true hs
  simp only [bne_iff_ne, ne_eq]
  intro hz
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz) with hs | hs <;> omega

private def children (p : ℕ) : List ℕ :=
  ([1, 3, 5, 7].map fun j => 2 ^ j * p - 1).filter passesTrial

private def cutoff (p : ℕ) : ℕ := 512 * p - 1

private def pathWeight (d p : ℕ) : ℚ := weight children cutoff d p

theorem path_eq (d p : ℕ) : pathWeight d p = weight children cutoff d p := rfl

theorem child_size (c : ℕ) (hc : 2 ≤ c) (p : ℕ) (hp : p ∈ children c) :
    2 * c ≤ p + 1 := by
  have hm := (List.mem_filter.mp hp).1
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hm
  have hj1 : 1 ≤ j := by simp at hj; omega
  have hm : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj1
  have := Nat.mul_le_mul_right c hm
  omega

theorem cutoff_size (c : ℕ) (_ : 2 ≤ c) : 2 * c ≤ cutoff c + 1 := by
  unfold cutoff
  omega

theorem parent_mem_or_large {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    p ∈ children c ∨ cutoff c ≤ p := by
  by_cases hbig : cutoff c ≤ p
  · exact Or.inr hbig
  left
  have hcop : Nat.Coprime 2 c := by
    apply Nat.coprime_two_left.mpr
    rcases hc.eq_two_or_odd with h | h
    · omega
    · exact Nat.odd_iff.mpr h
  obtain ⟨e, m, hodd, he⟩ := split_odd hp hp2 hcop hd
  have hm : m = 1 := by
    by_contra hn
    obtain ⟨r, k, hr, hr2, hm, hk⟩ := odd_prime_factor hodd hn
    have hrd : r ∣ p + 1 := ⟨2 * c * (2 ^ e * k), by rw [he, hm]; ring⟩
    have hrge := hother r hr hr2 hrd
    have hrm : r ≤ m := by rw [hm]; exact Nat.le_mul_of_pos_right _ hk
    have hlarge : 256 ≤ 2 ^ e * m := by
      have hh := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
      omega
    have hmul := Nat.mul_le_mul_left (2 * c) hlarge
    have hs : 2 * c * 256 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have heq : p + 1 = 2 * c * 2 ^ e := by simpa [hm] using he
  have he8 : e < 8 := by
    by_contra hn
    have hh : 2 ^ 8 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul := Nat.mul_le_mul_left (2 * c) hh
    have hs : 2 * c * 2 ^ 8 = 512 * c := by ring
    unfold cutoff at hbig
    omega
  have hpgt : 2017 < p := by
    have hh := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
    omega
  refine List.mem_filter.mpr ⟨?_, trial_of_prime hp hpgt⟩
  have hpure : p = 2 ^ (e + 1) * c - 1 := by
    have hh : 2 ^ (e + 1) * c = 2 * c * 2 ^ e := by rw [pow_succ]; ring
    omega
  interval_cases e <;> norm_num at hpure heq
  · exact List.mem_map.mpr ⟨1, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨3, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨5, by simp, hpure.symm⟩
  · omega
  · exact List.mem_map.mpr ⟨7, by simp, hpure.symm⟩
  · omega

theorem pruned_step {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * pathWeight 2 p ≤ pathWeight 2 c := by
  rw [path_eq, path_eq]
  have hcp := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
  have hpge : 2 ≤ p := by omega
  rcases parent_mem_or_large hc hcg hp hp2 hc3 hp3 hd hother with hm | hl
  · exact (mul_le_mul_of_nonneg_left
      (weight_antitone_succ child_size cutoff_size 1 hpge) (by positivity)).trans
      (weight_step_of_child hm)
  · exact (mul_le_mul_of_nonneg_left
      (weight_bounds child_size cutoff_size 2 hpge).2 (by positivity)).trans
      (weight_step_of_tail (by unfold cutoff; omega) hl)

private def capped (β : ℕ → ℚ) (p : ℕ) : ℚ :=
  if 3931 ≤ p then min (β p) (pathWeight 2 p) else β p

theorem capped_le (β : ℕ → ℚ) (p : ℕ) : capped β p ≤ β p := by
  unfold capped
  split <;> simp

theorem capped_bounds (β : ℕ → ℚ) {p : ℕ} (hp : 2 ≤ p)
    (hβ : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ generic p) :
    1 + 1 / (p : ℚ) ≤ capped β p ∧ capped β p ≤ generic p := by
  refine ⟨?_, (capped_le β p).trans hβ.2⟩
  unfold capped
  split
  · rw [le_min_iff, path_eq]
    exact ⟨hβ.1, (weight_bounds child_size cutoff_size 2 hp).1⟩
  · exact hβ.1

theorem capped_step_of {β : ℕ → ℚ} {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1)
    (hold : (1 + 1 / (c : ℚ)) * capped β p ≤ β c)
    (hp5 : 3 ∣ p + 1 → p = 5) (hc5 : 3 ∣ c + 1 → c = 5)
    (hother : 3931 ≤ c → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * capped β p ≤ capped β c := by
  have hpos : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
  by_cases hcg : 3931 ≤ c
  · have hcp := two_mul_le hc hc2 hp hp2 hd
    have hpg : 3931 ≤ p := by omega
    have mod_three (n : ℕ) (hn : n.Prime) (hg : 3931 ≤ n)
        (h : 3 ∣ n + 1 → n = 5) : n % 3 = 1 := by
      have hneq : n ≠ 3 := by omega
      have hn3 : ¬ 3 ∣ n := fun hd =>
        hneq ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hn).mp hd).symm
      have hn2 : ¬ 3 ∣ n + 1 := fun hd => by have he := h hd; omega
      omega
    have hpw : capped β p ≤ pathWeight 2 p := by simp [capped, hpg]
    have hs := pruned_step hc hcg hp hp2 (mod_three c hc hcg hc5) (mod_three p hp hpg hp5)
      hd (hother hcg)
    simpa [capped, hcg, le_min_iff] using
      And.intro hold ((mul_le_mul_of_nonneg_left hpw hpos).trans hs)
  · simpa [capped, hcg] using hold

end Erdos1052SizeFour.SimplePath

namespace Erdos1052SizeFour.SimpleLeafResidues

private def scale : ℕ := 3 * 2 ^ 40

end Erdos1052SizeFour.SimpleLeafResidues

open scoped BigOperators

namespace Erdos1052SizeFour.LossBudget

end Erdos1052SizeFour.LossBudget

namespace Erdos1052SizeFour.SimpleResiduePath

open Erdos1052SizeFour.PathEnvelope
open Erdos1052SizeFour.LossBudget
open Erdos1052SizeFour.SimpleLeafResidues

end Erdos1052SizeFour.SimpleResiduePath

namespace Erdos1052SizeFour.SimpleResidueLeaf

open SimpleResiduePath SimpleLeafResidues LossBudget PathEnvelope

private def powers (r : ℕ) : List ℕ :=
  if r % 3 = 1 then [1, 3, 5, 7, 9] else [2, 4, 6, 8, 10]

private def cutoffFactor (r : ℕ) : ℕ := if r % 3 = 1 then 2048 else 4096

private def headFactor (u e : ℕ) : ℚ :=
  let p := 2 ^ e * u - 1
  if SimplePath.passesTrial p then SimplePath.pathWeight 3 p else 1

private def leafProduct (u : ℕ) : ℚ :=
  ((powers u).map (headFactor u)).prod *
    (3 * ((cutoffFactor u * u : ℕ) : ℚ) / (3 * ((cutoffFactor u * u : ℕ) : ℚ) - 8))

theorem powers_pos {u e : ℕ} (he : e ∈ powers u) : 1 ≤ e := by
  unfold powers at he
  split_ifs at he <;> simp at he <;> omega

end Erdos1052SizeFour.SimpleResidueLeaf

namespace Erdos1052SizeFour.SimpleEightRounding

open HigherCertificate (precision divUp le_divUp roundedGeneric roundedProduct generic_round
  fold_max_round rounded_product_aux scale)
open SimplePath SimpleResidueLeaf
open PathEnvelope (generic)

private def roundedPath : ℕ → ℕ → ℕ
  | 0, p => roundedGeneric p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter passesTrial).map (roundedPath depth)
    divUp ((p + 1) * bounds.foldl max (roundedGeneric (512 * p - 1))) p

private def roundedLeaf (u : ℕ) : ℕ :=
  let limit := cutoffFactor u * u
  let head := ((powers u).map fun j => 2 ^ j * u - 1).filter passesTrial
  divUp (3 * limit * roundedProduct (head.map (roundedPath 3))) (3 * limit - 8) - precision

theorem rounded_path (d : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (precision : ℚ) * pathWeight d p ≤ roundedPath d p := by
  induction d generalizing p with
  | zero => exact generic_round hp
  | succ d ih =>
    let L := (([1,3,5,7].map fun j => 2 ^ j * p - 1).filter passesTrial)
    let A := (L.map (pathWeight d)).foldl max (generic (512*p-1))
    let B := (L.map (roundedPath d)).foldl max (roundedGeneric (512*p-1))
    change (precision : ℚ) * ((1 + 1 / (p : ℚ)) * A) ≤ divUp ((p+1)*B) p
    have hB : (precision : ℚ) * A ≤ B :=
      fold_max_round L _ _ _ _ (generic_round (by omega)) (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
        have hj' : 1 ≤ j := by simp at hj; omega
        have hh := Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        exact ih (by omega))
    have hq : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
    have hdiv := le_divUp ((p+1)*B) p (by omega)
    push_cast at hdiv
    have he : 1 + 1 / (p : ℚ) = ((p : ℚ) + 1) / p := by
      field_simp
    rw [he]
    calc
      _ = (((p : ℚ) + 1) / p) * ((precision : ℚ) * A) := by ring
      _ ≤ (((p : ℚ) + 1) / p) * (B : ℚ) :=
        mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        exact hdiv

private theorem product_head {u : ℕ} (l : List ℕ) :
    ((((l.map fun j => 2 ^ j * u - 1).filter passesTrial).map (pathWeight 3)).prod) =
    (l.map (headFactor u)).prod := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    by_cases h : passesTrial (2 ^ j * u - 1) = true <;> simp [headFactor, h, ih]

theorem rounded_leaf {u : ℕ} (hu : 2 ≤ u) :
    (precision : ℚ) * (leafProduct u - 1) ≤ roundedLeaf u := by
  let J := powers u
  let cutoff := cutoffFactor u * u
  let L := (J.map fun j => 2 ^ j * u - 1).filter passesTrial
  let A := (L.map (pathWeight 3)).prod
  let B := roundedProduct (L.map (roundedPath 3))
  unfold leafProduct
  rw [← product_head (powers u)]
  change (precision : ℚ) * (A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) - 1) ≤
    (divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ)
  have hc : 8 < 3 * cutoff := by dsimp [cutoff, cutoffFactor]; split <;> omega
  have hcq : (8 : ℚ) < 3 * cutoff := by exact_mod_cast hc
  have hB : (precision : ℚ) * A ≤ B := by
    have h := rounded_product_aux L (pathWeight 3) (roundedPath 3) 1 precision
      zero_le_one (by simp) (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hp).1
        have hj' : 1 ≤ j := powers_pos hj
        have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hj')
        have hp : 2 ≤ 2 ^ j * u - 1 := by omega
        have hn := (PathEnvelope.weight_bounds child_size cutoff_size 3 hp).1
        rw [← path_eq] at hn
        exact ⟨(by positivity : (0 : ℚ) ≤ 1 + 1 / ((2 ^ j * u - 1 : ℕ) : ℚ)).trans hn,
          rounded_path 3 hp⟩)
    simpa [A, B, roundedProduct] using h
  have hdiv := le_divUp (3 * cutoff * B) (3 * cutoff - 8) (by omega)
  push_cast [Nat.cast_sub (by omega : 8 ≤ 3 * cutoff)] at hdiv
  have hM : (precision : ℚ) * A * (3 * (cutoff : ℚ) / (3 * (cutoff : ℚ) - 8)) ≤
      divUp (3 * cutoff * B) (3 * cutoff - 8) := by
    apply le_trans (mul_le_mul_of_nonneg_right hB (div_nonneg (by positivity) (by linarith)))
    simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
  have hsub := Nat.sub_le_iff_le_add.mp (le_rfl (a := divUp (3 * cutoff * B) (3 * cutoff - 8) - precision))
  have hsub' : (divUp (3 * cutoff * B) (3 * cutoff - 8) : ℚ) ≤
      ((divUp (3 * cutoff * B) (3 * cutoff - 8) - precision : ℕ) : ℚ) + precision := by
    exact_mod_cast hsub
  linarith

private def roundedCovered (pairs : List (ℕ × ℕ)) (k p : ℕ) : Bool :=
  if p < 48000 ∧ passesTrial p = true then
    pairs.reverse.any fun (c,w) =>
      decide (c * (p - k - 2) ≤ scale) &&
        decide (scale * roundedLeaf p ≤ precision * w)
  else true

end Erdos1052SizeFour.SimpleEightRounding

namespace Erdos1052SizeFour.EightFastTrial

open HigherCertificate (precision divUp roundedGeneric roundedProduct scale)
open SimplePath SimpleResidueLeaf SimpleEightRounding

private def modulus : ℕ := 1557158963133076272924334897669614824908050839036260883741259035066268851592642398036145

private def trial (p : ℕ) : Bool := Nat.gcd modulus p == 1

theorem trial_eq (p : ℕ) : trial p = passesTrial p := by
  have hprod : trialDivisors.prod = modulus := by decide
  have hprimes : trialDivisors.all (fun p => decide p.Prime) = true := by decide +kernel
  apply Bool.eq_iff_iff.mpr
  rw [trial, beq_iff_eq, passesTrial, List.all_eq_true, ← hprod]
  change Nat.Coprime trialDivisors.prod p ↔ _
  rw [Nat.coprime_list_prod_left_iff]
  constructor <;> intro h d hd
  · have hp := of_decide_eq_true (List.all_eq_true.mp hprimes d hd)
    simpa [Nat.dvd_iff_mod_eq_zero] using hp.coprime_iff_not_dvd.mp (h d hd)
  · have hp := of_decide_eq_true (List.all_eq_true.mp hprimes d hd)
    apply hp.coprime_iff_not_dvd.mpr
    simpa [Nat.dvd_iff_mod_eq_zero] using h d hd

private def fastPath : ℕ → ℕ → ℕ
  | 0, p => roundedGeneric p
  | depth + 1, p =>
    let candidates := [1, 3, 5, 7].map fun j => 2 ^ j * p - 1
    let bounds := (candidates.filter trial).map (fastPath depth)
    divUp ((p + 1) * bounds.foldl max (roundedGeneric (512 * p - 1))) p

theorem fast_path_eq (d p : ℕ) : fastPath d p = roundedPath d p := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    have htrial : trial = passesTrial := funext trial_eq
    have hpath : fastPath d = roundedPath d := funext ih
    simp only [fastPath, roundedPath, htrial, hpath]

private def fastLeaf (u : ℕ) : ℕ :=
  let limit := cutoffFactor u * u
  let head := ((powers u).map fun j => 2 ^ j * u - 1).filter trial
  divUp (3 * limit * roundedProduct (head.map (fastPath 3))) (3 * limit - 8) - precision

theorem fast_leaf_eq (u : ℕ) : fastLeaf u = roundedLeaf u := by
  have htrial : trial = passesTrial := funext trial_eq
  have hpath : fastPath 3 = roundedPath 3 := funext (fast_path_eq 3)
  simp only [fastLeaf, roundedLeaf, htrial, hpath]

private def fastCovered (pairs : List (ℕ × ℕ)) (k p : ℕ) : Bool :=
  if p < 48000 ∧ trial p = true then
    pairs.reverse.any fun (c,w) =>
      decide (c * (p - k - 2) ≤ scale) &&
        decide (scale * fastLeaf p ≤ precision * w)
  else true

end Erdos1052SizeFour.EightFastTrial

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleResidueFiber

open Erdos1052SizeFour.WeightedFiber
open Erdos1052SizeFour.PathEnvelope
open Erdos1052SizeFour.SimplePath Erdos1052SizeFour.SimpleResidueLeaf

private def leafCutoff (u : ℕ) : ℕ := cutoffFactor u * u

private theorem small_exponent {u k p : ℕ} (_hu : 3931 ≤ u) (_hu3 : u % 3 ≠ 0)
    (hk : 1 ≤ k) (he : p + 1 = 2 ^ k * u) (hm : (p + 1) % 3 = 2)
    (hcut : p + 1 < leafCutoff u) : k ∈ powers u := by
  by_cases hu1 : u % 3 = 1
  · simp [powers, hu1]
    have hk11 : k < 11 := by
      by_contra hn
      have hp : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, cutoffFactor, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega
  · simp [powers, hu1]
    have hk12 : k < 12 := by
      by_contra hn
      have hp : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, cutoffFactor, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega

theorem bounded_fiber_three {u : ℕ} (hu : 3931 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u) :
    ∏ p ∈ Q, pathWeight 3 p ≤ leafProduct u := by
  classical
  let raw := (powers u).map (fun j => 2 ^ j * u - 1)
  let H := raw.filter passesTrial
  have size (j : ℕ) (hj : j ∈ powers u) : 1 ≤ j := by
    unfold powers at hj
    split_ifs at hj <;> simp at hj <;> omega
  have hraw : raw.Nodup := by
    have hpow : Function.Injective (fun j : ℕ => 2 ^ j * u - 1) := by
      intro a b h
      change 2 ^ a * u - 1 = 2 ^ b * u - 1 at h
      have hm (j : ℕ) : 1 ≤ 2 ^ j * u := by
        have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        exact (by omega : 1 ≤ u).trans (Nat.le_mul_of_pos_left u hp)
      have heq : 2 ^ a * u = 2 ^ b * u := by
        have := hm a
        have := hm b
        omega
      exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)))
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < u) heq)
    apply List.Nodup.map hpow
    unfold powers
    split <;> decide
  have hH : H.Nodup := hraw.filter _
  have hsize (p : ℕ) (hp : p ∈ Q ∪ H.toFinset) : 2 ≤ p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hQ p hp).1.two_le
    have hh := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
    have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (size j hj))
    omega
  have hX : 4 ≤ leafCutoff u := by unfold leafCutoff cutoffFactor; split <;> omega
  have hmain := head_tail Q H.toFinset (pathWeight 3) (leafCutoff u) hX
    (fun p hp => by
      rw [path_eq]
      exact le_trans (by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity] : 1 ≤ 1 + 1 / (p : ℚ))
        (weight_bounds child_size cutoff_size 3 (hsize p hp)).1)
    (fun p hp => by
      rw [path_eq]
      exact (weight_bounds child_size cutoff_size 3 (hQ p hp).1.two_le).2)
    (fun p hp hsmall => by
      obtain ⟨hprime, hmod, k, hk, he⟩ := hQ p hp
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      have hgt : 2017 < p := by omega
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨k, small_exponent hu hu3 hk he hmod hsmall, by omega⟩,
        trial_of_prime hprime hgt⟩)
    (fun p hp q hq hlt => by
      obtain ⟨_, hp3, j, _, he⟩ := hQ p hp
      obtain ⟨_, hq3, k, _, hf⟩ := hQ q hq
      exact spacing he hf hp3 hq3 hlt)
  rw [List.prod_toFinset _ hH] at hmain
  have hprod (J : List ℕ) :
      ((((J.map fun j => 2 ^ j * u - 1).filter passesTrial).map (pathWeight 3)).prod) =
      (J.map (headFactor u)).prod := by
    induction J with
    | nil => rfl
    | cons j J ih =>
      by_cases hp : passesTrial (2 ^ j * u - 1) = true
      · simp [headFactor, hp, ih]
      · simp [headFactor, hp, ih]
  have hhead : (H.map (pathWeight 3)).prod = ((powers u).map (headFactor u)).prod :=
    hprod (powers u)
  rw [hhead] at hmain
  exact hmain

end Erdos1052SizeFour.SimpleResidueFiber

namespace Erdos1052SizeFour.SimplePath

open Erdos1052SizeFour.PathEnvelope
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

end Erdos1052SizeFour.SimplePath

open scoped BigOperators

namespace Erdos1052SizeFour.SimplePathExclusions

open Erdos1052SizeFour.WeightedFiber hiding generic
open Erdos1052SizeFour.PathEnvelope
open Erdos1052SizeFour.SimpleResidueLeaf
open SimplePath (cutoff cutoff_size passesTrial trial_of_prime parent_mem_or_large)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

private def passes (X : List ℕ) (p : ℕ) : Bool :=
  passesTrial p && decide (p ∉ X)

theorem passes_of_prime {X : List ℕ} {p : ℕ} (hp : p.Prime) (hgt : 2017 < p)
    (hx : p ∉ X) : passes X p = true := by
  simp [passes, trial_of_prime hp hgt, hx]

private def children (X : List ℕ) (p : ℕ) : List ℕ :=
  (SimplePath.children p).filter fun child => decide (child ∉ X)

private def pathWeight (X : List ℕ) (d p : ℕ) : ℚ := weight (children X) cutoff d p

theorem child_size (X : List ℕ) (p : ℕ) (hp : 2 ≤ p) (c : ℕ) (hc : c ∈ children X p) :
    2 * p ≤ c + 1 := SimplePath.child_size p hp c (List.mem_filter.mp hc).1

theorem pruned_step {X : List ℕ} {c p : ℕ} (hc : c.Prime) (hcg : 3931 ≤ c)
    (hp : p.Prime) (hp2 : p ≠ 2) (hc3 : c % 3 = 1) (hp3 : p % 3 = 1)
    (hd : c ∣ p + 1)
    (hn : p ∉ X)
    (hother : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * pathWeight X 3 p ≤ pathWeight X 3 c := by
  unfold pathWeight
  have hcp := two_mul_le hc (by omega : c ≠ 2) hp hp2 hd
  have hpge : 2 ≤ p := by omega
  rcases parent_mem_or_large hc hcg hp hp2 hc3 hp3 hd hother with hm | hl
  · exact (mul_le_mul_of_nonneg_left
      (weight_antitone_succ (child_size X) cutoff_size 2 hpge) (by positivity)).trans
      (weight_step_of_child (List.mem_filter.mpr ⟨hm, by simp [hn]⟩))
  · exact (mul_le_mul_of_nonneg_left
      (weight_bounds (child_size X) cutoff_size 3 hpge).2 (by positivity)).trans
      (weight_step_of_tail (by unfold cutoff; omega) hl)

private def headFactor (X : List ℕ) (u j : ℕ) : ℚ :=
  let p := 2 ^ j * u - 1
  if passes X p then pathWeight X 3 p else 1

private def leafProduct (X : List ℕ) (u : ℕ) : ℚ :=
  let c := (cutoffFactor u * u : ℕ)
  ((powers u).map (headFactor X u)).prod * (3 * (c : ℚ) / (3 * (c : ℚ) - 8))

private def leafCutoff (u : ℕ) : ℕ := cutoffFactor u * u

private theorem small_exponent {u k p : ℕ} (_hu : 3931 ≤ u) (_hu3 : u % 3 ≠ 0)
    (hk : 1 ≤ k) (he : p + 1 = 2 ^ k * u) (hm : (p + 1) % 3 = 2)
    (hcut : p + 1 < leafCutoff u) : k ∈ powers u := by
  by_cases hu1 : u % 3 = 1
  · simp [powers, hu1]
    have hk11 : k < 11 := by
      by_contra hn
      have hp : 2 ^ 11 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, cutoffFactor, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega
  · simp [powers, hu1]
    have hk12 : k < 12 := by
      by_contra hn
      have hp : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
      have hh := Nat.mul_le_mul_right u hp
      simp [leafCutoff, cutoffFactor, hu1] at hcut
      norm_num at hh
      omega
    interval_cases k <;> norm_num at he ⊢ <;> omega

theorem bounded_fiber_three (X : List ℕ) {u : ℕ} (hu : 3931 ≤ u) (hu3 : u % 3 ≠ 0) (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u)
    (hXQ : ∀ p ∈ Q, p ∉ X) :
    ∏ p ∈ Q, pathWeight X 3 p ≤ leafProduct X u := by
  classical
  let raw := (powers u).map (fun j => 2 ^ j * u - 1)
  let H := raw.filter (passes X)
  have size (j : ℕ) (hj : j ∈ powers u) : 1 ≤ j := by
    unfold powers at hj
    split_ifs at hj <;> simp at hj <;> omega
  have hraw : raw.Nodup := by
    have hpow : Function.Injective (fun j : ℕ => 2 ^ j * u - 1) := by
      intro a b h
      change 2 ^ a * u - 1 = 2 ^ b * u - 1 at h
      have hm (j : ℕ) : 1 ≤ 2 ^ j * u := by
        have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
        exact (by omega : 1 ≤ u).trans (Nat.le_mul_of_pos_left u hp)
      have heq : 2 ^ a * u = 2 ^ b * u := by
        have := hm a
        have := hm b
        omega
      exact (Nat.pow_right_injective (by decide : 1 < (2 : ℕ)))
        (Nat.eq_of_mul_eq_mul_right (by omega : 0 < u) heq)
    apply List.Nodup.map hpow
    unfold powers
    split <;> decide
  have hH : H.Nodup := hraw.filter _
  have hsize (p : ℕ) (hp : p ∈ Q ∪ H.toFinset) : 2 ≤ p := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hQ p hp).1.two_le
    have hh := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hh
    have h2 := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) (size j hj))
    omega
  have hX : 4 ≤ leafCutoff u := by unfold leafCutoff cutoffFactor; split <;> omega
  have hmain := head_tail Q H.toFinset (pathWeight X 3) (leafCutoff u) hX
    (fun p hp => by
      unfold pathWeight
      exact le_trans (by linarith [show (0 : ℚ) ≤ 1 / (p : ℚ) by positivity] : 1 ≤ 1 + 1 / (p : ℚ))
        (weight_bounds (child_size X) cutoff_size 3 (hsize p hp)).1)
    (fun p hp => by
      unfold pathWeight
      exact (weight_bounds (child_size X) cutoff_size 3 (hQ p hp).1.two_le).2)
    (fun p hp hsmall => by
      obtain ⟨hprime, hmod, k, hk, he⟩ := hQ p hp
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      have hgt : 2017 < p := by omega
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr
      exact ⟨List.mem_map.mpr ⟨k, small_exponent hu hu3 hk he hmod hsmall, by omega⟩,
        passes_of_prime hprime hgt (hXQ p hp)⟩)
    (fun p hp q hq hlt => by
      obtain ⟨_, hp3, j, _, he⟩ := hQ p hp
      obtain ⟨_, hq3, k, _, hf⟩ := hQ q hq
      exact spacing he hf hp3 hq3 hlt)
  rw [List.prod_toFinset _ hH] at hmain
  have hprod (J : List ℕ) :
      ((((J.map fun j => 2 ^ j * u - 1).filter (passes X)).map (pathWeight X 3)).prod) =
      (J.map (headFactor X u)).prod := by
    induction J with
    | nil => rfl
    | cons j J ih =>
      by_cases hp : passes X (2 ^ j * u - 1) = true
      · simp [headFactor, hp, ih]
      · simp [headFactor, hp, ih]
  have hhead : (H.map (pathWeight X 3)).prod = ((powers u).map (headFactor X u)).prod :=
    hprod (powers u)
  rw [hhead] at hmain
  exact hmain

private def capped (X : List ℕ) (β : ℕ → ℚ) (p : ℕ) : ℚ :=
  if 3931 ≤ p then min (β p) (pathWeight X 3 p) else β p

theorem capped_le (X : List ℕ) (β : ℕ → ℚ) (p : ℕ) : capped X β p ≤ β p := by
  unfold capped
  split <;> simp

theorem capped_bounds (X : List ℕ) (β : ℕ → ℚ) {p : ℕ} (hp : 2 ≤ p)
    (hβ : 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ generic p) :
    1 + 1 / (p : ℚ) ≤ capped X β p ∧ capped X β p ≤ generic p := by
  refine ⟨?_, (capped_le X β p).trans hβ.2⟩
  unfold capped
  split
  · rw [le_min_iff, pathWeight]
    exact ⟨hβ.1, (weight_bounds (child_size X) cutoff_size 3 hp).1⟩
  · exact hβ.1

theorem capped_step_of {X : List ℕ} {β : ℕ → ℚ} {p c : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hn : p ∉ X)
    (hold : (1 + 1 / (c : ℚ)) * capped X β p ≤ β c)
    (hp5 : 3 ∣ p + 1 → p = 5) (hc5 : 3 ∣ c + 1 → c = 5)
    (hother : 3931 ≤ c → ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 3931 ≤ r) :
    (1 + 1 / (c : ℚ)) * capped X β p ≤ capped X β c := by
  have hpos : 0 ≤ 1 + 1 / (c : ℚ) := by positivity
  by_cases hcg : 3931 ≤ c
  · have hcp := two_mul_le hc hc2 hp hp2 hd
    have hpg : 3931 ≤ p := by omega
    have mod_three (n : ℕ) (hn : n.Prime) (hg : 3931 ≤ n)
        (h : 3 ∣ n + 1 → n = 5) : n % 3 = 1 := by
      have hneq : n ≠ 3 := by omega
      have hn3 : ¬ 3 ∣ n := fun hd =>
        hneq ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hn).mp hd).symm
      have hn2 : ¬ 3 ∣ n + 1 := fun hd => by have he := h hd; omega
      omega
    have hpw : capped X β p ≤ pathWeight X 3 p := by simp [capped, hpg]
    have hs := pruned_step hc hcg hp hp2 (mod_three c hc hcg hc5) (mod_three p hp hpg hp5)
      hd hn (hother hcg)
    simpa [capped, hcg, le_min_iff] using
      And.intro hold ((mul_le_mul_of_nonneg_left hpw hpos).trans hs)
  · simpa [capped, hcg] using hold

theorem path_le_plain (X : List ℕ) (d p : ℕ) : pathWeight X d p ≤ SimplePath.pathWeight d p := by
  unfold pathWeight
  rw [SimplePath.path_eq]
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    simp only [weight]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine fold_max_le (init_le_fold_max _ _) ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact (ih i).trans (mem_le_fold_max (List.mem_map.mpr
      ⟨i, (List.mem_filter.mp hi).1, rfl⟩) _)

set_option maxRecDepth 30000 in
theorem cap4159 :
    leafProduct [532351, 266173, 4258783] 4159 - 1 ≤ (188462 : ℚ) / 1000000000 := by
  decide +kernel

theorem exclusions4159 (p : ℕ) (hp : p.Prime) :
    p ∉ ([532351, 266173, 4258783] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl | rfl) <;> norm_num at hp

end Erdos1052SizeFour.SimplePathExclusions

open scoped BigOperators

namespace Erdos1052SizeFour.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem small_mersenne_tail {q k : ℕ} (hp : q.Prime) (hk : q + 1 = 2 ^ k)
    (hlo : 131071 ≤ q) (hhi : q < 8388607) : q = 131071 ∨ q = 524287 := by
  have h17 : 17 ≤ k := by
    by_contra h
    have hh : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh
    omega
  have h23 : k < 23 := by
    by_contra h
    have hh : 2 ^ 23 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hh
    omega
  interval_cases k <;> norm_num at hk
  · exact Or.inl (by omega)
  · have he : q = 262143 := by omega
    norm_num [he] at hp
  · exact Or.inr (by omega)
  · have he : q = 1048575 := by omega
    norm_num [he] at hp
  · have he : q = 2097151 := by omega
    norm_num [he] at hp
  · have he : q = 4194303 := by omega
    norm_num [he] at hp

end Erdos1052SizeFour.WeightedFiber

open scoped BigOperators

namespace Erdos1052SizeFour.WeightedFiber

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem balance_from_leaves_at_ratio {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (R : ℚ) (hR : 0 ≤ R) (hKr : (K' : ℚ) / K ≤ R)
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hD : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      ∏ q ∈ L, β q ≤ 1 / (1 - D))
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (M : ℚ)
    (hM : ∀ L : Finset ℕ, L ⊆ P → (∀ q ∈ L, ∃ k : ℕ, q + 1 = 2 ^ k) →
      ∏ q ∈ L, β q ≤ M)
    (hfin : ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * M *
      (R * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine hD _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤ M := by
    refine hM _ (fun q hq => hLP q (Finset.mem_filter.mp hq).1) (fun q hq => ?_)
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        M := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) := by
    have h2 : (2 : ℚ) ^ 48 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 48 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * R :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (mul_nonneg (by norm_num) hR)
  have e2 : ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * R *
      ((1 / (1 - D)) *
        M) =
      ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) * M *
      (R * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

end Erdos1052SizeFour.WeightedFiber

namespace Erdos1052SizeFour.SimpleHighNumerics

open SimplePath PathEnvelope

private def continuation1783 : ℚ := 1 + 4420 / 1000000000
private def mersenne8191 : ℚ := 1 + 183378 / 1000000000
private def mersenne131071 : ℚ := 1 + 7928 / 1000000000
private def mersenne524287 : ℚ := 1 + 2865 / 1000000000
private def remainingMersenne : ℚ := 8388608 / 8388604
theorem continuation1783_caps :
    pathWeight 2 228223 ≤ continuation1783 ∧ generic 912895 ≤ continuation1783 := by
  decide +kernel

theorem mersenne_caps : pathWeight 2 8191 ≤ mersenne8191 ∧
    pathWeight 2 131071 ≤ mersenne131071 ∧ pathWeight 2 524287 ≤ mersenne524287 := by
  decide +kernel

end Erdos1052SizeFour.SimpleHighNumerics

namespace Erdos1052SizeFour.SimpleParent1783

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

theorem candidates {p : ℕ} (hp : p.Prime) (hmod : p % 3 = 1)
    (hd : 1783 ∣ p + 1) (hsq : ¬ 1783 * 1783 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 1783 ≤ r) :
    p = 228223 ∨ 912895 ≤ p := by
  have hlo := T1783w hp hd hsq hmin
  by_cases hbig : 912895 ≤ p
  · exact Or.inr hbig
  left
  obtain ⟨e, m, ho, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 1783) hd
  norm_num at he
  have hm : m = 1 := by
    by_contra h
    obtain ⟨r, t, hr, hr2, rfl, ht⟩ := odd_prime_factor ho h
    have hrd : r ∣ p + 1 := ⟨3566 * (2 ^ e * t), by rw [he]; ring⟩
    have hge := hmin r hr hr2 hrd
    have hle : 1783 ≤ 2 ^ e * (r * t) :=
      hge.trans ((Nat.le_mul_of_pos_right r ht).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow (n := e))))
    omega
  rw [hm, mul_one] at he
  have hel : 6 ≤ e := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 5 by omega)
    norm_num at hle
    omega
  have heh : e < 8 := by
    by_contra! h
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hle
    omega
  interval_cases e <;> norm_num at he <;> omega

end Erdos1052SizeFour.SimpleParent1783

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleMersenneBound

open WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private def small : Finset ℕ := {3, 7, 31, 127, 8191, 131071, 524287}

theorem small_mem {p k : ℕ} (hp : p.Prime) (hk : p + 1 = 2 ^ k)
    (hlt : p < 8388607) : p ∈ small := by
  by_cases h₁ : p < 8191
  · have h := mersenne_small hp hk h₁
    rcases h with rfl | rfl | rfl | rfl <;> decide
  by_cases h₂ : p < 131071
  · have h := mersenne_small7 hp hk h₂
    have he : p = 8191 := by omega
    subst p
    decide
  have h := small_mersenne_tail hp hk (by omega) hlt
  rcases h with rfl | rfl <;> decide

theorem tail_factor (L : Finset ℕ) (hM : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (hmin : ∀ p ∈ L, 8388607 ≤ p) :
    ∏ p ∈ L, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤ (8388608 / 8388604 : ℚ) := by
  have h := tail_bound L.card L 8388607 rfl (by decide) hmin (fun p hp q hq hpq => by
    obtain ⟨j, hj⟩ := hM p hp
    obtain ⟨k, hk⟩ := hM q hq
    have hjk : j < k := by
      by_contra! h
      have hle := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show j + 1 ≤ k by omega)
    rw [pow_succ] at hpow
    omega)
  refine h.trans_eq ?_
  norm_num

theorem product_bound (L : Finset ℕ) (β c : ℕ → ℚ)
    (hP : ∀ p ∈ L, p.Prime) (hM : ∀ p ∈ L, ∃ k : ℕ, p + 1 = 2 ^ k)
    (hB : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hcap : ∀ p ∈ L, p ∈ small → β p ≤ c p)
    (hc : ∀ p ∈ small, 1 ≤ c p) :
    (∏ p ∈ L, β p) ≤ (∏ p ∈ small, c p) * (8388608 / 8388604 : ℚ) := by
  classical
  let S := L.filter (fun p => p < 8388607)
  let T := L.filter (fun p => ¬ p < 8388607)
  have hsub : S ⊆ small := fun p hp => by
    obtain ⟨hL, hlt⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hM p hL
    exact small_mem (hP p hL) hk hlt
  have hhead : (∏ p ∈ S, β p) ≤ ∏ p ∈ small, c p := by
    refine (Finset.prod_le_prod
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => hcap p (Finset.mem_filter.mp hp).1 (hsub hp))).trans ?_
    exact Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun p hp => zero_le_one.trans (hc p (hsub hp))) (fun p hp _ => hc p hp)
  have htail : (∏ p ∈ T, β p) ≤ (8388608 / 8388604 : ℚ) := by
    refine (Finset.prod_le_prod
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (hB p (Finset.mem_filter.mp hp).1).2)).trans ?_
    exact tail_factor T (fun p hp => hM p (Finset.mem_filter.mp hp).1)
      (fun p hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
  have hsplit : (∏ p ∈ S, β p) * ∏ p ∈ T, β p = ∏ p ∈ L, β p :=
    Finset.prod_filter_mul_prod_filter_not L (fun p => p < 8388607) β
  rw [← hsplit]
  exact mul_le_mul hhead htail (Finset.prod_nonneg fun p hp => (hB p (Finset.mem_filter.mp hp).1).1)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (hc p hp))

end Erdos1052SizeFour.SimpleMersenneBound

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleAbundanceFloor

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- A finite set of forced simple primes excludes every further simple prime below
the explicit floor given by its two products. -/
theorem free_prime_floor {m K K' : ℕ} {P A : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : 0 < K) (hKK : K ≤ K')
    (hE : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : A ⊆ P) {p k : ℕ} (hp : p ∈ P) (hfree : p ∉ A)
    (hbound : 2 * (k - 1) * (∏ r ∈ A, r) ≤ k * (∏ r ∈ A, (r + 1))) :
    k ≤ p := by
  classical
  have hab := S_abund hP hK hKK hE (Finset.insert_subset hp hA)
  rw [Finset.prod_insert hfree, Finset.prod_insert hfree] at hab
  let a := ∏ r ∈ A, (r + 1)
  let b := ∏ r ∈ A, r
  change (p + 1) * a < 2 * (p * b) at hab
  change 2 * (k - 1) * b ≤ k * a at hbound
  have hb : 0 < b := Finset.prod_pos fun r hr => (hP r (hA hr)).1.pos
  have hδ : a < 2 * b := by
    by_contra! h
    have h' := Nat.mul_le_mul_right p h
    nlinarith only [h', hab, Nat.zero_le a]
  by_contra! hlt
  have hle : p ≤ k - 1 := Nat.le_sub_one_of_lt hlt
  have hk : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
  have hmono := Nat.mul_le_mul_right (k - 1 - p) (Nat.le_of_lt hδ)
  have he := Nat.sub_add_cancel hle
  nlinarith only [hab, hbound, hk, hmono, he]

private def smallSimple : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783, 7927}

theorem smallSimple_witness :
    2 * (2497 - 1) * (∏ r ∈ smallSimple, r) ≤ 2497 * (∏ r ∈ smallSimple, (r + 1)) := by
  decide

end Erdos1052SizeFour.SimpleAbundanceFloor

open scoped BigOperators

namespace Erdos1052SizeFour.TerminalBounds

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open SimpleHighNumerics PathEnvelope

theorem node_simple_four {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / 10000000) (hKK1 : K ≤ K')
    (hNz : ∀ z ∈ N, 3931 ≤ z)
    (X : List ℕ) (hX : ∀ p ∈ P, p ∉ X) (C D M₀ : ℚ)
    (hC₁ : 1 ≤ C) (hC₂ : C ≤ generic 67753) (hD₁ : D < 1)
    (hD : ∀ (β : ℕ → ℚ) (L : Finset ℕ), L ⊆ P →
      (∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧
        (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
        ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) →
      (∀ p ∈ L, 0 ≤ β p ∧ β p ≤ generic p) →
      (∀ p ∈ L, 3931 ≤ p → β p ≤ SimplePathExclusions.pathWeight X 3 p) →
      ∏ q ∈ L, β q ≤ 1 / (1 - D))
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 48 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P)
    (h19Cap : ∀ p ∈ P, 19 ∣ p + 1 → ¬19 * 19 ∣ p + 1 → 67753 ≤ p →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → r = 1783 ∨ 2497 ≤ r) →
      min (generic p) (SimplePathExclusions.pathWeight X 3 p) ≤ C)
    (h8191Cap : 8191 ∈ P → SimplePathExclusions.pathWeight X 3 8191 ≤ M₀)
    (hM₀ : 1 ≤ M₀)
    (hfin : ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) *
      (4 / 3 * (6 / 5 * (20 / 19 * C))) *
      (8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783))) *
      (32 / 31 * (992 / 991 * (7928 / 7927 * generic 49955953))) *
      (M₀ * mersenne131071 * mersenne524287 * remainingMersenne) *
      ((1 + 1 / 10000000) * (1 / (1 - D))) < 2) :
    False := by
  have hNb : ∀ z ∈ N, 2100 ≤ z := fun z hz => (by decide : 2100 ≤ 3931).trans (hNz z hz)
  have hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 := by
    intro q hq hlt
    have hcl := hcat q hq (by omega)
    omega
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have hA : SimpleAbundanceFloor.smallSimple ⊆ P := by
    intro x hx
    simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have mod3 (p : ℕ) (hp : p ∈ P) (hlarge : 1783 ≤ p) : p % 3 = 1 := by
    have hdiv : ¬ 3 ∣ p := fun h => by
      have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hP p hp).1).mp h
      omega
    have hnext : ¬ 3 ∣ p + 1 := fun h => by have := T3 p hp h; omega
    omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * C)) else
      if p = 5 then 6 / 5 * (20 / 19 * C) else
      if p = 19 then 20 / 19 * C else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) else
      if p = 223 then 224 / 223 * (1784 / 1783 * continuation1783) else
      if p = 1783 then 1784 / 1783 * continuation1783 else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (generic 49955953)) else
      if p = 7927 then 7928 / 7927 * (generic 49955953) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * C)) := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b5 : β 5 = 6 / 5 * (20 / 19 * C) := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b19 : β 19 = 20 / 19 * C := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783)) := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * continuation1783) := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b1783 : β 1783 = 1784 / 1783 * continuation1783 := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (generic 49955953))) := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (generic 49955953)) := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b7927 : β 7927 = 7928 / 7927 * (generic 49955953) := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have b127 : β 127 = 1 := by rw [hβ]; norm_num [continuation1783, PathEnvelope.generic]
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e127]
  have hC₂' : C ≤ (67754 : ℚ) / 67752 := by convert hC₂ using 1 <;> norm_num [generic]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; constructor <;> norm_num <;> linarith only [hC₁, hC₂']
    by_cases e5 : p = 5
    · subst e5; rw [b5]; constructor <;> norm_num <;> linarith only [hC₁, hC₂']
    by_cases e19 : p = 19
    · subst e19; rw [b19]; constructor <;> norm_num <;> linarith only [hC₁, hC₂']
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num [continuation1783, PathEnvelope.generic]
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num [continuation1783, PathEnvelope.generic]
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num [continuation1783, PathEnvelope.generic]
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num [continuation1783, PathEnvelope.generic]
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num [continuation1783, PathEnvelope.generic]
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num [continuation1783, PathEnvelope.generic]
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  let γ := SimplePathExclusions.capped X β
  have hg (p : ℕ) (hp : p ∈ P) : 1 + 1 / (p : ℚ) ≤ γ p ∧ γ p ≤ generic p :=
    SimplePathExclusions.capped_bounds X β (hP p hp).1.two_le (hB p hp)
  have hpath3 (p : ℕ) (hp : 3931 ≤ p) : γ p ≤ SimplePathExclusions.pathWeight X 3 p := by
    simp [γ, SimplePathExclusions.capped, hp]
  have hpathcap (p : ℕ) (hp : 3931 ≤ p) : γ p ≤ SimplePath.pathWeight 2 p := by
    exact ((hpath3 p hp).trans (SimplePathExclusions.path_le_plain X 3 p)).trans (by
      rw [SimplePath.path_eq, SimplePath.path_eq]
      exact weight_antitone_succ SimplePath.child_size SimplePath.cutoff_size 2 (by omega))
  have hstep (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ P) (hd : c ∣ p + 1)
      (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p + 1 → c ≤ r) :
      (1 + 1 / (c : ℚ)) * γ p ≤ β c := by
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [show γ 5 = β 5 by norm_num [γ, SimplePathExclusions.capped], b3, b5]
      norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [show γ 19 = β 19 by norm_num [γ, SimplePathExclusions.capped], b5, b19]
      norm_num
    by_cases e19 : c = 19
    · subst e19
      have hmins (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr19 : r ≠ 19)
          (hrd : r ∣ p + 1) : r = 1783 ∨ 2497 ≤ r := by
        by_cases hrN : r ∈ N
        · exact Or.inr ((by decide : 2497 ≤ 3931).trans (hNz r hrN))
        have hrP := S1 r hr hr2 hrN p hp hrd
        have hrl := hmin r hr hr2 hrN hrd
        by_cases hmA : r ∈ SimpleAbundanceFloor.smallSimple
        swap
        · exact Or.inr (SimpleAbundanceFloor.free_prime_floor hP (K_pos hN hK) hKK1 E
            hA hrP hmA SimpleAbundanceFloor.smallSimple_witness)
        simp only [SimpleAbundanceFloor.smallSimple, Finset.mem_insert, Finset.mem_singleton] at hmA
        rcases hmA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · omega
        · omega
        · have he := T31 p hp hrd
          norm_num [he] at hd
        · have he := T223 p hp hrd
          norm_num [he] at hd
        · have he := T991p p hp hrd
          norm_num [he] at hd
        · exact Or.inl rfl
        · exact Or.inr (by decide)
      have hsq := S4b 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp
      have hge : 67753 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 19) hd hsq
        (by decide : 67753 + 1 ≤ 2 * 19 * 1783)
        (fun r hr hr2 hr19 hrd => by rcases hmins r hr hr2 hr19 hrd with h | h <;> omega)
        (fun e he => pure_parent_19 (hP p hp).1
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => by have hc := hcat p hp (by omega); omega)
          (fun heq => h607 (heq ▸ hp)) he)
      have hγ : γ p ≤ C := by
        apply le_trans (le_min (hg p hp).2 (hpath3 p (by omega)))
        exact h19Cap p hp hd hsq hge hmins
      rw [b19]
      rw [show (1 + 1 / ((19 : ℕ) : ℚ)) = 20 / 19 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [show γ 223 = β 223 by norm_num [γ, SimplePathExclusions.capped], b7, b223]
      norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [show γ 1783 = β 1783 by norm_num [γ, SimplePathExclusions.capped], b223, b1783]
      norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge := SimpleParent1783.candidates (hP p hp).1
        (mod3 p hp (by have := two_mul_le (hP 1783 hc).1 (hP 1783 hc).2 (hP p hp).1 (hP p hp).2 hd; omega))
        hd (S4b 1783 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNz r hrN; omega
          else hmin r hr hr2 hrN hrd)
      have hγ : γ p ≤ continuation1783 := by
        rcases hge with rfl | hge
        · exact (hpathcap 228223 (by decide)).trans continuation1783_caps.1
        · exact ((hg p hp).2.trans (generic_antitone (by decide) hge)).trans continuation1783_caps.2
      rw [b1783]
      rw [show (1 + 1 / ((1783 : ℕ) : ℚ)) = 1784 / 1783 by norm_num]
      exact mul_le_mul_of_nonneg_left hγ (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [show γ 991 = β 991 by norm_num [γ, SimplePathExclusions.capped], b31, b991]
      norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991]
      rw [show (1 + 1 / ((991 : ℕ) : ℚ)) = 992 / 991 by norm_num]
      exact mul_le_mul_of_nonneg_left ((SimplePathExclusions.capped_le X β 7927).trans_eq b7927) (by norm_num)
    by_cases e7927 : c = 7927
    · subst e7927
      have hge : 49955953 ≤ p := parent_floor (hP p hp).1 (hP p hp).2
        (by decide : Nat.Coprime 2 7927) hd
        (S4b 7927 (by norm_num) (by norm_num) h7927N p hp)
        (by decide : 49955953 + 1 ≤ 2 * 7927 * 3151) (fun r hr hr2 _ hrd => by
          by_cases hrN : r ∈ N
          · exact (by decide : 3151 ≤ 3931).trans (hNz r hrN)
          · exact (by decide : 3151 ≤ 7927).trans (hmin r hr hr2 hrN hrd))
        (fun e he => pure_parent_7927 (hP p hp).1 he)
      rw [b7927]
      exact step_ge (t := 49955953) (by norm_num) hge (hg p hp).2 (by norm_num [generic])
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    rw [bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e127]
    exact (mul_le_mul_of_nonneg_left (hg p hp).2 (by positivity)).trans
      (B_step (hP c hc).1.two_le (two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd))
  let cM (p : ℕ) : ℚ := if p = 8191 then M₀ else if p = 131071 then mersenne131071
    else if p = 524287 then mersenne524287 else β p
  let M := (∏ p ∈ SimpleMersenneBound.small, cM p) * remainingMersenne
  have hcM (p : ℕ) (hp : p ∈ SimpleMersenneBound.small) : 1 ≤ cM p := by
    simp only [SimpleMersenneBound.small, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [cM, b3, b7, b31, b127, mersenne8191, mersenne131071, mersenne524287,
        continuation1783, generic] <;> linarith only [hC₁, hM₀]
  have hcap (p : ℕ) (hp : p ∈ P) : γ p ≤ cM p := by
    dsimp [cM]
    split_ifs with h₁ h₂ h₃
    · subst p
      exact (hpath3 _ (by decide)).trans (h8191Cap hp)
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.1
    · subst p
      exact (hpathcap _ (by decide)).trans mersenne_caps.2.2
    · exact SimplePathExclusions.capped_le X β p
  refine WeightedFiber.balance_from_leaves_at_ratio hP hN hK (1 + 1 / 10000000)
    (by norm_num) hKr hNb D hD₁ E hm T3 γ ?_ hg ?_ M ?_ ?_
  · intro L hLP hL
    apply hD γ L hLP hL
    · intro p hp
      have hx := hg p (hLP hp)
      exact ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans hx.1, hx.2⟩
    · intro p _ hpg
      exact hpath3 p hpg
  · intro p hp c hc hd hmin _
    apply SimplePathExclusions.capped_step_of (hP p hp).1 (hP p hp).2 (hP c hc).1 (hP c hc).2
      hd (hX p hp) (hstep p hp c hc hd hmin) (T3 p hp) (T3 c hc)
    intro hcg r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact hNz r hrN
    · exact hcg.trans (hmin r hr hr2 hrN hrd)
  · intro L hLP hLm
    exact SimpleMersenneBound.product_bound L γ cM (fun p hp => (hP p (hLP hp)).1) hLm
      (fun p hp => ⟨(by positivity : 0 ≤ 1 + 1 / (p : ℚ)).trans (hg p (hLP hp)).1, (hg p (hLP hp)).2⟩)
      (fun p hp _ => hcap p (hLP hp)) hcM
  · have hEq : M = β 3 * β 7 * β 31 * β 127 *
        (M₀ * mersenne131071 * mersenne524287 * remainingMersenne) := by
      unfold M SimpleMersenneBound.small
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      norm_num [cM] <;> ring
    rw [hEq, b3, b7, b31, b127]
    simpa only [mul_one, mul_assoc] using hfin

end Erdos1052SizeFour.TerminalBounds

open scoped BigOperators

namespace Erdos1052SizeFour.HigherCertificate

private def fixed : Finset ℕ := {65537, 414721, 44479210368001}
end Erdos1052SizeFour.HigherCertificate

namespace Erdos1052SizeFour.HigherCertificate

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7

theorem composites_small (S : Finset ℕ) (hmin : ∀ p ∈ S, 4538 ≤ p)
    (hsum : (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 4000) :
    (4 * 4538 / (3 * 4538 - 4) : ℚ) *
      ((∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) - 1 -
        ∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 5000000 := by
  let x (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)
  let X := ∑ p ∈ S, x p
  let P := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)
  let Y := ∑ p ∈ S, 1 / (p : ℚ)
  change _ * (P - 1 - Y) ≤ _
  change X ≤ _ at hsum
  have hpos (p : ℕ) (hp : p ∈ S) : (4538 : ℚ) ≤ p := by exact_mod_cast (hmin p hp)
  have hn (p : ℕ) (hp : p ∈ S) : 0 ≤ x p := div_nonneg (by norm_num) (by linarith [hpos p hp])
  have hX : 0 ≤ X := Finset.sum_nonneg hn
  have hfac : (∏ p ∈ S, (1 + x p)) = P := Finset.prod_congr rfl fun p hp => by
    dsimp [x]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    field_simp
    ring
  have hP := one_sub_sum_mul_prod_le S x hn
  change (1-X) * _ ≤ 1 at hP
  rw [hfac] at hP
  have hXX : X * X ≤ (1 / 4000 : ℚ) * (1 / 4000) :=
    mul_le_mul hsum hsum hX (by norm_num)
  have he : (1-X) * (P - 1 - X) ≤ (1-X) * (1 / (4000 * 3999) : ℚ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ 1 / (4000 * 3999) by norm_num)]
  have hPX := le_of_mul_le_mul_left he (show 0 < 1-X by linarith)
  have hsub : X - Y ≤ X / 4538 := by
    dsimp [X, Y]
    rw [← Finset.sum_sub_distrib, div_eq_mul_one_div (∑ p ∈ S, x p), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have hq : (p : ℚ) ≠ 0 := by linarith [hpos p hp]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    have ee : x p - 1 / (p : ℚ) = x p * (1 / (p : ℚ)) := by
      dsimp [x]
      field_simp
      ring
    rw [ee]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (hpos p hp)) (hn p hp)
  have hsub' : X - Y ≤ (1 / 4000 : ℚ) / 4538 :=
    hsub.trans (div_le_div_of_nonneg_right hsum (by norm_num))
  linarith

end Erdos1052SizeFour.HigherCertificate

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleFourKernel

open HigherCertificate

theorem ratio_bound (S : Finset ℕ) (hcard : S.card = 4) (hfixed : fixed ⊆ S)
    (hmin : ∀ p ∈ S, 3931 ≤ p) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ 2) ≤ 1 + 1 / 10000000 := by
  classical
  let f (p : ℕ) : ℚ := 1 + 1 / (p : ℚ) ^ 2
  have hcard' : (S \ fixed).card = 1 := by
    rw [Finset.card_sdiff_of_subset hfixed, hcard]
    decide
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard'
  have hqm : q ∈ S \ fixed := by rw [hq]; simp
  have hq' : (3931 : ℚ) ≤ q := by exact_mod_cast hmin q (Finset.mem_sdiff.mp hqm).1
  have hpow : (3931 : ℚ) ^ 2 ≤ (q : ℚ) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hq' _
  have hqf : f q ≤ f 3931 := by
    dsimp [f]
    exact add_le_add le_rfl
      (one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3931 ^ 2) hpow)
  have hfixed' : ∏ p ∈ fixed, f p = f 65537 * f 414721 * f 44479210368001 := by
    unfold fixed
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    ring
  change (∏ p ∈ S, f p) ≤ _
  rw [← Finset.prod_sdiff hfixed, hq, Finset.prod_singleton, hfixed']
  refine (mul_le_mul_of_nonneg_right hqf (by positivity)).trans ?_
  norm_num [f]

end Erdos1052SizeFour.SimpleFourKernel

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleEightBudget

open HigherCertificate SimpleResidueLeaf FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private def detailed (S : Finset ℕ) (u : ℕ) : Prop :=
  u ∈ S ∧ (u < 48000 ∨ u = 65537 ∨ u = 414721)

private instance (S : Finset ℕ) (u : ℕ) : Decidable (detailed S u) :=
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _ ∨ _)))

private def large (S : Finset ℕ) (u : ℕ) : Prop := u ∈ S ∧ 48000 ≤ u ∧ u ∉ fixed

private instance (S : Finset ℕ) (u : ℕ) : Decidable (large S u) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

private def weight (S : Finset ℕ) (u : ℕ) : ℚ :=
  if detailed S u then leafProduct u - 1
  else if large S u then (12523 / 10000) / ((u : ℚ) - 1 - 12523 / 10000)
  else if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

theorem weight_nonneg (S : Finset ℕ) {u : ℕ} (hu : 4538 ≤ u) (hu3 : u % 3 ≠ 0) :
    0 ≤ weight S u := by
  unfold weight
  split
  · have h := SimpleResidueFiber.bounded_fiber_three (show 3931 ≤ u by omega) hu3 ∅ (by simp)
    simp only [Finset.prod_empty] at h
    linarith
  · have hh : (4538 : ℚ) ≤ u := by exact_mod_cast hu
    split_ifs <;> apply div_nonneg <;> linarith

private theorem fixed_bound (S : Finset ℕ) (hfixed : fixed ⊆ S) :
    ∑ p ∈ fixed, weight S p + 1 / 5000000 ≤ (4108 : ℚ) / scale := by
  have hf : detailed S 65537 := ⟨hfixed (by decide), Or.inr (Or.inl rfl)⟩
  have hm : detailed S 414721 := ⟨hfixed (by decide), Or.inr (Or.inr rfl)⟩
  have hF := SimpleEightRounding.rounded_leaf (show 2 ≤ 65537 by decide)
  have hM := SimpleEightRounding.rounded_leaf (show 2 ≤ 414721 by decide)
  have hFnum : SimpleEightRounding.roundedLeaf 65537 ≤ 3903 * (precision / scale) := by decide +kernel
  have hMnum : SimpleEightRounding.roundedLeaf 414721 ≤ 4 * (precision / scale) := by decide +kernel
  have hF' : (precision : ℚ) * (leafProduct 65537 - 1) ≤ (390300000000000 : ℚ) :=
    hF.trans (by exact_mod_cast hFnum)
  have hM' : (precision : ℚ) * (leafProduct 414721 - 1) ≤ (400000000000 : ℚ) :=
    hM.trans (by exact_mod_cast hMnum)
  have hL : weight S 44479210368001 = (4 / (3 * 44479210368001 - 4) : ℚ) := by
    simp [weight, detailed, large, fixed]
  unfold fixed
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [weight, if_pos hf]
  change leafProduct 65537 - 1 + (weight S 414721 + weight S 44479210368001) + _ ≤ _
  rw [show weight S 414721 = leafProduct 414721 - 1 by rw [weight, if_pos hm], hL]
  norm_num [precision, scale] at hF' hM' ⊢
  linarith

theorem fixed_weight_bound (S : Finset ℕ) (hfixed : fixed ⊆ S) :
    ∑ p ∈ fixed, weight S p + 1 / 5000000 ≤ (4108 : ℚ) / scale :=
  fixed_bound S hfixed

end Erdos1052SizeFour.SimpleEightBudget

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleFourSmooth

open HigherCertificate FourthCertificate WeightedFiber
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

private theorem composites_small (S : Finset ℕ) (hmin : ∀ p ∈ S, 3931 ≤ p)
    (hsum : (∑ p ∈ S, 1 / ((p : ℚ) - 1)) ≤ 1 / 3600) :
    (4 * 3931 / (3 * 3931 - 4) : ℚ) *
      ((∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)) - 1 -
        ∑ p ∈ S, 1 / (p : ℚ)) ≤ 1 / 5000000 := by
  let x (p : ℕ) : ℚ := 1 / ((p : ℚ) - 1)
  let X := ∑ p ∈ S, x p
  let P := ∏ p ∈ S, (p : ℚ) / ((p : ℚ) - 1)
  let Y := ∑ p ∈ S, 1 / (p : ℚ)
  change _ * (P - 1 - Y) ≤ _
  change X ≤ _ at hsum
  have hpos (p : ℕ) (hp : p ∈ S) : (3931 : ℚ) ≤ p := by exact_mod_cast (hmin p hp)
  have hn (p : ℕ) (hp : p ∈ S) : 0 ≤ x p := div_nonneg (by norm_num) (by linarith [hpos p hp])
  have hX : 0 ≤ X := Finset.sum_nonneg hn
  have hfac : (∏ p ∈ S, (1 + x p)) = P := Finset.prod_congr rfl fun p hp => by
    dsimp [x]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    field_simp
    ring
  have hP := one_sub_sum_mul_prod_le S x hn
  change (1-X) * _ ≤ 1 at hP
  rw [hfac] at hP
  have hXX : X * X ≤ (1 / 3600 : ℚ) * (1 / 3600) :=
    mul_le_mul hsum hsum hX (by norm_num)
  have he : (1-X) * (P - 1 - X) ≤ (1-X) * (1 / (3600 * 3599) : ℚ) := by
    nlinarith [mul_le_mul_of_nonneg_left hsum (show (0 : ℚ) ≤ 1 / (3600 * 3599) by norm_num)]
  have hPX := le_of_mul_le_mul_left he (show 0 < 1-X by linarith)
  have hsub : X - Y ≤ X / 3931 := by
    dsimp [X, Y]
    rw [← Finset.sum_sub_distrib, div_eq_mul_one_div (∑ p ∈ S, x p), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    have hq : (p : ℚ) ≠ 0 := by linarith [hpos p hp]
    have hd : (p : ℚ) - 1 ≠ 0 := by linarith [hpos p hp]
    have ee : x p - 1 / (p : ℚ) = x p * (1 / (p : ℚ)) := by
      dsimp [x]
      field_simp
      ring
    rw [ee]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) (hpos p hp)) (hn p hp)
  have hsub' : X - Y ≤ (1 / 3600 : ℚ) / 3931 :=
    hsub.trans (div_le_div_of_nonneg_right hsum (by norm_num))
  linarith

private def weight (X : List ℕ) (q : ℕ) (S : Finset ℕ) (p : ℕ) : ℚ :=
  if p = q then SimplePathExclusions.leafProduct X q - 1 else SimpleEightBudget.weight S p

private theorem member_floor {q : ℕ} (hq : 3931 ≤ q) (p : ℕ) (hp : p ∈ insert q fixed) :
    3931 ≤ p := by
  simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> omega

private theorem mass {q : ℕ} (hlo : 3931 ≤ q) (hn : q ∉ fixed) :
    (∑ p ∈ insert q fixed, 1 / ((p : ℚ) - 1)) ≤ 1 / 3600 := by
  have hq : (3931 : ℚ) ≤ q := by exact_mod_cast hlo
  have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3931 - 1)
    (show (3931 : ℚ) - 1 ≤ (q : ℚ) - 1 by linarith)
  rw [Finset.sum_insert hn]
  unfold fixed
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num at hle ⊢
  linarith

theorem smooth_weight_bound (X : List ℕ) {q : ℕ} (hlo : 3931 ≤ q) (hn : q ∉ fixed)
    (hprime : ∀ p ∈ insert q fixed, p.Prime) (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ insert q fixed)
    (d : ℚ) (hcap : SimplePathExclusions.leafProduct X q - 1 ≤ (d - 4108) / scale) :
    ∑ u ∈ U, weight X q (insert q fixed) u ≤ d / scale := by
  classical
  let S := insert q fixed
  change ∑ u ∈ U, weight X q S u ≤ d / scale
  have hfixed : fixed ⊆ S := by intro p hp; exact Finset.mem_insert_of_mem hp
  let C : ℚ := 4 * 3931 / (3 * 3931 - 4)
  have hC : 0 ≤ C := by norm_num [C]
  have hUlower (u : ℕ) (hu : u ∈ U) : 3931 ≤ u :=
    (member_floor hlo _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have h3 (p : ℕ) (hp : p ∈ S) : p % 3 ≠ 0 := by
    intro hh
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) (hprime p hp)).mp
      (Nat.dvd_of_mod_eq_zero hh)
    have hh := member_floor hlo p hp
    omega
  have hcoef : 4 / 3 * (3 * ((3931 : ℕ) : ℚ) / (3 * ((3931 : ℕ) : ℚ) - 4)) = C := by norm_num [C]
  have hle (u : ℕ) (hu : 3931 ≤ u) (hn : u ∉ S) : weight X q S u ≤ C * (1 / (u : ℚ)) := by
    have h := xw_le (show 2 ≤ 3931 by decide) hu
    rw [hcoef] at h
    have hneq : u ≠ q := fun h => hn (h ▸ Finset.mem_insert_self q fixed)
    simpa [weight, SimpleEightBudget.weight, SimpleEightBudget.detailed, SimpleEightBudget.large, hn, hneq] using h
  have hnonneg (p : ℕ) (hp : p ∈ S) : 0 ≤ weight X q S p := by
    by_cases he : p = q
    · subst p
      have h := SimplePathExclusions.bounded_fiber_three X hlo (h3 q hp) ∅ (by simp) (by simp)
      simp only [Finset.prod_empty] at h
      rw [weight, if_pos rfl]
      linarith
    · rw [weight, if_neg he]
      by_cases heF : p ∈ fixed
      · have hh : p = 65537 ∨ p = 414721 ∨ p = 44479210368001 := by simpa [fixed] using heF
        exact SimpleEightBudget.weight_nonneg S (by omega) (h3 p hp)
      · exact False.elim (heF ((Finset.mem_insert.mp hp).resolve_left he))
  have hweights := weight_sum_le S U (weight X q S) C hC hprime hU hnonneg
    (fun u hu hnot => hle u (hUlower u hu) hnot)
  have hcomp := composites_small S (member_floor hlo) (mass hlo hn)
  have hfixedBudget := SimpleEightBudget.fixed_weight_bound S hfixed
  have hfixedEq : (∑ p ∈ fixed, weight X q S p) = ∑ p ∈ fixed, SimpleEightBudget.weight S p :=
    Finset.sum_congr rfl fun p hp => by
      rw [weight, if_neg (show p ≠ q from fun h => hn (h ▸ hp))]
  have hEq : ∑ p ∈ S, weight X q S p =
      (SimplePathExclusions.leafProduct X q - 1) + ∑ p ∈ fixed, SimpleEightBudget.weight S p := by
    conv_lhs => change ∑ p ∈ insert q fixed, weight X q S p
    rw [Finset.sum_insert hn, hfixedEq, weight, if_pos rfl]
  rw [hEq] at hweights
  norm_num [C, scale] at hweights hcomp hfixedBudget hcap ⊢
  linarith

end Erdos1052SizeFour.SimpleFourSmooth

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleFourSmooth

open Erdos1052SizeFour.WeightedFiber Erdos1052SizeFour.FourthCertificate
open HigherCertificate (fixed)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11

theorem simple_four_leaves (X : List ℕ) (N L : Finset ℕ) (q : ℕ) (hshape : N = insert q fixed)
    (hNprime : ∀ p ∈ N, p.Prime) (hlo : 3931 ≤ q) (hhi : q < 16046)
    (hX : ∀ p ∈ L, p ∉ X) (D : ℚ) (hD : D < 1)
    (hbudget : ∀ U : Finset ℕ,
      (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N) →
      ∑ u ∈ U, weight X q N u ≤ D)
    (hLprime : ∀ p ∈ L, p.Prime)
    (hL : ∀ p ∈ L, 2 ∣ p + 1 ∧ (p + 1) % 3 = 2 ∧
      (p + 1) / 2 ^ (p + 1).factorization 2 ≠ 1 ∧
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r ∈ N)
    (β : ℕ → ℚ)
    (hβ : ∀ p ∈ L, 0 ≤ β p ∧ β p ≤ WeightedFiber.generic p)
    (hβpath : ∀ p ∈ L, 3931 ≤ p → β p ≤ SimplePathExclusions.pathWeight X 3 p) :
    ∏ p ∈ L, β p ≤ 1 / (1 - D) := by
  classical
  have hNge (p : ℕ) (hp : p ∈ N) : 3931 ≤ p := by
    rw [hshape] at hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> omega
  let oddPart (p : ℕ) := (p + 1) / 2 ^ (p + 1).factorization 2
  have hfact (p : ℕ) (hp : p ∈ L) :
      1 ≤ (p + 1).factorization 2 ∧ p + 1 = 2 ^ (p + 1).factorization 2 * oddPart p :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (hL p hp).1,
      (Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2).symm⟩
  let U := L.image oddPart
  have hU (u : ℕ) (hu : u ∈ U) :
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ N := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    have h0 : p + 1 ≠ 0 := by omega
    refine ⟨(Nat.ordCompl_pos 2 h0).ne', (hL p hp).2.2.1, fun r hr hd => ?_⟩
    have hodd := Nat.not_dvd_ordCompl Nat.prime_two h0
    have hr2 : r ≠ 2 := by rintro rfl; exact hodd hd
    exact (hL p hp).2.2.2 r hr hr2 (hd.trans (Nat.ordCompl_dvd (p + 1) 2))
  have hUge (u : ℕ) (hu : u ∈ U) : 3931 ≤ u :=
    (hNge _ ((hU u hu).2.2 _ (Nat.minFac_prime (hU u hu).2.1) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero (hU u hu).1))
  have hU3 (u : ℕ) (hu : u ∈ U) : u % 3 ≠ 0 := by
    intro h
    have hmem := (hU u hu).2.2 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h)
    have hs := hNge 3 hmem
    omega
  apply of_fibers L oddPart β (weight X q N) D
    (fun p hp => (hβ p hp).1) _ _ (hbudget U hU) hD
  · intro u hu
    unfold weight
    split
    · rename_i eq
      subst u
      have h := SimplePathExclusions.bounded_fiber_three X hlo (hU3 q hu) ∅ (by simp) (by simp)
      simp only [Finset.prod_empty] at h
      linarith
    · unfold SimpleEightBudget.weight
      split
      · have h := SimpleResidueFiber.bounded_fiber_three (hUge u hu) (hU3 u hu) ∅ (by simp)
        simp only [Finset.prod_empty] at h
        linarith
      · have h : (3931 : ℚ) ≤ u := by exact_mod_cast hUge u hu
        split_ifs <;> apply div_nonneg <;> linarith
  · intro u hu
    have hF (p : ℕ) (hp : p ∈ L.filter (fun p => oddPart p = u)) :
        p.Prime ∧ (p + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ p + 1 = 2 ^ k * u := by
      obtain ⟨hpL, he⟩ := Finset.mem_filter.mp hp
      obtain ⟨hk, hf⟩ := hfact p hpL
      exact ⟨hLprime p hpL, (hL p hpL).2.1, _, hk, he ▸ hf⟩
    have hprod : ∏ p ∈ L.filter (fun p => oddPart p = u), β p ≤
        ∏ p ∈ L.filter (fun p => oddPart p = u), SimplePathExclusions.pathWeight X 3 p := by
      refine Finset.prod_le_prod (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1) (fun p hp => ?_)
      obtain ⟨_, _, k, hk, he⟩ := hF p hp
      have hg := hUge u hu
      have hh := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
      exact hβpath p (Finset.mem_filter.mp hp).1 (by omega)
    unfold weight
    split
    · rename_i eq
      subst u
      have hb := hprod.trans (SimplePathExclusions.bounded_fiber_three X hlo (hU3 q hu) _ hF
        (fun p hp => hX p (Finset.mem_filter.mp hp).1))
      linarith
    · unfold SimpleEightBudget.weight
      split
      · have hp : ∏ p ∈ L.filter (fun p => oddPart p = u), SimplePathExclusions.pathWeight X 3 p ≤
            ∏ p ∈ L.filter (fun p => oddPart p = u), SimplePath.pathWeight 3 p := by
          refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => SimplePathExclusions.path_le_plain X 3 p)
          have hge := (hF p hp).1.two_le
          have hb := (PathEnvelope.weight_bounds (SimplePathExclusions.child_size X) SimplePath.cutoff_size 3 hge).1
          exact (by positivity : (0 : ℚ) ≤ 1 + 1 / (p : ℚ)).trans hb
        have hb := hprod.trans (hp.trans (SimpleResidueFiber.bounded_fiber_three (hUge u hu) (hU3 u hu) _ hF))
        linarith
      · split
        · rename_i hl
          obtain ⟨hmem, hlarge, hn⟩ := hl
          rw [hshape] at hmem
          obtain he | he := Finset.mem_insert.mp hmem
          · omega
          · exact False.elim (hn he)
        · refine (Finset.prod_le_prod
            (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).1)
            (fun p hp => (hβ p (Finset.mem_filter.mp hp).1).2)).trans ?_
          exact fiber3 ((by decide : 3 ≤ 3931).trans (hUge u hu)) (hU3 u hu) _
            (fun p hp => (hF p hp).2)

end Erdos1052SizeFour.SimpleFourSmooth

namespace Erdos1052SizeFour.SimpleFourNumerics

open PathEnvelope SimpleHighNumerics

private def valid (c d : ℚ) : Prop :=
    ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) *
      (4 / 3 * (6 / 5 * (20 / 19 * c))) *
      (8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783))) *
      (32 / 31 * (992 / 991 * (7928 / 7927 * generic 49955953))) *
      (mersenne8191 * mersenne131071 * mersenne524287 * remainingMersenne) *
      ((1 + 1 / 10000000) * (1 / (1 - d / 1000000000))) < 2

theorem ordinary : valid (generic 149377) 187700 := by
  unfold valid
  decide +kernel

theorem choice4159 : valid (generic 240000) 192570 := by
  unfold valid
  decide +kernel

theorem choice4951 : valid (generic 188137) 190360 := by
  unfold valid
  decide +kernel

theorem choice4261 : valid (generic 400000) 196084 := by
  unfold valid
  decide +kernel

theorem choice4231 : valid (generic 500000) 196548 := by
  unfold valid
  decide +kernel

end Erdos1052SizeFour.SimpleFourNumerics

open scoped BigOperators

namespace Erdos1052SizeFour.SimpleFourSpecialCaps

open SimplePathExclusions SimpleFourNumerics
open PathEnvelope (generic)
open SimpleHighNumerics

theorem empty_path (d p : ℕ) : pathWeight [] d p = SimplePath.pathWeight d p := by
  have heq : children [] = SimplePath.children := by
    funext n
    simp [children]
  rw [pathWeight, SimplePath.pathWeight, heq]

theorem empty_leaf (u : ℕ) : leafProduct [] u = SimpleResidueLeaf.leafProduct u := by
  have hmap : (SimpleResidueLeaf.powers u).map (headFactor [] u) =
      (SimpleResidueLeaf.powers u).map (SimpleResidueLeaf.headFactor u) := by
    apply List.map_congr_left
    intro j _
    simp [headFactor, SimpleResidueLeaf.headFactor, passes, empty_path]
  simp [leafProduct, SimpleResidueLeaf.leafProduct, hmap]

theorem cap4951 : leafProduct [] 4951 - 1 ≤ (190360 - 4108 : ℚ) / 1000000000 := by
  decide +kernel

theorem cap4261 :
    leafProduct [465193,7443103] 4261 - 1 ≤ (196084 - 4108 : ℚ) / 1000000000 := by
  decide +kernel

theorem composites4261 (p : ℕ) (h : p.Prime) : p ∉ ([465193,7443103] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl) <;> norm_num at h

theorem cap4231 : leafProduct [] 4231 - 1 ≤ (196548 - 4108 : ℚ) / 1000000000 := by
  decide +kernel

theorem cap4231_no8191 : leafProduct [8191] 4231 - 1 ≤ (196548 - 4108 : ℚ) / 1000000000 := by
  decide +kernel

theorem cap4231_no8461 : leafProduct [8461] 4231 - 1 ≤ (12000 - 4108 : ℚ) / 1000000000 := by
  decide +kernel

theorem cap4231_no16381 : leafProduct [16381] 4231 - 1 ≤ (196548 - 4108 : ℚ) / 1000000000 := by
  decide +kernel

theorem cap8191_no16381 : pathWeight [16381] 3 8191 ≤ (1 + 127928 / 1000000000 : ℚ) := by
  decide +kernel

private def validWith (c d m₀ : ℚ) : Prop :=
    ((2 ^ 48 + 1 : ℚ) / 2 ^ 48) *
      (4 / 3 * (6 / 5 * (20 / 19 * c))) *
      (8 / 7 * (224 / 223 * (1784 / 1783 * continuation1783))) *
      (32 / 31 * (992 / 991 * (7928 / 7927 * generic 49955953))) *
      (m₀ * mersenne131071 * mersenne524287 * remainingMersenne) *
      ((1 + 1 / 10000000) * (1 / (1 - d / 1000000000))) < 2

theorem no8191 : validWith (generic 149377) 196548 1 := by
  unfold validWith
  decide +kernel

theorem no8461 : validWith (generic 149377) 12000 mersenne8191 := by
  unfold validWith
  decide +kernel

theorem no16381 : validWith (generic 149377) 196548 (1 + 127928 / 1000000000) := by
  unfold validWith
  decide +kernel

private def forced : Finset ℕ := {3, 5, 7, 19, 31, 223, 991, 1783, 7927, 8191, 8461, 16381}

theorem floor_witness :
    2 * (10084 - 1) * (∏ r ∈ forced, r) ≤ 10084 * (∏ r ∈ forced, (r + 1)) := by
  decide +kernel

end Erdos1052SizeFour.SimpleFourSpecialCaps

namespace Erdos1052SizeFour.SimpleFourCoverage

open SimplePath SimpleEightRounding SimpleResidueLeaf
open HigherCertificate (scale precision)

private def exceptional (p : ℕ) : Bool :=
  p == 4159 || p == 4231 || p == 4261 || p == 4951

private def checkChunk (j : ℕ) : Bool :=
  (List.range 32).all fun i =>
    let p := 3931 + 2 * (32 * j + i)
    decide (16046 ≤ p) || exceptional p || roundedCovered [(0,183592)] 4 p

theorem bridge {p : ℕ} (hp : p.Prime) (hl : 3931 ≤ p) (hu : p < 16046)
    (hchunks : ∀ j < 190, checkChunk j = true) :
    p = 4159 ∨ p = 4231 ∨ p = 4261 ∨ p = 4951 ∨ leafProduct p - 1 ≤ (183592 : ℚ) / scale := by
  have ho : p % 2 = 1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  have htrial := trial_of_prime hp (by omega)
  let i := (p - 3931) / 2
  let j := i / 32
  let s := i % 32
  have hq : p = 3931 + 2 * (32 * j + s) := by dsimp [i, j, s]; omega
  have hj : j < 190 := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have hh := List.all_eq_true.mp (hchunks j hj) s (List.mem_range.mpr hs)
  change (decide (16046 ≤ 3931 + 2 * (32 * j + s)) ||
    exceptional (3931 + 2 * (32 * j + s)) ||
    roundedCovered [(0,183592)] 4 (3931 + 2 * (32 * j + s))) = true at hh
  rw [← hq] at hh
  have hcases : p = 4159 ∨ p = 4231 ∨ p = 4261 ∨ p = 4951 ∨
      scale * roundedLeaf p ≤ precision * 183592 := by
    simpa [exceptional, roundedCovered, show ¬ 16046 ≤ p by omega, show p < 48000 by omega,
      htrial, Bool.or_eq_true, or_assoc] using hh
  rcases hcases with he | he | he | he | he
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr (Or.inl he))
  · exact Or.inr (Or.inr (Or.inr (Or.inl he)))
  · right; right; right; right
    have heq : (scale : ℚ) * roundedLeaf p ≤ (precision : ℚ) * 183592 := by exact_mod_cast he
    have hr := mul_le_mul_of_nonneg_left (rounded_leaf hp.two_le) (show 0 ≤ (scale : ℚ) by positivity)
    apply (le_div_iff₀ (by decide : 0 < (scale : ℚ))).mpr
    apply le_of_mul_le_mul_left _ (show 0 < (precision : ℚ) by decide)
    calc
      _ = (scale : ℚ) * ((precision : ℚ) * (leafProduct p - 1)) := by ring
      _ ≤ _ := hr.trans heq

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

private def fastCheckChunk (j : ℕ) : Bool :=
  (List.range 32).all fun i =>
    let p := 3931 + 2 * (32 * j + i)
    decide (16046 ≤ p) || exceptional p || EightFastTrial.fastCovered [(0,183592)] 4 p

private theorem fast_check_chunk_eq (j : ℕ) : fastCheckChunk j = checkChunk j := by
  simp only [fastCheckChunk, checkChunk, EightFastTrial.fastCovered,
    SimpleEightRounding.roundedCovered, EightFastTrial.trial_eq, EightFastTrial.fast_leaf_eq]

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleParent19Screen

private def divisors : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 47, 53, 59, 61, 67, 71, 73, 79, 89,
   157, 163, 173, 211, 227, 263, 277, 397]

private def forbidden : List ℕ :=
  [11, 17, 23, 29, 41, 43, 47, 53, 59, 151, 181, 257, 359, 409, 439, 619, 911, 983,
   1061, 1297, 1553, 1867]

private def passes (p : ℕ) : Bool :=
  divisors.all (fun d => p % d != 0) &&
  forbidden.all (fun d => (p + 1) % d != 0) &&
  (p == 19 || (p + 1) % 5 != 0) &&
  (p == 223 || (p + 1) % 7 != 0) &&
  (p == 991 || (p + 1) % 31 != 0)

theorem allowed {p : ℕ} (hp : p.Prime) (hlarge : 1783 ≤ p)
    (hnot : ∀ d ∈ forbidden, ¬ d ∣ p + 1)
    (h5 : 5 ∣ p + 1 → p = 19) (h7 : 7 ∣ p + 1 → p = 223) (h31 : 31 ∣ p + 1 → p = 991) :
    passes p = true := by
  have hbounds : divisors.all (fun d => decide (1 < d ∧ d ≤ 397)) = true := by decide
  have hprime : divisors.all (fun d => p % d != 0) = true := by
    apply List.all_eq_true.mpr
    intro d hd
    have hc := List.all_eq_true.mp hbounds d hd
    simp only [decide_eq_true_eq] at hc
    apply bne_iff_ne.mpr
    intro he
    have hcases := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he)
    omega
  have hsv : forbidden.all (fun d => (p + 1) % d != 0) = true := by
    exact List.all_eq_true.mpr fun d hd =>
      bne_iff_ne.mpr fun he => hnot d hd (Nat.dvd_of_mod_eq_zero he)
  simp only [passes, hprime, hsv, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne]
  exact ⟨⟨or_iff_not_imp_right.mpr (fun hd => h5 (Nat.dvd_of_mod_eq_zero (not_not.mp hd))),
    or_iff_not_imp_right.mpr (fun hd => h7 (Nat.dvd_of_mod_eq_zero (not_not.mp hd)))⟩,
    or_iff_not_imp_right.mpr (fun hd => h31 (Nat.dvd_of_mod_eq_zero (not_not.mp hd)))⟩

private def test (r : ℕ) : Bool :=
  decide (6316 ≤ r) || !(passes r && passes (38 * r - 1)) || (r == 6073 || r == 6121)

private def chunk (j : ℕ) : Bool :=
  (List.range 32).all fun i => test (2497 + 2 * (32 * j + i))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 1200000 in
theorem all_chunks (j : ℕ) (hj : j < 60) : chunk j = true := by
  interval_cases j <;> decide +kernel

theorem two_candidates {r : ℕ} (hlo : 2497 ≤ r) (hhi : r < 6316) (hodd : r % 2 = 1)
    (hr : passes r = true) (hp : passes (38 * r - 1) = true) :
    r = 6073 ∨ r = 6121 := by
  let i := (r - 2497) / 2
  let j := i / 32
  let s := i % 32
  have hh : r = 2497 + 2 * (32 * j + s) := by
    dsimp [i, j, s]
    omega
  have hj : j < 60 := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have ht := List.all_eq_true.mp (all_chunks j hj) s (List.mem_range.mpr hs)
  change test (2497 + 2 * (32 * j + s)) = true at ht
  rw [← hh] at ht
  simpa [test, hr, hp, Bool.or_eq_true, show ¬6316 ≤ r by omega] using ht

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

theorem small_path_caps :
    FourthCertificate.pathWeight 2 230773 ≤ FourthCertificate.generic 240000 ∧
      FourthCertificate.pathWeight 2 232597 ≤ FourthCertificate.generic 240000 := by
  decide +kernel

end Erdos1052SizeFour.SimpleParent19Screen

namespace Erdos1052SizeFour.SimpleParent19Screen

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

set_option maxHeartbeats 1000000 in
theorem small_parent_cofactor {p : ℕ} (hp : p.Prime) (hlo : 67753 ≤ p) (hhi : p < 500000)
    (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → 1783 ≤ r) :
    ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ 19 ∧ r ∣ p + 1 ∧ 1783 ≤ r ∧ r < 13158 ∧
      (p + 1 = 38 * r ∨ p + 1 = 76 * r ∨ p + 1 = 152 * r) := by
  obtain ⟨e, m, hodd, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 19) hd
  norm_num at he
  have hm19 : ¬ 19 ∣ m := by
    rintro ⟨d, hm⟩
    apply hsq
    exact ⟨2 * 2 ^ e * d, by rw [he, hm]; ring⟩
  have hdiv : m ∣ p + 1 := ⟨38 * 2 ^ e, by rw [he]; ring⟩
  have hmSmall : m < 13158 := by
    have hx := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
    omega
  by_cases hm1 : m = 1
  · simp only [hm1, mul_one] at he
    have hel : 11 ≤ e := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 10 by omega)
      norm_num at hx
      omega
    have heh : e < 14 := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
      norm_num at hx
      omega
    interval_cases e <;> norm_num at he
    · have hp' : p = 77823 := by omega
      subst p
      norm_num at hp
    · have hp' : p = 155647 := by omega
      subst p
      norm_num at hp
    · have hp' : p = 311295 := by omega
      subst p
      norm_num at hp
  obtain ⟨r, t, hr, hr2, hmt, ht⟩ := odd_prime_factor hodd hm1
  have hrdm : r ∣ m := ⟨t, hmt⟩
  have hr19 : r ≠ 19 := fun h => hm19 (h ▸ hrdm)
  have hrd := hrdm.trans hdiv
  have hrlo : 1783 ≤ r := hmin r hr hr2 hr19 hrd
  have ht1 : t = 1 := by
    by_contra ht1
    have hto : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro heven
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp heven) ⟨r, by rw [hmt, mul_comm]⟩))
    obtain ⟨s, l, hs, hs2, htl, hl⟩ := odd_prime_factor hto ht1
    have hstd : s ∣ t := ⟨l, htl⟩
    have hsdm := hstd.trans (show t ∣ m from ⟨r, by rw [hmt, mul_comm]⟩)
    have hs19 : s ≠ 19 := fun h => hm19 (h ▸ hsdm)
    have hslo : 1783 ≤ s := hmin s hs hs2 hs19 (hsdm.trans hdiv)
    have hsl := Nat.le_of_dvd (show 0 < t by omega) hstd
    have hprod := Nat.mul_le_mul hrlo (hslo.trans hsl)
    norm_num at hprod
    rw [← hmt] at hprod
    omega
  have hm : m = r := by simpa [ht1] using hmt
  have hrhi : r < 13158 := by rwa [hm] at hmSmall
  have hes : e < 3 := by
    by_contra! h
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hx
    have hmul := Nat.mul_le_mul hx hrlo
    norm_num at hmul
    rw [hm] at he
    omega
  refine ⟨r, hr, hr2, hr19, hrd, hrlo, hrhi, ?_⟩
  rw [hm] at he
  interval_cases e <;> norm_num at he <;> omega

end Erdos1052SizeFour.SimpleParent19Screen

namespace Erdos1052SizeFour.SimpleFourParentTable

open SimpleParent19Screen
open SimplePathExclusions
open PathEnvelope (generic)

private def plausible (q lower : ℕ) (mandatory : List ℕ) (r : ℕ) : Bool :=
  (r == 1783 || r == q || decide (r ∈ mandatory)) ||
    (decide (lower ≤ r) && (r % 3 == 1) && SimpleParent19Screen.passes r &&
      ((r + 1) % 127 != 0) && ((r + 1) % 149 != 0) && ((r + 1) % 1301 != 0))

private def checkParent (limit : ℕ) (X : List ℕ) (r a : ℕ) : Bool :=
  let p := a * r - 1
  if p < limit ∧ SimpleParent19Screen.passes p = true ∧ SimplePath.passesTrial p = true then
    decide (pathWeight X 3 p ≤ generic limit)
  else true

private def checkChunk (q lower limit : ℕ) (mandatory X : List ℕ) (j : ℕ) : Bool :=
  (List.range 32).all fun i =>
    let r := 1783 + 2 * (32 * j + i)
    !(plausible q lower mandatory r) ||
      ([38,76,152] : List ℕ).all (checkParent limit X r)

theorem from_chunks {q lower limit p : ℕ} {mandatory X : List ℕ}
    (hchunks : ∀ j < 178, checkChunk q lower limit mandatory X j = true)
    (hp : p.Prime) (hl : 67753 ≤ p) (hu : p < limit) (hlim : limit ≤ 500000)
    (h19 : 19 ∣ p + 1) (hsq : ¬19 * 19 ∣ p + 1)
    (hpass : SimpleParent19Screen.passes p = true)
    (hfactors : ∀ r, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → 1783 ≤ r)
    (heligible : ∀ r, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 →
      r < 13158 → plausible q lower mandatory r = true) :
    pathWeight X 3 p ≤ generic limit := by
  obtain ⟨r, hr, hr2, hr19, hrd, hrlo, hrhi, ha⟩ :=
    small_parent_cofactor hp hl (hu.trans_le hlim) h19 hsq hfactors
  have hpl := heligible r hr hr2 hr19 hrd hrhi
  have hodd : r % 2 = 1 := hr.eq_two_or_odd.resolve_left hr2
  have htp := SimplePath.trial_of_prime hp (by omega)
  let i := (r - 1783) / 2
  let j := i / 32
  let s := i % 32
  have hrEq : r = 1783 + 2 * (32 * j + s) := by dsimp [i, j, s]; omega
  have hj : j < 178 := by dsimp [i, j]; omega
  have hs : s < 32 := Nat.mod_lt _ (by decide)
  have hc := List.all_eq_true.mp (hchunks j hj) s (List.mem_range.mpr hs)
  change (!(plausible q lower mandatory (1783 + 2 * (32 * j + s))) ||
      ([38,76,152] : List ℕ).all (checkParent limit X (1783 + 2 * (32 * j + s)))) = true at hc
  rw [← hrEq] at hc
  simp only [hpl, Bool.not_true, Bool.false_or] at hc
  have hb (a : ℕ) (ham : a ∈ ([38,76,152] : List ℕ)) (he : p + 1 = a * r) :
      pathWeight X 3 p ≤ generic limit := by
    have hh := List.all_eq_true.mp hc a ham
    have hep : a * r - 1 = p := by omega
    simpa [checkParent, hep, hu, hpass, htp] using hh
  rcases ha with ha | ha | ha
  · exact hb 38 (by decide) ha
  · exact hb 76 (by decide) ha
  · exact hb 152 (by decide) ha

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleParent19Screen

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9

set_option maxHeartbeats 1000000 in
theorem parent_candidates_with_extra {p q : ℕ} (hp : p.Prime) (hlo : 67753 ≤ p) (hhi : p < 240000)
    (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1) (hp3 : p % 3 = 1)
    (hpass : passes p = true)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → r = 1783 ∨ 2497 ≤ r)
    (hq : 3931 ≤ q)
    (hsmall : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 →
      r < 6316 → (passes r = true ∧ r % 3 = 1) ∨ r = q) :
    p = 230773 ∨ p = 232597 ∨ (3931 ≤ q ∧ (p = 38 * q - 1 ∨ p = 76 * q - 1)) := by
  obtain ⟨e, m, hodd, he⟩ := split_odd hp (by omega : p ≠ 2)
    (by decide : Nat.Coprime 2 19) hd
  norm_num at he
  have hm19 : ¬ 19 ∣ m := by
    rintro ⟨d, hm⟩
    apply hsq
    exact ⟨2 * 2 ^ e * d, by rw [he, hm]; ring⟩
  have hdiv : m ∣ p + 1 := ⟨38 * 2 ^ e, by rw [he]; ring⟩
  have hmSmall : m < 6316 := by
    have hx := Nat.le_mul_of_pos_left m (Nat.one_le_two_pow (n := e))
    omega
  by_cases hm1 : m = 1
  · simp only [hm1, mul_one] at he
    have hel : 11 ≤ e := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) (show e ≤ 10 by omega)
      norm_num at hx
      omega
    have heh : e < 13 := by
      by_contra! h
      have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
      norm_num at hx
      omega
    interval_cases e <;> norm_num at he
    · omega
    · have hp' : p = 155647 := by omega
      subst p
      norm_num at hp
  obtain ⟨r, t, hr, hr2, hmt, ht⟩ := odd_prime_factor hodd hm1
  have hrdm : r ∣ m := ⟨t, hmt⟩
  have hr19 : r ≠ 19 := fun h => hm19 (h ▸ hrdm)
  have hrd := hrdm.trans hdiv
  have hrlo : 1783 ≤ r := by rcases hmin r hr hr2 hr19 hrd with h | h <;> omega
  have ht1 : t = 1 := by
    by_contra ht1
    have hto : Odd t := by
      apply Nat.not_even_iff_odd.mp
      intro heven
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr
        (dvd_trans (even_iff_two_dvd.mp heven) ⟨r, by rw [hmt, mul_comm]⟩))
    obtain ⟨s, l, hs, hs2, htl, hl⟩ := odd_prime_factor hto ht1
    have hstd : s ∣ t := ⟨l, htl⟩
    have hsdm := hstd.trans (show t ∣ m from ⟨r, by rw [hmt, mul_comm]⟩)
    have hs19 : s ≠ 19 := fun h => hm19 (h ▸ hsdm)
    have hslo : 1783 ≤ s := by rcases hmin s hs hs2 hs19 (hsdm.trans hdiv) with h | h <;> omega
    have hsl := Nat.le_of_dvd (show 0 < t by omega) hstd
    have hprod := Nat.mul_le_mul hrlo (hslo.trans hsl)
    norm_num at hprod
    rw [← hmt] at hprod
    omega
  have hm : m = r := by simpa [ht1] using hmt
  have hrhi : r < 6316 := by rwa [hm] at hmSmall
  have hgood := hsmall r hr hr2 hr19 hrd hrhi
  have hes : e < 2 := by
    by_contra! h
    have hx := Nat.pow_le_pow_right (by decide : 0 < 2) h
    norm_num at hx
    have hmul := Nat.mul_le_mul hx hrlo
    norm_num at hmul
    rw [hm] at he
    omega
  rw [hm] at he
  interval_cases e <;> norm_num at he
  · rcases hmin r hr hr2 hr19 hrd with rfl | hrlo'
    · have hp' : p = 67753 := by omega
      subst p
      norm_num at hp
    · have hp' : p = 38 * r - 1 := by omega
      have hodd' : r % 2 = 1 := by rw [hm] at hodd; exact Nat.odd_iff.mp hodd
      rcases hgood with hgood | rfl
      · rcases two_candidates hrlo' hrhi hodd' hgood.1 (hp' ▸ hpass) with rfl | rfl
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr ⟨hq, Or.inl hp'⟩)
  · rcases hgood with ⟨_, hmod⟩ | rfl
    · omega
    · exact Or.inr (Or.inr ⟨hq, Or.inr (by omega)⟩)

end Erdos1052SizeFour.SimpleParent19Screen

open scoped BigOperators

namespace Erdos1052SizeFour.TerminalBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open Erdos1052SizeFour.WeightedFiber

theorem fourth_interval {q : ℕ} (hq : 7 ≤ q)
    (hcap : (((65537 : ℚ) + 1) / (65537 - 6)) * (((414721 : ℚ) + 1) / (414721 - 6)) *
      (((44479210368001 : ℚ) + 1) / (44479210368001 - 6)) *
      (((q : ℚ) + 1) / ((q : ℚ) - 6)) ≤ 2101 / 2097)
    (hfloor : 2501 / 2500 < (1 + 5 / (65537 : ℚ)) * (1 + 5 / (414721 : ℚ)) *
      (1 + 5 / (44479210368001 : ℚ)) * (1 + 5 / (q : ℚ))) :
    3931 ≤ q ∧ q ≤ 16045 := by
  have h7 : (7 : ℚ) ≤ q := by exact_mod_cast hq
  have h0 : (0 : ℚ) < q := by linarith
  have hden : 0 < (q : ℚ) - 6 := by linarith
  have hcap' := mul_le_mul_of_nonneg_right hcap hden.le
  rw [mul_assoc, div_mul_cancel₀ _ hden.ne'] at hcap'
  have hfloor' := mul_lt_mul_of_pos_right hfloor h0
  have hm : (1 + 5 / (q : ℚ)) * (q : ℚ) = (q : ℚ) + 5 := by
    rw [add_mul, one_mul, div_mul_cancel₀ _ h0.ne']
  have hr : (1 + 5 / (65537 : ℚ)) * (1 + 5 / (414721 : ℚ)) *
      (1 + 5 / (44479210368001 : ℚ)) * (1 + 5 / (q : ℚ)) * (q : ℚ) =
      (1 + 5 / (65537 : ℚ)) * (1 + 5 / (414721 : ℚ)) *
      (1 + 5 / (44479210368001 : ℚ)) * ((q : ℚ) + 5) := by
    rw [mul_assoc, hm]
  rw [hr] at hfloor'
  norm_num at hcap' hfloor'
  have hlow : (3930 : ℚ) < q := by linarith
  have hhigh : (q : ℚ) < 16046 := by linarith
  have hlo : 3930 < q := by exact_mod_cast hlow
  have hhi : q < 16046 := by exact_mod_cast hhigh
  omega

end Erdos1052SizeFour.TerminalBounds

open scoped BigOperators

namespace Erdos1052SizeFour.TerminalBounds
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C9
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C11
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C16

open Erdos1052SizeFour.WeightedFiber hiding generic
open PathEnvelope (generic generic_antitone)
open SimpleFourSpecialCaps

open Erdos1052SizeFour.HigherCertificate

private theorem simple_mod_three {p : ℕ} (hp : p.Prime) (hl : 1783 ≤ p)
    (hn : ¬ 3 ∣ p + 1) : p % 3 = 1 := by
  have hdiv : ¬ 3 ∣ p := fun hd => by
    have he := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 3) hp).mp hd
    omega
  omega

private theorem simple_r_floor {r : ℕ} (h : r = 1783 ∨ 2497 ≤ r) : 1783 ≤ r := by
  omega

private theorem simple_parent_floor {p q : ℕ} (hq : 3931 ≤ q)
    (hp : p = 38 * q - 1 ∨ p = 76 * q - 1) : 149377 ≤ p := by
  omega

theorem four_impossible_of_simple_given_chunks
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : S.card = 4) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hsimple : 7927 ∣ n ∧ 7927 ∉ S)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : 48 ≤ padicValNat 2 n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)))
    (hcoverage : ∀ j < 190, SimpleFourCoverage.checkChunk j = true)
    (hchunks4231 : ∀ j < 178,
      SimpleFourParentTable.checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true)
    (hchunks4261 : ∀ j < 178,
      SimpleFourParentTable.checkChunk 4261 2497 400000 [] [465193,7443103] j = true) :
    False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (p := 2) (n := n)
    ((by decide : 1 ≤ 48).trans hm)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z :=
    fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩
  have hNb := adm_ge_2100 hNS hadm2
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  obtain ⟨_, _, S2, _, _, _, _, _⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hqn : q ∣ n) (hlt : q < 2100) (hq2 : q ≠ 2) : q ∈ P :=
    (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by norm_num) h3 (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5 (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7 (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19 (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m991 := mem 991 (by norm_num) h991 (by norm_num) (by norm_num)
  have m1783 := mem 1783 (by norm_num) h1783 (by norm_num) (by norm_num)
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have hcat : ∀ q ∈ P, q < 1899 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783 := by
    intro q hq hlt
    obtain ⟨hqp, hq2, hqn, _⟩ := (hmem q).mp hq
    exact (hsmall q hqp hqn hlt).resolve_left hq2
  have n607 : 607 ∉ P := by
    intro hx
    obtain ⟨hp, _, hd, _⟩ := (hmem 607).mp hx
    have hc := hsmall 607 hp hd (by norm_num)
    norm_num at hc
  have m7927 : 7927 ∈ P :=
    (hmem 7927).mpr ⟨by norm_num, by decide, hsimple.1, hsimple.2⟩
  have h61 : ¬ 61 ∣ n := by
    intro h61
    have hh := hsmall 61 (by norm_num) h61 (by decide)
    norm_num at hh
  have hL := Erdos1052.TerminalBounds.force_large_prime h hS hadm1 hadm2 ha32 ha5 h61
  have hFmem := (hS 65537).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_65537, by decide, hF⟩
  have hMmem := (hS 414721).mpr
    ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2.prime_414721, by decide, hM⟩
  have hfixed : fixed ⊆ S := by
    intro p hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hmin : ∀ p ∈ S, S.card + 3 ≤ p := fun p hp => (hadm1 p hp).2
  have hex : (S \ fixed).card = 1 := by
    rw [Finset.card_sdiff_of_subset hfixed, hcard]
    decide
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hex
  have hdq : q ∈ S \ fixed := by rw [hq]; simp
  obtain ⟨hqs, hqnot⟩ := Finset.mem_sdiff.mp hdq
  have hshape : S = insert q fixed := by
    have hu := Finset.sdiff_union_of_subset hfixed
    rw [hq, Finset.singleton_union] at hu
    exact hu.symm
  have hq7 : 7 ≤ q := by simpa only [hcard] using hmin q hqs
  have hc := hadm2
  have hth := hthick
  have hf : 65537 ∉ ({414721, 44479210368001} : Finset ℕ) := by decide
  have hg : 414721 ∉ ({44479210368001} : Finset ℕ) := by decide
  rw [hcard, hshape, Finset.prod_insert hqnot] at hc
  rw [hshape, Finset.prod_insert hqnot] at hth
  unfold fixed at hc hth
  rw [Finset.prod_insert hf, Finset.prod_insert hg, Finset.prod_singleton] at hc hth
  obtain ⟨hql, hqu⟩ := fourth_interval hq7
    (by convert hc using 1 <;> ring)
    (by convert hth using 1 <;> ring)
  have hfloor (p : ℕ) (hp : p ∈ S) : 3931 ≤ p := by
    rw [hshape] at hp
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hql
    · decide
    · decide
    · decide
  have hratio := hKr0.trans (SimpleFourKernel.ratio_bound S hcard hfixed hfloor)
  have hsetPrime (p : ℕ) (hp : p ∈ insert q fixed) : p.Prime :=
    (hNS p (hshape ▸ hp)).1
  obtain ⟨S1, _, _, _, _, _, _, _⟩ := facts hP hK E
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 m223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 m991 hd (by norm_num)
  have mod3 (p : ℕ) (hp : p ∈ P) (hlo : 1783 ≤ p) : p % 3 = 1 := by
    refine simple_mod_three (hP p hp).1 hlo ?_
    intro hd
    have hh := T3 p hp hd
    subst p
    exact (by decide : ¬ 1783 ≤ 5) hlo
  have hpass (p : ℕ) (hp : p ∈ P) (hlo : 1783 ≤ p) : SimpleParent19Screen.passes p = true := by
    apply SimpleParent19Screen.allowed (hP p hp).1 hlo _ (T5 p hp) (T7 p hp) (T31 p hp)
    intro d hd hdp
    have hrList : d.Prime ∧ d ≠ 2 ∧ d < 1899 ∧ d ∉ SimpleAbundanceFloor.smallSimple := by
      simp only [SimpleParent19Screen.forbidden, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [SimpleAbundanceFloor.smallSimple]
    obtain ⟨hdp', hd2, hdlt, hdnA⟩ := hrList
    have hdP := S1 d hdp' hd2 (big_notMem hNb (hdlt.trans (by decide))) p hp hdp
    apply hdnA
    have hh := hcat d hdP hdlt
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfixedCases (r : ℕ) (hr : r ∈ S) (hrl : r < 13158) : r = q := by
    rw [hshape] at hr
    simp only [fixed, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rfl
    · exact False.elim ((by decide : ¬ 65537 < 13158) hrl)
    · exact False.elim ((by decide : ¬ 414721 < 13158) hrl)
    · exact False.elim ((by decide : ¬ 44479210368001 < 13158) hrl)
  have coarse (p : ℕ) (hp : p ∈ P) (hd : 19 ∣ p + 1) (hsq : ¬19 * 19 ∣ p + 1)
      (hl : 67753 ≤ p) (hu : p < 240000)
      (hmins : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → r = 1783 ∨ 2497 ≤ r) :
      p = 230773 ∨ p = 232597 ∨ (3931 ≤ q ∧ (p = 38 * q - 1 ∨ p = 76 * q - 1)) := by
    apply SimpleParent19Screen.parent_candidates_with_extra (hP p hp).1 hl hu hd hsq
      (mod3 p hp ((by decide : 1783 ≤ 67753).trans hl))
      (hpass p hp ((by decide : 1783 ≤ 67753).trans hl)) hmins hql
    intro r hr hr2 hr19 hrd hrl
    by_cases hm : r ∈ S
    · exact Or.inr (hfixedCases r hm (hrl.trans (by decide)))
    · have hrP := S1 r hr hr2 hm p hp hrd
      have hlow : 1783 ≤ r := simple_r_floor (hmins r hr hr2 hr19 hrd)
      exact Or.inl ⟨hpass r hrP hlow, mod3 r hrP hlow⟩
  let parentBound (X : List ℕ) (C : ℚ) : Prop :=
    ∀ p ∈ P, 19 ∣ p + 1 → ¬19 * 19 ∣ p + 1 → 67753 ≤ p →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 → r = 1783 ∨ 2497 ≤ r) →
      min (generic p) (SimplePathExclusions.pathWeight X 3 p) ≤ C
  have broad (X : List ℕ) : parentBound X (generic 149377) := by
    intro p hp hd hsq hl hm
    refine (min_le_left _ _).trans (generic_antitone (by decide) ?_)
    by_cases hbig : 240000 ≤ p
    · exact (by decide : 149377 ≤ 240000).trans hbig
    obtain rfl | rfl | ⟨hq, hp'⟩ := coarse p hp hd hsq hl (Nat.lt_of_not_ge hbig) hm
    · decide
    · decide
    · exact simple_parent_floor hq hp' 
  have wideNear (X : List ℕ) {t : ℕ} (ht : 2 ≤ t) (htt : t ≤ 240000)
      (hExtra : ∀ p ∈ P, p = 38 * q - 1 ∨ p = 76 * q - 1 → t ≤ p) :
      parentBound X (generic t) := by
    intro p hp hd hsq hl hm
    by_cases hbig : 240000 ≤ p
    · exact (min_le_left _ _).trans (generic_antitone ht (htt.trans hbig))
    obtain rfl | rfl | ⟨_, hx⟩ := coarse p hp hd hsq hl (Nat.lt_of_not_ge hbig) hm
    · apply (min_le_right _ _).trans
      exact ((SimplePathExclusions.path_le_plain X 3 230773).trans
        ((show SimplePath.pathWeight 3 230773 ≤ FourthCertificate.pathWeight 2 230773 by decide +kernel).trans
          SimpleParent19Screen.small_path_caps.1)).trans (generic_antitone ht htt)
    · apply (min_le_right _ _).trans
      exact ((SimplePathExclusions.path_le_plain X 3 232597).trans
        ((show SimplePath.pathWeight 3 232597 ≤ FourthCertificate.pathWeight 2 232597 by decide +kernel).trans
          SimpleParent19Screen.small_path_caps.2)).trans (generic_antitone ht htt)
    · exact (min_le_left _ _).trans (generic_antitone ht (hExtra p hp hx))
  have extraForbidden (p : ℕ) (hp : p ∈ P) :
      (p + 1) % 127 ≠ 0 ∧ (p + 1) % 149 ≠ 0 ∧ (p + 1) % 1301 ≠ 0 := by
    have excluded (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hrl : r < 1899)
        (hbad : r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 19 ∧ r ≠ 31 ∧ r ≠ 223 ∧ r ≠ 991 ∧ r ≠ 1783)
        (hdiv : (p + 1) % r = 0) : False := by
      have hrP := S1 r hr hr2 (big_notMem hNb (hrl.trans (by decide))) p hp (Nat.dvd_of_mod_eq_zero hdiv)
      obtain ⟨a,b,c,d,e,f,g,i⟩ := hbad
      rcases hcat r hrP hrl with h | h | h | h | h | h | h | h
      exacts [a h, b h, c h, d h, e h, f h, g h, i h]
    exact ⟨excluded 127 (by norm_num) (by decide) (by decide) (by decide),
      excluded 149 (by norm_num) (by decide) (by decide) (by decide),
      excluded 1301 (by norm_num) (by decide) (by decide) (by decide)⟩
  have table (X mandatory : List ℕ) (lower limit : ℕ) (ht : 2 ≤ limit)
      (htt : limit ≤ 500000)
      (hchunks : ∀ j < 178, SimpleFourParentTable.checkChunk q lower limit mandatory X j = true)
      (hLower : ∀ p ∈ P, ∀ r, r.Prime → r ≠ 2 → r ≠ 19 → r ∣ p + 1 →
        r ∈ P → (r = 1783 ∨ 2497 ≤ r) → r = 1783 ∨ r ∈ mandatory ∨ lower ≤ r) :
      parentBound X (generic limit) := by
    intro p hp hd hsq hl hm
    by_cases hbig : limit ≤ p
    · exact (min_le_left _ _).trans (generic_antitone ht hbig)
    apply (min_le_right _ _).trans
    apply SimpleFourParentTable.from_chunks hchunks (hP p hp).1 hl (Nat.lt_of_not_ge hbig) htt hd hsq
      (hpass p hp ((by decide : 1783 ≤ 67753).trans hl))
    · intro r hr hr2 hr19 hrd
      exact simple_r_floor (hm r hr hr2 hr19 hrd)
    · intro r hr hr2 hr19 hrd hrl
      by_cases hrS : r ∈ S
      · have hh := hfixedCases r hrS hrl
        simp [SimpleFourParentTable.plausible, hh]
      have hrP := S1 r hr hr2 hrS p hp hrd
      obtain rfl | hrKnown | hrlow := hLower p hp r hr hr2 hr19 hrd hrP (hm r hr hr2 hr19 hrd)
      · simp [SimpleFourParentTable.plausible]
      · simp [SimpleFourParentTable.plausible, hrKnown]
      · have hlo : 1783 ≤ r := simple_r_floor (hm r hr hr2 hr19 hrd)
        obtain ⟨h127, h149, h1301⟩ := extraForbidden r hrP
        simp [SimpleFourParentTable.plausible, hrlow, mod3 r hrP hlo, hpass r hrP hlo, h127, h149, h1301]
  have use_case (X : List ℕ) (t : ℕ) (d m₀ : ℚ)
      (ht : 67753 ≤ t) (hd : d < 1000000000)
      (hX : ∀ p ∈ P, p ∉ X)
      (hLeaf : SimplePathExclusions.leafProduct X q - 1 ≤ (d - 4108) / scale)
      (hPar : parentBound X (generic t))
      (hM : 8191 ∈ P → SimplePathExclusions.pathWeight X 3 8191 ≤ m₀)
      (hM0 : 1 ≤ m₀) (hFin : validWith (generic t) d m₀) : False := by
    have ht' : (67753 : ℚ) ≤ t := by exact_mod_cast ht
    have hgen : 1 ≤ generic t := by
      unfold generic
      rw [le_div_iff₀ (by linarith only [ht'])]
      linarith only [ht']
    have hd' : d / (1000000000 : ℚ) < 1 := (div_lt_iff₀ (by norm_num)).mpr (by linarith only [hd])
    refine node_simple_four hP hNS hK hratio hKK1 hfloor X hX (generic t)
      (d / 1000000000) m₀ hgen (generic_antitone (by decide) ht) hd' ?_
      E hm T3 T5 hcat m3 m5 m7 m19 m31 m223 m991 m1783 m7927 hsimple.2 n607
      hPar hM hM0 hFin
    intro β L hLP hL hβ hβpath
    refine SimpleFourSmooth.simple_four_leaves X S L q hshape (fun p hp => (hNS p hp).1)
      hql (Nat.lt_succ_of_le hqu) (fun p hp => hX p (hLP hp)) _ hd' ?_
      (fun p hp => (hP p (hLP hp)).1) hL β hβ hβpath
    intro U hU
    have hu (u : ℕ) (hu : u ∈ U) :
        u ≠ 0 ∧ u ≠ 1 ∧ ∀ p, p.Prime → p ∣ u → p ∈ insert q fixed := by
      simpa only [hshape] using hU u hu
    rw [hshape]
    exact SimpleFourSmooth.smooth_weight_bound X hql hqnot hsetPrime U hu d hLeaf
  have mersenneDefault (X : List ℕ) (_ : 8191 ∈ P) :
      SimplePathExclusions.pathWeight X 3 8191 ≤ SimpleHighNumerics.mersenne8191 := by
    exact (SimplePathExclusions.path_le_plain X 3 8191).trans (by decide +kernel)
  have mersenneOne : 1 ≤ SimpleHighNumerics.mersenne8191 := by
    norm_num [SimpleHighNumerics.mersenne8191]
  rcases SimpleFourCoverage.bridge (hNS q hqs).1 hql (Nat.lt_succ_of_le hqu) hcoverage with
    rfl | rfl | rfl | rfl | hOrd
  · refine use_case [532351,266173,4258783] 240000 192570 _ (by decide) (by decide)
      (fun p hp => SimplePathExclusions.exclusions4159 p (hP p hp).1)
      (by convert SimplePathExclusions.cap4159 using 1 <;> norm_num [scale]) (wideNear _ (by decide) (by decide) ?_)
      (mersenneDefault _) mersenneOne SimpleFourNumerics.choice4159
    intro p hp he
    rcases he with he | he
    · norm_num at he
      subst p
      have hh := (hP 158041 hp).1
      norm_num at hh
    · rw [he]
      decide
  · have m8191 : 8191 ∈ P := by
      by_contra h
      exact use_case [8191] 149377 196548 1 (by decide) (by decide)
        (fun p hp => by simpa using show p ≠ 8191 from fun he => h (he ▸ hp))
        cap4231_no8191 (broad _) (fun hp => False.elim (h hp)) (by decide) no8191
    have m8461 : 8461 ∈ P := by
      by_contra h
      exact use_case [8461] 149377 12000 _ (by decide) (by decide)
        (fun p hp => by simpa using show p ≠ 8461 from fun he => h (he ▸ hp))
        cap4231_no8461 (broad _) (mersenneDefault _) mersenneOne no8461
    have m16381 : 16381 ∈ P := by
      by_contra h
      exact use_case [16381] 149377 196548 _ (by decide) (by decide)
        (fun p hp => by simpa using show p ≠ 16381 from fun he => h (he ▸ hp))
        cap4231_no16381 (broad _) (fun _ => cap8191_no16381) (by norm_num) no16381
    have hForced : forced ⊆ P := by
      intro r hr
      simp only [forced, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    refine use_case [] 500000 196548 _ (by decide) (by decide) (by simp) cap4231
      (table [] [7927,8191,8461,16381] 10084 500000 (by decide) (by decide)
        hchunks4231 ?_) (mersenneDefault _) mersenneOne SimpleFourNumerics.choice4231
    intro p hp r hr hr2 hr19 hrd hrP hrl
    by_cases hh : r ∈ forced
    · simp only [forced, Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num at hrl <;> norm_num
    · exact Or.inr (Or.inr (SimpleAbundanceFloor.free_prime_floor hP (K_pos hNS hK) hKK1 E
        hForced hrP hh floor_witness))
  · exact use_case [465193,7443103] 400000 196084 _ (by decide) (by decide)
      (fun p hp => composites4261 p (hP p hp).1)
      cap4261 (table _ [] 2497 400000 (by decide) (by decide) hchunks4261
        (fun _ _ _ _ _ _ _ _ hh => hh.imp_right Or.inr))
      (mersenneDefault _) mersenneOne SimpleFourNumerics.choice4261
  · exact use_case [] 188137 190360 _ (by decide) (by decide) (by simp) cap4951
      (wideNear _ (by decide) (by decide) (by intro p _ h; rcases h with rfl | rfl <;> decide))
      (mersenneDefault _) mersenneOne SimpleFourNumerics.choice4951
  · refine use_case [] 149377 187700 _ (by decide) (by decide) (by simp) ?_
      (broad _) (mersenneDefault _) mersenneOne SimpleFourNumerics.ordinary
    simpa only [empty_leaf, show (187700 - 4108 : ℚ) = 183592 by norm_num] using hOrd

end Erdos1052SizeFour.TerminalBounds

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j < 18) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_18 (j : ℕ) (hlo : 18 ≤ j) (hhi : j < 36) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_36 (j : ℕ) (hlo : 36 ≤ j) (hhi : j < 54) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_54 (j : ℕ) (hlo : 54 ≤ j) (hhi : j < 72) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_72 (j : ℕ) (hlo : 72 ≤ j) (hhi : j < 90) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_90 (j : ℕ) (hlo : 90 ≤ j) (hhi : j < 108) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_108 (j : ℕ) (hlo : 108 ≤ j) (hhi : j < 126) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_126 (j : ℕ) (hlo : 126 ≤ j) (hhi : j < 144) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_144 (j : ℕ) (hlo : 144 ≤ j) (hhi : j < 162) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_162 (j : ℕ) (hlo : 162 ≤ j) (hhi : j < 180) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_180 (j : ℕ) (hlo : 180 ≤ j) (hhi : j < 190) :
    checkChunk j = true := by
  rw [← fast_check_chunk_eq]
  interval_cases j <;> rfl

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourCoverage

theorem all_chunks (j : ℕ) (hj : j < 190) : checkChunk j = true := by
  by_cases h18 : j < 18
  · exact block_0 j (by omega) h18
  by_cases h36 : j < 36
  · exact block_18 j (by omega) h36
  by_cases h54 : j < 54
  · exact block_36 j (by omega) h54
  by_cases h72 : j < 72
  · exact block_54 j (by omega) h72
  by_cases h90 : j < 90
  · exact block_72 j (by omega) h90
  by_cases h108 : j < 108
  · exact block_90 j (by omega) h108
  by_cases h126 : j < 126
  · exact block_108 j (by omega) h126
  by_cases h144 : j < 144
  · exact block_126 j (by omega) h144
  by_cases h162 : j < 162
  · exact block_144 j (by omega) h162
  by_cases h180 : j < 180
  · exact block_162 j (by omega) h180
  exact block_180 j (by omega) hj

end Erdos1052SizeFour.SimpleFourCoverage

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j < 12) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_12 (j : ℕ) (hlo : 12 ≤ j) (hhi : j < 24) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_24 (j : ℕ) (hlo : 24 ≤ j) (hhi : j < 36) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_36 (j : ℕ) (hlo : 36 ≤ j) (hhi : j < 48) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_48 (j : ℕ) (hlo : 48 ≤ j) (hhi : j < 60) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_60 (j : ℕ) (hlo : 60 ≤ j) (hhi : j < 72) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_72 (j : ℕ) (hlo : 72 ≤ j) (hhi : j < 84) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_84 (j : ℕ) (hlo : 84 ≤ j) (hhi : j < 96) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_96 (j : ℕ) (hlo : 96 ≤ j) (hhi : j < 108) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_108 (j : ℕ) (hlo : 108 ≤ j) (hhi : j < 120) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_120 (j : ℕ) (hlo : 120 ≤ j) (hhi : j < 132) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_132 (j : ℕ) (hlo : 132 ≤ j) (hhi : j < 144) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_144 (j : ℕ) (hlo : 144 ≤ j) (hhi : j < 156) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_156 (j : ℕ) (hlo : 156 ≤ j) (hhi : j < 168) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4231_168 (j : ℕ) (hlo : 168 ≤ j) (hhi : j < 178) :
    checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_0 (j : ℕ) (hlo : 0 ≤ j) (hhi : j < 12) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_12 (j : ℕ) (hlo : 12 ≤ j) (hhi : j < 24) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_24 (j : ℕ) (hlo : 24 ≤ j) (hhi : j < 36) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_36 (j : ℕ) (hlo : 36 ≤ j) (hhi : j < 48) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_48 (j : ℕ) (hlo : 48 ≤ j) (hhi : j < 60) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_60 (j : ℕ) (hlo : 60 ≤ j) (hhi : j < 72) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_72 (j : ℕ) (hlo : 72 ≤ j) (hhi : j < 84) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_84 (j : ℕ) (hlo : 84 ≤ j) (hhi : j < 96) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_96 (j : ℕ) (hlo : 96 ≤ j) (hhi : j < 108) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_108 (j : ℕ) (hlo : 108 ≤ j) (hhi : j < 120) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_120 (j : ℕ) (hlo : 120 ≤ j) (hhi : j < 132) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_132 (j : ℕ) (hlo : 132 ≤ j) (hhi : j < 144) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_144 (j : ℕ) (hlo : 144 ≤ j) (hhi : j < 156) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_156 (j : ℕ) (hlo : 156 ≤ j) (hhi : j < 168) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem block_4261_168 (j : ℕ) (hlo : 168 ≤ j) (hhi : j < 178) :
    checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  interval_cases j <;> decide +kernel

end Erdos1052SizeFour.SimpleFourParentTable

namespace Erdos1052SizeFour.SimpleFourParentTable

theorem chunks_4231 (j : ℕ) (hj : j < 178) : checkChunk 4231 10084 500000 [7927,8191,8461,16381] [] j = true := by
  by_cases h12 : j < 12
  · exact block_4231_0 j (by omega) h12
  by_cases h24 : j < 24
  · exact block_4231_12 j (by omega) h24
  by_cases h36 : j < 36
  · exact block_4231_24 j (by omega) h36
  by_cases h48 : j < 48
  · exact block_4231_36 j (by omega) h48
  by_cases h60 : j < 60
  · exact block_4231_48 j (by omega) h60
  by_cases h72 : j < 72
  · exact block_4231_60 j (by omega) h72
  by_cases h84 : j < 84
  · exact block_4231_72 j (by omega) h84
  by_cases h96 : j < 96
  · exact block_4231_84 j (by omega) h96
  by_cases h108 : j < 108
  · exact block_4231_96 j (by omega) h108
  by_cases h120 : j < 120
  · exact block_4231_108 j (by omega) h120
  by_cases h132 : j < 132
  · exact block_4231_120 j (by omega) h132
  by_cases h144 : j < 144
  · exact block_4231_132 j (by omega) h144
  by_cases h156 : j < 156
  · exact block_4231_144 j (by omega) h156
  by_cases h168 : j < 168
  · exact block_4231_156 j (by omega) h168
  exact block_4231_168 j (by omega) hj

theorem chunks_4261 (j : ℕ) (hj : j < 178) : checkChunk 4261 2497 400000 [] [465193,7443103] j = true := by
  by_cases h12 : j < 12
  · exact block_4261_0 j (by omega) h12
  by_cases h24 : j < 24
  · exact block_4261_12 j (by omega) h24
  by_cases h36 : j < 36
  · exact block_4261_24 j (by omega) h36
  by_cases h48 : j < 48
  · exact block_4261_36 j (by omega) h48
  by_cases h60 : j < 60
  · exact block_4261_48 j (by omega) h60
  by_cases h72 : j < 72
  · exact block_4261_60 j (by omega) h72
  by_cases h84 : j < 84
  · exact block_4261_72 j (by omega) h84
  by_cases h96 : j < 96
  · exact block_4261_84 j (by omega) h96
  by_cases h108 : j < 108
  · exact block_4261_96 j (by omega) h108
  by_cases h120 : j < 120
  · exact block_4261_108 j (by omega) h120
  by_cases h132 : j < 132
  · exact block_4261_120 j (by omega) h132
  by_cases h144 : j < 144
  · exact block_4261_132 j (by omega) h144
  by_cases h156 : j < 156
  · exact block_4261_144 j (by omega) h156
  by_cases h168 : j < 168
  · exact block_4261_156 j (by omega) h168
  exact block_4261_168 j (by omega) hj

end Erdos1052SizeFour.SimpleFourParentTable

open scoped BigOperators

namespace Erdos1052SizeFour.TerminalBounds

theorem four_impossible_of_simple
    {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hcard : S.card = 4) (hF : 65537 ^ 2 ∣ n) (hM : 414721 ^ 2 ∣ n)
    (ha32 : padicValNat 2 n % 32 = 16) (ha5 : 5 ∣ padicValNat 2 n)
    (hsimple : 7927 ∣ n ∧ 7927 ∉ S)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n)
    (hm : 48 ≤ padicValNat 2 n)
    (hsmall : ∀ q, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) :
    False := by
  exact four_impossible_of_simple_given_chunks h hS hadm1 hadm2 hcard hF hM ha32 ha5 hsimple
    h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall hthick
    SimpleFourCoverage.all_chunks SimpleFourParentTable.chunks_4231 SimpleFourParentTable.chunks_4261

end Erdos1052SizeFour.TerminalBounds

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R2_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n h _ S hS hadm1 hadm2 _ h3 h5 h7 h19 _ _ _ h31 hsmall h223 h991 h1783 hm
    hthick _ ha32 hF _ _ _ _ ha5 hM _ hsimple hcard
  exact (Erdos1052SizeFour.TerminalBounds.four_impossible_of_simple h hS hadm1 hadm2 hcard hF hM
    ha32 ha5 hsimple h3 h5 h7 h19 h31 h223 h991 h1783 hm hsmall hthick).elim
