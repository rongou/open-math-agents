import OMAReductions.R_mo_209029_R1_H2_R1
import Mathlib

-- Step mo-209029.R1.H2.R1.H1: hypothesis H1 of reduction mo-209029.R1.H2.R1
-- Credit: @dchaplinsky

/-!
# MathOverflow 209029: every positive integer occurs as a difference with at least one sign

`a 0 = d 0 = 0`, and `d (k + 1)` is the least integer `h > -a k` that is not an earlier difference
and for which `a k + h` is not an earlier value; `a (k + 1) = a k + d (k + 1)`. The values are OEIS
A257883 and the differences A175499.

Claim: for every `z > 0`, `z` or `-z` occurs among the differences.

This is the same statement and the same proof as the step mo-209029.R1.H1.R1.H1; the two reductions
split the positive and the negative step in mirrored ways and share this hypothesis.

The proof adapts A. Floros, A note on the Slater-Vélez permutation, arXiv:2610.15860 (2026), where
the absolute differences are distinct. Call a positive value an up value or a down value according
to the sign of the step that leaves it.

1. (`abs_diff_occurs`) Suppose neither `z` nor `-z` occurs. From some index on every up-step is
   longer than `z`, so an up value `v` reached late has `v + z` visited earlier
   (`up_step_shadowed`). At that earlier moment `v` was unvisited and `-z` unused, so the rule
   stepped down from `v + z`. Hence late up values inject into down values by `v ↦ v + z`, and the
   number of up values among `1, ..., N` is at most `N / 2` plus a constant.
2. (`ups_exceed_half`) That is impossible. If the up values were at most `N / 2 + C` for all `N`,
   summation by parts (`abel`) bounds the sum of the `q` down values up to `N` from above by about
   `q ^ 2`. Each down value is its target plus its magnitude; the magnitudes are distinct, the
   targets are distinct and avoid the targets of up-steps. Because `a k ≤ 2 k` (`le_twice`) and at
   least `n / 8` of the first `n` steps are up-steps (`up_steps_linear`), at least `q / 16`
   targets of up-steps lie in `1, ..., q`, which pushes the sum of the targets of the down values
   up by a quadratic amount (`two_sum_ge` applied to the union): contradiction for large `N`.

In Floros's setting a finite set of exceptional ascents is absorbed using the injectivity of
absolute differences. Here only the signed differences are distinct, so that step is replaced by
the count of targets of up-steps in 2.
-/

open Finset

namespace MO209029Abs

/-- The greedy rule of mo-209029. -/
def Rule (a d : ℕ → ℤ) : Prop :=
  ∀ k : ℕ, IsLeast {h : ℤ | -a k < h ∧ (∀ i ≤ k, d i ≠ h) ∧ ∀ i ≤ k, a i ≠ a k + h}
    (d (k + 1)) ∧ a (k + 1) = a k + d (k + 1)

variable {a d : ℕ → ℤ}

lemma step_mem (hr : Rule a d) (k : ℕ) :
    -a k < d (k + 1) ∧ (∀ i ≤ k, d i ≠ d (k + 1)) ∧ ∀ i ≤ k, a i ≠ a (k + 1) := by
  obtain ⟨h1, h2, h3⟩ := (hr k).1.1
  refine ⟨h1, h2, fun i hi => ?_⟩
  rw [(hr k).2]
  exact h3 i hi

lemma step_min (hr : Rule a d) (k : ℕ) (h : ℤ) (h1 : -a k < h) (h2 : ∀ i ≤ k, d i ≠ h)
    (h3 : ∀ i ≤ k, a i ≠ a k + h) : d (k + 1) ≤ h :=
  (hr k).1.2 ⟨h1, h2, h3⟩

lemma pos_succ (hr : Rule a d) (k : ℕ) : 0 < a (k + 1) := by
  have h := (step_mem hr k).1
  rw [(hr k).2]
  linarith

lemma nonneg (h0 : a 0 = 0) (hr : Rule a d) (k : ℕ) : 0 ≤ a k := by
  cases k with
  | zero => rw [h0]
  | succ k => exact (pos_succ hr k).le

lemma a_ne (hr : Rule a d) {i j : ℕ} (hij : i < j) : a i ≠ a j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (step_mem hr k).2.2 i (by omega)

lemma a_inj (hr : Rule a d) : Function.Injective a := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (a_ne hr h)
  · exact h
  · exact absurd hij.symm (a_ne hr h)

lemma d_ne (hr : Rule a d) {i j : ℕ} (hij : i < j) : d i ≠ d j := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (step_mem hr k).2.1 i (by omega)

lemma d_inj (hr : Rule a d) : Function.Injective d := by
  intro i j hij
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij (d_ne hr h)
  · exact h
  · exact absurd hij.symm (d_ne hr h)

lemma d_ne_zero (hd0 : d 0 = 0) (hr : Rule a d) (k : ℕ) : d (k + 1) ≠ 0 := by
  have h := (step_mem hr k).2.1 0 (Nat.zero_le k)
  rw [hd0] at h
  exact fun e => h e.symm

/-- The value reached after `k + 1` steps is at most `2 k + 1`: among the targets
`1, ..., 2 k + 1` at most `k` are visited and at most `k` need a used difference. -/
lemma succ_le (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) (k : ℕ) :
    a (k + 1) ≤ 2 * (k : ℤ) + 1 := by
  classical
  set B : Finset ℤ := (Icc 1 k).image a ∪ (Icc 1 k).image (fun i => a k + d i) with hB
  have hBcard : B.card ≤ 2 * k := by
    calc B.card ≤ ((Icc 1 k).image a).card + ((Icc 1 k).image (fun i => a k + d i)).card :=
          card_union_le _ _
      _ ≤ (Icc 1 k).card + (Icc 1 k).card := add_le_add card_image_le card_image_le
      _ = 2 * k := by rw [Nat.card_Icc]; omega
  have hIcard : (Icc (1 : ℤ) (2 * (k : ℤ) + 1)).card = 2 * k + 1 := by
    rw [Int.card_Icc]; omega
  obtain ⟨c, hc, hcB⟩ := exists_mem_notMem_of_card_lt_card
    (s := B) (t := Icc (1 : ℤ) (2 * (k : ℤ) + 1)) (by rw [hIcard]; omega)
  rw [mem_Icc] at hc
  have h2 : ∀ i ≤ k, d i ≠ c - a k := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [hd0] at h
      have hck : c = a k := by linarith
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · rw [h0] at hck; omega
        · exact hk
      exact hcB (mem_union_left _ (mem_image.2 ⟨k, mem_Icc.2 ⟨hk, le_rfl⟩, hck.symm⟩))
    · exact hcB (mem_union_right _ (mem_image.2 ⟨i, mem_Icc.2 ⟨hipos, hi⟩, by linarith⟩))
  have h3 : ∀ i ≤ k, a i ≠ a k + (c - a k) := by
    intro i hi h
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [h0] at h
      have : c = 0 := by linarith
      omega
    · exact hcB (mem_union_left _ (mem_image.2 ⟨i, mem_Icc.2 ⟨hipos, hi⟩, by linarith⟩))
  have hmin := step_min hr k (c - a k) (by linarith) h2 h3
  have := (hr k).2
  linarith

lemma le_twice (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) (k : ℕ) : a k ≤ 2 * (k : ℤ) := by
  cases k with
  | zero => simp [h0]
  | succ k =>
    have := succ_le h0 hd0 hr k
    push_cast
    linarith

/-- Distinct positive integers have a large sum. -/
lemma two_sum_ge (T : Finset ℤ) (hpos : ∀ x ∈ T, 1 ≤ x) :
    (T.card : ℤ) * (T.card + 1) ≤ 2 * ∑ x ∈ T, x := by
  induction' hn : T.card with n ih generalizing T
  · simp [Finset.card_eq_zero.mp hn]
  · have hne : T.Nonempty := by
      rw [← Finset.card_pos]; omega
    have hMmem : T.max' hne ∈ T := T.max'_mem hne
    have hsub : T ⊆ Icc 1 (T.max' hne) :=
      fun x hx => mem_Icc.2 ⟨hpos x hx, T.le_max' x hx⟩
    have hcard : ((n : ℤ) + 1) ≤ T.max' hne := by
      have h1 := card_le_card hsub
      rw [Int.card_Icc, hn] at h1
      have hM1 := hpos _ hMmem
      omega
    have herase : (T.erase (T.max' hne)).card = n := by
      rw [card_erase_of_mem hMmem, hn]; rfl
    have ih' := ih (T.erase (T.max' hne)) (fun x hx => hpos x (mem_of_mem_erase hx)) herase
    have hsum : ∑ x ∈ T, x = ∑ x ∈ T.erase (T.max' hne), x + T.max' hne :=
      (sum_erase_add T (fun x => x) hMmem).symm
    rw [hsum]
    push_cast
    nlinarith

lemma two_sum_ge_of_injOn {ι : Type*} (S : Finset ι) (f : ι → ℤ) (hinj : Set.InjOn f S)
    (hpos : ∀ x ∈ S, 1 ≤ f x) : (S.card : ℤ) * (S.card + 1) ≤ 2 * ∑ x ∈ S, f x := by
  classical
  have h := two_sum_ge (S.image f) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact hpos x hx)
  rw [card_image_of_injOn hinj, sum_image (fun x hx y hy hxy => hinj hx hy hxy)] at h
  exact h

lemma sum_d (h0 : a 0 = 0) (hr : Rule a d) (n : ℕ) : ∑ k ∈ range n, d (k + 1) = a n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [sum_range_succ, ih, (hr n).2]

/-- Among the first `n` steps at least `n / 8` are up-steps. -/
lemma up_steps_linear (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) (n : ℕ) :
    n ≤ 8 * ((range n).filter (fun k => 0 < d (k + 1))).card := by
  classical
  have hcard := card_filter_add_card_filter_not (s := range n) (fun k => 0 < d (k + 1))
  rw [card_range] at hcard
  have hsplit := sum_filter_add_sum_filter_not (range n) (fun k => 0 < d (k + 1))
    (fun k => d (k + 1))
  rw [sum_d h0 hr n] at hsplit
  have hup : ∑ k ∈ (range n).filter (fun k => 0 < d (k + 1)), d (k + 1) ≤
      ((range n).filter (fun k => 0 < d (k + 1))).card * (2 * (n : ℤ)) := by
    rw [← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro k hk
    have hk' := mem_range.1 (mem_filter.1 hk).1
    have h1 := le_twice h0 hd0 hr (k + 1)
    have h2 := nonneg h0 hr k
    have h3 := (hr k).2
    have h4 : ((k + 1 : ℕ) : ℤ) ≤ n := by exact_mod_cast hk'
    linarith
  have hdown := two_sum_ge_of_injOn ((range n).filter (fun k => ¬ 0 < d (k + 1)))
    (fun k => -d (k + 1))
    (by
      intro i _ j _ hij
      have : d (i + 1) = d (j + 1) := by simpa using hij
      exact Nat.succ_injective (d_inj hr this))
    (by
      intro k hk
      have h1 := (mem_filter.1 hk).2
      have h2 := d_ne_zero hd0 hr k
      omega)
  rw [sum_neg_distrib] at hdown
  have hn := nonneg h0 hr n
  by_contra hcon
  rw [not_le] at hcon
  set r := ((range n).filter (fun k => 0 < d (k + 1))).card with hrdef
  set r' := ((range n).filter (fun k => ¬ 0 < d (k + 1))).card with hr'def
  have e1 : (r' : ℤ) = n - r := by
    have : (r : ℤ) + r' = n := by exact_mod_cast hcard
    linarith
  have e2 : (8 : ℤ) * r + 1 ≤ n := by exact_mod_cast hcon
  have e3 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
  nlinarith


/-- Positive differences occur at arbitrarily large indices. -/
lemma exists_pos_after (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) (L : ℕ) :
    ∃ i, L < i ∧ 0 < d i := by
  by_contra hcon
  have hneg : ∀ i, L < i → d i ≤ -1 := by
    intro i hi
    have h1 : ¬ 0 < d i := fun h => hcon ⟨i, hi, h⟩
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have h2 := d_ne_zero hd0 hr j
    omega
  have hdec : ∀ j : ℕ, a (L + j) ≤ a L - j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : a (L + j + 1) = a (L + j) + d (L + j + 1) := (hr (L + j)).2
      have h2 := hneg (L + j + 1) (by omega)
      have e : L + (j + 1) = L + j + 1 := rfl
      rw [e, h1]
      push_cast
      linarith
  have h1 := hdec ((a L).toNat + 1)
  have h2 := nonneg h0 hr (L + ((a L).toNat + 1))
  have h3 : ((a L).toNat : ℤ) = a L := Int.toNat_of_nonneg (nonneg h0 hr L)
  push_cast at h1
  linarith

/-- Every positive integer is a value (step H3 of the reduction mo-209029.R1; the argument is
Fedor Petrov's comment on the MathOverflow question, and this formalization follows the proof of
that step by christos-h in `proofs/mo-209029.R1.H3.lean`). -/
theorem values (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) :
    ∀ n : ℕ, 0 < n → ∃ k, a k = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  by_contra hcon
  have hnot : ∀ k, a k ≠ (n : ℤ) := fun k hk => hcon ⟨k, hk⟩
  have hbound : ∀ b, b ≤ n → ∃ K, ∀ m : ℕ, m < b → 0 < m → ∃ i, i < K ∧ a i = (m : ℤ) := by
    intro b
    induction b with
    | zero => intro _; exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ b ihb =>
      intro hb
      obtain ⟨K, hK⟩ := ihb (by omega)
      by_cases hb0 : 0 < b
      · obtain ⟨i, hi⟩ := ih b (by omega) hb0
        refine ⟨max K (i + 1), fun m hm hm0 => ?_⟩
        by_cases hmb : m = b
        · exact ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right K (i + 1)), by rw [hi, hmb]⟩
        · obtain ⟨i', hi', hai'⟩ := hK m (by omega) hm0
          exact ⟨i', lt_of_lt_of_le hi' (le_max_left K (i + 1)), hai'⟩
      · exact ⟨K, fun m hm hm0 => by omega⟩
  obtain ⟨K, hK⟩ := hbound n le_rfl
  have hlarge : ∀ k, K + 1 ≤ k → (n : ℤ) < a k := by
    intro k hk
    by_contra hle
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hpos := pos_succ hr j
    have hne := hnot (j + 1)
    have hlt : a (j + 1) < (n : ℤ) := by omega
    have hm : ((a (j + 1)).toNat : ℤ) = a (j + 1) := Int.toNat_of_nonneg hpos.le
    obtain ⟨i, hi, hai⟩ := hK (a (j + 1)).toNat (by omega) (by omega)
    rw [hm] at hai
    exact a_ne hr (show i < j + 1 by omega) hai
  have hblock : ∀ k, K + 1 ≤ k → ∃ i, i ≤ k ∧ d i = (n : ℤ) - a k := by
    intro k hk
    by_contra hno
    have hfresh : ∀ i ≤ k, d i ≠ (n : ℤ) - a k := fun i hi h => hno ⟨i, hi, h⟩
    have hn' : (0 : ℤ) < n := by exact_mod_cast hn
    have hmin := step_min hr k ((n : ℤ) - a k) (by linarith) hfresh
      (fun i _ h => hnot i (by rw [h]; ring))
    have h1 : a (k + 1) = a k + d (k + 1) := (hr k).2
    have h2 := hlarge (k + 1) (by omega)
    linarith
  choose! g hg using hblock
  have hnegcard : ∀ N, K + 1 ≤ N →
      N + 1 - (K + 1) ≤ ((Finset.range (N + 1)).filter (fun i => d i < 0)).card := by
    intro N hN
    have hmaps : ∀ k ∈ Finset.Icc (K + 1) N,
        g k ∈ (Finset.range (N + 1)).filter (fun i => d i < 0) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      obtain ⟨h1, h2⟩ := hg k hk.1
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [h2]
      have := hlarge k hk.1
      linarith
    have hinj : Set.InjOn g (Finset.Icc (K + 1) N : Set ℕ) := by
      intro k hk k' hk' hgg
      rw [Finset.mem_coe, Finset.mem_Icc] at hk hk'
      have e1 := (hg k hk.1).2
      have e2 := (hg k' hk'.1).2
      rw [hgg] at e1
      have e3 : a k = a k' := by linarith
      exact a_inj hr e3
    have hcard := Finset.card_le_card_of_injOn g
      (fun k hk => hmaps k (Finset.mem_coe.1 hk)) hinj
    rw [Nat.card_Icc] at hcard
    exact hcard
  have hsum : ∀ N, ((Finset.range (N + 1)).filter (fun i => d i < 0)).card +
      ((Finset.range (N + 1)).filter (fun i => 0 < d i)).card ≤ N := by
    intro N
    have hdisj : Disjoint ((Finset.range (N + 1)).filter (fun i => d i < 0))
        ((Finset.range (N + 1)).filter (fun i => 0 < d i)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2
      linarith
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub : (Finset.range (N + 1)).filter (fun i => d i < 0) ∪
        (Finset.range (N + 1)).filter (fun i => 0 < d i) ⊆ Finset.Icc 1 N := by
      intro i hi
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      have hi0 : i ≠ 0 := by
        rintro rfl
        rw [hd0] at hi
        rcases hi with ⟨_, h⟩ | ⟨_, h⟩ <;> exact lt_irrefl _ h
      rcases hi with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  have hposcard : ∀ m, ∃ N, m ≤ ((Finset.range (N + 1)).filter (fun i => 0 < d i)).card := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ihm =>
      obtain ⟨N, hN⟩ := ihm
      obtain ⟨i, hi, hdi⟩ := exists_pos_after h0 hd0 hr N
      refine ⟨i, ?_⟩
      have hsub : insert i ((Finset.range (N + 1)).filter (fun i => 0 < d i)) ⊆
          (Finset.range (i + 1)).filter (fun i => 0 < d i) := by
        intro j hj
        rw [Finset.mem_insert] at hj
        rw [Finset.mem_filter, Finset.mem_range]
        rcases hj with rfl | hj
        · exact ⟨by omega, hdi⟩
        · rw [Finset.mem_filter, Finset.mem_range] at hj
          exact ⟨by omega, hj.2⟩
      have hnotin : i ∉ (Finset.range (N + 1)).filter (fun i => 0 < d i) := by
        intro h
        rw [Finset.mem_filter, Finset.mem_range] at h
        omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnotin] at hcard
      omega
  obtain ⟨N₀, hN₀⟩ := hposcard (K + 1)
  have hmono : ((Finset.range (N₀ + 1)).filter (fun i => 0 < d i)).card ≤
      ((Finset.range (max N₀ (K + 1) + 1)).filter (fun i => 0 < d i)).card := by
    apply Finset.card_le_card
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have := le_max_left N₀ (K + 1)
    exact ⟨by omega, hj.2⟩
  have h1 := hnegcard (max N₀ (K + 1)) (le_max_right _ _)
  have h2 := hsum (max N₀ (K + 1))
  have h3 := le_max_right N₀ (K + 1)
  omega

/-- If `z > 0` is never a difference, then from some time on every up-step leaves from a value
`a k` whose translate `a k + z` was visited strictly earlier. -/
theorem up_step_shadowed (h0 : a 0 = 0) (hr : Rule a d) {z : ℤ} (hz : 0 < z)
    (hn : ∀ i, d i ≠ z) : ∃ K, ∀ k ≥ K, 0 < d (k + 1) → ∃ i < k, a i = a k + z := by
  have hfin : (d ⁻¹' (Set.Icc 0 z)).Finite :=
    (Set.finite_Icc (0 : ℤ) z).preimage (d_inj hr).injOn
  obtain ⟨K, hK⟩ := hfin.bddAbove
  refine ⟨K, fun k hk hpos => ?_⟩
  by_contra hcon
  have hfree : ∀ i ≤ k, a i ≠ a k + z := by
    intro i hi he
    rcases Nat.lt_or_ge i k with h | h
    · exact hcon ⟨i, h, he⟩
    · have : i = k := le_antisymm hi h
      subst this
      omega
  have hlt : d (k + 1) < z := by
    have hle := step_min hr k z (by have := nonneg h0 hr k; omega) (fun i _ => hn i) hfree
    have hne := hn (k + 1)
    omega
  have hmem : k + 1 ∈ d ⁻¹' (Set.Icc 0 z) := ⟨hpos.le, hlt.le⟩
  have := hK hmem
  omega


section Counting

open Classical

/-- Number of `n` in `0, ..., N` that satisfy `p`. -/
noncomputable def cnt (p : ℕ → Prop) (N : ℕ) : ℕ := ((range (N + 1)).filter p).card

lemma cnt_succ (p : ℕ → Prop) (N : ℕ) :
    cnt p (N + 1) = cnt p N + if p (N + 1) then 1 else 0 := by
  unfold cnt
  rw [show range (N + 1 + 1) = insert (N + 1) (range (N + 1)) from Finset.range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · simp

lemma cnt_zero (p : ℕ → Prop) (hp : ¬ p 0) : cnt p 0 = 0 := by
  unfold cnt
  simp [hp]

lemma cnt_mono (p : ℕ → Prop) {M N : ℕ} (h : M ≤ N) : cnt p M ≤ cnt p N := by
  unfold cnt
  apply card_le_card
  apply filter_subset_filter
  exact range_mono (by omega)

/-- Summation by parts for the elements of `0, ..., N` that satisfy `p`. -/
lemma abel (p : ℕ → Prop) (N : ℕ) :
    ∑ n ∈ (range (N + 1)).filter p, (n : ℤ) + ∑ X ∈ range N, (cnt p X : ℤ) = N * cnt p N := by
  induction N with
  | zero =>
    have h : ∀ n ∈ (range (0 + 1)).filter p, (n : ℤ) = 0 := by
      intro n hn
      have h1 := mem_range.1 (mem_filter.1 hn).1
      have h2 : n = 0 := by omega
      simp [h2]
    rw [sum_eq_zero h]
    simp
  | succ N ih =>
    rw [show range (N + 1 + 1) = insert (N + 1) (range (N + 1)) from Finset.range_add_one, filter_insert,
      sum_range_succ, cnt_succ]
    split_ifs with h
    · rw [sum_insert (by simp)]
      push_cast
      linear_combination ih
    · push_cast
      linear_combination ih

lemma two_sum_range (n : ℕ) : 2 * ∑ X ∈ range n, (X : ℤ) = (n : ℤ) * (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

/-- `n` is a positive value from which the sequence steps down. -/
def dn (d : ℕ → ℤ) (τ : ℕ → ℕ) (n : ℕ) : Prop := 0 < n ∧ d (τ n + 1) < 0

/-- `n` is a positive value from which the sequence steps up. -/
def up (d : ℕ → ℤ) (τ : ℕ → ℕ) (n : ℕ) : Prop := 0 < n ∧ 0 < d (τ n + 1)

lemma cnt_up_add_cnt_dn (hd0 : d 0 = 0) (hr : Rule a d) (τ : ℕ → ℕ) (N : ℕ) :
    cnt (up d τ) N + cnt (dn d τ) N = N := by
  induction N with
  | zero => rw [cnt_zero _ (by simp [up]), cnt_zero _ (by simp [dn])]
  | succ N ih =>
    rw [cnt_succ, cnt_succ]
    have h := d_ne_zero hd0 hr (τ (N + 1))
    by_cases h1 : 0 < d (τ (N + 1) + 1)
    · have hu : up d τ (N + 1) := ⟨by omega, h1⟩
      have hdn : ¬ dn d τ (N + 1) := fun h => by have := h.2; omega
      rw [if_pos hu, if_neg hdn]; omega
    · have hu : ¬ up d τ (N + 1) := fun h => h1 h.2
      have hdn : dn d τ (N + 1) := ⟨by omega, by omega⟩
      rw [if_neg hu, if_pos hdn]; omega

/-- Among the values `1, ..., N`, those left by an up-step exceed one half by an unbounded
amount. (For permutations with distinct absolute differences this is Lemma 1 of A. Floros,
A note on the Slater-Vélez permutation, arXiv:2610.15860. Here only signed differences are
distinct, and the argument is closed with the targets of the first up-steps.) -/
theorem ups_exceed_half (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) (τ : ℕ → ℕ)
    (hτ : ∀ n : ℕ, 0 < n → a (τ n) = (n : ℤ)) (C : ℕ) :
    ∃ N, N + 2 * C < 2 * cnt (up d τ) N := by
  by_contra hcon
  have hall : ∀ X, X ≤ 2 * cnt (dn d τ) X + 2 * C := by
    intro X
    have h1 : ¬ (X + 2 * C < 2 * cnt (up d τ) X) := fun h => hcon ⟨X, h⟩
    have h2 := cnt_up_add_cnt_dn hd0 hr τ X
    omega
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 8192 * (C + 1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset ℕ, Q = (range (N + 1)).filter (dn d τ) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = cnt (dn d τ) N := ⟨_, rfl⟩
  have hqQ : Q.card = q := by rw [hQ, hq]; rfl
  have hmemQ : ∀ n ∈ Q, 0 < n ∧ d (τ n + 1) < 0 := by
    intro n hn
    rw [hQ] at hn
    exact (mem_filter.1 hn).2
  -- upper bound for the sum of the down values
  have habel := abel (dn d τ) N
  rw [← hQ, ← hq] at habel
  have hsumD : (N : ℤ) * (N - 1) ≤ 4 * ∑ X ∈ range N, (cnt (dn d τ) X : ℤ) + 4 * C * N := by
    have h1 : ∑ X ∈ range N, (X : ℤ) ≤ ∑ X ∈ range N, (2 * (cnt (dn d τ) X : ℤ) + 2 * C) := by
      apply sum_le_sum
      intro X _
      have := hall X
      exact_mod_cast this
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h1
    have h2 := two_sum_range N
    linarith
  -- value = target + magnitude for a down value
  have hident : ∑ n ∈ Q, (n : ℤ) = ∑ n ∈ Q, a (τ n + 1) + ∑ n ∈ Q, (-d (τ n + 1)) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro n hn
    have h1 := hτ n (hmemQ n hn).1
    have h2 := (hr (τ n)).2
    linarith
  have hτinj : ∀ n ∈ Q, ∀ n' ∈ Q, τ n = τ n' → n = n' := by
    intro n hn n' hn' h
    have h1 := hτ n (hmemQ n hn).1
    have h2 := hτ n' (hmemQ n' hn').1
    rw [h] at h1
    have : (n : ℤ) = n' := by rw [← h1, ← h2]
    exact_mod_cast this
  have hmag := two_sum_ge_of_injOn Q (fun n => -d (τ n + 1))
    (by
      intro n hn n' hn' h
      have h' : d (τ n + 1) = d (τ n' + 1) := by simpa using h
      exact hτinj n (mem_coe.1 hn) n' (mem_coe.1 hn') (Nat.succ_injective (d_inj hr h')))
    (by
      intro n hn
      have := (hmemQ n hn).2
      show 1 ≤ -d (τ n + 1)
      omega)
  rw [hqQ] at hmag
  -- the targets of the first `q / 2` up-steps are not targets of down-steps
  obtain ⟨R, hR⟩ : ∃ R : Finset ℕ, R = (range (q / 2)).filter (fun k => 0 < d (k + 1)) :=
    ⟨_, rfl⟩
  have hRcard : q / 2 ≤ 8 * R.card := by
    rw [hR]
    convert up_steps_linear h0 hd0 hr (q / 2) using 3
  obtain ⟨Tg, hTg⟩ : ∃ Tg : Finset ℤ, Tg = Q.image (fun n => a (τ n + 1)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Finset ℤ, U = R.image (fun k => a (k + 1)) := ⟨_, rfl⟩
  have hTgcard : Tg.card = q := by
    rw [hTg, card_image_of_injOn, hqQ]
    intro n hn n' hn' h
    exact hτinj n (mem_coe.1 hn) n' (mem_coe.1 hn') (Nat.succ_injective (a_inj hr h))
  have hUcard : U.card = R.card := by
    rw [hU, card_image_of_injOn]
    intro k _ k' _ h
    exact Nat.succ_injective (a_inj hr h)
  have hdisj : Disjoint Tg U := by
    rw [disjoint_left]
    intro x hx hx'
    rw [hTg] at hx
    rw [hU] at hx'
    obtain ⟨n, hn, rfl⟩ := mem_image.1 hx
    obtain ⟨k, hk, hk'⟩ := mem_image.1 hx'
    have e : k + 1 = τ n + 1 := a_inj hr hk'
    rw [hR] at hk
    have h1 := (mem_filter.1 hk).2
    have h2 := (hmemQ n hn).2
    rw [e] at h1
    linarith
  have hpos : ∀ x ∈ Tg ∪ U, 1 ≤ x := by
    intro x hx
    rcases mem_union.1 hx with h | h
    · rw [hTg] at h
      obtain ⟨n, _, rfl⟩ := mem_image.1 h
      have := pos_succ hr (τ n)
      omega
    · rw [hU] at h
      obtain ⟨k, _, rfl⟩ := mem_image.1 h
      have := pos_succ hr k
      omega
  have hunion := two_sum_ge (Tg ∪ U) hpos
  rw [card_union_of_disjoint hdisj, sum_union hdisj, hTgcard, hUcard] at hunion
  have hUsum : ∑ x ∈ U, x ≤ R.card * (q : ℤ) := by
    rw [← hUcard, ← nsmul_eq_mul]
    apply sum_le_card_nsmul
    intro x hx
    rw [hU] at hx
    obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    rw [hR] at hk
    have hk' := mem_range.1 (mem_filter.1 hk).1
    have h1 := le_twice h0 hd0 hr (k + 1)
    have h2 : 2 * ((k + 1 : ℕ) : ℤ) ≤ q := by
      have : 2 * (k + 1) ≤ q := by omega
      exact_mod_cast this
    linarith
  have hTgsum : ∑ x ∈ Tg, x = ∑ n ∈ Q, a (τ n + 1) := by
    rw [hTg, sum_image]
    intro n hn n' hn' h
    exact hτinj n hn n' hn' (Nat.succ_injective (a_inj hr h))
  rw [hTgsum] at hunion
  -- arithmetic
  obtain ⟨r, hr'⟩ : ∃ r : ℕ, r = R.card := ⟨_, rfl⟩
  rw [← hr'] at hunion hUsum hRcard
  have hNq := hall N
  rw [← hq] at hNq
  have key2 : (8190 : ℤ) * (C + 1) ≤ 32 * r := by
    have : 8190 * (C + 1) ≤ 32 * r := by omega
    exact_mod_cast this
  push_cast at hunion
  have hNz : (N : ℤ) = 8192 * (C + 1) := by exact_mod_cast hN
  have key1 : 2 * (r : ℤ) ^ 2 ≤ N + 4 * C * N := by
    nlinarith [sq_nonneg (2 * (q : ℤ) - N), Int.natCast_nonneg q, Int.natCast_nonneg r]
  have hC : (0 : ℤ) ≤ C := Int.natCast_nonneg C
  have key3 := mul_le_mul key2 key2 (by positivity) (by positivity)
  nlinarith [sq_nonneg (C : ℤ)]

/-- **Every positive integer occurs as a difference with at least one sign.** -/
theorem abs_diff_occurs (h0 : a 0 = 0) (hd0 : d 0 = 0) (hr : Rule a d) (z : ℤ) (hz : 0 < z) :
    (∃ k, d k = z) ∨ ∃ k, d k = -z := by
  by_contra hcon
  have hz1 : ∀ k, d k ≠ z := fun k hk => hcon (Or.inl ⟨k, hk⟩)
  have hz2 : ∀ k, d k ≠ -z := fun k hk => hcon (Or.inr ⟨k, hk⟩)
  choose! τ hτ using values h0 hd0 hr
  obtain ⟨K, hK⟩ := up_step_shadowed h0 hr hz hz1
  obtain ⟨Z, rfl⟩ := Int.eq_ofNat_of_zero_le hz.le
  have hZ : 0 < Z := by exact_mod_cast hz
  have hτinj : ∀ n n' : ℕ, 0 < n → 0 < n' → τ n = τ n' → n = n' := by
    intro n n' hn hn' h
    have h1 := hτ n hn
    have h2 := hτ n' hn'
    rw [h] at h1
    have : (n : ℤ) = n' := by rw [← h1, ← h2]
    exact_mod_cast this
  -- a late up value has a down value `Z` above it
  have hshift : ∀ n, up d τ n → K ≤ τ n → dn d τ (n + Z) := by
    intro n hn hK'
    obtain ⟨i, hi, hai⟩ := hK (τ n) hK' hn.2
    have h1 := hτ n hn.1
    have h2 := hτ (n + Z) (by omega)
    have e : τ (n + Z) = i := by
      apply a_inj hr
      rw [h2, hai, h1]
      push_cast
      ring
    refine ⟨by omega, ?_⟩
    rw [e]
    have hnpos : (0 : ℤ) < n := by exact_mod_cast hn.1
    have hmin := step_min hr i (-(Z : ℤ)) (by rw [hai, h1]; linarith) (fun j _ => hz2 j)
      (by
        intro j hj h
        have h3 : a j = a (τ n) := by rw [h, hai]; ring
        exact a_ne hr (lt_of_le_of_lt hj hi) h3)
    linarith
  have hcount : ∀ N, cnt (up d τ) N ≤ cnt (dn d τ) (N + Z) + K := by
    intro N
    unfold cnt
    have hsplit := card_filter_add_card_filter_not (s := (range (N + 1)).filter (up d τ))
      (fun n => K ≤ τ n)
    have hlate : (((range (N + 1)).filter (up d τ)).filter (fun n => K ≤ τ n)).card ≤
        ((range (N + Z + 1)).filter (dn d τ)).card := by
      apply card_le_card_of_injOn (fun n => n + Z)
      · intro n hn
        rw [mem_coe, mem_filter, mem_filter, mem_range] at hn
        rw [mem_coe, mem_filter, mem_range]
        refine ⟨?_, hshift n hn.1.2 hn.2⟩
        show n + Z < N + Z + 1
        omega
      · intro n _ n' _ h
        exact Nat.add_right_cancel h
    have hearly : (((range (N + 1)).filter (up d τ)).filter (fun n => ¬ K ≤ τ n)).card ≤ K := by
      have h := card_le_card_of_injOn (s := ((range (N + 1)).filter (up d τ)).filter
        (fun n => ¬ K ≤ τ n)) (t := range K) τ
        (by
          intro n hn
          rw [mem_coe, mem_filter, mem_filter] at hn
          rw [mem_coe, mem_range]
          omega)
        (by
          intro n hn n' hn' h
          rw [mem_coe, mem_filter, mem_filter] at hn hn'
          exact hτinj n n' hn.1.2.1 hn'.1.2.1 h)
      rwa [card_range] at h
    omega
  obtain ⟨N, hN⟩ := ups_exceed_half h0 hd0 hr τ hτ (Z + K)
  have h1 := hcount N
  have h2 := cnt_up_add_cnt_dn hd0 hr τ (N + Z)
  have h3 := cnt_mono (up d τ) (show N ≤ N + Z by omega)
  omega

end Counting

end MO209029Abs

theorem OMA.solution : OMA.R_mo_209029_R1_H2_R1.H1 := by
  intro a d h0 hd0 hr z hz
  exact MO209029Abs.abs_diff_occurs h0 hd0 hr z hz
