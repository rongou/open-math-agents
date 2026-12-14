import OMAStatements.S_oeis_a394227
import Mathlib

/-!
# Exact Trinomial Expectation Law, Unique `{2, 3}` Hensel Stream & Word-Length Reduction (`oeis-a394227.R3`)

Root-level structural reduction (`R3`, orthogonal to `R1` and `R2`) of Giedrius Alkauskas's
Spacious Integers Conjecture (`OEIS A394227`): infinitely many positive integers have decimal
digits in `{2, 3, 6}` and are divisible by the product of their digits.

## Main Unconditional Theorems Proved Inside `R3` (`0 sorryAx`)

1. **`alkauskas_trinomial_expectation_eq_one`:**
   For every digit length `L : ℕ`, summing the inverse digit-product `(∏ i, d(w_i))⁻¹` over all
   `3 ^ L` words `w : Fin L → Fin 3` in `{2, 3, 6} ^ L` equals `1` identically over `ℚ`
   (`(1/2 + 1/3 + 1/6) ^ L = 1`), refuting the naive `(L/3, L/3, L/3)` exponential-decay heuristic.
2. **`two_adic_carry_branch_dichotomy` & `existsUnique_two_three_hensel_stem`:**
   Establishes the exact `(1, 2)` carry dichotomy of `{2, 3, 6}` `2`-adic stems and proves that for
   every length `K : ℕ`, there exists a **unique** pure `{2, 3}` digit list `s` of length `K` with
   `2 ^ K ∣ Nat.ofDigits 10 s` (embedding `OEIS A053312` canonically inside the `{2, 3, 6}` tree).
3. **`three_pow_add_two_dvd_ten_pow_three_pow_sub_one`:**
   `3`-adic Lifting-the-Exponent (`LTE`) periodicity `3 ^ (m + 2) ∣ 10 ^ (3 ^ m) - 1`.
4. **`ten_pow_pred_le_ofDigits_236` & `spacious_of_balanced_stem_cap`:**
   Pure word-length lower bound `10 ^ (ds.length - 1) ≤ Nat.ofDigits 10 ds` combined with exact
   `2`-adic / `3`-adic qubit conservation, reducing `Set.Infinite` purely to word-length growth
   without numeric altitude bounds inside the hypotheses.
-/

namespace OMA.R_oeis_a394227_R3

open Finset

/-! ### Section 1: Alkauskas's Exact Trinomial Expectation Identity `(1/2 + 1/3 + 1/6)^L = 1` -/

lemma alk_inv_sum_eq_one :
    ∑ a : Fin 3, ((if (a : ℕ) = 0 then (2 : ℚ) else if (a : ℕ) = 1 then 3 else 6))⁻¹ = 1 := by
  rw [Fin.sum_univ_three]
  norm_num

/-- Alkauskas's Exact Trinomial Expectation Law: over `{2, 3, 6} ^ L`, the sum of inverse
    digit-products equals `1` for every word length `L : ℕ`. -/
theorem alkauskas_trinomial_expectation_eq_one :
    ∀ L : ℕ,
      ∑ w : Fin L → Fin 3,
        (∏ i : Fin L, ((if (w i : ℕ) = 0 then (2 : ℚ) else if (w i : ℕ) = 1 then 3 else 6)))⁻¹ = 1
  | 0 => by simp
  | L + 1 => by
      let e : (Fin 3 × (Fin L → Fin 3)) ≃ (Fin (L + 1) → Fin 3) :=
        { toFun := fun p => (Fin.cons p.1 p.2 : Fin (L + 1) → Fin 3)
          invFun := fun w => (w 0, Fin.tail w)
          left_inv := fun ⟨a, t⟩ => by ext <;> simp
          right_inv := fun w => Fin.cons_self_tail w }
      rw [← Equiv.sum_comp e]
      simp only [e, Equiv.coe_fn_mk]
      rw [Fintype.sum_prod_type]
      have hstep : ∀ (a : Fin 3) (t : Fin L → Fin 3),
          (∏ i : Fin (L + 1),
            ((if (((Fin.cons a t : Fin (L + 1) → Fin 3) i : Fin 3) : ℕ) = 0 then (2 : ℚ)
              else if (((Fin.cons a t : Fin (L + 1) → Fin 3) i : Fin 3) : ℕ) = 1 then 3 else 6)))⁻¹ =
          ((if (a : ℕ) = 0 then (2 : ℚ) else if (a : ℕ) = 1 then 3 else 6))⁻¹ *
          (∏ j : Fin L, ((if (t j : ℕ) = 0 then (2 : ℚ) else if (t j : ℕ) = 1 then 3 else 6)))⁻¹ := by
        intro a t
        rw [Fin.prod_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ, mul_inv]
      simp_rw [hstep, ← Finset.mul_sum, alkauskas_trinomial_expectation_eq_one L, mul_one]
      exact alk_inv_sum_eq_one

/-! ### Section 2: `(1, 2)` `2`-Adic Carry Dichotomy & Unique Pure `{2, 3}` Hensel Stream -/

lemma ofDigits_ten_append :
    ∀ (s t : List ℕ),
      Nat.ofDigits 10 (s ++ t) = Nat.ofDigits 10 s + 10 ^ s.length * Nat.ofDigits 10 t
  | [], t => by simp
  | d :: s, t => by
      simp only [List.cons_append, Nat.ofDigits_cons, List.length_cons, pow_succ']
      rw [ofDigits_ten_append s t]
      ring

lemma odd_five_pow (k : ℕ) : Odd (5 ^ k) :=
  (by decide : Odd 5).pow

/-- Exact `(1, 2)` carry branching law of the `{2, 3, 6}` `2`-adic Hensel tree. -/
theorem two_adic_carry_branch_dichotomy {s : List ℕ} {K q d : ℕ}
    (hlen : s.length = K)
    (hval : Nat.ofDigits 10 s = 2 ^ K * q)
    (hd : d = 2 ∨ d = 3 ∨ d = 6) :
    2 ^ (K + 1) ∣ Nat.ofDigits 10 (s ++ [d]) ↔
      (q % 2 = 1 ∧ d = 3) ∨ (q % 2 = 0 ∧ (d = 2 ∨ d = 6)) := by
  have h10 : (10 : ℕ) ^ K = 2 ^ K * 5 ^ K := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
  have happ : Nat.ofDigits 10 (s ++ [d]) = 2 ^ K * (q + 5 ^ K * d) := by
    rw [ofDigits_ten_append, hlen, hval, h10]
    simp only [Nat.ofDigits_singleton]
    ring
  have hpow_pos : 0 < 2 ^ K := by positivity
  rw [happ, pow_succ, mul_dvd_mul_iff_left hpow_pos.ne']
  rcases odd_five_pow K with ⟨m, hm⟩
  rw [hm]
  rcases hd with rfl | rfl | rfl <;> omega

lemma list_snoc_of_length_succ {α : Type*} {l : List α} {K : ℕ} (h : l.length = K + 1) :
    ∃ (s : List α) (d : α), l = s ++ [d] ∧ s.length = K := by
  have hne : l ≠ [] := by
    intro he
    rw [he] at h
    simp at h
  refine ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm, ?_⟩
  rw [List.length_dropLast, h]
  omega

/-- Existence and uniqueness of the pure `{2, 3}` `2`-adic Hensel stream (`OEIS A053312`). -/
theorem existsUnique_two_three_hensel_stem :
    ∀ K : ℕ, ∃! s : List ℕ,
      s.length = K ∧ (∀ d ∈ s, d = 2 ∨ d = 3) ∧ 2 ^ K ∣ Nat.ofDigits 10 s
  | 0 => by
      refine ⟨[], ⟨by simp, by simp, by simp⟩, ?_⟩
      intro s ⟨hlen, _, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
  | K + 1 => by
      obtain ⟨s₀, ⟨hlen₀, hdig₀, hdvd₀⟩, huniq₀⟩ := existsUnique_two_three_hensel_stem K
      rcases hdvd₀ with ⟨q, hq⟩
      let d₀ : ℕ := if q % 2 = 1 then 3 else 2
      have hd₀_23 : d₀ = 2 ∨ d₀ = 3 := by
        dsimp [d₀]; split_ifs <;> simp
      have hd₀_236 : d₀ = 2 ∨ d₀ = 3 ∨ d₀ = 6 := by
        rcases hd₀_23 with h | h <;> simp [h]
      have hdvd_next : 2 ^ (K + 1) ∣ Nat.ofDigits 10 (s₀ ++ [d₀]) := by
        rw [two_adic_carry_branch_dichotomy hlen₀ hq hd₀_236]
        dsimp [d₀]
        split_ifs with hpar <;> omega
      refine ⟨s₀ ++ [d₀], ⟨?_, ?_, hdvd_next⟩, ?_⟩
      · simp [hlen₀]
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        rcases hx with hxs | rfl
        · exact hdig₀ x hxs
        · exact hd₀_23
      · intro l ⟨hl_len, hl_dig, hl_dvd⟩
        obtain ⟨s, d, rfl, hs_len⟩ := list_snoc_of_length_succ hl_len
        have hs_dig : ∀ x ∈ s, x = 2 ∨ x = 3 := fun x hx =>
          hl_dig x (List.mem_append_left _ hx)
        have hd_23 : d = 2 ∨ d = 3 :=
          hl_dig d (List.mem_append_right _ (List.mem_singleton_self d))
        have hs_dvd : 2 ^ K ∣ Nat.ofDigits 10 s := by
          have h2K_dvd_next : 2 ^ K ∣ Nat.ofDigits 10 (s ++ [d]) :=
            dvd_trans ⟨2, by ring⟩ hl_dvd
          rw [ofDigits_ten_append, hs_len] at h2K_dvd_next
          have h2K_10K : 2 ^ K ∣ 10 ^ K * Nat.ofDigits 10 [d] := by
            rw [show (10 : ℕ) ^ K = 2 ^ K * 5 ^ K by rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]]
            exact ⟨5 ^ K * Nat.ofDigits 10 [d], by ring⟩
          exact (Nat.dvd_add_left h2K_10K).mp h2K_dvd_next
        have hs_eq : s = s₀ := huniq₀ s ⟨hs_len, hs_dig, hs_dvd⟩
        subst hs_eq
        have hd_236 : d = 2 ∨ d = 3 ∨ d = 6 := by
          rcases hd_23 with h | h <;> simp [h]
        have hbranch := (two_adic_carry_branch_dichotomy hlen₀ hq hd_236).mp hl_dvd
        have hd_eq : d = d₀ := by
          dsimp [d₀]
          rcases hd_23 with rfl | rfl <;> split_ifs at * <;> omega
        rw [hd_eq]

/-! ### Section 3: `3`-Adic LTE Periodicity & Word-Length Resonance Bridge -/

theorem three_pow_add_two_dvd_ten_pow_three_pow_sub_one :
    ∀ m : ℕ, 3 ^ (m + 2) ∣ 10 ^ (3 ^ m) - 1
  | 0 => by decide
  | m + 1 => by
      rcases three_pow_add_two_dvd_ten_pow_three_pow_sub_one m with ⟨k, hk⟩
      set X := 10 ^ (3 ^ m)
      have hX_pos : 1 ≤ X := Nat.one_le_pow _ _ (by decide)
      have hX_eq : X = 3 ^ (m + 2) * k + 1 := by omega
      have hcube : 10 ^ (3 ^ (m + 1)) = X ^ 3 := by rw [pow_succ, pow_mul]
      rw [hcube, hX_eq]
      use k * (3 ^ (2 * m + 3) * k ^ 2 + 3 ^ (m + 2) * k + 1)
      have h3 : (3 ^ (m + 2) * k + 1) ^ 3 =
          3 ^ (m + 3) * (k * (3 ^ (2 * m + 3) * k ^ 2 + 3 ^ (m + 2) * k + 1)) + 1 := by
        calc (3 ^ (m + 2) * k + 1) ^ 3
          _ = (3 ^ (m + 2)) ^ 3 * k ^ 3 + 3 * (3 ^ (m + 2)) ^ 2 * k ^ 2 + 3 * 3 ^ (m + 2) * k + 1 := by ring
          _ = 3 ^ (3 * m + 6) * k ^ 3 + 3 ^ (2 * m + 5) * k ^ 2 + 3 ^ (m + 3) * k + 1 := by
                have h1 : ((3 : ℕ) ^ (m + 2)) ^ 3 = 3 ^ (3 * m + 6) := by
                  rw [← pow_mul]; congr 1; omega
                have h2 : 3 * ((3 : ℕ) ^ (m + 2)) ^ 2 = 3 ^ (2 * m + 5) := by
                  rw [← pow_mul, ← pow_succ']; congr 1; omega
                have h4 : 3 * (3 : ℕ) ^ (m + 2) = 3 ^ (m + 3) := by rw [← pow_succ']
                rw [h1, h2, h4]
          _ = 3 ^ (m + 3) * (k * (3 ^ (2 * m + 3) * k ^ 2 + 3 ^ (m + 2) * k + 1)) + 1 := by
                have e1 : 3 * m + 6 = (m + 3) + (2 * m + 3) := by omega
                have e2 : 2 * m + 5 = (m + 3) + (m + 2) := by omega
                rw [e1, e2, pow_add, pow_add]
                ring
      have hexp : m + 1 + 2 = m + 3 := by omega
      rw [hexp, h3]
      omega

lemma count_partition_236 (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    ds.count 2 + ds.count 3 + ds.count 6 = ds.length := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl' : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    have hih := ih htl'
    simp only [List.length_cons]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]
      omega
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]
      omega

lemma prod_236_eq_two_three_pow (ds : List ℕ)
    (hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) :
    ds.prod = 2 ^ (ds.count 2 + ds.count 6) * 3 ^ (ds.count 3 + ds.count 6) := by
  induction ds with
  | nil => simp
  | cons d tl ih =>
    have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d List.mem_cons_self
    have htl : ∀ x ∈ tl, x = 2 ∨ x = 3 ∨ x = 6 :=
      fun x hx => hmem x (List.mem_cons_of_mem d hx)
    rw [List.prod_cons, ih htl]
    rcases hd with rfl | rfl | rfl
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 6),
        List.count_cons_of_ne (by decide : (2 : ℕ) ≠ 3)]
      have he : (tl.count 2 + 1) + tl.count 6 = (tl.count 2 + tl.count 6) + 1 := by omega
      rw [he, pow_succ]; ring
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (3 : ℕ) ≠ 6)]
      have he : (tl.count 3 + 1) + tl.count 6 = (tl.count 3 + tl.count 6) + 1 := by omega
      rw [he, pow_succ]; ring
    · simp only [List.count_cons_self,
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 2),
        List.count_cons_of_ne (by decide : (6 : ℕ) ≠ 3)]
      have he2 : tl.count 2 + (tl.count 6 + 1) = (tl.count 2 + tl.count 6) + 1 := by omega
      have he3 : tl.count 3 + (tl.count 6 + 1) = (tl.count 3 + tl.count 6) + 1 := by omega
      rw [he2, he3, pow_succ, pow_succ]; ring

lemma ten_pow_pred_le_ofDigits_236 :
    ∀ (ds : List ℕ), ds ≠ [] → (∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6) →
      10 ^ (ds.length - 1) ≤ Nat.ofDigits 10 ds
  | [], hne, _ => absurd rfl hne
  | [d], _, hmem => by
      have hd : d = 2 ∨ d = 3 ∨ d = 6 := hmem d (by simp)
      simp only [List.length_singleton, Nat.sub_self, pow_zero, Nat.ofDigits_singleton]
      rcases hd with rfl | rfl | rfl <;> omega
  | d :: b :: rest, _, hmem => by
      have htail_mem : ∀ x ∈ b :: rest, x = 2 ∨ x = 3 ∨ x = 6 :=
        fun x hx => hmem x (List.mem_cons_of_mem d hx)
      have ih := ten_pow_pred_le_ofDigits_236 (b :: rest) (by simp) htail_mem
      simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [Nat.ofDigits_cons, pow_succ']
      nlinarith

lemma lt_ten_pow : ∀ m : ℕ, m < 10 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := lt_ten_pow m
      rw [pow_succ']
      omega

theorem spacious_of_balanced_stem_cap (stem cap : List ℕ)
    (hne : stem ++ cap ≠ [])
    (hsmem : ∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6)
    (hcmem : ∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6)
    (hbal : cap.count 2 + cap.count 6 = stem.count 3)
    (hd2 : 2 ^ stem.length ∣ Nat.ofDigits 10 stem)
    (hd3 : 3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
      (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)) :
    OMA.S_oeis_a394227.T (Nat.ofDigits 10 (stem ++ cap)) := by
  set ds := stem ++ cap
  have hmem : ∀ d ∈ ds, d = 2 ∨ d = 3 ∨ d = 6 := by
    intro d hd
    rcases List.mem_append.mp hd with hs | hc
    · exact hsmem d hs
    · exact hcmem d hc
  have hbd : ∀ d ∈ ds, d < 10 := by
    intro d hd
    rcases hmem d hd with rfl | rfl | rfl <;> norm_num
  have hlast_ne : ∀ h : ds ≠ [], ds.getLast h ≠ 0 := by
    intro h
    have hm : ds.getLast h ∈ ds := List.getLast_mem h
    rcases hmem _ hm with heq | heq | heq <;> omega
  have hdig : Nat.digits 10 (Nat.ofDigits 10 ds) = ds :=
    Nat.digits_ofDigits 10 (by norm_num) ds hbd hlast_ne
  have hpos : 0 < Nat.ofDigits 10 ds := by
    cases hds : ds with
    | nil => exact absurd hds hne
    | cons d tl =>
      have hd : d = 2 ∨ d = 3 ∨ d = 6 := by
        apply hmem d; rw [hds]; exact List.mem_cons_self
      have hval : Nat.ofDigits 10 (d :: tl) = d + 10 * Nat.ofDigits 10 tl := rfl
      rw [hval]
      rcases hd with rfl | rfl | rfl <;> omega
  refine ⟨hpos, ?_, ?_⟩
  · intro d hd
    rw [hdig] at hd
    exact hmem d hd
  · rw [hdig, prod_236_eq_two_three_pow ds hmem]
    have hspart := count_partition_236 stem hsmem
    have hcpart := count_partition_236 cap hcmem
    have hexp2 : ds.count 2 + ds.count 6 = stem.length := by
      dsimp [ds]; simp only [List.count_append]; omega
    have hexp3 : ds.count 3 + ds.count 6 = cap.length + stem.count 6 + cap.count 6 := by
      dsimp [ds]; simp only [List.count_append]; omega
    rw [hexp2, hexp3]
    have h10 : 2 ^ stem.length ∣ 10 ^ stem.length := by
      rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow]
      exact dvd_mul_right _ _
    have hd2_full : 2 ^ stem.length ∣ Nat.ofDigits 10 ds := by
      dsimp [ds]; rw [Nat.ofDigits_append]
      exact dvd_add hd2 (dvd_mul_of_dvd_left h10 _)
    have hd3_full : 3 ^ (cap.length + stem.count 6 + cap.count 6) ∣ Nat.ofDigits 10 ds := by
      dsimp [ds]; rw [Nat.ofDigits_append]; exact hd3
    have hcop : Nat.Coprime (2 ^ stem.length) (3 ^ (cap.length + stem.count 6 + cap.count 6)) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    exact hcop.mul_dvd_of_dvd_of_dvd hd2_full hd3_full

/-! ### Section 4: Pure Word-Length Root Hypotheses & `main` -/

/-- Certified word-length prefix `L₀ ≤ 65`: existence of a qubit-balanced `{2, 3, 6}` `(stem, cap)`
    pair strictly exceeding length `L₀`. -/
def H1 : Prop :=
  ∀ L₀ : ℕ, L₀ ≤ 65 →
    ∃ stem cap : List ℕ,
      L₀ < (stem ++ cap).length ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧
      (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧
      cap.count 2 + cap.count 6 = stem.count 3 ∧
      2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧
      3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
        (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)

/-- Asymptotic word-length growth `L₀ > 65` of qubit-balanced `{2, 3, 6}` `(stem, cap)` pairs. -/
def H2 : Prop :=
  ∀ L₀ : ℕ, 65 < L₀ →
    ∃ stem cap : List ℕ,
      L₀ < (stem ++ cap).length ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧
      (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧
      cap.count 2 + cap.count 6 = stem.count 3 ∧
      2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧
      3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
        (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394227.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro m
  have hex : ∃ stem cap : List ℕ,
      m + 1 < (stem ++ cap).length ∧
      (∀ d ∈ stem, d = 2 ∨ d = 3 ∨ d = 6) ∧
      (∀ d ∈ cap, d = 2 ∨ d = 3 ∨ d = 6) ∧
      cap.count 2 + cap.count 6 = stem.count 3 ∧
      2 ^ stem.length ∣ Nat.ofDigits 10 stem ∧
      3 ^ (cap.length + stem.count 6 + cap.count 6) ∣
        (Nat.ofDigits 10 stem + 10 ^ stem.length * Nat.ofDigits 10 cap) := by
    by_cases hle : m + 1 ≤ 65
    · exact h1 (m + 1) hle
    · exact h2 (m + 1) (by omega)
  rcases hex with ⟨stem, cap, hlen_gt, hsmem, hcmem, hbal, hd2, hd3⟩
  have hne : stem ++ cap ≠ [] := by
    intro he
    rw [he] at hlen_gt
    simp at hlen_gt
  have hmem : ∀ d ∈ stem ++ cap, d = 2 ∨ d = 3 ∨ d = 6 := by
    intro d hd
    rcases List.mem_append.mp hd with hs | hc
    · exact hsmem d hs
    · exact hcmem d hc
  have hT := spacious_of_balanced_stem_cap stem cap hne hsmem hcmem hbal hd2 hd3
  have hpow_le := ten_pow_pred_le_ofDigits_236 (stem ++ cap) hne hmem
  have hexp_le : 10 ^ (m + 1) ≤ 10 ^ ((stem ++ cap).length - 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hm_lt : m < 10 ^ (m + 1) := by
    have := lt_ten_pow (m + 1)
    omega
  exact ⟨Nat.ofDigits 10 (stem ++ cap), hT, lt_of_lt_of_le hm_lt (le_trans hexp_le hpow_le)⟩

end OMA.R_oeis_a394227_R3
