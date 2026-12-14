import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2_H2_R1

/-!
If all the denominators exceed `2 * A * 2 ^ K`, their successor ratios have
product at most `1 + 1 / (2 * A)`. The equation then gives `x ≤ 2 * A + 1`.
Otherwise, remove a denominator below the threshold and absorb its factor into
`A` and `B`. The supremum of the finitely many resulting bounds completes the
induction on `K`.
-/

namespace SuccessorRatioBound

open Finset

private def ratio (q : ℕ) : ℚ := 1 + 1 / (q : ℚ)

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/42023
private theorem pow_upper {u : ℚ} (hu : 0 ≤ u) (hle : u ≤ 1) (k : ℕ) :
    (1 + u) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * u := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hc : 0 ≤ (2 : ℚ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hc (mul_nonneg hu (sub_nonneg.mpr hle))]

private theorem ratio_equation {A B x : ℕ} {S : Finset ℕ}
    (hq : ∀ q ∈ S, 0 < q)
    (eq : (x + 1) * A * (∏ q ∈ S, (1 + q)) = x * B * (∏ q ∈ S, q)) :
    ((x : ℚ) + 1) * (A : ℚ) * (∏ q ∈ S, ratio q) = (x : ℚ) * (B : ℚ) := by
  have product : (∏ q ∈ S, ratio q) =
      ((∏ q ∈ S, (1 + q) : ℕ) : ℚ) / ((∏ q ∈ S, q : ℕ) : ℚ) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q hq'
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hq q hq').ne'
    unfold ratio
    field_simp [hq0]
    ring
  have denominator : 0 < ((∏ q ∈ S, q : ℕ) : ℚ) := by
    exact_mod_cast (Finset.prod_pos hq : 0 < ∏ q ∈ S, q)
  rw [product, ← mul_div_assoc]
  exact (div_eq_iff denominator.ne').2 (by exact_mod_cast eq)

set_option maxHeartbeats 1200000 in
private theorem all_large {A K : ℕ} {S : Finset ℕ} (hA : 0 < A) (hcard : S.card ≤ K)
    (hlarge : ∀ q ∈ S, 2 * A * 2 ^ K < q) :
    (∏ q ∈ S, ratio q) ≤ 1 + 1 / (2 * (A : ℚ)) := by
  let d : ℚ := (2 * (A : ℚ)) * (2 : ℚ) ^ K
  let u : ℚ := 1 / d
  have hAq : (0 : ℚ) < A := by exact_mod_cast hA
  have hd : 0 < d := by dsimp [d]; positivity
  have hd1 : 1 ≤ d := by
    dsimp [d]
    have ha : (1 : ℚ) ≤ A := by exact_mod_cast hA
    have hp : (1 : ℚ) ≤ (2 : ℚ) ^ K := one_le_pow₀ (by norm_num)
    calc
      1 ≤ 2 * (A : ℚ) := by linarith
      _ ≤ (2 * (A : ℚ)) * (2 : ℚ) ^ K := le_mul_of_one_le_right (by positivity) hp
  have hu : 0 ≤ u := by exact div_nonneg zero_le_one hd.le
  have hu1 : u ≤ 1 := (div_le_one hd).2 hd1
  have each (q : ℕ) (hs : q ∈ S) : ratio q ≤ 1 + u := by
    have hl : d ≤ (q : ℚ) := by
      dsimp [d]
      exact_mod_cast (hlarge q hs).le
    exact add_le_add (le_refl (1 : ℚ)) (one_div_le_one_div_of_le hd hl)
  calc
    (∏ q ∈ S, ratio q) ≤ ∏ _q ∈ S, (1 + u) :=
      Finset.prod_le_prod (fun q _ => by unfold ratio; positivity) each
    _ = (1 + u) ^ S.card := by simp
    _ ≤ (1 + u) ^ K := pow_le_pow_right₀ (by linarith) hcard
    _ ≤ 1 + ((2 : ℚ) ^ K - 1) * u := pow_upper hu hu1 K
    _ ≤ 1 + (2 : ℚ) ^ K * u :=
      add_le_add (le_refl (1 : ℚ)) (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hu)
    _ = 1 + 1 / (2 * (A : ℚ)) := by
      have hp : (2 : ℚ) ^ K ≠ 0 := by positivity
      dsimp [u, d]
      field_simp

private theorem from_small_product {A B x : ℕ} {S : Finset ℕ} (ha : 0 < A)
    (hb : ∀ q ∈ S, 0 < q)
    (eq : (x + 1) * A * (∏ q ∈ S, (1 + q)) = x * B * (∏ q ∈ S, q))
    (upper : (∏ q ∈ S, ratio q) ≤ 1 + 1 / (2 * (A : ℚ))) : x ≤ 2 * A + 1 := by
  have hA : (0 : ℚ) < A := by exact_mod_cast ha
  have hEq := ratio_equation hb eq
  have atLeastOne : (1 : ℚ) ≤ ∏ q ∈ S, ratio q :=
    Finset.one_le_prod fun q _ => by
      unfold ratio
      have invNonneg : 0 ≤ 1 / (q : ℚ) := by positivity
      linarith
  have lowerB : (x : ℚ) * (A : ℚ) + (A : ℚ) ≤ (x : ℚ) * (B : ℚ) := by
    have key := mul_le_mul_of_nonneg_left atLeastOne
      (by positivity : 0 ≤ ((x : ℚ) + 1) * (A : ℚ))
    rw [mul_one, hEq] at key
    linarith
  have AB : A < B := by
    by_contra! leBA
    have leBA' : (B : ℚ) ≤ A := by exact_mod_cast leBA
    have le := mul_le_mul_of_nonneg_left leBA' (by positivity : (0 : ℚ) ≤ x)
    linarith
  have hB : (A : ℚ) + 1 ≤ B := by exact_mod_cast (show A + 1 ≤ B from by omega)
  have lower := mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℚ) ≤ x)
  have top : (x : ℚ) * (B : ℚ) ≤ ((x : ℚ) + 1) * ((A : ℚ) + 1 / 2) := by
    calc
      _ = ((x : ℚ) + 1) * (A : ℚ) * (∏ q ∈ S, ratio q) := hEq.symm
      _ ≤ ((x : ℚ) + 1) * (A : ℚ) * (1 + 1 / (2 * (A : ℚ))) :=
        mul_le_mul_of_nonneg_left upper (by positivity)
      _ = _ := by field_simp
  have bound : (x : ℚ) ≤ 2 * (A : ℚ) + 1 := by linarith only [lower, top]
  exact_mod_cast bound

private theorem bound (K : ℕ) :
    ∀ A B : ℕ, 0 < A → 0 < B → ∃ N : ℕ, ∀ (S : Finset ℕ) (x : ℕ),
      S.card ≤ K → (∀ q ∈ S, 0 < q) →
      (x+1)*A*(∏ q ∈ S, (1+q)) = x*B*(∏ q ∈ S, q) → x ≤ N := by
  induction K with
  | zero =>
    intro A B hA _
    refine ⟨2 * A + 1, fun S x hS hq eq => from_small_product hA hq eq ?_⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hS), Finset.prod_empty]
    have : 0 ≤ 1 / (2 * (A : ℚ)) := by positivity
    linarith
  | succ K ih =>
    intro A B hA hB
    let M := 2 * A * 2 ^ (K + 1)
    choose limit hlimit using fun q : ℕ =>
      ih (A * (1 + (q + 1))) (B * (q + 1)) (by positivity) (by positivity)
    refine ⟨max (2 * A + 1) ((Finset.range (M+1)).sup limit), ?_⟩
    intro S x hS hq eq
    by_cases small : ∃ q ∈ S, q ≤ M
    · obtain ⟨q, hqS, hqM⟩ := small
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hq q hqS).ne'
      change j + 1 ∈ S at hqS
      have card : (S.erase (j+1)).card ≤ K := by
        have removed := Finset.card_erase_add_one hqS
        change (S.erase (j+1)).card + 1 = S.card at removed
        omega
      have eq' : (x+1)*(A*(1+(j+1)))*(∏ q ∈ S.erase (j+1), (1+q)) =
          x*(B*(j+1))*(∏ q ∈ S.erase (j+1), q) := by
        calc
          _ = (x+1)*A*(∏ q ∈ S, (1+q)) := by
            rw [← Finset.mul_prod_erase S (fun q => 1+q) hqS]
            ac_rfl
          _ = x*B*(∏ q ∈ S, q) := eq
          _ = _ := by
            rw [← Finset.mul_prod_erase S (fun q : ℕ => q) hqS]
            ac_rfl
      have hx := hlimit j (S.erase (j+1)) x card (fun p hp => hq p (Finset.mem_of_mem_erase hp)) eq'
      exact hx.trans ((Finset.le_sup (f := limit) (Finset.mem_range.mpr (by omega : j < M+1))).trans (le_max_right _ _))
    · have hl (q : ℕ) (hqS : q ∈ S) : M < q :=
        lt_of_not_ge (fun h => small ⟨q, hqS, h⟩)
      exact (from_small_product hA hq eq (all_large hA hS hl)).trans (le_max_left _ _)

end SuccessorRatioBound

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R3_H1_R2_H2_R1.H2 := by
  intro A B K hA hB
  exact SuccessorRatioBound.bound K A B hA hB
