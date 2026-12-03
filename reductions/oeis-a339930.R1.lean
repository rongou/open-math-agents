import OMAStatements.S_oeis_a339930

-- Reduction oeis-a339930.R1 of A339930: a(n+1) = a(n-2-a(n)^2) + 1, starting with a(1) = a(2) = a(3) = 0.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a339930_R1

open OMA.S_oeis_a339930
open Filter Asymptotics
open scoped Topology

private lemma cubeRatioImpliesEquivalent (u : ℕ → ℕ)
    (h : Tendsto (fun n : ℕ => (u n : ℝ)^3 / (3 * (n : ℝ))) atTop (𝓝 1)) :
    IsEquivalent atTop (fun n : ℕ => (u n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  have hc : IsEquivalent atTop (fun n : ℕ => (u n : ℝ)^3) (fun n : ℕ => 3 * (n : ℝ)) :=
    isEquivalent_of_tendsto_one h
  have hr := IsEquivalent.rpow (r := (1 : ℝ) / 3) (fun n => by positivity) hc
  have hfun : ((fun n : ℕ => (u n : ℝ)^3) ^ ((1 : ℝ) / 3)) = (fun n : ℕ => (u n : ℝ)) := by
    funext n
    change ((u n : ℝ)^3)^((1 : ℝ)/3) = (u n : ℝ)
    simpa only [one_div, Nat.cast_ofNat] using
      (Real.pow_rpow_inv_natCast (n:=3) (show 0 ≤ (u n : ℝ) by positivity) (by decide))
  rw [hfun] at hr
  exact hr

private lemma cubeBoundsImpliesEquivalent (u : ℕ → ℕ)
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (1-ε)*(3*(n : ℝ)) ≤ (u n : ℝ)^3)
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (u n : ℝ)^3 ≤ (1+ε)*(3*(n : ℝ))) :
    IsEquivalent atTop (fun n : ℕ => (u n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  apply cubeRatioImpliesEquivalent
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [lower (ε/2) (by positivity), upper (ε/2) (by positivity),
    eventually_gt_atTop (0:ℕ)] with n hL hU hn
  have hp : 0 < 3 * (n : ℝ) := by positivity
  have h1 := (le_div_iff₀ hp).mpr hL
  have h2 := (div_le_iff₀ hp).mpr hU
  rw [Real.dist_eq]
  apply abs_lt.mpr
  constructor <;> linarith

private theorem table_length (k : ℕ) : (table k).length = k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [table, extend, List.length_append, List.length_singleton, ih]

private theorem table_getD_stable {k l i : ℕ} (hkl : k ≤ l) (hi : i < k + 3) :
    (table l).getD i 0 = (table k).getD i 0 := by
  induction l with
  | zero =>
      have hk : k = 0 := by omega
      subst k
      rfl
  | succ l ih =>
      by_cases h : k ≤ l
      · rw [table, extend, List.getD_append _ _ _ _ (by rw [table_length]; omega)]
        exact ih h
      · have he : k = l + 1 := by omega
        subst k
        rfl

private theorem a_eq_table_getD {m k : ℕ} (hm : 1 ≤ m) (hk : m ≤ k + 3) :
    a m = (table k).getD (m - 1) 0 := by
  unfold a
  rcases le_total m k with h | h
  · exact (table_getD_stable h (by omega)).symm
  · exact table_getD_stable h (by omega)

private theorem a_eq_table_getLastD (k : ℕ) : a (k + 3) = (table k).getLastD 0 := by
  rw [a_eq_table_getD (k := k) (by omega) (by omega),
    List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, table_length]

private theorem recurrence {n : ℕ} (hn : 3 ≤ n) :
    a (n + 1) = a (max 1 (n - 2 - (a n)^2)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a_eq_table_getD (k := k + 1) (by omega) (by omega)]
  rw [table, extend, List.getD_append_right _ _ _ _ (by rw [table_length]; omega)]
  rw [table_length, show k + 3 + 1 - 1 - (k + 3) = 0 by omega]
  simp only [List.getD_cons_zero]
  rw [← a_eq_table_getLastD]
  rw [a_eq_table_getD (m := max 1 (k + 3 - 2 - (a (k + 3)) ^ 2))
    (k := k) (by omega) (by omega)]
  have hidx : k + 3 - 2 - (a (k + 3)) ^ 2 - 1 =
      max 1 (k + 3 - 2 - (a (k + 3)) ^ 2) - 1 := by omega
  rw [hidx]

private lemma boundedFromPrior (N : ℕ) (f : ℕ → ℝ) (p : ℕ → ℕ)
    (hlt : ∀ n > N, p n < n) (hstep : ∀ n > N, f n ≤ f (p n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, f n ≤ C := by
  let C := ∑ n ∈ Finset.range (N+1), |f n|
  refine ⟨C, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ N
    · exact (le_abs_self (f n)).trans
        (Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.mpr (by omega : n < N+1)))
    · exact (hstep n (by omega)).trans (ih (p n) (hlt n (by omega)))

/-- The exact lag of each large parent step asymptotically dominates
the drop in the cube of its height, after normalizing the lag by three. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    let p : ℕ := max 1 (n - 3 - (a (n - 1))^2)
    (1-ε)*((a n : ℝ)^3-((a n : ℝ)-1)^3) ≤ 3*((n : ℝ)-(p : ℝ))

/-- Conversely, the normalized parent lag is asymptotically no larger
than the potential drop. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    let p : ℕ := max 1 (n - 3 - (a (n - 1))^2)
    3*((n : ℝ)-(p : ℝ)) ≤ (1+ε)*((a n : ℝ)^3-((a n : ℝ)-1)^3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339930.main := by
  intro hLagLower hLagUpper
  let p (n : ℕ) := max 1 (n - 3 - (a (n - 1))^2)
  have hHeight (n : ℕ) (hn : 4 ≤ n) : a n = a (p n) + 1 := by
    have h := recurrence (n := n-1) (by omega)
    rw [show n-1+1 = n by omega, show n-1-2 = n-3 by omega] at h
    exact h
  have both (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
      (1-ε)*(3*(n : ℝ)) ≤ (a n : ℝ)^3 ∧ (a n : ℝ)^3 ≤ (1+ε)*(3*(n : ℝ)) := by
    let e := min (ε/8) (1/4)
    have he : 0 < e := lt_min (by positivity) (by norm_num)
    have heε : e ≤ ε/8 := min_le_left _ _
    have he4 : e ≤ 1/4 := min_le_right _ _
    obtain ⟨L, hL⟩ := hLagLower e he
    obtain ⟨U, hU⟩ := hLagUpper e he
    let N := max 3 (max L U)
    have hparent (n : ℕ) (hn : N < n) : p n < n := by
      have hn3 : 3 < n := (le_max_left _ _).trans_lt hn
      exact max_lt_iff.mpr ⟨by omega, (Nat.sub_le _ _).trans_lt (by omega)⟩
    let f (n : ℕ) := (1-e)*(a n : ℝ)^3 - 3*(n : ℝ)
    let g (n : ℕ) := 3*(n : ℝ) - (1+e)*(a n : ℝ)^3
    have hbound (n : ℕ) (hn : N < n) : f n ≤ f (p n) ∧ g n ≤ g (p n) := by
      have hnL : L ≤ n := ((le_max_left L U).trans (le_max_right 3 (max L U))).trans hn.le
      have hnU : U ≤ n := ((le_max_right L U).trans (le_max_right 3 (max L U))).trans hn.le
      have hn3 : 3 < n := (le_max_left _ _).trans_lt hn
      have ha : (a n : ℝ) = (a (p n) : ℝ) + 1 := by exact_mod_cast hHeight n (by omega)
      have hc : (a n : ℝ) - 1 = (a (p n) : ℝ) := by linarith
      have hlo := hL n hnL
      have hhi := hU n hnU
      change (1-e)*((a n : ℝ)^3-((a n : ℝ)-1)^3) ≤ 3*((n : ℝ)-(p n : ℝ)) at hlo
      change 3*((n : ℝ)-(p n : ℝ)) ≤ (1+e)*((a n : ℝ)^3-((a n : ℝ)-1)^3) at hhi
      rw [hc] at hlo hhi
      dsimp only [f, g]
      constructor <;> linarith only [hlo, hhi]
    obtain ⟨C, hC, hF⟩ := boundedFromPrior N f p hparent (fun n hn => (hbound n hn).1)
    obtain ⟨D, hD, hG⟩ := boundedFromPrior N g p hparent (fun n hn => (hbound n hn).2)
    obtain ⟨K, hK⟩ := exists_nat_ge (max C D / (3*e))
    apply eventually_atTop.mpr
    refine ⟨K, ?_⟩
    intro n hn
    have hKn : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hCd : max C D ≤ (n : ℝ) * (3*e) :=
      (div_le_iff₀ (by positivity)).mp (hK.trans hKn)
    have hCe : C ≤ e*(3*(n : ℝ)) := by linarith only [(le_max_left C D).trans hCd]
    have hDe : D ≤ e*(3*(n : ℝ)) := by linarith only [(le_max_right C D).trans hCd]
    have hfn := hF n
    have hgn := hG n
    change (1-e)*(a n : ℝ)^3 - 3*(n : ℝ) ≤ C at hfn
    change 3*(n : ℝ) - (1+e)*(a n : ℝ)^3 ≤ D at hgn
    have hn0 : 0 ≤ 3*(n : ℝ) := by positivity
    have hεe : e*ε ≤ ε/4 := by
      have h := mul_le_mul_of_nonneg_right he4 hε.le
      linarith only [h]
    have hup : 1+e ≤ (1-e)*(1+ε) := by nlinarith only [heε, hεe, hε]
    have hdown : (1+e)*(1-ε) ≤ 1-e := by nlinarith only [heε, hε, mul_nonneg he.le hε.le]
    constructor
    · refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1+e)
      calc
        (1+e)*((1-ε)*(3*(n : ℝ))) ≤ (1-e)*(3*(n : ℝ)) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hdown hn0
        _ ≤ (1+e)*(a n : ℝ)^3 := by linarith only [hgn, hDe]
    · refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1-e)
      calc
        (1-e)*(a n : ℝ)^3 ≤ (1+e)*(3*(n : ℝ)) := by linarith only [hfn, hCe]
        _ ≤ (1-e)*((1+ε)*(3*(n : ℝ))) := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hup hn0
  exact cubeBoundsImpliesEquivalent a
    (fun ε hε => (both ε hε).mono (fun _ h => h.1))
    (fun ε hε => (both ε hε).mono (fun _ h => h.2))

end OMA.R_oeis_a339930_R1
