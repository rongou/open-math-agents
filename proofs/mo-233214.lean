import OMAStatements.S_mo_233214

-- Infinite Chacon word c (0-indexed), h n = |B n|, h (n+1) = 3 h n + 1. For |z| = 1 and U N = ∑_{p<N} (c p - λ) z^p one has
--   U(h (n+1)) = (1 + w + w² z) U(h n) + (1-λ) w²,  w = z^(h n).
-- If z ≠ 1 then |1 + w + w² z| ≤ ρ < 3 uniformly, so U(h n)/h n → 0 (λ = 0); for z = 1, λ = 1/3, U(h n) = -1/3.
-- Cutting a prefix into blocks B n gives |U N| ≤ α N + h n with α = (|U(h n)| + 1)/h n, so U N / N → 0.
-- Progressions: finite Fourier. Bohr sets: Weyl's criterion and the portmanteau theorem on the circle.

namespace OMA.Chacon

open Filter Topology Finset

section word

variable {B : ℕ → List Bool} (hB0 : B 0 = [false]) (hB : ∀ n, B (n + 1) = B n ++ B n ++ [true] ++ B n)

def c (B : ℕ → List Bool) (p : ℕ) : Bool := (B (p + 1)).getD p false
def h (B : ℕ → List Bool) (n : ℕ) : ℕ := (B n).length

include hB in
lemma h_succ (n : ℕ) : h B (n + 1) = 3 * h B n + 1 := by
  unfold h; rw [hB]; simp; ring

include hB0 hB in
lemma h_ge (n : ℕ) : 3 ^ n ≤ h B n ∧ n + 1 ≤ h B n := by
  induction n with
  | zero => simp [h, hB0]
  | succ n ih => rw [h_succ hB, pow_succ]; omega

include hB in
lemma getD_prefix {m n p : ℕ} (hmn : m ≤ n) (hp : p < h B m) :
    (B n).getD p false = (B m).getD p false := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have hle : h B m ≤ h B n := by
      clear ih
      induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n _ ih2 => rw [h_succ hB]; omega
    have hpn : p < (B n).length := lt_of_lt_of_le hp hle
    rw [hB, List.append_assoc, List.append_assoc, List.getD_append _ _ _ _ hpn, ih]

include hB0 hB in
lemma c_eq {n p : ℕ} (hp : p < h B n) : c B p = (B n).getD p false := by
  unfold c
  rcases le_total (p + 1) n with hle | hle
  · exact (getD_prefix hB hle (by have := (h_ge hB0 hB (p + 1)).2; omega)).symm
  · exact getD_prefix hB hle hp

include hB0 hB in
lemma c_second {n r : ℕ} (hr : r < h B n) : c B (h B n + r) = c B r := by
  rw [c_eq hB0 hB (n := n + 1) (by rw [h_succ hB]; omega), c_eq hB0 hB hr, hB, List.append_assoc,
    List.append_assoc, List.getD_append_right _ _ _ _ (by unfold h; omega)]
  rw [show h B n + r - (B n).length = r by unfold h; omega]
  exact List.getD_append _ _ _ _ hr

include hB0 hB in
lemma c_spacer (n : ℕ) : c B (2 * h B n) = true := by
  rw [c_eq hB0 hB (n := n + 1) (by rw [h_succ hB]; omega), hB, List.append_assoc,
    List.getD_append_right _ _ _ _ (by simp [h]; omega)]
  rw [show 2 * h B n - (B n ++ B n).length = 0 by simp [h]; omega]
  rfl

include hB0 hB in
lemma c_third {n r : ℕ} (hr : r < h B n) : c B (2 * h B n + 1 + r) = c B r := by
  rw [c_eq hB0 hB (n := n + 1) (by rw [h_succ hB]; omega), c_eq hB0 hB hr, hB,
    List.getD_append_right _ _ _ _ (by simp [h]; omega)]
  rw [show 2 * h B n + 1 + r - (B n ++ B n ++ [true]).length = r by simp [h]; omega]

/-- weight -/
noncomputable def x (B : ℕ → List Bool) (l : ℂ) (p : ℕ) : ℂ := (if c B p = true then 1 else 0) - l

noncomputable def U (B : ℕ → List Bool) (l z : ℂ) (N : ℕ) : ℂ := ∑ p ∈ range N, x B l p * z ^ p

variable (l z : ℂ)

include hB0 hB in
lemma U_second {n r : ℕ} (hr : r ≤ h B n) :
    U B l z (h B n + r) = U B l z (h B n) + z ^ h B n * U B l z r := by
  unfold U
  rw [sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  have hp' := mem_range.1 hp
  unfold x
  rw [c_second hB0 hB (by omega), pow_add]
  ring

include hB0 hB in
lemma U_third {n r : ℕ} (hr : r ≤ h B n) :
    U B l z (2 * h B n + 1 + r) = U B l z (h B n) + z ^ h B n * U B l z (h B n) + (1 - l) * z ^ (2 * h B n)
      + z ^ (2 * h B n + 1) * U B l z r := by
  have h1 : U B l z (2 * h B n + 1 + r) = U B l z (2 * h B n + 1) + z ^ (2 * h B n + 1) * U B l z r := by
    unfold U
    rw [sum_range_add, mul_sum]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.1 hp
    unfold x
    rw [c_third hB0 hB (by omega), pow_add z (2 * h B n + 1) p]
    ring
  have h2 : U B l z (2 * h B n + 1) = U B l z (2 * h B n) + (1 - l) * z ^ (2 * h B n) := by
    unfold U
    rw [sum_range_succ]
    congr 1
    unfold x
    rw [c_spacer hB0 hB, if_pos rfl]
  rw [h1, h2, two_mul, U_second hB0 hB l z le_rfl, ← two_mul]

include hB0 hB in
lemma U_h (n : ℕ) : U B l z (h B (n + 1)) =
    (1 + z ^ h B n + (z ^ h B n) ^ 2 * z) * U B l z (h B n) + (1 - l) * (z ^ h B n) ^ 2 := by
  have := U_third hB0 hB l z (le_refl (h B n))
  rw [h_succ hB, show 3 * h B n + 1 = 2 * h B n + 1 + h B n by ring, this]
  ring

variable {l z}

include hB0 hB in
/-- block decomposition -/
lemma U_bound (hz : ‖z‖ = 1) (hl : ‖1 - l‖ ≤ 1) (hl' : ‖l‖ ≤ 1) (n N : ℕ) :
    ‖U B l z N‖ ≤ (‖U B l z (h B n)‖ + 1) / h B n * N + h B n := by
  have hn0 : (0 : ℝ) < h B n := by
    have := (h_ge hB0 hB n).2
    exact_mod_cast (show 0 < h B n by omega)
  set α := (‖U B l z (h B n)‖ + 1) / h B n with hα
  have hα0 : 0 ≤ α := by positivity
  have hzp : ∀ k : ℕ, ‖z ^ k‖ = 1 := fun k => by simp_all
  have hfull : ∀ m, n ≤ m → ‖U B l z (h B m)‖ ≤ α * h B m - 1 / 2 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => rw [hα, div_mul_cancel₀ _ hn0.ne']; linarith
    | succ m _ ih =>
      rw [U_h hB0 hB]
      have h1 : ‖(1 + z ^ h B m + (z ^ h B m) ^ 2 * z) * U B l z (h B m)‖ ≤ 3 * ‖U B l z (h B m)‖ := by
        rw [norm_mul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine (norm_add_le _ _).trans ?_
        have := norm_add_le (1 : ℂ) (z ^ h B m)
        rw [norm_mul, hz, norm_pow, hzp, one_pow, one_mul]
        rw [norm_one, hzp] at this
        grind
      have h2 : ‖(1 - l) * (z ^ h B m) ^ 2‖ ≤ 1 := by aesop
      have h3 := norm_add_le ((1 + z ^ h B m + (z ^ h B m) ^ 2 * z) * U B l z (h B m)) ((1 - l) * (z ^ h B m) ^ 2)
      rw [h_succ hB]; push_cast
      linarith
  have key : ∀ m, n ≤ m → ∀ N, N ≤ h B m → ‖U B l z N‖ ≤ α * N + h B n := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro N hN
      have hx : ∀ p, ‖x B l p * z ^ p‖ ≤ 1 := by
        intro p
        rw [norm_mul, hzp, mul_one]
        unfold x
        split_ifs
        · exact hl
        · aesop
      have h1 : ‖U B l z N‖ ≤ N := by
        refine (norm_sum_le _ _).trans ((sum_le_sum fun p _ => hx p).trans ?_)
        simp
      have h2 : (N : ℝ) ≤ h B n := by exact_mod_cast hN
      have h3 : 0 ≤ α * N := by positivity
      linarith
    | succ m hm ih =>
      intro N hN
      rw [h_succ hB] at hN
      have hf := hfull m hm
      rcases le_total N (h B m) with h1 | h1
      · exact ih N h1
      · rcases le_total N (2 * h B m) with h2 | h2
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
          rw [U_second hB0 hB l z (by omega)]
          have h3 := norm_add_le (U B l z (h B m)) (z ^ h B m * U B l z r)
          rw [norm_mul, hzp, one_mul] at h3
          have h4 := ih r (by omega)
          push_cast
          linarith
        · rcases h2.eq_or_lt with h2 | h2
          · rw [← h2, two_mul, U_second hB0 hB l z le_rfl]
            have h3 := norm_add_le (U B l z (h B m)) (z ^ h B m * U B l z (h B m))
            rw [norm_mul, hzp, one_mul] at h3
            push_cast
            linarith
          · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h2)
            rw [Nat.succ_eq_add_one, U_third hB0 hB l z (by omega)]
            have h4 := ih r (by omega)
            have h5 : ‖(1 - l) * z ^ (2 * h B m)‖ ≤ 1 := by simp_all
            have h6 := norm_add_le (U B l z (h B m) + z ^ h B m * U B l z (h B m) + (1 - l) * z ^ (2 * h B m))
              (z ^ (2 * h B m + 1) * U B l z r)
            have h7 := norm_add_le (U B l z (h B m) + z ^ h B m * U B l z (h B m)) ((1 - l) * z ^ (2 * h B m))
            have h8 := norm_add_le (U B l z (h B m)) (z ^ h B m * U B l z (h B m))
            rw [norm_mul, hzp, one_mul] at h6 h8
            push_cast
            linarith
  exact key (max n N) (le_max_left _ _) N (by
    have := (h_ge hB0 hB (max n N)).2
    have := le_max_right n N
    omega)


include hB0 hB in
/-- from block averages to all averages -/
lemma avg (hz : ‖z‖ = 1) (hl : ‖1 - l‖ ≤ 1) (hl' : ‖l‖ ≤ 1)
    (hlim : Tendsto (fun n => (‖U B l z (h B n)‖ + 1) / h B n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => U B l z N / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (half_pos hε))).exists
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((h B n : ℝ) / (ε / 2))
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hb := U_bound hB0 hB hz hl hl' n N
  rw [dist_zero_right, norm_div, Complex.norm_natCast, div_lt_iff₀ hNpos]
  have h1 : (h B n : ℝ) < ε / 2 * N := by
    rw [div_lt_iff₀ (half_pos hε)] at hN0
    have : (N0 : ℝ) ≤ N := by exact_mod_cast (show N0 ≤ N by omega)
    nlinarith
  nlinarith

include hB0 hB in
lemma inv_h : Tendsto (fun n => (1 : ℝ) / h B n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => (h B n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have := (h_ge hB0 hB n).2
    exact_mod_cast (show n ≤ h B n by omega)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp h1

/-- strict inequality, uniformly on the circle -/
lemma rho (hz : ‖z‖ = 1) (hz1 : z ≠ 1) : ∃ ρ : ℝ, 1 ≤ ρ ∧ ρ < 3 ∧ ∀ w : ℂ, ‖w‖ = 1 → ‖1 + w + w ^ 2 * z‖ ≤ ρ := by
  have hcomp : IsCompact (Metric.sphere (0 : ℂ) 1) := isCompact_sphere _ _
  obtain ⟨w0, hw0, hmax⟩ := hcomp.exists_isMaxOn ⟨1, by simp⟩
    (f := fun w : ℂ => ‖1 + w + w ^ 2 * z‖) (by fun_prop)
  have hw0' : ‖w0‖ = 1 := by simpa using hw0
  have key : ∀ v : ℂ, ‖v‖ = 1 → ‖1 + v‖ = 2 → v = 1 := by
    intro v hv h2
    have e1 : Complex.normSq v = 1 := by rw [Complex.normSq_eq_norm_sq, hv]; norm_num
    have e2 : Complex.normSq (1 + v) = 4 := by rw [Complex.normSq_eq_norm_sq, h2]; norm_num
    rw [Complex.normSq_apply] at e1 e2
    simp at e2
    have hre : v.re = 1 := by nlinarith
    have him : v.im = 0 := by grind
    exact Complex.ext (by simpa using hre) (by simpa using him)
  have hlt : ‖1 + w0 + w0 ^ 2 * z‖ < 3 := by
    have hn1 : ‖w0 ^ 2 * z‖ = 1 := by simp_all
    by_contra hcon
    push Not at hcon
    have a1 := norm_add_le (1 + w0) (w0 ^ 2 * z)
    have a2 := norm_add_le (1 : ℂ) w0
    have a3 : ‖1 + w0 + w0 ^ 2 * z‖ ≤ 1 + ‖1 + w0 * z‖ := by
      have e : 1 + w0 + w0 ^ 2 * z = 1 + w0 * (1 + w0 * z) := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_mul, hw0', one_mul]
    have a4 := norm_add_le (1 : ℂ) (w0 * z)
    rw [norm_one, hw0'] at a2
    grind
  refine ⟨max 1 ‖1 + w0 + w0 ^ 2 * z‖, le_max_left _ _, max_lt (by norm_num) hlt, fun w hw => ?_⟩
  exact (hmax (by simpa using hw)).trans (le_max_right _ _)

include hB0 hB in
lemma avg_ne_one (hz : ‖z‖ = 1) (hz1 : z ≠ 1) : Tendsto (fun N : ℕ => U B 0 z N / N) atTop (𝓝 0) := by
  refine avg hB0 hB hz (by simp) (by simp) ?_
  obtain ⟨ρ, hρ1, hρ3, hρ⟩ := rho hz hz1
  have hU : ∀ n, ‖U B 0 z (h B n)‖ ≤ (n + 1) * ρ ^ n := by
    intro n
    induction n with
    | zero =>
      have h0 : h B 0 = 1 := by simp [h, hB0]
      have hc : ‖x B 0 0‖ ≤ 1 := by unfold x; split_ifs <;> simp
      rw [h0]; simpa [U] using hc
    | succ n ih =>
      rw [U_h hB0 hB]
      have hw : ‖z ^ h B n‖ = 1 := by simp_all
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, hw]
      have h1 := hρ _ hw
      have h2 : ‖1 + z ^ h B n + (z ^ h B n) ^ 2 * z‖ * ‖U B 0 z (h B n)‖ ≤ ρ * ((n + 1) * ρ ^ n) :=
        mul_le_mul h1 ih (norm_nonneg _) (by linarith)
      have h3 : (1 : ℝ) ≤ ρ ^ (n + 1) := one_le_pow₀ hρ1
      have h4 : ‖(1 : ℂ) - 0‖ * 1 ^ 2 = 1 := by simp
      rw [h4]
      push_cast
      calc _ ≤ ρ * ((n + 1) * ρ ^ n) + ρ ^ (n + 1) := add_le_add h2 h3
        _ = _ := by ring
  have hr : Tendsto (fun n : ℕ => (n : ℝ) * (ρ / 3) ^ n + (ρ / 3) ^ n + 1 / h B n) atTop (𝓝 0) := by
    have h1 := tendsto_self_mul_const_pow_of_lt_one (r := ρ / 3) (by linarith) (by linarith)
    have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := ρ / 3) (by linarith) (by linarith)
    simpa using (h1.add h2).add (inv_h hB0 hB)
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) hr
  have hhn : (3 : ℝ) ^ n ≤ h B n := by exact_mod_cast (h_ge hB0 hB n).1
  have h3n : (0 : ℝ) < 3 ^ n := by positivity
  rw [add_div]
  refine add_le_add ?_ le_rfl
  calc ‖U B 0 z (h B n)‖ / h B n ≤ ((n + 1) * ρ ^ n) / 3 ^ n := by
        refine div_le_div₀ (by positivity) (hU n) h3n hhn
    _ = _ := by rw [div_pow]; ring

include hB0 hB in
lemma avg_one : Tendsto (fun N : ℕ => U B 0 1 N / N) atTop (𝓝 (1 / 3)) := by
  have hU : ∀ n, U B (1 / 3) 1 (h B n) = -1 / 3 := by
    intro n
    induction n with
    | zero =>
      have h0 : h B 0 = 1 := by simp [h, hB0]
      have hc : c B 0 = false := by simp [c, hB, hB0]
      have hx : x B (1 / 3) 0 = -1 / 3 := by unfold x; rw [hc]; norm_num
      rw [h0]; unfold U; rw [sum_range_one, pow_zero, mul_one, hx]
    | succ n ih => rw [U_h hB0 hB, ih]; simp; norm_num
  have h1 : Tendsto (fun N : ℕ => U B (1 / 3) 1 N / N) atTop (𝓝 0) := by
    refine avg hB0 hB (by simp) ?_ ?_ ?_
    · norm_num
    · norm_num
    · simp only [hU]
      have := (inv_h hB0 hB).const_mul (‖(-1 / 3 : ℂ)‖ + 1)
      simpa [mul_one_div, div_eq_mul_inv] using this
  have h2 := h1.add_const (1 / 3 : ℂ)
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := by aesop
  have e : U B (1 / 3) 1 N = U B 0 1 N - N / 3 := by
    unfold U x
    simp only [one_pow, mul_one, sub_zero]
    rw [sum_sub_distrib]
    simp; ring
  grind

include hB0 hB in
open Classical in
lemma avg_all (hz : ‖z‖ = 1) : Tendsto (fun N : ℕ => U B 0 z N / N) atTop (𝓝 (if z = 1 then 1 / 3 else 0)) := by
  split_ifs with hz1
  · rw [hz1]; exact avg_one hB0 hB
  · exact avg_ne_one hB0 hB hz hz1

end word

lemma sum_Icc_shift {β : Type*} [AddCommMonoid β] (g : ℕ → β) (N : ℕ) :
    ∑ i ∈ Icc 1 N, g i = ∑ p ∈ range N, g (p + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]

/-- counting form -/
lemma count_eq (B : ℕ → List Bool) (P : ℕ → Prop) [DecidablePred P] (N : ℕ) :
    (((Icc 1 N).filter fun i => P i ∧ (B i).getD (i - 1) false = true).card : ℂ) =
      ∑ p ∈ range N, (if P (p + 1) then 1 else 0) * (x B 0 p) := by
  rw [card_filter, Nat.cast_sum, sum_Icc_shift]
  refine sum_congr rfl fun p _ => ?_
  have : (B (p + 1)).getD (p + 1 - 1) false = c B p := rfl
  rw [this]
  unfold x
  by_cases h1 : P (p + 1) <;> by_cases h2 : c B p = true <;> simp [h1, h2]

section ap

variable {B : ℕ → List Bool} (hB0 : B 0 = [false]) (hB : ∀ n, B (n + 1) = B n ++ B n ++ [true] ++ B n)

include hB0 hB in
lemma ap (j k : ℕ) (hj : 0 < j) : Tendsto (fun N : ℕ =>
    (((Icc 1 N).filter (fun i : ℕ => i % j = k % j ∧ (B i).getD (i - 1) false = true)).card : ℝ) / N)
    atTop (𝓝 (1 / (3 * j))) := by
  classical
  have hj' : (j : ℂ) ≠ 0 := by aesop
  set ζ := Complex.exp (2 * Real.pi * Complex.I / j) with hζ
  have hprim : IsPrimitiveRoot ζ j := Complex.isPrimitiveRoot_exp j hj.ne'
  have hζn : ‖ζ‖ = 1 := hprim.norm'_eq_one hj.ne'
  have hind : ∀ i : ℕ, (if i % j = k % j then (1 : ℂ) else 0) =
      1 / j * ∑ m ∈ range j, (ζ ^ m) ^ (i + (j - 1) * k) := by
    intro i
    have hdvd : i % j = k % j ↔ j ∣ i + (j - 1) * k := by
      have e : i + (j - 1) * k + k = i + j * k := by
        obtain ⟨q, rfl⟩ : ∃ q, j = q + 1 := ⟨j - 1, by omega⟩
        grind
      constructor
      · intro h
        have h1 : i ≡ k [MOD j] := h
        have h2 : i + (j - 1) * k + k ≡ 0 + k [MOD j] := by aesop
        exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_right_cancel' k h2)
      · intro h
        have h1 : i + (j - 1) * k + k ≡ 0 + k [MOD j] := Nat.ModEq.add_right k (Nat.modEq_zero_iff_dvd.2 h)
        rw [e, zero_add] at h1
        have : i + j * k ≡ i + 0 [MOD j] := Nat.ModEq.add_left i (Nat.modEq_zero_iff_dvd.2 (Dvd.intro _ rfl))
        exact this.symm.trans h1
    have hswap : ∀ m, (ζ ^ m) ^ (i + (j - 1) * k) = (ζ ^ (i + (j - 1) * k)) ^ m := fun m => by ring
    simp only [hswap]
    by_cases hd : i % j = k % j
    · rw [if_pos hd]
      have : ζ ^ (i + (j - 1) * k) = 1 := (hprim.pow_eq_one_iff_dvd _).2 (hdvd.1 hd)
      rw [this]; simp [hj']
    · rw [if_neg hd]
      have hne : ζ ^ (i + (j - 1) * k) ≠ 1 := fun h => hd (hdvd.2 ((hprim.pow_eq_one_iff_dvd _).1 h))
      rw [geom_sum_eq hne, ← pow_mul, mul_comm _ j, pow_mul, hprim.pow_eq_one, one_pow]
      simp
  have hmain : Tendsto (fun N : ℕ => ((((Icc 1 N).filter
      (fun i : ℕ => i % j = k % j ∧ (B i).getD (i - 1) false = true)).card : ℂ) / N))
      atTop (𝓝 (1 / j * ∑ m ∈ range j, (ζ ^ m) ^ (1 + (j - 1) * k) * (if ζ ^ m = 1 then 1 / 3 else 0))) := by
    have hlim : Tendsto (fun N : ℕ => 1 / (j : ℂ) * ∑ m ∈ range j,
        (ζ ^ m) ^ (1 + (j - 1) * k) * (U B 0 (ζ ^ m) N / N)) atTop
        (𝓝 (1 / j * ∑ m ∈ range j, (ζ ^ m) ^ (1 + (j - 1) * k) * (if ζ ^ m = 1 then 1 / 3 else 0))) := by
      refine Tendsto.const_mul _ (tendsto_finsetSum _ fun m _ => Tendsto.const_mul _ ?_)
      exact avg_all hB0 hB (by rw [norm_pow, hζn, one_pow])
    refine hlim.congr fun N => ?_
    rw [count_eq B (fun i => i % j = k % j)]
    simp only [hind]
    rw [mul_sum, sum_div]
    simp only [U, mul_sum, sum_mul, sum_div]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => sum_congr rfl fun m _ => ?_
    rw [show p + 1 + (j - 1) * k = (1 + (j - 1) * k) + p by ring, pow_add (ζ ^ m)]
    ring
  have hval : (1 / (j : ℂ) * ∑ m ∈ range j, (ζ ^ m) ^ (1 + (j - 1) * k) * (if ζ ^ m = 1 then 1 / 3 else 0)) =
      ((1 / (3 * j) : ℝ) : ℂ) := by
    rw [sum_eq_single 0]
    · simp
    · intro m hm h0
      have : ζ ^ m ≠ 1 := hprim.pow_ne_one_of_pos_of_lt h0 (mem_range.1 hm)
      rw [if_neg this, mul_zero]
    · grind
  rw [hval] at hmain
  have := (Complex.continuous_re.tendsto _).comp hmain
  rw [Complex.ofReal_re] at this
  refine this.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [show (((Icc 1 N).filter (fun i : ℕ => i % j = k % j ∧ (B i).getD (i - 1) false = true)).card : ℂ) / N =
    ((((Icc 1 N).filter (fun i : ℕ => i % j = k % j ∧ (B i).getD (i - 1) false = true)).card / N : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re]

end ap


section bohr

open MeasureTheory

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ]; simp⟩

variable {B : ℕ → List Bool} (hB0 : B 0 = [false]) (hB : ∀ n, B (n + 1) = B n ++ B n ++ [true] ++ B n)
variable {γ : ℝ} (hγ : Irrational γ)

noncomputable def y (γ : ℝ) (p : ℕ) : UnitAddCircle := (((p + 1 : ℕ) : ℝ) * γ : ℝ)

/-- weighted averages -/
noncomputable def G (B : ℕ → List Bool) (γ : ℝ) (f : UnitAddCircle → ℂ) (N : ℕ) : ℂ :=
  (∑ p ∈ range N, x B 0 p * f (y γ p)) / N

lemma x_norm (p : ℕ) : ‖x B 0 p‖ ≤ 1 := by unfold x; split_ifs <;> simp

lemma G_bound (f : C(UnitAddCircle, ℂ)) (N : ℕ) : ‖G B γ f N‖ ≤ ‖f‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [G]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  unfold G
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hN']
  refine (norm_sum_le _ _).trans ?_
  have : ∀ p ∈ range N, ‖x B 0 p * f (y γ p)‖ ≤ ‖f‖ := by
    intro p _
    rw [norm_mul]
    calc _ ≤ 1 * ‖f‖ := mul_le_mul (x_norm p) (f.norm_coe_le_norm _) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine (sum_le_sum this).trans ?_
  rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

lemma int_fourier (m : ℤ) (hm : m ≠ 0) : ∫ t : UnitAddCircle, (fourier m t : ℂ) = 0 := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  exact integral_eq_zero_of_add_right_eq_neg (g := ((1 / 2 / m : ℝ) : UnitAddCircle))
    fun t => fourier_add_half_inv_index hm one_pos t

include hB0 hB hγ in
lemma weyl_fourier (m : ℤ) : Tendsto (G B γ (fourier m)) atTop (𝓝 ((1 / 3) * ∫ t : UnitAddCircle, (fourier m t : ℂ))) := by
  set z := Complex.exp (2 * Real.pi * Complex.I * m * γ) with hz
  have hzn : ‖z‖ = 1 := by
    have : z = Complex.exp ((2 * Real.pi * m * γ : ℝ) * Complex.I) := by
      rw [hz]; congr 1; push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hG : ∀ N, G B γ (fourier m) N = z * (U B 0 z N / N) := by
    intro N
    unfold G U
    rw [← mul_div_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    have : (fourier m (y γ p) : ℂ) = z ^ (p + 1) := by
      unfold y
      rw [fourier_coe_apply, hz, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    grind
  have hfun : G B γ (fourier m) = fun N : ℕ => z * (U B 0 z N / N) := funext hG
  rw [hfun]
  classical
  have hlim := (avg_all hB0 hB hzn).const_mul z
  convert hlim using 2
  by_cases hm : m = 0
  · aesop
  · rw [int_fourier m hm]
    have hz1 : z ≠ 1 := by
      intro h
      rw [hz, Complex.exp_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have h1 : (m : ℂ) * γ = k := by
        have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
        grind
      have h3 : (m : ℝ) * γ = k := by exact_mod_cast h1
      exact (hγ.intCast_mul hm) ⟨k, by push_cast; exact h3.symm⟩
    rw [if_neg hz1]
    simp

include hB0 hB hγ in
lemma weyl (f : C(UnitAddCircle, ℂ)) : Tendsto (G B γ f) atTop (𝓝 ((1 / 3) * ∫ t : UnitAddCircle, f t)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have hint : ∀ f : C(UnitAddCircle, ℂ), Integrable (fun t => f t) (volume : Measure UnitAddCircle) := fun f =>
    (BoundedContinuousFunction.mkOfCompact f).integrable _
  let S : Submodule ℂ C(UnitAddCircle, ℂ) :=
    { carrier := {f | Tendsto (G B γ f) atTop (𝓝 ((1 / 3) * ∫ t : UnitAddCircle, f t))}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        have : G B γ (0 : C(UnitAddCircle, ℂ)) = fun _ => 0 := by funext N; simp [G]
        rw [this]; simp
      add_mem' := by
        intro f g hf hg
        simp only [Set.mem_ofPred_eq] at hf hg ⊢
        have e : G B γ (f + g : C(UnitAddCircle, ℂ)) = fun N => G B γ f N + G B γ g N := by
          funext N
          simp only [G, ContinuousMap.add_apply, mul_add, sum_add_distrib, add_div]
        rw [e]
        have e2 : ∫ t : UnitAddCircle, (f + g) t = (∫ t : UnitAddCircle, f t) + ∫ t : UnitAddCircle, g t :=
          integral_add (hint f) (hint g)
        rw [e2, mul_add]
        exact hf.add hg
      smul_mem' := by
        intro r f hf
        simp only [Set.mem_ofPred_eq] at hf ⊢
        have e : G B γ (r • f : C(UnitAddCircle, ℂ)) = fun N => r * G B γ f N := by
          funext N
          simp only [G, ContinuousMap.smul_apply, smul_eq_mul]
          rw [← mul_div_assoc, mul_sum]
          grind
        rw [e]
        have e2 : ∫ t : UnitAddCircle, (r • f) t = r * ∫ t : UnitAddCircle, f t := by
          simp only [ContinuousMap.smul_apply, smul_eq_mul]
          exact integral_const_mul r _
        rw [e2, mul_left_comm]
        exact hf.const_mul r }
  have hspan : Submodule.span ℂ (Set.range (@fourier 1)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact weyl_fourier hB0 hB hγ m
  have hdense : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hdense (ε / 4) (by linarith)
  have hgS : Tendsto (G B γ g) atTop (𝓝 ((1 / 3) * ∫ t : UnitAddCircle, g t)) := hspan hg
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hgS) (ε / 4) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := hN0 N hN
  have hfg' : ‖f - g‖ < ε / 4 := by rwa [← dist_eq_norm]
  have e1 : G B γ f N - G B γ g N = G B γ (f - g : C(UnitAddCircle, ℂ)) N := by
    simp only [G, ContinuousMap.sub_apply, mul_sub, sum_sub_distrib, sub_div]
  have h2 : ‖G B γ f N - G B γ g N‖ < ε / 4 := by
    rw [e1]; exact lt_of_le_of_lt (G_bound _ _) hfg'
  have e2 : (∫ t : UnitAddCircle, f t) - ∫ t : UnitAddCircle, g t = ∫ t : UnitAddCircle, (f - g) t :=
    (integral_sub (hint f) (hint g)).symm
  have h3 : ‖(∫ t : UnitAddCircle, f t) - ∫ t : UnitAddCircle, g t‖ ≤ ‖f - g‖ := by
    rw [e2]
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure UnitAddCircle))
      (f := fun t => (f - g) t) (C := ‖f - g‖) (ae_of_all _ fun t => (f - g).norm_coe_le_norm t)
    simpa using this
  rw [dist_eq_norm] at h1 ⊢
  have e3 : G B γ f N - 1 / 3 * ∫ t : UnitAddCircle, f t =
      (G B γ f N - G B γ g N) + (G B γ g N - 1 / 3 * ∫ t : UnitAddCircle, g t)
      + -(1 / 3 * ((∫ t : UnitAddCircle, f t) - ∫ t : UnitAddCircle, g t)) := by ring
  have h4 : ‖-((1 / 3 : ℂ) * ((∫ t : UnitAddCircle, f t) - ∫ t : UnitAddCircle, g t))‖ < ε / 4 := by
    rw [norm_neg, norm_mul]
    have : ‖(1 / 3 : ℂ)‖ ≤ 1 := by
      have : (1 : ℂ) / 3 = ((1 / 3 : ℝ) : ℂ) := by push_cast; norm_num
      norm_num
    nlinarith [norm_nonneg ((∫ t : UnitAddCircle, f t) - ∫ t : UnitAddCircle, g t), norm_nonneg (f - g)]
  rw [e3]
  have h5 := norm_add₃_le (a := G B γ f N - G B γ g N) (b := G B γ g N - 1 / 3 * ∫ t : UnitAddCircle, g t)
    (c := -((1 / 3 : ℂ) * ((∫ t : UnitAddCircle, f t) - ∫ t : UnitAddCircle, g t)))
  grind

/-! measures -/

def sel (B : ℕ → List Bool) (N : ℕ) : Finset ℕ := (range N).filter fun p => c B p = true

lemma sel_card (N : ℕ) : ((sel B N).card : ℂ) = U B 0 1 N := by
  unfold sel U x
  simp

lemma sum_sel (g : ℕ → ℂ) (N : ℕ) : ∑ p ∈ sel B N, g p = ∑ p ∈ range N, x B 0 p * g p := by
  unfold sel x
  rw [sum_filter]
  simp

noncomputable def emp (B : ℕ → List Bool) (γ : ℝ) (N : ℕ) : Measure UnitAddCircle :=
  if sel B N = ∅ then Measure.dirac 0 else
    ((sel B N).card : ENNReal)⁻¹ • ∑ p ∈ sel B N, Measure.dirac (y γ p)

instance (N : ℕ) : IsProbabilityMeasure (emp B γ N) := by
  unfold emp
  split_ifs with h
  · infer_instance
  · constructor
    rw [Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, sum_const, nsmul_eq_mul, mul_one, smul_eq_mul]
    have hc : (sel B N).card ≠ 0 := fun h0 => h (card_eq_zero.1 h0)
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hc) (ENNReal.natCast_ne_top _)

lemma emp_integral {N : ℕ} (h : sel B N ≠ ∅) (f : UnitAddCircle → ℝ) :
    ∫ t, f t ∂(emp B γ N) = (∑ p ∈ sel B N, f (y γ p)) / (sel B N).card := by
  unfold emp
  rw [if_neg h, integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac]
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, inv_mul_eq_div]
  · intro p _
    exact integrable_dirac (by simp)

lemma emp_apply {N : ℕ} (h : sel B N ≠ ∅) (E : Set UnitAddCircle) [DecidablePred (· ∈ E)] :
    ((emp B γ N) E).toReal = (((sel B N).filter fun p => y γ p ∈ E).card : ℝ) / (sel B N).card := by
  unfold emp
  rw [if_neg h, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply, Set.indicator_apply, Pi.one_apply]
  rw [smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_mul_eq_div]
  congr 1
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_natCast]

include hB0 hB in
lemma sel_density : Tendsto (fun N : ℕ => ((sel B N).card : ℝ) / N) atTop (𝓝 (1 / 3)) := by
  have h1 := (Complex.continuous_re.tendsto _).comp (avg_one hB0 hB)
  have e : ((1 / 3 : ℂ)).re = 1 / 3 := by simp
  rw [e] at h1
  refine h1.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [← sel_card]
  simp

include hB0 hB in
lemma sel_ne : ∀ᶠ N in atTop, sel B N ≠ ∅ := by
  filter_upwards [(sel_density hB0 hB).eventually (lt_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num))] with N hN h0
  rw [h0] at hN
  simp at hN

noncomputable def empP (B : ℕ → List Bool) (γ : ℝ) (N : ℕ) : ProbabilityMeasure UnitAddCircle :=
  ⟨emp B γ N, inferInstance⟩

noncomputable def volP : ProbabilityMeasure UnitAddCircle := ⟨volume, inferInstance⟩

include hB0 hB hγ in
lemma emp_tendsto : Tendsto (fun N => empP B γ N) atTop (𝓝 volP) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let F : C(UnitAddCircle, ℂ) := ⟨fun t => (f t : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have h1 := weyl hB0 hB hγ F
  have hF : ∫ t : UnitAddCircle, F t = ((∫ t : UnitAddCircle, f t : ℝ) : ℂ) := integral_ofReal
  have h2 := (Complex.continuous_re.tendsto _).comp h1
  have e0 : ((1 / 3 : ℂ) * ∫ t : UnitAddCircle, F t).re = 1 / 3 * ∫ t : UnitAddCircle, f t := by aesop
  rw [e0] at h2
  have h3 := h2.div (sel_density hB0 hB) (by norm_num)
  have e1 : (1 / 3 * ∫ t : UnitAddCircle, f t) / (1 / 3) = ∫ t : UnitAddCircle, f t := by field_simp
  rw [e1] at h3
  refine h3.congr' ?_
  filter_upwards [sel_ne hB0 hB, eventually_gt_atTop 0] with N hN hN0
  have hN0' : (N : ℝ) ≠ 0 := by positivity
  simp only [Pi.div_apply, Function.comp_apply]
  change _ = ∫ t, f t ∂(emp B γ N)
  rw [emp_integral hN]
  have e2 : G B γ F N = (((∑ p ∈ sel B N, f (y γ p)) / N : ℝ) : ℂ) := by
    unfold G
    rw [← sum_sel (fun p => F (y γ p))]
    push_cast
    rfl
  rw [e2, Complex.ofReal_re]
  grind

/-! arcs -/

noncomputable def mk (t : ℝ) : UnitAddCircle := (t : UnitAddCircle)

lemma mk_eq {s t : ℝ} : mk s = mk t ↔ ∃ n : ℤ, s - t = n := by
  unfold mk
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  grind

variable {a d : ℝ}

lemma mem_arc (ha : 0 ≤ a) (hd : d ≤ 1) (s : ℝ) :
    mk s ∈ mk '' Set.Ico a d ↔ a ≤ Int.fract s ∧ Int.fract s < d := by
  constructor
  · rintro ⟨q, hq, hqs⟩
    obtain ⟨n, hn⟩ := mk_eq.1 hqs
    have : Int.fract s = q := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hq.1], by linarith [hq.2], ⟨-n, by push_cast; linarith⟩⟩
    rw [this]; exact hq
  · rintro ⟨h1, h2⟩
    refine ⟨Int.fract s, ⟨h1, h2⟩, mk_eq.2 ⟨-⌊s⌋, ?_⟩⟩
    rw [Int.fract]; push_cast; ring

lemma vol_closed (ha : 0 ≤ a) (hd : d ≤ 1) : volume (mk '' Set.Icc a d) ≤ ENNReal.ofReal (d - a) := by
  have hK : IsCompact (mk '' Set.Icc a d) :=
    isCompact_Icc.image (AddCircle.continuous_mk' 1)
  rw [AddCircle.add_projection_respects_measure (T := 1) (d - 1) hK.isClosed.measurableSet,
    ← Real.volume_Icc]
  refine measure_mono ?_
  rintro s ⟨⟨q, hq, hqs⟩, hs1, hs2⟩
  obtain ⟨n, hn⟩ := mk_eq.1 (show mk q = mk s from hqs)
  have h1 : (n : ℝ) < 1 := by linarith [hq.2]
  have h2 : (-1 : ℝ) ≤ n := by linarith [hq.1]
  have h1' : n < 1 := by exact_mod_cast h1
  have h2' : -1 ≤ n := by exact_mod_cast h2
  rcases (show n = 0 ∨ n = -1 by omega) with rfl | rfl
  · grind
  · grind

lemma open_arc : IsOpen (mk '' Set.Ioo a d) :=
  QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo

lemma vol_open (ha : 0 ≤ a) (hd : d ≤ 1) : ENNReal.ofReal (d - a) ≤ volume (mk '' Set.Ioo a d) := by
  rw [AddCircle.add_projection_respects_measure (T := 1) (d - 1) open_arc.measurableSet, ← Real.volume_Ioo]
  refine measure_mono ?_
  intro s hs
  exact ⟨⟨s, hs, rfl⟩, by linarith [hs.1], by linarith [hs.2]⟩

lemma arc_facts (ha : 0 ≤ a) (hd : d ≤ 1) : volume (mk '' Set.Ico a d) = ENNReal.ofReal (d - a) ∧
    volume (frontier (mk '' Set.Ico a d)) = 0 := by
  have hK : IsCompact (mk '' Set.Icc a d) := isCompact_Icc.image (AddCircle.continuous_mk' 1)
  have h1 : mk '' Set.Ioo a d ⊆ mk '' Set.Ico a d := Set.image_mono Set.Ioo_subset_Ico_self
  have h2 : mk '' Set.Ico a d ⊆ mk '' Set.Icc a d := Set.image_mono Set.Ico_subset_Icc_self
  refine ⟨le_antisymm ((measure_mono h2).trans (vol_closed ha hd)) ((vol_open ha hd).trans (measure_mono h1)), ?_⟩
  have hfr : frontier (mk '' Set.Ico a d) ⊆ mk '' Set.Icc a d \ mk '' Set.Ioo a d := by
    unfold frontier
    exact Set.sdiff_subset_sdiff (closure_minimal h2 hK.isClosed) (interior_maximal h1 open_arc)
  refine measure_mono_null hfr ?_
  rw [measure_sdiff (h1.trans h2) open_arc.measurableSet.nullMeasurableSet (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le ((vol_closed ha hd).trans (vol_open ha hd))

include hB0 hB hγ in
lemma bohr (ha : 0 ≤ a) (had : a < d) (hd : d ≤ 1) : Tendsto (fun N : ℕ =>
    (((Icc 1 N).filter (fun i : ℕ => a ≤ Int.fract ((i : ℝ) * γ) ∧ Int.fract ((i : ℝ) * γ) < d ∧
      (B i).getD (i - 1) false = true)).card : ℝ) / N) atTop (𝓝 ((d - a) / 3)) := by
  classical
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' (emp_tendsto hB0 hB hγ)
    (E := mk '' Set.Ico a d) (arc_facts ha hd).2
  have h1 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hport
  change Tendsto (fun N => ((emp B γ N) (mk '' Set.Ico a d)).toReal) atTop
    (𝓝 ((volume (mk '' Set.Ico a d)).toReal)) at h1
  rw [(arc_facts ha hd).1, ENNReal.toReal_ofReal (by linarith)] at h1
  have h2 := h1.mul (sel_density hB0 hB)
  rw [mul_one_div] at h2
  refine h2.congr' ?_
  filter_upwards [sel_ne hB0 hB] with N hN
  rw [emp_apply hN]
  have hcard : ((sel B N).card : ℝ) ≠ 0 := by aesop
  have e : ((sel B N).filter fun p => y γ p ∈ mk '' Set.Ico a d).card =
      ((Icc 1 N).filter (fun i : ℕ => a ≤ Int.fract ((i : ℝ) * γ) ∧ Int.fract ((i : ℝ) * γ) < d ∧
      (B i).getD (i - 1) false = true)).card := by
    refine card_bij (fun p _ => p + 1) ?_ (fun p _ q _ h => Nat.succ_injective h) ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
      obtain ⟨hp3, hp4⟩ := mem_filter.1 hp1
      have h3 := (mem_arc ha hd (((p + 1 : ℕ) : ℝ) * γ)).1 hp2
      exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by have := mem_range.1 hp3; omega⟩, h3.1, h3.2, hp4⟩
    · intro i hi
      obtain ⟨hi1, hi2, hi3, hi4⟩ := mem_filter.1 hi
      obtain ⟨hi5, hi6⟩ := mem_Icc.1 hi1
      obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      exact ⟨p, mem_filter.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), hi4⟩,
        (mem_arc ha hd (((p + 1 : ℕ) : ℝ) * γ)).2 ⟨hi2, hi3⟩⟩, rfl⟩
  rw [e]
  exact div_mul_div_cancel₀ hcard

end bohr

end OMA.Chacon

open OMA.Chacon in
theorem OMA.solution : type_of% @OMA.S_mo_233214.main := by
  intro B hB0 hB b
  exact ⟨fun j k hj => ap hB0 hB j k hj, fun γ a c hγ _ _ ha hac hc => bohr hB0 hB hγ ha hac hc⟩
