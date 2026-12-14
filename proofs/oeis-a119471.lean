import OMAStatements.S_oeis_a119471
import Mathlib

/- Proof sketch. For 0 < x, the coefficients of G m increase with m and equal a k from m = k on,
so the partial sums of the series at x are bounded by orbit x n, which is bounded by A(x).
Hence orbit x converges iff A(x) is finite, and then the limit is A(x).
If some orbit value reaches 1 the orbit blows up, so A(x) is at most 1 for x below the radius.
If A(radius) were below 1, the orbit at radius would converge geometrically fast and by continuity
so would the orbit slightly above radius, contradicting the definition of radius. So A(radius) = 1. -/
namespace OMA.A119471Aux
open OMA.S_oeis_a119471 Polynomial

lemma orbit_eq (t : ℝ) (m : ℕ) : orbit t m = ((G m).map (Nat.castRingHom ℝ)).eval t := by
  induction m with
  | zero => simp [orbit, G]
  | succ m ih => simp [orbit, G, ih]

lemma G_coeff_mono (m k : ℕ) : (G m).coeff k ≤ (G (m+1)).coeff k := by
  simp [G]

lemma X_dvd_G (m : ℕ) : X ∣ G m := by
  induction m with
  | zero => exact dvd_refl _
  | succ m ih => exact dvd_add ih (dvd_pow ih (by omega))

lemma G_coeff_stable (k : ℕ) : ∀ m, k ≤ m → (G m).coeff k = a k := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih]
    simp only [G, coeff_add]
    obtain ⟨q, hq⟩ := X_dvd_G m
    rw [hq, mul_pow, coeff_X_pow_mul']
    simp
    omega

lemma G_coeff_mono' (k : ℕ) : Monotone (fun m => (G m).coeff k) :=
  monotone_nat_of_le_succ (fun m => G_coeff_mono m k)

lemma G_coeff_le (m k : ℕ) : (G m).coeff k ≤ a k := by
  rcases le_total k m with h | h
  · rw [G_coeff_stable k m h]
  · exact G_coeff_mono' k h

lemma partial_le_orbit (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), (a k : ℝ) * x ^ k ≤ orbit x n := by
  rw [orbit_eq, eval_eq_sum_range' (n := max (n+1) ((G n).natDegree + 1))]
  · calc ∑ k ∈ Finset.range (n+1), (a k : ℝ) * x ^ k
        = ∑ k ∈ Finset.range (n+1), ((map (Nat.castRingHom ℝ) (G n)).coeff k) * x ^ k := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          rw [coeff_map, G_coeff_stable k n (by simp at hk; omega)]
          simp
      _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.range_subset_range.mpr (le_max_left _ _)
          · intro k _ _
            rw [coeff_map]
            exact mul_nonneg (by simp) (pow_nonneg hx k)
  · simp
    exact Or.inr natDegree_map_le


lemma orbit_nonneg (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : 0 ≤ orbit x n := by
  induction n with
  | zero => exact hx
  | succ n ih => simp only [orbit]; positivity

lemma orbit_succ_ge (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : orbit x n ≤ orbit x (n+1) := by
  simp only [orbit]
  have := orbit_nonneg x hx n
  have : 0 ≤ orbit x n ^ (n+2) := by positivity
  linarith

lemma orbit_mono (x : ℝ) (hx : 0 ≤ x) : Monotone (orbit x) :=
  monotone_nat_of_le_succ (orbit_succ_ge x hx)

lemma orbit_cont (m : ℕ) : Continuous (fun x => orbit x m) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih => exact ih.add (ih.pow _)

lemma escape (x : ℝ) (hx : 0 ≤ x) (m : ℕ) (h : 1 ≤ orbit x m) :
    ∀ k : ℕ, 1 + (k : ℝ) ≤ orbit x (m + k) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have h1 : 1 ≤ orbit x (m + k) := by
      have : (0:ℝ) ≤ k := by positivity
      linarith
    have : 1 ≤ orbit x (m + k) ^ (m + k + 2) := one_le_pow₀ h1
    show 1 + ((k + 1 : ℕ) : ℝ) ≤ orbit x (m + k) + orbit x (m + k) ^ (m + k + 2)
    push_cast
    linarith

lemma lt_one_of_bdd (x : ℝ) (hx : 0 ≤ x) (T : ℝ) (hT : ∀ n, orbit x n ≤ T) (n : ℕ) :
    orbit x n < 1 := by
  by_contra h
  push_neg at h
  obtain ⟨k, hk⟩ := exists_nat_gt T
  have := escape x hx n h k
  have := hT (n + k)
  linarith

lemma orbit_le_tsum (x : ℝ) (hx : 0 ≤ x) (hs : Summable (fun k => (a k : ℝ) * x ^ k)) (n : ℕ) :
    orbit x n ≤ ∑' k, (a k : ℝ) * x ^ k := by
  rw [orbit_eq, eval_eq_sum_range]
  refine le_trans ?_ (hs.sum_le_tsum (Finset.range ((G n).map (Nat.castRingHom ℝ)).natDegree.succ)
    (fun k _ => by positivity))
  apply Finset.sum_le_sum
  intro k _
  rw [coeff_map]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hx k)
  simp only [eq_natCast, Nat.cast_le]
  exact G_coeff_le n k

lemma summable_of_lt (x : ℝ) (hx : 0 ≤ x) (h : ∀ n, orbit x n < 1) :
    Summable (fun k => (a k : ℝ) * x ^ k) := by
  apply summable_of_sum_range_le (c := 1) (fun k => by positivity)
  intro n
  cases n with
  | zero => simp
  | succ n => exact (partial_le_orbit x hx n).trans (h n).le

lemma trap (x d : ℝ) (hx : 0 ≤ x) (hd0 : 0 < d) (hd1 : d < 1) (M : ℕ)
    (hM : orbit x M ≤ d - d ^ (M + 2) / (1 - d)) :
    ∀ k, orbit x (M + k) ≤ d - d ^ (M + k + 2) / (1 - d) := by
  have h1d : 0 < 1 - d := by linarith
  intro k
  induction k with
  | zero => simpa using hM
  | succ k ih =>
    have hy0 := orbit_nonneg x hx (M + k)
    have hyd : orbit x (M + k) ≤ d := by
      have : 0 ≤ d ^ (M + k + 2) / (1 - d) := by positivity
      linarith
    have hp : orbit x (M + k) ^ (M + k + 2) ≤ d ^ (M + k + 2) := pow_le_pow_left₀ hy0 hyd _
    show orbit x (M + k) + orbit x (M + k) ^ (M + k + 2) ≤ d - d ^ (M + (k + 1) + 2) / (1 - d)
    have e : d ^ (M + (k + 1) + 2) = d ^ (M + k + 2) * d := by
      rw [show M + (k + 1) + 2 = M + k + 2 + 1 by omega, pow_succ]
    rw [e]
    have : d - d ^ (M + k + 2) / (1 - d) + d ^ (M + k + 2) = d - d ^ (M + k + 2) * d / (1 - d) := by
      field_simp
      ring
    linarith

lemma orbit_zero (n : ℕ) : orbit 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [orbit, ih]

def Rset : Set ℝ := {t : ℝ | 0 ≤ t ∧ BddAbove (Set.range fun k : ℕ => (a k : ℝ) * t ^ k)}

lemma inR (x : ℝ) (hx : 0 ≤ x) (h : ∀ n, orbit x n < 1) : x ∈ Rset := by
  refine ⟨hx, ⟨∑' k, (a k : ℝ) * x ^ k, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  exact (summable_of_lt x hx h).le_tsum k (fun j _ => by positivity)

lemma claimA (t : ℝ) (ht : t ∈ Rset) (x : ℝ) (hx : 0 ≤ x) (hxt : x < t) : ∀ n, orbit x n < 1 := by
  obtain ⟨ht0, C, hC⟩ := ht
  have htpos : 0 < t := lt_of_le_of_lt hx hxt
  have hs : Summable (fun k => (a k : ℝ) * x ^ k) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (div_nonneg hx htpos.le) ((div_lt_one htpos).mpr hxt)).mul_left C)
    have hk : (a k : ℝ) * t ^ k ≤ C := hC ⟨k, rfl⟩
    have e : (a k : ℝ) * x ^ k = ((a k : ℝ) * t ^ k) * (x / t) ^ k := by
      rw [div_pow, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ (pow_ne_zero _ htpos.ne')]
    rw [e]
    exact mul_le_mul_of_nonneg_right hk (by positivity)
  exact lt_one_of_bdd x hx _ (orbit_le_tsum x hx hs)

lemma R_le_one (t : ℝ) (ht : t ∈ Rset) : t ≤ 1 := by
  by_contra h
  push_neg at h
  have := claimA t ht 1 zero_le_one h 0
  simp [orbit] at this

lemma R_bdd : BddAbove Rset := ⟨1, fun t ht => R_le_one t ht⟩

lemma zero_in_R : (0 : ℝ) ∈ Rset := inR 0 le_rfl (fun n => by rw [orbit_zero]; norm_num)

lemma radius_eq : radius = sSup Rset := rfl

lemma step1 (x : ℝ) (hx : 0 ≤ x) (hxr : x < radius) : ∀ n, orbit x n < 1 := by
  rw [radius_eq] at hxr
  obtain ⟨t, ht, hxt⟩ := exists_lt_of_lt_csSup ⟨0, zero_in_R⟩ hxr
  exact claimA t ht x hx hxt

lemma radius_nonneg : 0 ≤ radius := le_csSup R_bdd zero_in_R

lemma step2 (m : ℕ) : orbit radius m < 1 := by
  by_contra h
  push_neg at h
  have h2 := escape radius radius_nonneg m h 1
  push_cast at h2
  rcases radius_nonneg.eq_or_lt with h0 | hpos
  · rw [← h0, orbit_zero] at h2; linarith
  have hev : ∀ᶠ x in nhds radius, 3 / 2 < orbit x (m + 1) :=
    (orbit_cont (m+1)).continuousAt.eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp hev
  set y := max (radius / 2) (radius - ε / 2) with hy
  have hy0 : 0 ≤ y := le_trans (by positivity) (le_max_left _ _)
  have hyr : y < radius := max_lt (by linarith) (by linarith)
  have hd : dist y radius < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor
    · have := le_max_right (radius / 2) (radius - ε / 2); linarith
    · linarith
  have := hP hd
  have := step1 y hy0 hyr (m + 1)
  linarith

lemma final : HasSum (fun k : ℕ => (a k : ℝ) * radius ^ k) 1 ∧
      Filter.Tendsto (orbit radius) Filter.atTop (nhds 1) := by
  have hr0 := radius_nonneg
  have hs := summable_of_lt radius hr0 step2
  have hbdd : BddAbove (Set.range (orbit radius)) := ⟨1, by rintro _ ⟨n, rfl⟩; exact (step2 n).le⟩
  set L := ⨆ n, orbit radius n with hL
  have htend : Filter.Tendsto (orbit radius) Filter.atTop (nhds L) :=
    tendsto_atTop_ciSup (orbit_mono radius hr0) hbdd
  have hle : ∀ n, orbit radius n ≤ L := fun n => le_ciSup hbdd n
  have hL1 : L ≤ 1 := ciSup_le (fun n => (step2 n).le)
  have hTL : ∑' k, (a k : ℝ) * radius ^ k = L := by
    apply le_antisymm
    · apply Real.tsum_le_of_sum_range_le (fun k => by positivity)
      intro n
      cases n with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact (orbit_nonneg _ hr0 0).trans (hle 0)
      | succ n => exact (partial_le_orbit radius hr0 n).trans (hle n)
    · exact ciSup_le (orbit_le_tsum radius hr0 hs)
  have hL : L = 1 := by
    by_contra hne
    have hlt : L < 1 := lt_of_le_of_ne hL1 hne
    have hL0 : 0 ≤ L := (orbit_nonneg _ hr0 0).trans (hle 0)
    set d := (L + 1) / 2 with hd
    have hd0 : 0 < d := by linarith
    have hd1 : d < 1 := by linarith
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < (d - L) * (1 - d) by nlinarith) hd1
    have hgM : L < d - d ^ (M + 2) / (1 - d) := by
      have h1 : d ^ (M + 2) ≤ d ^ M := pow_le_pow_of_le_one hd0.le hd1.le (by omega)
      have h2 : d ^ (M + 2) / (1 - d) < d - L := by
        rw [div_lt_iff₀ (by linarith)]; linarith
      linarith
    have hev : ∀ᶠ x in nhds radius, orbit x M < d - d ^ (M + 2) / (1 - d) :=
      (orbit_cont M).continuousAt.eventually (gt_mem_nhds (lt_of_le_of_lt (hle M) hgM))
    obtain ⟨ε, hε, hP⟩ := Metric.eventually_nhds_iff.mp hev
    set y := radius + ε / 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hdist : dist y radius < ε := by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hyM := (hP hdist).le
    have htr := trap y d hy0 hd0 hd1 M hyM
    have hall : ∀ n, orbit y n < 1 := by
      intro n
      have h1 := orbit_mono y hy0 (show n ≤ M + n by omega)
      have h2 := htr n
      have : 0 ≤ d ^ (M + n + 2) / (1 - d) := div_nonneg (by positivity) (by linarith)
      linarith
    have hyR := inR y hy0 hall
    have : y ≤ radius := le_csSup R_bdd hyR
    linarith
  refine ⟨?_, hL ▸ htend⟩
  rw [← hL, ← hTL]
  exact hs.hasSum

end OMA.A119471Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a119471.main := OMA.A119471Aux.final
