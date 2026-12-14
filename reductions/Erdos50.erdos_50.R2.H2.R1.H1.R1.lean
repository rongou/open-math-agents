import OMAReductions.R_Erdos50_erdos_50_R2_H2_R1

/-!
# Inverse distances from primes to totient thresholds

A finite positive derivative at x forces a positive limit for a sum over
completed crossings. Take the window [x-x/t,x) on products of primes at
most t. A pattern D below x contributes its reciprocal weight from time
p = max D through L = x/(x-r(D)), where r is its Euler product. Summing
over t ≤ N gives (L-p)/prod D for each completed crossing, up to rounding.
The total rounding error is bounded by the reciprocal Euler product.
The cost of unfinished crossings is bounded by N times the final window
mass. Both errors disappear after division by the sum of 1/(t M_t),
where M_t is the Euler product over all primes at most t.

Removing p gives a cofactor E whose Euler product u exceeds x. Put
z = u/(u-x). The completed crossing weighs (p-1)/((z-p) prod E).
There is at most one integer p strictly between z-1 and z. This separates
the arithmetic question about that candidate from the prime sum at
distances at least one. The latter sum can be restricted to z-p < p/K
for any fixed K > 0. Outside it the multiplier is at most K and the
cofactor lies in the right window at p. The sum of those right windows
is negligible by telescoping the inverse Euler product on the primes.

The two remaining arithmetic estimates are hypotheses of this reduction.
-/

-- Credit: @Eloitor


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos50.erdos_50.R2.H2.R1.H2.R1.lean (via LTS Wiki)
-- Adapted to include M = 1. In the lower sandwich the lone exception at
-- zero contributes at most 1/N. The finite distribution argument in the
-- source builds on @Genbox's Schoenberg proof and @sanchan's reduction.
namespace CrossingTransfer
open Finset Set Filter Topology
open scoped Classical

theorem pd_eq :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  ∀ (S : Set ℕ) (b : ℕ),
    S.partialDensity Set.univ b = (cnt S b : ℝ) / b := by
  intro cnt S b
  simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
  have h1 : S ∩ Set.Iio b = ↑((Finset.range b).filter (· ∈ S)) := by
    ext n; simp [and_comm]
  rw [h1, Set.ncard_coe_finset, Nat.ncard_Iio]

theorem hasDensity_iff :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  ∀ (S : Set ℕ) (d : ℝ),
    S.HasDensity d ↔ Tendsto (fun b => (cnt S b : ℝ) / b) atTop (𝓝 d) := by
  intro cnt S d
  have pd_eq (S : Set ℕ) (b : ℕ) : S.partialDensity Set.univ b = (cnt S b : ℝ) / b := @CrossingTransfer.pd_eq S b
  simp only [Set.HasDensity, pd_eq]

theorem cnt_succ :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  ∀ (S : Set ℕ) (n : ℕ),
    cnt S (n + 1) = cnt S n + (if n ∈ S then 1 else 0) := by
  intro cnt S n
  unfold cnt
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem cnt_le :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  ∀ (S : Set ℕ) (n : ℕ),
    cnt S n ≤ n := by
  intro cnt S n
  unfold cnt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem cnt_mono :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  ∀ {S T : Set ℕ} (_h : S ⊆ T) (n : ℕ),
    cnt S n ≤ cnt T n := by
  intro cnt S T h n
  unfold cnt
  exact Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h hx.2⟩)

theorem cnt_union_le :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  ∀ (S T : Set ℕ) (n : ℕ),
    cnt (S ∪ T) n ≤ cnt S n + cnt T n := by
  intro cnt S T n
  unfold cnt
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hx ⊢
  tauto

theorem cnt_split :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  ∀ (S X : Set ℕ) (n : ℕ),
    cnt S n = cnt (S ∩ X) n + cnt (S \ X) n := by
  intro cnt S X n
  unfold cnt
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, Set.mem_inter_iff,
      Set.mem_sdiff]; tauto
  · rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter, Set.mem_inter_iff, Set.mem_sdiff] at h1 h2; tauto

theorem period_mem_add_mul :
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N : ℕ} (_h : Per Y N) (n k : ℕ),
    n ∈ Y ↔ n + N * k ∈ Y := by
  intro Per Y N h n k
  induction k with
  | zero => simp
  | succ k ih => rw [ih, h (n + N * k)]; ring_nf

theorem period_mem_mod :
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N : ℕ} (_h : Per Y N) (n : ℕ),
    n ∈ Y ↔ n % N ∈ Y := by
  intro Per Y N h n
  have period_mem_add_mul {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n k : ℕ) : n ∈ Y ↔ n + N * k ∈ Y := @CrossingTransfer.period_mem_add_mul Y N h n k
  rw [period_mem_add_mul h (n % N) (n / N), Nat.mod_add_div]

theorem period_cnt_add :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N : ℕ} (_h : Per Y N) (n : ℕ),
    cnt Y (n + N) = cnt Y n + cnt Y N := by
  intro cnt Per Y N h n
  have cnt_succ (S : Set ℕ) (n : ℕ) : cnt S (n + 1) = cnt S n + (if n ∈ S then 1 else 0) := @CrossingTransfer.cnt_succ S n
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [show n + 1 + N = (n + N) + 1 by ring, cnt_succ, ih, cnt_succ]
    have := h n
    by_cases hn : n ∈ Y
    · rw [if_pos hn, if_pos (this.1 hn)]; omega
    · rw [if_neg hn, if_neg (fun h' => hn (this.2 h'))]; omega

theorem period_cnt_approx :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N : ℕ} (_h : Per Y N) (_hN : 0 < N) (n : ℕ),
    |(cnt Y n : ℝ) - n * (cnt Y N) / N| ≤ N := by
  intro cnt Per Y N h hN n
  have cnt_le (S : Set ℕ) (n : ℕ) : cnt S n ≤ n := @CrossingTransfer.cnt_le S n
  have period_cnt_add {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n : ℕ) : cnt Y (n + N) = cnt Y n + cnt Y N := @CrossingTransfer.period_cnt_add Y N h n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < N
    · have h1 : (cnt Y n : ℝ) ≤ n := by exact_mod_cast cnt_le Y n
      have h2 : (cnt Y N : ℝ) ≤ N := by exact_mod_cast cnt_le Y N
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      have h3 : (n : ℝ) * cnt Y N / N ≤ n := by
        rw [div_le_iff₀ hN']; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : (0 : ℝ) ≤ n * cnt Y N / N := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
      have h5 : (n : ℝ) ≤ N := by exact_mod_cast hn.le
      rw [abs_le]; constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (cnt Y n)]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      have := ih m (by omega)
      rw [period_cnt_add h]
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      have e : ((cnt Y m + cnt Y N : ℕ) : ℝ) - ((m + N : ℕ) : ℝ) * cnt Y N / N
          = (cnt Y m : ℝ) - m * cnt Y N / N := by
        push_cast; field_simp; ring
      rw [e]; exact this

theorem period_hasDensity :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N : ℕ} (_h : Per Y N) (_hN : 0 < N),
    Y.HasDensity ((cnt Y N : ℝ) / N) := by
  intro cnt Per Y N h hN
  have hasDensity_iff (S : Set ℕ) (d : ℝ) : S.HasDensity d ↔ Tendsto (fun b => (cnt S b : ℝ) / b) atTop (𝓝 d) := @CrossingTransfer.hasDensity_iff S d
  have period_cnt_approx {Y : Set ℕ} {N : ℕ} (h : Per Y N) (hN : 0 < N) (n : ℕ) : |(cnt Y n : ℝ) - n * (cnt Y N) / N| ≤ N := @CrossingTransfer.period_cnt_approx Y N h hN n
  rw [hasDensity_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n0, hn0⟩ := exists_nat_gt ((N : ℝ) / ε)
  refine ⟨n0 + 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn' : (N : ℝ) / ε < n := lt_of_lt_of_le hn0 (by exact_mod_cast (show n0 ≤ n by omega))
  rw [Real.dist_eq]
  have e : (cnt Y n : ℝ) / n - cnt Y N / N = ((cnt Y n : ℝ) - n * cnt Y N / N) / n := by
    field_simp
  rw [e, abs_div, abs_of_pos hnpos, div_lt_iff₀ hnpos]
  refine lt_of_le_of_lt (period_cnt_approx h hN n) ?_
  rwa [div_lt_iff₀ hε, mul_comm] at hn'

theorem density_unique {S : Set ℕ} {a b : ℝ} (ha : S.HasDensity a) (hb : S.HasDensity b) :
    a = b := tendsto_nhds_unique ha hb

theorem density_diff {S X : Set ℕ} {a b : ℝ} (ha : S.HasDensity a)
    (hb : (S ∩ X).HasDensity b) : (S \ X).HasDensity (a - b) := by
  rw [hasDensity_iff] at *
  refine (ha.sub hb).congr (fun n => ?_)
  rw [cnt_split S X n]; push_cast; ring

theorem period_cnt_dvd :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N p : ℕ} (_h : Per Y N) (_hN : 0 < N) (_hp : 0 < p) (_hc : Nat.Coprime p N),
    cnt (Y ∩ {n | p ∣ n}) (p * N) = cnt Y N := by
  intro cnt Per Y N p h hN hp hc
  have period_mem_mod {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n : ℕ) : n ∈ Y ↔ n % N ∈ Y := @CrossingTransfer.period_mem_mod Y N h n
  unfold cnt
  have e1 : (Finset.range (p * N)).filter (· ∈ Y ∩ {n | p ∣ n}) =
      ((Finset.range N).filter (fun k => p * k ∈ Y)).image (p * ·) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, k, rfl⟩
      exact ⟨k, ⟨by nlinarith, h2⟩, rfl⟩
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      exact ⟨by nlinarith, h2, dvd_mul_right _ _⟩
  refine Eq.trans (b := (((Finset.range N).filter (fun k => p * k ∈ Y)).image (p * ·)).card)
    (by convert congrArg Finset.card e1) ?_
  rw [Finset.card_image_of_injective _ (fun a b hab => by
    simpa [hp.ne'] using hab)]
  -- bijection k ↦ p*k % N
  have hinj : ∀ a ∈ Finset.range N, ∀ b ∈ Finset.range N, p * a % N = p * b % N → a = b := by
    intro a ha b hb hab
    simp only [Finset.mem_range] at ha hb
    have h1 : p * a ≡ p * b [MOD N] := hab
    have h2 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hc) h1
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h2
  have himg : (Finset.range N).image (fun k => p * k % N) = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; simp only [Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨k, -, rfl⟩ := hx; exact Nat.mod_lt _ hN
    · rw [Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)]
  apply Finset.card_nbij (fun k => p * k % N)
  · intro k hk
    have hk' := Finset.mem_filter.1 hk
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.mod_lt _ hN), (period_mem_mod h _).1 hk'.2⟩
  · intro a ha b hb hab
    have ha' := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
    have hb' := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    exact hinj a ha'.1 b hb'.1 hab
  · intro m hm
    have hm' := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
    have : m ∈ (Finset.range N).image (fun k => p * k % N) := by
      rw [himg]; exact hm'.1
    obtain ⟨k, hk, hkm⟩ := Finset.mem_image.1 this
    refine ⟨k, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hk, ?_⟩), hkm⟩
    rw [period_mem_mod h, hkm]; exact hm'.2

theorem period_inter_dvd :
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N p : ℕ} (_h : Per Y N),
    Per (Y ∩ {n | p ∣ n}) (p * N) := by
  intro Per Y N p h
  have period_mem_add_mul {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n k : ℕ) : n ∈ Y ↔ n + N * k ∈ Y := @CrossingTransfer.period_mem_add_mul Y N h n k
  intro n
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [period_mem_add_mul h n p, mul_comm N p, Nat.dvd_add_left (dvd_mul_right p N)]

theorem period_hasDensity_dvd :
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  ∀ {Y : Set ℕ} {N p : ℕ} (_h : Per Y N) (_hN : 0 < N) (_hp : 0 < p) (_hc : Nat.Coprime p N) {d : ℝ} (_hd : Y.HasDensity d),
    (Y ∩ {n | p ∣ n}).HasDensity (d / p) := by
  intro Per Y N p h hN hp hc d hd
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  have period_hasDensity {Y : Set ℕ} {N : ℕ} (h : Per Y N) (hN : 0 < N) : Y.HasDensity ((cnt Y N : ℝ) / N) := @CrossingTransfer.period_hasDensity Y N h hN
  have density_unique {S : Set ℕ} {a b : ℝ} (ha : S.HasDensity a) (hb : S.HasDensity b) : a = b := @CrossingTransfer.density_unique S a b ha hb
  have period_cnt_dvd {Y : Set ℕ} {N p : ℕ} (h : Per Y N) (hN : 0 < N) (hp : 0 < p) (hc : Nat.Coprime p N) : cnt (Y ∩ {n | p ∣ n}) (p * N) = cnt Y N := @CrossingTransfer.period_cnt_dvd Y N p h hN hp hc
  have period_inter_dvd {Y : Set ℕ} {N p : ℕ} (h : Per Y N) : Per (Y ∩ {n | p ∣ n}) (p * N) := @CrossingTransfer.period_inter_dvd Y N p h
  have e := density_unique hd (period_hasDensity h hN)
  have := period_hasDensity (period_inter_dvd (p := p) h) (Nat.mul_pos hp hN)
  rw [period_cnt_dvd h hN hp hc] at this
  convert this using 1
  rw [e]; push_cast; field_simp

theorem one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := by
  rcases Nat.eq_zero_or_pos p with h | h
  · simp [h]
  · have : (1 : ℝ) / p ≤ 1 := by
      rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h
    linarith

theorem g_nonneg :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  ∀ (D : Finset ℕ),
    0 ≤ g D := by
  intro g D
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  exact Finset.prod_nonneg fun p _ => one_sub_nonneg' p

theorem g_insert :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  ∀ {p : ℕ} {E : Finset ℕ} (_h : p ∉ E),
    g (insert p E) = (1 - 1 / (p : ℝ)) * g E := by
  intro g p E h
  unfold g; rw [Finset.prod_insert h]

theorem status_per :
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  ∀ (Q : Finset ℕ) (R : Finset ℕ → Prop),
    Per {n | R (status Q n)} (∏ p ∈ Q, p) := by
  intro Per status Q R n
  simp only [Set.mem_ofPred_eq]
  have : status Q (n + ∏ p ∈ Q, p) = status Q n := by
    unfold status
    refine Finset.filter_congr fun p hp => ?_
    exact Nat.dvd_add_left (Finset.dvd_prod_of_mem _ hp)
  rw [this]

theorem prod_pos_of_primes (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) : 0 < ∏ p ∈ Q, p :=
  Finset.prod_pos fun p hp => (hQ p hp).pos

theorem status_insert :
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  ∀ {p : ℕ} {Q : Finset ℕ} (n : ℕ),
    status (insert p Q) n = if p ∣ n then insert p (status Q n) else status Q n := by
  intro status p Q n
  unfold status; rw [Finset.filter_insert]

theorem density_status :
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ (Q : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime),
    ∀ D ⊆ Q, {n | status Q n = D}.HasDensity (w Q D) := by
  intro status w Q hQ
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  have density_diff {S X : Set ℕ} {a b : ℝ} (ha : S.HasDensity a) (hb : (S ∩ X).HasDensity b) : (S \ X).HasDensity (a - b) := @CrossingTransfer.density_diff S X a b ha hb
  have period_hasDensity_dvd {Y : Set ℕ} {N p : ℕ} (h : Per Y N) (hN : 0 < N) (hp : 0 < p) (hc : Nat.Coprime p N) {d : ℝ} (hd : Y.HasDensity d) : (Y ∩ {n | p ∣ n}).HasDensity (d / p) := @CrossingTransfer.period_hasDensity_dvd Y N p h hN hp hc d hd
  have status_per (Q : Finset ℕ) (R : Finset ℕ → Prop) : Per {n | R (status Q n)} (∏ p ∈ Q, p) := @CrossingTransfer.status_per Q R
  have prod_pos_of_primes (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) : 0 < ∏ p ∈ Q, p := @CrossingTransfer.prod_pos_of_primes Q hQ
  have status_insert {p : ℕ} {Q : Finset ℕ} (n : ℕ) : status (insert p Q) n = if p ∣ n then insert p (status Q n) else status Q n := @CrossingTransfer.status_insert p Q n
  induction Q using Finset.induction_on with
  | empty =>
    intro D hD
    rw [Finset.subset_empty] at hD
    subst hD
    have : {n | status ∅ n = (∅ : Finset ℕ)} = Set.univ := by
      ext n; simp [status]
    rw [this]
    simp [w]
  | insert p Q hpQ ih =>
    intro D hD
    have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have hQ' : ∀ q ∈ Q, q.Prime := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ Q, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hQ' q hq)).2 (fun h => hpQ (h ▸ hq))
    have hN := prod_pos_of_primes Q hQ'
    have hpS : ∀ n, p ∉ status Q n := fun n h => hpQ (Finset.mem_filter.1 h).1
    by_cases hpD : p ∈ D
    · have hE : D.erase p ⊆ Q := by
        intro x hx
        have := Finset.mem_erase.1 hx
        rcases Finset.mem_insert.1 (hD this.2) with h | h
        · exact absurd h this.1
        · exact h
      have hset : {n | status (insert p Q) n = D} =
          {n | status Q n = D.erase p} ∩ {n | p ∣ n} := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, status_insert]
        by_cases hn : p ∣ n
        · rw [if_pos hn]
          constructor
          · intro h; refine ⟨?_, hn⟩; rw [← h, Finset.erase_insert (hpS n)]
          · intro h; rw [h.1, Finset.insert_erase hpD]
        · rw [if_neg hn]
          constructor
          · intro h; exact absurd (h ▸ hpD) (hpS n)
          · intro h; exact absurd h.2 hn
      rw [hset]
      have := period_hasDensity_dvd (status_per Q (· = D.erase p)) hN hp.pos hcop (ih hQ' _ hE)
      convert this using 1
      unfold w
      rw [← Finset.mul_prod_erase D _ hpD]
      have : insert p Q \ D = Q \ D.erase p := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact absurd (h1 ▸ hpD) h2
          · exact ⟨h1, fun h => h2 h.2⟩
        · rintro ⟨h1, h2⟩
          refine ⟨Or.inr h1, fun h => h2 ⟨?_, h⟩⟩
          rintro rfl; exact hpQ h1
      rw [this]; ring
    · have hD' : D ⊆ Q := by
        intro x hx
        rcases Finset.mem_insert.1 (hD hx) with h | h
        · exact absurd (h ▸ hx) hpD
        · exact h
      have hset : {n | status (insert p Q) n = D} =
          {n | status Q n = D} \ {n | p ∣ n} := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, status_insert]
        by_cases hn : p ∣ n
        · rw [if_pos hn]
          constructor
          · intro h; exact absurd (h ▸ Finset.mem_insert_self p _) hpD
          · intro h; exact absurd hn h.2
        · rw [if_neg hn]; tauto
      rw [hset]
      have h1 := ih hQ' D hD'
      have h2 := period_hasDensity_dvd (status_per Q (· = D)) hN hp.pos hcop h1
      have := density_diff h1 h2
      convert this using 1
      unfold w
      have : insert p Q \ D = insert p (Q \ D) := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨h1 | h1, h2⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h1, h2⟩
        · rintro (h1 | ⟨h1, h2⟩)
          · exact ⟨Or.inl h1, h1 ▸ hpD⟩
          · exact ⟨Or.inr h1, h2⟩
      rw [this, Finset.prod_insert (fun h => hpQ (Finset.mem_sdiff.1 h).1)]
      ring

theorem density_pred :
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ (Q : Finset ℕ) (_hQ : ∀ p ∈ Q, p.Prime) (R : Finset ℕ → Prop),
    {n | R (status Q n)}.HasDensity (∑ D ∈ Q.powerset.filter R, w Q D) := by
  intro status w Q hQ R
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  have hasDensity_iff (S : Set ℕ) (d : ℝ) : S.HasDensity d ↔ Tendsto (fun b => (cnt S b : ℝ) / b) atTop (𝓝 d) := @CrossingTransfer.hasDensity_iff S d
  have density_status (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) : ∀ D ⊆ Q, {n | status Q n = D}.HasDensity (w Q D) := @CrossingTransfer.density_status Q hQ
  have hc : ∀ b, cnt {n | R (status Q n)} b =
      ∑ D ∈ Q.powerset.filter R, cnt {n | status Q n = D} b := by
    intro b
    unfold cnt
    rw [Finset.card_eq_sum_card_fiberwise (f := status Q) (t := Q.powerset.filter R)]
    · refine Finset.sum_congr rfl fun D hD => ?_
      congr 1
      ext n
      simp only [Finset.mem_filter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3 ▸ (Finset.mem_filter.1 hD).2⟩, h3⟩
    · intro n hn
      have hn' := (Finset.mem_filter.1 hn).2
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hn'⟩
  rw [hasDensity_iff]
  have := tendsto_finsetSum (Q.powerset.filter R) (fun D hD =>
    (hasDensity_iff _ _).1 (density_status Q hQ D (Finset.mem_powerset.1 (Finset.mem_filter.1 hD).1)))
  refine this.congr fun b => ?_
  rw [hc b]; push_cast; rw [Finset.sum_div]

theorem sum_w :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ (Q : Finset ℕ),
    ∑ D ∈ Q.powerset, w Q D = 1 := by
  intro w Q
  unfold w
  rw [← Finset.prod_add]
  simp

theorem phi_eq {n : ℕ} (_hn : n ≠ 0) :
    (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  push_cast at h
  simpa [one_div] using h

theorem QK_prime :
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  ∀ (K : ℕ),
    ∀ p ∈ QK K, p.Prime := by
  intro QK K
  exact fun _ hp => (Finset.mem_filter.1 hp).2

theorem prod_ge (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h0 := one_sub_nonneg' a
    have hy : 0 ≤ ∑ p ∈ s, 1 / (p : ℝ) := Finset.sum_nonneg fun p _ => by positivity
    have hx : 0 ≤ 1 / (a : ℝ) := by positivity
    have : (1 - 1 / (a : ℝ)) * (1 - ∑ p ∈ s, 1 / (p : ℝ)) ≤
        (1 - 1 / (a : ℝ)) * ∏ p ∈ s, (1 - 1 / (p : ℝ)) := mul_le_mul_of_nonneg_left ih h0
    nlinarith

theorem phi_split :
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  ∀ {n : ℕ} (_hn : n ≠ 0) (K : ℕ),
    (Nat.totient n : ℝ) = n * (g (status (QK K) n) *
          ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ))) := by
  intro status g QK n hn K
  have phi_eq {n : ℕ} (_hn : n ≠ 0) : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := @CrossingTransfer.phi_eq n _hn
  rw [phi_eq hn, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p ≤ K)]
  congr 2
  unfold g status QK
  congr 1
  ext p
  simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨⟨by omega, h1⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h2, h3, hn⟩, by omega⟩

theorem lower_incl :
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  ∀ {n : ℕ} (_hn : n ≠ 0) (K : ℕ) {c : ℝ} (_h : g (status (QK K) n) < c),
    (Nat.totient n : ℝ) < c * n := by
  intro status g QK n hn K c h
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  have g_nonneg (D : Finset ℕ) : 0 ≤ g D := @CrossingTransfer.g_nonneg D
  have phi_split {n : ℕ} (hn : n ≠ 0) (K : ℕ) : (Nat.totient n : ℝ) = n * (g (status (QK K) n) *
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ))) := @CrossingTransfer.phi_split n hn K
  rw [phi_split hn K]
  have hR : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ)) ≤ 1 :=
    Finset.prod_le_one (fun p _ => one_sub_nonneg' p) (fun p _ => by
      have : 0 ≤ 1 / (p : ℝ) := by positivity
      linarith)
  have hR0 : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ)) :=
    Finset.prod_nonneg fun p _ => one_sub_nonneg' p
  have hg := g_nonneg (status (QK K) n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have : g (status (QK K) n) * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K),
      (1 - 1 / (p : ℝ)) < c := by nlinarith
  nlinarith

theorem tail_sq (K : ℕ) (hK : 1 ≤ K) (N : ℕ) :
    ∑ m ∈ (Finset.range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := by
  have key : ∀ j : ℕ, ∑ m ∈ (Finset.range (j + K + 1)).filter (fun m => ¬ m ≤ K),
      1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) - 1 / ((j + K : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero =>
      have : (Finset.range (0 + K + 1)).filter (fun m => ¬ m ≤ K) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro m hm; simp only [Finset.mem_range] at hm; omega
      rw [this]; simp
    | succ j ih =>
      rw [show j + 1 + K + 1 = (j + K + 1) + 1 by ring, Finset.range_add_one,
        Finset.filter_insert, if_pos (by omega),
        Finset.sum_insert (by simp)]
      have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
      have hjK : (0 : ℝ) < (j + K : ℕ) := by push_cast; positivity
      have e : 1 / (((j + K + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / ((j + K : ℕ) : ℝ) - 1 / ((j + 1 + K : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  have hsub : (Finset.range N).filter (fun m => ¬ m ≤ K) ⊆
      (Finset.range (N + K + 1)).filter (fun m => ¬ m ≤ K) :=
    Finset.filter_subset_filter _ (Finset.range_subset_range.2 (by omega))
  calc _ ≤ ∑ m ∈ (Finset.range (N + K + 1)).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / (K : ℝ) - 1 / ((N + K : ℕ) : ℝ) := key N
    _ ≤ 1 / (K : ℝ) := by
        have : (0 : ℝ) ≤ 1 / ((N + K : ℕ) : ℝ) := by positivity
        linarith

theorem card_mult_le (p N : ℕ) (hp : 0 < p) :
    (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) ≤ N / p := by
  have h : (Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0) ⊆
      (Finset.Icc 1 (N / p)).image (p * ·) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, ⟨k, rfl⟩, hn0⟩ := hn
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨k, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos k with h | h
      · simp [h] at hn0
      · exact h
    · rw [Nat.le_div_iff_mul_le hp]; linarith
  have h1 := Finset.card_le_card h
  have h2 := Finset.card_image_le (s := Finset.Icc 1 (N / p)) (f := (p * ·))
  simp only [Nat.card_Icc, add_tsub_cancel_right] at h2
  have h3 : ((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card ≤ N / p := h1.trans h2
  calc (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) ≤ ((N / p : ℕ) : ℝ) := by
        exact_mod_cast h3
    _ ≤ N / p := Nat.cast_div_le

theorem sum_hK :
  let hK (K n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  ∀ (K N : ℕ) (_hK1 : 1 ≤ K),
    ∑ n ∈ Finset.range N, hK K n ≤ N / K := by
  intro hK K N hK1
  have tail_sq (K : ℕ) (hK : 1 ≤ K) (N : ℕ) : ∑ m ∈ (Finset.range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 ≤ 1 / (K : ℝ) := @CrossingTransfer.tail_sq K hK N
  have card_mult_le (p N : ℕ) (hp : 0 < p) : (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) ≤ N / p := @CrossingTransfer.card_mult_le p N hp
  have e1 : ∀ n ∈ Finset.range N, hK K n = ∑ p ∈ Finset.range N,
      if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0 := by
    intro n hn
    rw [← Finset.sum_filter]
    unfold hK
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hn ⊢
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero h3) h2) hn, ⟨h1, h4⟩, h2, h3⟩
    · rintro ⟨_, ⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have e2 : ∀ p ∈ Finset.range N, (∑ n ∈ Finset.range N,
      if (p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0) then 1 / (p : ℝ) else 0) ≤
      if ¬ p ≤ K then N * (1 / (p : ℝ) ^ 2) else 0 := by
    intro p _
    by_cases hp : p.Prime ∧ ¬ p ≤ K
    · have hiff : ∀ n, ((p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0)) ↔ (p ∣ n ∧ n ≠ 0) :=
        fun n => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
      rw [if_pos hp.2, Finset.sum_congr rfl (fun n _ => if_congr (hiff n) rfl rfl),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have := card_mult_le p N hp.1.pos
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1.pos
      calc (((Finset.range N).filter (fun n => p ∣ n ∧ n ≠ 0)).card : ℝ) * (1 / p)
          ≤ (N / p) * (1 / p) := mul_le_mul_of_nonneg_right this (by positivity)
        _ = N * (1 / (p : ℝ) ^ 2) := by field_simp
    · have : ∀ n, ¬ ((p.Prime ∧ ¬ p ≤ K) ∧ (p ∣ n ∧ n ≠ 0)) := fun n h => hp h.1
      simp only [this, if_false, Finset.sum_const_zero]
      split_ifs <;> positivity
  calc _ ≤ ∑ p ∈ Finset.range N, (if ¬ p ≤ K then N * (1 / (p : ℝ) ^ 2) else 0) :=
        Finset.sum_le_sum e2
    _ = N * ∑ m ∈ (Finset.range N).filter (fun m => ¬ m ≤ K), 1 / (m : ℝ) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ N * (1 / K) := mul_le_mul_of_nonneg_left (tail_sq K hK1 N) (by positivity)
    _ = N / K := by ring

theorem cnt_bad :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let hK (K n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  ∀ (K N : ℕ) (_hK1 : 1 ≤ K) {δ : ℝ} (_hδ : 0 < δ),
    (cnt {n | δ < hK K n} N : ℝ) ≤ N / (K * δ) := by
  intro cnt hK K N hK1 δ hδ
  have sum_hK (K N : ℕ) (hK1 : 1 ≤ K) : ∑ n ∈ Finset.range N, hK K n ≤ N / K := @CrossingTransfer.sum_hK K N hK1
  have hnn : ∀ n, 0 ≤ hK K n := fun n => Finset.sum_nonneg fun p _ => by positivity
  have h1 : (cnt {n | δ < hK K n} N : ℝ) * δ ≤ ∑ n ∈ Finset.range N, hK K n := by
    unfold cnt
    calc (((Finset.range N).filter (· ∈ {n | δ < hK K n})).card : ℝ) * δ
        = ∑ n ∈ (Finset.range N).filter (· ∈ {n | δ < hK K n}), δ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ (Finset.range N).filter (· ∈ {n | δ < hK K n}), hK K n :=
          Finset.sum_le_sum fun n hn => (Finset.mem_filter.1 hn).2.le
      _ ≤ ∑ n ∈ Finset.range N, hK K n :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hnn n)
  have h2 := sum_hK K N hK1
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK1
  have h3 : (cnt {n | δ < hK K n} N : ℝ) * δ ≤ N / K := h1.trans h2
  rw [le_div_iff₀ hK'] at h3
  rw [le_div_iff₀ (by positivity)]
  calc (cnt {n | δ < hK K n} N : ℝ) * (K * δ) = cnt {n | δ < hK K n} N * δ * K := by ring
    _ ≤ N := h3

theorem finiteCDF_density :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {M : ℕ} (_hM : 0<M) (K : ℕ) (c : ℝ),
    {n : ℕ | n.Coprime M ∧ g (status (QK K) n)<c}.HasDensity (finiteCDF M K c) := by
  intro cnt status g QK finiteCDF M hM K c
  let Per (Y : Set ℕ) (N : ℕ) : Prop := ∀ n, n ∈ Y ↔ n + N ∈ Y
  have period_mem_add_mul {Y : Set ℕ} {N : ℕ} (h : Per Y N) (n k : ℕ) : n ∈ Y ↔ n + N * k ∈ Y := @CrossingTransfer.period_mem_add_mul Y N h n k
  have period_hasDensity {Y : Set ℕ} {N : ℕ} (h : Per Y N) (hN : 0 < N) : Y.HasDensity ((cnt Y N : ℝ) / N) := @CrossingTransfer.period_hasDensity Y N h hN
  have status_per (Q : Finset ℕ) (R : Finset ℕ → Prop) : Per {n | R (status Q n)} (∏ p ∈ Q, p) := @CrossingTransfer.status_per Q R
  have prod_pos_of_primes (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) : 0 < ∏ p ∈ Q, p := @CrossingTransfer.prod_pos_of_primes Q hQ
  have QK_prime (K : ℕ) : ∀ p ∈ QK K, p.Prime := @CrossingTransfer.QK_prime K
  let P := ∏ p ∈ QK K,p
  have pos := prod_pos_of_primes (QK K) (QK_prime K)
  apply period_hasDensity (N:=M*P) _ (Nat.mul_pos hM pos)
  intro n
  have per := status_per (QK K) (fun d => g d<c)
  have hh := period_mem_add_mul per n M
  have hg : g (status (QK K) n)<c ↔ g (status (QK K) (n+M*P))<c := by
    simpa [P,Nat.mul_comm] using hh
  have cop : (n+M*P).Coprime M ↔ n.Coprime M := by
    rw [Nat.mul_comm M P,Nat.coprime_add_mul_right_left]
  exact and_congr cop.symm hg

theorem between_truncation :
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let hK (K n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  ∀ {n : ℕ} (_hn : n≠0) (K : ℕ),
    let F := g (status (QK K) n)
        let x := (n.totient:ℝ)/n
        x ≤ F ∧ F ≤ x+hK K n := by
  intro status g hK QK n hn K
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  have g_nonneg (D : Finset ℕ) : 0 ≤ g D := @CrossingTransfer.g_nonneg D
  have prod_ge (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := @CrossingTransfer.prod_ge s
  have phi_split {n : ℕ} (hn : n ≠ 0) (K : ℕ) : (Nat.totient n : ℝ) = n * (g (status (QK K) n) *
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), (1 - 1 / (p : ℝ))) := @CrossingTransfer.phi_split n hn K
  let F := g (status (QK K) n)
  let T := n.primeFactors.filter fun p => ¬ p≤K
  let G := ∏ p ∈ T,(1-1/(p:ℝ))
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn
  have ratio : (n.totient:ℝ)/n=F*G := by rw [phi_split hn K]; dsimp [F,G,T]; field_simp
  have Fpos := g_nonneg (status (QK K) n)
  have Fone : F≤1 := Finset.prod_le_one (fun p _ => one_sub_nonneg' p) (fun p _ => sub_le_self _ (by positivity))
  have Gone : G≤1 := Finset.prod_le_one (fun p _ => one_sub_nonneg' p) (fun p _ => sub_le_self _ (by positivity))
  have Glow : 1-hK K n≤G := prod_ge T
  have hpos : 0≤hK K n := Finset.sum_nonneg (fun p _ => by positivity)
  change _ ≤ F ∧ F ≤ _
  rw [ratio]
  constructor
  · exact (mul_le_mul_of_nonneg_left Gone Fpos).trans_eq (mul_one F)
  · have h := mul_le_mul_of_nonneg_left Glow Fpos
    have hh := mul_le_mul_of_nonneg_right Fone hpos
    nlinarith only [h, hh]

theorem finite_sandwich :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {M K : ℕ} (_hM : 0 < M) (_hkpos : 1 ≤ K) {c η f : ℝ} (_heta : 0<η) (_hf : {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity f),
    finiteCDF M K c ≤ f ∧ f ≤ finiteCDF M K (c+η)+1/(K*η) := by
  intro cnt status g QK finiteCDF M K hM hkpos c η f heta hf
  let hK (K n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  have hasDensity_iff (S : Set ℕ) (d : ℝ) : S.HasDensity d ↔ Tendsto (fun b => (cnt S b : ℝ) / b) atTop (𝓝 d) := @CrossingTransfer.hasDensity_iff S d
  have cnt_mono {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) : cnt S n ≤ cnt T n := @CrossingTransfer.cnt_mono S T h n
  have cnt_union_le (S T : Set ℕ) (n : ℕ) : cnt (S ∪ T) n ≤ cnt S n + cnt T n := @CrossingTransfer.cnt_union_le S T n
  have lower_incl {n : ℕ} (hn : n ≠ 0) (K : ℕ) {c : ℝ} (h : g (status (QK K) n) < c) : (Nat.totient n : ℝ) < c * n := @CrossingTransfer.lower_incl n hn K c h
  have cnt_bad (K N : ℕ) (hK1 : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ) : (cnt {n | δ < hK K n} N : ℝ) ≤ N / (K * δ) := @CrossingTransfer.cnt_bad K N hK1 δ hδ
  have finiteCDF_density {M : ℕ} (hM : 0<M) (K : ℕ) (c : ℝ) : {n : ℕ | n.Coprime M ∧ g (status (QK K) n)<c}.HasDensity (finiteCDF M K c) := @CrossingTransfer.finiteCDF_density M hM K c
  have between_truncation {n : ℕ} (hn : n≠0) (K : ℕ) : let F := g (status (QK K) n)
      let x := (n.totient:ℝ)/n
      x ≤ F ∧ F ≤ x+hK K n := @CrossingTransfer.between_truncation n hn K
  let S (t : ℝ) := {n : ℕ | n.Coprime M ∧ g (status (QK K) n)<t}
  let T := {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}
  have finD (t) : (S t).HasDensity (finiteCDF M K t) := finiteCDF_density (by omega) K t
  have good : S c ⊆ T ∪ {0} := by
    intro n hn
    obtain ⟨cop,small⟩ := hn
    by_cases nz : n=0
    · exact Or.inr nz
    exact Or.inl ⟨cop,lower_incl nz K small⟩
  have upper : T ⊆ (S (c+η)) ∪ {n | η<hK K n} := by
    intro n hn
    obtain ⟨cop,small⟩ := hn
    by_cases bad : η<hK K n
    · exact Or.inr bad
    · left
      refine ⟨cop,?_⟩
      have nz : n≠0 := by rintro rfl; simp at small
      have pn : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero nz
      have hs := (div_lt_iff₀ pn).mpr small
      linarith [(between_truncation nz K).2, le_of_not_gt bad]
  constructor
  · have lim := ((hasDensity_iff _ _).mp hf).add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at lim
    apply le_of_tendsto_of_tendsto' ((hasDensity_iff _ _).mp (finD c)) lim
    intro N
    have single : cnt {0} N ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro i hi j hj
      simp only [Finset.mem_filter, Set.mem_singleton_iff] at hi hj
      exact hi.2.trans hj.2.symm
    have bound := (cnt_mono good N).trans ((cnt_union_le T {0} N).trans (Nat.add_le_add_left single _))
    change (cnt (S c) N : ℝ) / N ≤ (cnt T N : ℝ) / N + 1 / N
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast bound) (by positivity)
  · apply le_of_tendsto_of_tendsto ((hasDensity_iff _ _).mp hf)
      (((hasDensity_iff _ _).mp (finD (c+η))).add (tendsto_const_nhds (x:=1/((K:ℝ)*η))))
    filter_upwards [eventually_gt_atTop 0] with N hN
    have pn : (0:ℝ)<N := by exact_mod_cast hN
    have count := (cnt_mono upper N).trans (cnt_union_le _ _ N)
    have count' : (cnt T N:ℝ) ≤ cnt (S (c+η)) N + (cnt {n | η<hK K n} N:ℝ) := by exact_mod_cast count
    have err := cnt_bad K N hkpos heta
    change (cnt T N:ℝ) / N ≤ _ + 1/((K:ℝ)*η)
    calc
      _ ≤ ((cnt (S (c+η)) N:ℝ)+(N:ℝ)/((K:ℝ)*η))/N :=
        div_le_div_of_nonneg_right (count'.trans (add_le_add_right err _)) pn.le
      _ = _ := by rw [add_div]; field_simp

theorem scaled_increment {f : ℝ → ℝ} {x y : ℝ} (hd : HasDerivAt f y x)
    (z : ℕ → ℝ) (s : ℝ) (hz : Tendsto z atTop (𝓝 0))
    (hs : Tendsto (fun n : ℕ => (n:ℝ)*z n) atTop (𝓝 s)) :
    Tendsto (fun n : ℕ => (n:ℝ)*(f (x+z n)-f x)) atTop (𝓝 (s*y)) := by
  classical
  let slope := Function.update (fun a => (f a-f x)/(a-x)) x y
  have near : Tendsto (fun n => x+z n) atTop (𝓝 x) := by simpa using tendsto_const_nhds.add hz
  have cont : ContinuousAt slope x := hd.continuousAt_div
  have ss : Tendsto (fun n => slope (x+z n)) atTop (𝓝 y) := by
    simpa [slope,Function.comp_def] using cont.tendsto.comp near
  apply (hs.mul ss).congr'
  filter_upwards with n
  by_cases h : z n=0
  · simp [h]
  · have ne : x+z n ≠ x := by intro he; apply h; linarith
    change ((n:ℝ)*z n)*slope (x+z n)=_
    simp only [slope,Function.update_of_ne ne,add_sub_cancel_left]
    field_simp

theorem finite_tangent :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {x y δ : ℝ} {M : ℕ} (_hm : 0<M) (_hδ : 0<δ) (f : ℝ → ℝ) (_dens : ∀ c ∈ Icc (x-δ) (x+δ),
      {k : ℕ | k.Coprime M ∧ (k.totient:ℝ)<c*k}.HasDensity (f c)) (_hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x) (a : ℝ),
    Tendsto (fun n : ℕ => (n:ℝ)*(finiteCDF M (n^4) (x+a/(n:ℝ))-f x))
          atTop (𝓝 (a*y)) := by
  intro cnt status g QK finiteCDF x y δ M hm hδ f dens hd a
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  have finite_sandwich {M K : ℕ} (hM : 0 < M) (hkpos : 1 ≤ K) {c η f : ℝ} (heta : 0<η) (hf : {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity f) : finiteCDF M K c ≤ f ∧ f ≤ finiteCDF M K (c+η)+1/(K*η) := @CrossingTransfer.finite_sandwich M K hM hkpos c η f heta hf
  have scaled_increment {f : ℝ → ℝ} {x y : ℝ} (hd : HasDerivAt f y x) (z : ℕ → ℝ) (s : ℝ) (hz : Tendsto z atTop (𝓝 0)) (hs : Tendsto (fun n : ℕ => (n:ℝ)*z n) atTop (𝓝 s)) : Tendsto (fun n : ℕ => (n:ℝ)*(f (x+z n)-f x)) atTop (𝓝 (s*y)) := @CrossingTransfer.scaled_increment f x y hd z s hz hs
  have nb : Icc (x-δ) (x+δ) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  have diff := hd.hasDerivAt nb
  let h (n : ℕ) := (1:ℝ)/n
  have hz : Tendsto h atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  let z (n : ℕ) := a*h n
  let w (n : ℕ) := z n-(h n)^2
  have z0 : Tendsto z atTop (𝓝 0) := by simpa [z] using (tendsto_const_nhds (x:=a)).mul hz
  have w0 : Tendsto w atTop (𝓝 0) := by simpa [w] using z0.sub (hz.pow 2)
  have idz : ∀ᶠ (n : ℕ) in atTop, (n:ℝ)*z n=a := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp [z,h]; field_simp
  have idw : ∀ᶠ (n : ℕ) in atTop, (n:ℝ)*w n=a-h n := by
    filter_upwards [eventually_gt_atTop 0,idz] with n hn he
    rw [show w n=z n-h n^2 from rfl,mul_sub,he]
    dsimp [h]; field_simp
  have z1 : Tendsto (fun n : ℕ => (n:ℝ)*z n) atTop (𝓝 a) := tendsto_const_nhds.congr' (idz.mono fun _ e => e.symm)
  have w1 : Tendsto (fun n : ℕ => (n:ℝ)*w n) atTop (𝓝 a) := by
    apply Tendsto.congr' (idw.mono fun _ e => e.symm)
    simpa using (tendsto_const_nhds (x:=a)).sub hz
  have ult := scaled_increment diff z a z0 z1
  have llt := scaled_increment diff w a w0 w1
  have llim : Tendsto (fun n : ℕ => (n:ℝ)*(f (x+w n)-f x)-h n) atTop (𝓝 (a*y)) := by
    simpa using llt.sub hz
  have zn : ∀ᶠ n in atTop, x+z n ∈ Icc (x-δ) (x+δ) :=
    (show Tendsto (fun n => x+z n) atTop (𝓝 x) by simpa using tendsto_const_nhds.add z0) nb
  have wn : ∀ᶠ n in atTop, x+w n ∈ Icc (x-δ) (x+δ) :=
    (show Tendsto (fun n => x+w n) atTop (𝓝 x) by simpa using tendsto_const_nhds.add w0) nb
  have eqz (n : ℕ) : a/(n:ℝ)=z n := by simp [z,h,div_eq_mul_inv]
  simp_rw [eqz]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' llim ult
  · filter_upwards [wn,eventually_gt_atTop 0] with n hwin hn
    have hpos : (0:ℝ)<h n := by dsimp [h]; positivity
    have hk : 1 ≤ n^4 := Nat.one_le_pow _ _ (by omega)
    have hl := (finite_sandwich hm hk (sq_pos_of_pos hpos) (dens _ hwin)).2
    rw [show x+w n+h n^2=x+z n by dsimp [w]; ring] at hl
    have err : (n:ℝ)*(1/((n^4:ℕ)*(h n)^2 : ℝ))=h n := by
      dsimp [h]; push_cast; field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n),err]
  · filter_upwards [zn,eventually_gt_atTop 0] with n hzn hn
    have hk : 1 ≤ n^4 := Nat.one_le_pow _ _ (by omega)
    have hu := (finite_sandwich hm hk (η:=1) (by norm_num) (dens _ hzn)).1
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hu _) (Nat.cast_nonneg _)

theorem bounded_products_closed :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  ∀ (k : ℕ) (S : Set ℕ) (_pr : ∀ p∈S,Nat.Prime p),
    IsClosed {x : ℝ | ∃ D : Finset ℕ, (D:Set ℕ) ⊆ S ∧ D.card ≤ k ∧ g D=x} := by
  intro g k S pr
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  have g_insert {p : ℕ} {E : Finset ℕ} (h : p ∉ E) : g (insert p E) = (1 - 1 / (p : ℝ)) * g E := @CrossingTransfer.g_insert p E h
  have prod_ge (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := @CrossingTransfer.prod_ge s
  induction k generalizing S with
  | zero =>
    have e : {x : ℝ | ∃ D : Finset ℕ, (D:Set ℕ) ⊆ S ∧ D.card ≤ 0 ∧ g D=x} = {1} := by
      ext x; constructor
      · rintro ⟨D,hS,hk,rfl⟩
        have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
        simp [he,g]
      · rintro (rfl : x=1); exact ⟨∅,by simp,by simp,by simp [g]⟩
    rw [e]; exact isClosed_singleton
  | succ k IH =>
    rw [←isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro x hx
    let E := {y : ℝ | ∃ D : Finset ℕ, (D:Set ℕ) ⊆ S ∧ D.card ≤ k+1 ∧ g D=y}
    change x ∉ E at hx
    change ∀ᶠ y in 𝓝 x,y ∉ E
    have nx : x≠1 := by rintro rfl; exact hx ⟨∅,by simp,by simp,by simp [g]⟩
    by_cases hlt : x<1
    · obtain ⟨B,hB⟩ := exists_nat_gt ((2*((k:ℝ)+1))/(1-x))
      have hBx : 0<(B:ℝ) := (by positivity : 0<2*((k:ℝ)+1)/(1-x)).trans hB
      have cutoff : ((k:ℝ)+1)/B < (1-x)/2 := by
        have h' := (div_lt_iff₀ (by linarith : 0<1-x)).mp hB
        rw [div_lt_iff₀ hBx]; linarith
      let small := (Finset.range (B+1)).filter fun p => p∈S
      have avoid (p) (hp : p∈small) :
          ∀ᶠ y in 𝓝 x, ¬ ∃ D : Finset ℕ, (D:Set ℕ)⊆S \ {p} ∧ D.card≤k ∧
            g D=y/(1-1/(p:ℝ)) := by
        have pm := (Finset.mem_filter.mp hp).2
        have pos : 0<1-1/(p:ℝ) := by
          have hp' : (1:ℝ)<p := by exact_mod_cast (pr p pm).one_lt
          exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hp')
        let F := {z : ℝ | ∃ D : Finset ℕ, (D:Set ℕ)⊆S \ {p} ∧ D.card≤k ∧ g D=z}
        have cls : IsClosed F := IH (S \ {p}) (fun q hq => pr q hq.1)
        have out : x/(1-1/(p:ℝ)) ∉ F := by
          rintro ⟨D,hD,hcard,he⟩
          have absent : p∉D := fun h => (hD h).2 rfl
          apply hx
          refine ⟨insert p D,?_,by rw [Finset.card_insert_of_notMem absent]; omega,?_⟩
          · intro q hq; rcases Finset.mem_insert.mp hq with rfl | h
            · exact pm
            · exact (hD h).1
          · rw [g_insert absent,he]; field_simp
        have near : Tendsto (fun y : ℝ => y/(1-1/(p:ℝ))) (𝓝 x) (𝓝 (x/(1-1/(p:ℝ)))) := continuousAt_id.div_const _
        exact near (cls.isOpen_compl.mem_nhds out)
      filter_upwards [(Filter.eventually_all_finset _).mpr avoid,
        (gt_mem_nhds (show x<(1+x)/2 by linarith))] with y hide hy
      rintro ⟨D,hD,hcard,he⟩
      by_cases has : ∃ p∈D,p≤B
      · obtain ⟨p,mem,hpB⟩ := has
        have ps : p∈small := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hD mem⟩
        apply hide p ps
        refine ⟨D.erase p,?_,?_,?_⟩
        · intro q hq; have hpq := Finset.mem_erase.mp hq; exact ⟨hD hpq.2,hpq.1⟩
        · rw [Finset.card_erase_of_mem mem]; omega
        · have pos : 0<1-1/(p:ℝ) := by
            have hp' : (1:ℝ)<p := by exact_mod_cast lt_of_lt_of_le Nat.one_lt_two (pr p (hD mem)).two_le
            exact sub_pos.mpr ((div_lt_one (by positivity)).mpr hp')
          have hz := g_insert (Finset.notMem_erase p D)
          rw [Finset.insert_erase mem,he] at hz
          field_simp; linarith
      · have large (p) (hp : p∈D) : (B:ℝ)<p := by exact_mod_cast (by by_contra! h; exact has ⟨p,hp,h⟩ : B<p)
        have sum : (∑ p ∈ D,1/(p:ℝ)) ≤ ((k:ℝ)+1)/B := calc
          _ ≤ ∑ _p ∈ D,1/(B:ℝ) := Finset.sum_le_sum (fun p hp => one_div_le_one_div_of_le hBx (large p hp).le)
          _ ≤ _ := by simp only [Finset.sum_const,nsmul_eq_mul]; rw [mul_one_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hBx.le
        have ge : 1-∑ p ∈ D,1/(p:ℝ) ≤ g D := prod_ge D
        rw [he] at ge
        linarith
    · have hx1 : 1<x := lt_of_le_of_ne (le_of_not_gt hlt) nx.symm
      filter_upwards [lt_mem_nhds hx1] with y hy
      rintro ⟨D,_,_,he⟩
      have le1 : g D ≤ 1 := Finset.prod_le_one (fun p _ => one_sub_nonneg' p) (fun p _ => sub_le_self _ (by positivity))
      linarith

theorem many_factors_near :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  ∀ {x : ℝ} (_nonratio : ¬ ∃ n : ℕ, 0<n ∧ x=(n.totient:ℝ)/n) (k : ℕ),
    ∃ η>0, ∀ D : Finset ℕ, (∀ p∈D,Nat.Prime p) → |g D-x|<η → k<D.card := by
  intro g x nonratio k
  have phi_eq {n : ℕ} (_hn : n ≠ 0) : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := @CrossingTransfer.phi_eq n _hn
  have bounded_products_closed (k : ℕ) (S : Set ℕ) (pr : ∀ p∈S,Nat.Prime p) : IsClosed {x : ℝ | ∃ D : Finset ℕ, (D:Set ℕ) ⊆ S ∧ D.card ≤ k ∧ g D=x} := @CrossingTransfer.bounded_products_closed k S pr
  let S := {p : ℕ | p.Prime}
  let F := {y : ℝ | ∃ D : Finset ℕ, (D:Set ℕ) ⊆ S ∧ D.card ≤ k ∧ g D=y}
  have closed : IsClosed F := bounded_products_closed k S (fun _ h => h)
  have out : x∉F := by
    rintro ⟨D,pr,_,he⟩
    let d := ∏ p ∈ D,p
    have pp : ∀ p∈D,Nat.Prime p := fun p h => pr h
    have pos : 0<d := Finset.prod_pos (fun p hp => (pp p hp).pos)
    have fac : d.primeFactors=D := Nat.primeFactors_prod pp
    apply nonratio
    refine ⟨d,pos,?_⟩
    rw [←he,phi_eq pos.ne',fac]
    dsimp [g]
    field_simp
  obtain ⟨η,hη,sub⟩ := Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds out)
  refine ⟨η,hη,?_⟩
  intro D pr near
  by_contra! card
  have mem : g D ∈ Metric.ball x η := by simpa [Real.dist_eq] using near
  exact sub mem ⟨D,fun p hp => pr p hp,card,rfl⟩

theorem coprime_status :
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  ∀ {M K n : ℕ} (_hM : 0<M) (_hK : M≤K),
    n.Coprime M ↔ ∀ p∈status (QK K) n, ¬p∣M := by
  intro status QK M K n hM hK
  have QK_prime (K : ℕ) : ∀ p ∈ QK K, p.Prime := @CrossingTransfer.QK_prime K
  constructor
  · intro h p hp hm
    obtain ⟨hq,pn⟩ := mem_filter.mp hp
    exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,QK_prime K p hq,pn,hm⟩) h
  · intro h
    by_contra nc
    obtain ⟨p,pr,pn,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp nc
    apply h p _ pm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_dvd hM pm; omega),pr⟩,pn⟩

theorem finiteCDF_eq_weights :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {M K : ℕ} (_hM : 0<M) (_hK : M≤K) (c : ℝ),
    finiteCDF M K c =
        ∑ D ∈ (QK K).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧ g D<c),w (QK K) D := by
  intro cnt status g w QK finiteCDF M K hM hK c
  have density_unique {S : Set ℕ} {a b : ℝ} (ha : S.HasDensity a) (hb : S.HasDensity b) : a = b := @CrossingTransfer.density_unique S a b ha hb
  have density_pred (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) (R : Finset ℕ → Prop) : {n | R (status Q n)}.HasDensity (∑ D ∈ Q.powerset.filter R, w Q D) := @CrossingTransfer.density_pred Q hQ R
  have QK_prime (K : ℕ) : ∀ p ∈ QK K, p.Prime := @CrossingTransfer.QK_prime K
  have finiteCDF_density {M : ℕ} (hM : 0<M) (K : ℕ) (c : ℝ) : {n : ℕ | n.Coprime M ∧ g (status (QK K) n)<c}.HasDensity (finiteCDF M K c) := @CrossingTransfer.finiteCDF_density M hM K c
  have coprime_status {M K n : ℕ} (hM : 0<M) (hK : M≤K) : n.Coprime M ↔ ∀ p∈status (QK K) n, ¬p∣M := @CrossingTransfer.coprime_status M K n hM hK
  let R (D : Finset ℕ) := (∀ p∈D,¬p∣M) ∧ g D<c
  have hh := density_pred (QK K) (QK_prime K) R
  apply density_unique (finiteCDF_density hM K c)
  convert hh using 1
  · ext n; exact and_congr (coprime_status hM hK) Iff.rfl
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext D; simp [R]

theorem weight_product :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ (Q : Finset ℕ) (z : ℕ → ℝ),
    ∑ D∈Q.powerset, w Q D*(∏ p∈D,z p) = ∏ p∈Q, (z p/(p:ℝ)+(1-1/(p:ℝ))) := by
  intro w Q z
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro D _
  simp only [w,div_eq_mul_inv,one_mul,Finset.prod_mul_distrib]; ring

theorem weight_mem_sum :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ (Q : Finset ℕ) {p : ℕ} (_hp : p∈Q),
    ∑ D ∈ Q.powerset, (if p∈D then w Q D else 0) = 1/(p:ℝ) := by
  intro w Q p hp
  have sum_w (Q : Finset ℕ) : ∑ D ∈ Q.powerset, w Q D = 1 := @CrossingTransfer.sum_w Q
  have weight_product (Q : Finset ℕ) (z : ℕ → ℝ) : ∑ D∈Q.powerset, w Q D*(∏ p∈D,z p) = ∏ p∈Q, (z p/(p:ℝ)+(1-1/(p:ℝ))) := @CrossingTransfer.weight_product Q z
  let z (i : ℕ) : ℝ := if i=p then 0 else 1
  have prodz (D : Finset ℕ) : ∏ i∈D,z i=if p∈D then 0 else 1 := by
    by_cases h : p∈D
    · rw [if_pos h]; exact Finset.prod_eq_zero h (by simp [z])
    · rw [if_neg h]; apply Finset.prod_eq_one; intro i hi; exact if_neg (show i≠p from fun e => h (e ▸ hi))
  have h := weight_product Q z
  have rhs : (∏ i∈Q,(z i/(i:ℝ)+(1-1/(i:ℝ))))=1-1/(p:ℝ) := by
    rw [Finset.prod_eq_single p]
    · simp [z]
    · intro b _ ne; rw [show z b=1 by exact if_neg ne]; ring
    · simp [hp]
  rw [rhs] at h
  simp_rw [prodz] at h
  have both : (∑ D ∈ Q.powerset, if p∈D then w Q D else 0) +
      (∑ D∈Q.powerset,w Q D*(if p∈D then 0 else 1))=1 := by
    rw [←Finset.sum_add_distrib]
    apply Eq.trans _ (sum_w Q)
    exact Finset.sum_congr rfl (fun D _ => by split_ifs <;> ring)
  linarith

theorem weight_tail_mean :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ (Q : Finset ℕ) (t : ℝ),
    ∑ D∈Q.powerset, w Q D*(t*∑ p∈D,1/(p:ℝ)) = t*∑ p∈Q,1/(p:ℝ)^2 := by
  intro w Q t
  have weight_mem_sum (Q : Finset ℕ) {p : ℕ} (hp : p∈Q) : ∑ D ∈ Q.powerset, (if p∈D then w Q D else 0) = 1/(p:ℝ) := @CrossingTransfer.weight_mem_sum Q p hp
  have exchange (D) (hD:D∈Q.powerset) : ∑ p∈D,1/(p:ℝ)=∑ p∈Q,if p∈D then 1/(p:ℝ) else 0 := by
    rw [←Finset.sum_filter]
    congr 1
    ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨Finset.mem_powerset.mp hD h,h⟩,And.right⟩
  calc
    _ = t * (∑ D∈Q.powerset,∑ p∈Q,(if p∈D then w Q D else 0)*(1/(p:ℝ))) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl
      intro D hD; rw [exchange D hD, mul_left_comm,Finset.mul_sum]
      congr 1; apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring
    _ = _ := by
      congr 1; rw [Finset.sum_comm]; apply Finset.sum_congr rfl
      intro p hp; rw [←Finset.sum_mul,weight_mem_sum Q hp]; ring

theorem g_disjoint :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  ∀ {D E : Finset ℕ} (_he : Disjoint D E),
    g (D∪E)=g D *g E := by
  intro g D E he
  unfold g; rw [Finset.prod_union he]

theorem w_disjoint :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ {P Q D E : Finset ℕ} (_hpq : Disjoint P Q) (_hd : D⊆P) (_he : E⊆Q),
    w (P∪Q) (D∪E)=w P D*w Q E := by
  intro w P Q D E hpq hd he
  have hde : Disjoint D E := hpq.mono hd he
  have hleft : Disjoint (P\D) (Q\E) := hpq.mono sdiff_subset sdiff_subset
  have comps : (P∪Q)\(D∪E)=(P\D)∪(Q\E) := by
    ext p
    have a : p∈P → p∉Q := fun h1 h2 => (Finset.disjoint_left.mp hpq) h1 h2
    have b := fun h : p∈D => hd h
    have c := fun h : p∈E => he h
    simp only [Finset.mem_sdiff,Finset.mem_union]; tauto
  simp only [w,comps,Finset.prod_union hde,Finset.prod_union hleft]; ring

theorem w_split :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ {P Q : Finset ℕ} (_hpq : Disjoint P Q) (f : Finset ℕ → ℝ),
    ∑ T∈(P∪Q).powerset,w (P∪Q) T*f T =
        ∑ D∈P.powerset,∑ E∈Q.powerset,w P D*w Q E*f (D∪E) := by
  intro w P Q hpq f
  have w_disjoint {P Q D E : Finset ℕ} (hpq : Disjoint P Q) (hd : D⊆P) (he : E⊆Q) : w (P∪Q) (D∪E)=w P D*w Q E := @CrossingTransfer.w_disjoint P Q D E hpq hd he
  rw [←Finset.sum_product']
  symm
  apply Finset.sum_bij (fun z _ => z.1∪z.2)
  · intro z hz
    obtain ⟨hd,he⟩ := Finset.mem_product.mp hz
    exact Finset.mem_powerset.mpr (Finset.union_subset_union (Finset.mem_powerset.mp hd) (Finset.mem_powerset.mp he))
  · intro z hz v hv eq
    obtain ⟨hd,he⟩ := Finset.mem_product.mp hz
    obtain ⟨hf,hg⟩ := Finset.mem_product.mp hv
    have D := Finset.mem_powerset.mp hd; have E := Finset.mem_powerset.mp he
    have F := Finset.mem_powerset.mp hf; have G := Finset.mem_powerset.mp hg
    apply Prod.ext
    · ext p
      have e := Finset.ext_iff.mp eq p
      have dd : p∈P → p∉Q := fun h1 h2 => (Finset.disjoint_left.mp hpq) h1 h2
      simp only [Finset.mem_union] at e; grind
    · ext p
      have e := Finset.ext_iff.mp eq p
      have dd : p∈P → p∉Q := fun h1 h2 => (Finset.disjoint_left.mp hpq) h1 h2
      simp only [Finset.mem_union] at e; grind
  · intro T hT
    refine ⟨(T∩P,T∩Q),Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr inter_subset_right,Finset.mem_powerset.mpr inter_subset_right⟩,?_⟩
    rw [←Finset.inter_union_distrib_left,Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hT)]
  · intro z hz
    obtain ⟨hd,he⟩ := Finset.mem_product.mp hz
    rw [w_disjoint hpq (Finset.mem_powerset.mp hd) (Finset.mem_powerset.mp he)]

theorem window_natural :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {M t : ℕ} (_hm : 0<M) (_hmt : M≤t) {u v : ℝ} (_huv : u≤v),
    finiteCDF M t v-finiteCDF M t u =
          ∑ D∈(QK t).powerset, if (∀p∈D, ¬p∣M) ∧ u≤g D ∧ g D<v then w (QK t) D else 0 := by
  intro cnt status g w QK finiteCDF M t hm hmt u v huv
  let hK (K n : ℕ) : ℝ := ∑ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ K), 1 / (p : ℝ)
  have finiteCDF_eq_weights {M K : ℕ} (hM : 0<M) (hK : M≤K) (c : ℝ) : finiteCDF M K c =
      ∑ D ∈ (QK K).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧ g D<c),w (QK K) D := @CrossingTransfer.finiteCDF_eq_weights M K hM hK c
  rw [finiteCDF_eq_weights hm hmt,finiteCDF_eq_weights hm hmt,
    Finset.sum_filter,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro D _
  split_ifs <;> grind

theorem q_union :
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  ∀ (t : ℕ),
    QK t ∪ medium t=QK (t^4) := by
  intro QK medium t
  apply Finset.union_sdiff_of_subset
  intro p hp
  have h := (Finset.mem_filter.mp hp)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
    have hh := Finset.mem_range.mp h.1; have hpow : t≤t^4 := Nat.le_self_pow (by decide) _; omega),h.2⟩

theorem qdis :
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  ∀ (t : ℕ),
    Disjoint (QK t) (medium t) := by
  intro QK medium t
  exact Finset.disjoint_sdiff

theorem medium_pr :
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  ∀ {t p : ℕ} (_hp : p∈medium t),
    Nat.Prime p ∧ t<p := by
  intro QK medium t p hp
  have QK_prime (K : ℕ) : ∀ p ∈ QK K, p.Prime := @CrossingTransfer.QK_prime K
  obtain ⟨big,out⟩ := Finset.mem_sdiff.mp hp
  have pr := QK_prime _ _ big
  exact ⟨pr,by by_contra! h; exact out (mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩)⟩

theorem small_weight_pos :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let smallWeight (M t : ℕ) (D : Finset ℕ) : ℝ :=
    if ∀ p∈D, ¬p∣M then w (QK t) D else 0
  ∀ {M t : ℕ} (D : Finset ℕ),
    0 ≤ smallWeight M t D := by
  intro w QK smallWeight M t D
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  unfold smallWeight; split_ifs
  · exact mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (Finset.prod_nonneg (fun p _ => one_sub_nonneg' p))
  · rfl

theorem window_large :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  let smallWeight (M t : ℕ) (D : Finset ℕ) : ℝ :=
    if ∀ p∈D, ¬p∣M then w (QK t) D else 0
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  ∀ {M t : ℕ} (_hm : 0<M) (_hmt : M≤t) {u v : ℝ} (_huv : u≤v),
    finiteCDF M (t^4) v - finiteCDF M (t^4) u =
        ∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
          if u≤g D*g E ∧ g D*g E<v then smallWeight M t D*w (medium t) E else 0 := by
  intro cnt status g w QK finiteCDF smallWeight medium M t hm hmt u v huv
  have g_disjoint {D E : Finset ℕ} (he : Disjoint D E) : g (D∪E)=g D *g E := @CrossingTransfer.g_disjoint D E he
  have w_split {P Q : Finset ℕ} (hpq : Disjoint P Q) (f : Finset ℕ → ℝ) : ∑ T∈(P∪Q).powerset,w (P∪Q) T*f T =
      ∑ D∈P.powerset,∑ E∈Q.powerset,w P D*w Q E*f (D∪E) := @CrossingTransfer.w_split P Q hpq f
  have window_natural {M t : ℕ} (hm : 0<M) (hmt : M≤t) {u v : ℝ} (huv : u≤v) : finiteCDF M t v-finiteCDF M t u =
        ∑ D∈(QK t).powerset, if (∀p∈D, ¬p∣M) ∧ u≤g D ∧ g D<v then w (QK t) D else 0 := @CrossingTransfer.window_natural M t hm hmt u v huv
  have q_union (t : ℕ) : QK t ∪ medium t=QK (t^4) := @CrossingTransfer.q_union t
  have qdis (t : ℕ) : Disjoint (QK t) (medium t) := @CrossingTransfer.qdis t
  have medium_pr {t p : ℕ} (hp : p∈medium t) : Nat.Prime p ∧ t<p := @CrossingTransfer.medium_pr t p hp
  have hpow : t≤t^4 := Nat.le_self_pow (by decide) _
  rw [window_natural hm (hmt.trans hpow) huv,←q_union t]
  let test (F : Finset ℕ) : ℝ := if (∀ p∈F,¬p∣M) ∧ u≤g F ∧ g F<v then 1 else 0
  have e (F) : (if (∀p∈F,¬p∣M) ∧ u≤g F ∧ g F<v then w (QK t∪medium t) F else 0) = w (QK t∪medium t) F *test F := by dsimp [test]; split_ifs <;> ring
  simp_rw [e]; rw [w_split (qdis t) test]
  apply Finset.sum_congr rfl
  intro D hD; apply Finset.sum_congr rfl
  intro E hE
  have dd := Finset.mem_powerset.mp hD
  have ee := Finset.mem_powerset.mp hE
  have cop : (∀ p∈D∪E,¬p∣M) ↔ ∀ p∈D, ¬p∣M := by
    constructor
    · exact fun h p hp => h p (Finset.mem_union_left E hp)
    · intro h p mem
      rcases Finset.mem_union.mp mem with m|m
      · exact h p m
      · exact fun bad => (not_lt_of_ge (Nat.le_of_dvd hm bad)) (hmt.trans_lt (medium_pr (ee m)).2)
  simp only [test,smallWeight,cop,g_disjoint ((qdis t).mono dd ee)]
  by_cases hc : ∀ p∈D, ¬p∣M <;> by_cases hc2 : u≤g D*g E ∧ g D*g E<v <;> simp [hc,hc2]

theorem window_small :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  let smallWeight (M t : ℕ) (D : Finset ℕ) : ℝ :=
    if ∀ p∈D, ¬p∣M then w (QK t) D else 0
  ∀ {M t : ℕ} (_hm : 0<M) (_hmt : M≤t) {u v : ℝ} (_huv : u≤v),
    finiteCDF M t v - finiteCDF M t u =
        ∑ D∈(QK t).powerset, if u≤g D ∧ g D<v then smallWeight M t D else 0 := by
  intro cnt status g w QK finiteCDF smallWeight M t hm hmt u v huv
  have window_natural {M t : ℕ} (hm : 0<M) (hmt : M≤t) {u v : ℝ} (huv : u≤v) : finiteCDF M t v-finiteCDF M t u =
        ∑ D∈(QK t).powerset, if (∀p∈D, ¬p∣M) ∧ u≤g D ∧ g D<v then w (QK t) D else 0 := @CrossingTransfer.window_natural M t hm hmt u v huv
  rw [window_natural hm hmt huv]
  apply Finset.sum_congr rfl; intro D _
  unfold smallWeight; by_cases hc : ∀ p∈D, ¬p∣M <;> by_cases hc2 : u≤g D ∧ g D<v <;> simp [hc,hc2]

theorem bernoulli_nonneg :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ (Q D : Finset ℕ),
    0 ≤ w Q D := by
  intro w Q D
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  exact mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity)) (Finset.prod_nonneg (fun p _ => one_sub_nonneg' p))

theorem small_shift :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  ∀ (t : ℕ) (_ht : 0<t) (D E : Finset ℕ),
    0≤g D-g D*g E ∧ g D-g D*g E≤((t:ℝ)*∑ p∈E,1/(p:ℝ))/t := by
  intro g t ht D E
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  have g_nonneg (D : Finset ℕ) : 0 ≤ g D := @CrossingTransfer.g_nonneg D
  have prod_ge (s : Finset ℕ) : 1 - ∑ p ∈ s, 1 / (p : ℝ) ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) := @CrossingTransfer.prod_ge s
  have one (F : Finset ℕ) : g F ≤ 1 := Finset.prod_le_one (fun p _ => one_sub_nonneg' p)
    (fun p _ => sub_le_self _ (by positivity))
  have low : 1-∑ p∈E,1/(p:ℝ) ≤ g E := prod_ge E
  have sumpos : 0≤ ∑ p∈E,1/(p:ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  rw [mul_div_cancel_left₀ _ (by positivity : (t:ℝ)≠0)]
  constructor
  · nlinarith only [mul_nonneg (g_nonneg D) (sub_nonneg.mpr (one E))]
  · nlinarith only [mul_le_mul_of_nonneg_left low (g_nonneg D),mul_le_mul_of_nonneg_right (one D) sumpos]

theorem eventually_prime_count_small {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, (Nat.primeCounting n : ℝ) ≤ η*n := by
  have casts : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have cheb := casts.eventually (Chebyshev.eventually_primeCounting_le (ε:=1) one_pos)
  have logs := (Real.tendsto_log_atTop.comp casts).eventually_ge_atTop ((Real.log 4+1)/η)
  filter_upwards [cheb,logs,eventually_ge_atTop 2] with n hπ hlog hn
  simp only [Nat.floor_natCast] at hπ
  change (Real.log 4+1)/η≤Real.log n at hlog
  have hpos : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  apply hπ.trans
  rw [div_le_iff₀ hpos]
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hlog) (Nat.cast_nonneg n : (0:ℝ)≤n)
  linarith only [h]

theorem finite_inverse_square_tail {t : ℕ} (ht : 0 < t) (b : ℕ) :
    (∑ j ∈ Finset.Ioc t b,(1:ℝ)/(j:ℝ)^2) ≤ 1/(t:ℝ) := by
  by_cases htb : t≤b
  · suffices h : (∑ j ∈ Finset.Ioc t b,(1:ℝ)/(j:ℝ)^2) ≤ 1/(t:ℝ)-1/(b:ℝ) by
      exact h.trans (sub_le_self _ (by positivity))
    induction b, htb using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ioc_succ_top hj]
      have jp : (0:ℝ)<j := by exact_mod_cast lt_of_lt_of_le ht hj
      have step : 1/(j:ℝ)+ -(1/((j:ℝ)+1)) ≥ 1/((j:ℝ)+1)^2 := by
        field_simp
        linarith
      push_cast
      linarith
  · rw [Finset.Ioc_eq_empty (by omega),sum_empty]
    positivity

theorem split_prime_inverse_squares {t A : ℕ} (ht : 0 < t) (hA : 0 < A) (b : ℕ) :
    (∑ p ∈ (Finset.Ioc t b).filter Nat.Prime,(1:ℝ)/(p:ℝ)^2) ≤
      Nat.primeCounting (A*t)/(t:ℝ)^2+1/((A:ℝ)*t) := by
  let s := (Finset.Ioc t b).filter Nat.Prime
  let near := s.filter (fun p=>p≤A*t)
  let far := s.filter (fun p=>¬p≤A*t)
  have count : near.card ≤ Nat.primeCounting (A*t) := by
    rw [←Nat.primesLE_card_eq_primeCounting]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hs,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨hp,(mem_filter.mp hs).2⟩
  have small : (∑ p ∈ near,(1:ℝ)/(p:ℝ)^2) ≤ Nat.primeCounting (A*t)/(t:ℝ)^2 := by
    calc _ ≤ ∑ p ∈ near,(1:ℝ)/(t:ℝ)^2 := by
                 apply sum_le_sum
                 intro p hp
                 have hpt : t < p := (Finset.mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
                 apply one_div_le_one_div_of_le (by positivity)
                 gcongr
         _ = near.card/(t:ℝ)^2 := by simp [div_eq_mul_inv]
         _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast count) (sq_nonneg _)
  have big : (∑ p ∈ far,(1:ℝ)/(p:ℝ)^2) ≤ 1/((A:ℝ)*t) := by
    have incl : far ⊆ Finset.Ioc (A*t) b := by
      intro p hp
      obtain ⟨hs,hn⟩ := mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨by omega,(Finset.mem_Ioc.mp (mem_filter.mp hs).1).2⟩
    calc _ ≤ ∑ p ∈ Finset.Ioc (A*t) b,(1:ℝ)/(p:ℝ)^2 :=
                 sum_le_sum_of_subset_of_nonneg incl (by intros; positivity)
         _ ≤ _ := by simpa only [Nat.cast_mul] using finite_inverse_square_tail (Nat.mul_pos hA ht) b
  have split := Finset.sum_filter_add_sum_filter_not s (fun p=>p≤A*t) (fun p=>(1:ℝ)/(p:ℝ)^2)
  change (∑p∈near,(1:ℝ)/(p:ℝ)^2)+(∑p∈far,(1:ℝ)/(p:ℝ)^2)=_ at split
  exact split ▸ add_le_add small big

theorem prime_inverse_square_tail_tendsto (b : ℕ → ℕ) :
    Tendsto (fun t : ℕ => (t:ℝ) * ∑ p ∈ (Finset.Ioc t (b t)).filter Nat.Prime,1/(p:ℝ)^2)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨A,hA⟩ := exists_nat_gt (2/ε)
  have hAreal : (0:ℝ)<A := lt_trans (by positivity : (0:ℝ)<2/ε) hA
  have Ap : 0 < A := by exact_mod_cast hAreal
  have invA : 1/(A:ℝ)<ε/2 := (div_lt_iff₀ hAreal).mpr (by linarith [(div_lt_iff₀ hε).mp hA])
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_prime_count_small (show 0<ε/(2*A) by positivity))
  refine ⟨max 1 N,fun t ht => ?_⟩
  have tp : 0 < t := by omega
  have tp' : (0:ℝ)<t := by exact_mod_cast tp
  have hAt : N≤A*t := (le_trans (le_max_right 1 N) ht).trans (Nat.le_mul_of_pos_left t Ap)
  have count := hN (A*t) hAt
  push_cast at count
  have scaled : (Nat.primeCounting (A*t):ℝ) ≤ (ε/2)*t := by
    convert count using 1
    field_simp
  have small := split_prime_inverse_squares tp Ap (b t)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  calc _ ≤ (t:ℝ)*(Nat.primeCounting (A*t)/(t:ℝ)^2+1/((A:ℝ)*t)) :=
           mul_le_mul_of_nonneg_left small tp'.le
       _ ≤ (t:ℝ)*((ε/2)*t/(t:ℝ)^2+1/((A:ℝ)*t)) := by gcongr
       _ = ε/2+1/(A:ℝ) := by field_simp
       _ < ε := by linarith

theorem finiteCDF_unit :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ (M K : ℕ) (c : ℝ),
    0 ≤ finiteCDF M K c ∧ finiteCDF M K c ≤ 1 := by
  intro cnt status g QK finiteCDF M K c
  have cnt_le (S : Set ℕ) (n : ℕ) : cnt S n ≤ n := @CrossingTransfer.cnt_le S n
  let P := M*∏ p ∈ QK K,p
  let S := {n : ℕ | n.Coprime M ∧ g (status (QK K) n)<c}
  change 0 ≤ (cnt S P:ℝ)/P ∧ (cnt S P:ℝ)/P ≤ 1
  exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast cnt_le S P) (by positivity)⟩

theorem finiteCDF_uniform_bound :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {x y δ : ℝ} {M : ℕ} (_hm : 0 < M) (_hδ : 0 < δ) (f : ℝ → ℝ) (_dens : ∀ c ∈ Icc (x-δ) (x+δ),
      {k : ℕ | k.Coprime M ∧ (k.totient:ℝ)<c*k}.HasDensity (f c)) (_hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x),
    ∃ C > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ v : ℝ, 0 ≤ v →
          finiteCDF M (t^4) (x+(v+1)/t)-finiteCDF M (t^4) (x-(v+1)/t) ≤ C*(v+1)/t := by
  intro cnt status g QK finiteCDF x y δ M hm hδ f dens hd
  have finite_sandwich {M K : ℕ} (hM : 0 < M) (hkpos : 1 ≤ K) {c η f : ℝ} (heta : 0<η) (hf : {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity f) : finiteCDF M K c ≤ f ∧ f ≤ finiteCDF M K (c+η)+1/(K*η) := @CrossingTransfer.finite_sandwich M K hM hkpos c η f heta hf
  have finiteCDF_unit (M K : ℕ) (c : ℝ) : 0 ≤ finiteCDF M K c ∧ finiteCDF M K c ≤ 1 := @CrossingTransfer.finiteCDF_unit M K c
  have nb : Icc (x-δ) (x+δ) ∈ 𝓝 x := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨B,hB,hnear⟩ := (hd.hasDerivAt nb).isBigO_sub.exists_pos
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp hnear.bound
  let ρ := min δ r/3
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have rd : 3*ρ ≤ δ := by dsimp [ρ]; linarith [min_le_left δ r]
  have rr : 3*ρ ≤ r := by dsimp [ρ]; linarith [min_le_right δ r]
  let C := max (3*B+1) (1/ρ)
  have cB : 3*B+1 ≤ C := le_max_left _ _
  have cρ : 1/ρ ≤ C := le_max_right _ _
  refine ⟨C,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  intro v hv
  let z := (v+1)/(t:ℝ)
  let η := 1/(t:ℝ)^2
  have tp : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have t1 : (1:ℝ) ≤ t := by exact_mod_cast ht
  have zpos : 0 < z := by dsimp [z]; positivity
  have epos : 0 < η := by dsimp [η]; positivity
  have ez : η ≤ z := by
    calc η ≤ (1:ℝ)/t := by
               apply one_div_le_one_div_of_le tp
               nlinarith [sq_nonneg ((t:ℝ)-1)]
         _ ≤ z := div_le_div_of_nonneg_right (by linarith) tp.le
  rw [mul_div_assoc]
  change finiteCDF M (t^4) (x+z)-finiteCDF M (t^4) (x-z) ≤ C*z
  by_cases localWindow : z < ρ
  · have up : x+z ∈ Icc (x-δ) (x+δ) := ⟨by linarith,by linarith⟩
    have down : x-z-η ∈ Icc (x-δ) (x+δ) := ⟨by linarith,by linarith⟩
    have hz : x+z ∈ Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_of_pos zpos]
      linarith
    have he : x-z-η ∈ Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,show x-z-η-x= -(z+η) by ring,abs_neg,abs_of_pos (by linarith)]
      linarith
    have fu := ball hz
    have fl := ball he
    change ‖f (x+z)-f x‖ ≤ B*‖x+z-x‖ at fu
    change ‖f (x-z-η)-f x‖ ≤ B*‖x-z-η-x‖ at fl
    simp only [Real.norm_eq_abs,add_sub_cancel_left,abs_of_pos zpos] at fu
    simp only [Real.norm_eq_abs,show x-z-η-x= -(z+η) by ring,abs_neg,abs_of_pos (by linarith : 0<z+η)] at fl
    have kpos : 1 ≤ t^4 := Nat.one_le_pow _ _ ht
    have upper := (finite_sandwich hm kpos (η:=1) (by norm_num) (dens _ up)).1
    have lower := (finite_sandwich hm kpos epos (dens _ down)).2
    rw [show x-z-η+η=x-z by ring] at lower
    have err : 1/((t^4:ℕ)*η:ℝ)=η := by dsimp [η]; push_cast; field_simp
    rw [err] at lower
    calc _ ≤ (3*B+1)*z := by
               have hfu := (abs_le.mp fu).2
               have hfl := (abs_le.mp fl).1
               nlinarith only [upper,lower,hfu,hfl,ez,mul_le_mul_of_nonneg_left ez hB.le]
         _ ≤ C*z := mul_le_mul_of_nonneg_right cB zpos.le
  · have whole := (finiteCDF_unit M (t^4) (x+z)).2
    have positive := (finiteCDF_unit M (t^4) (x-z)).1
    calc _ ≤ 1 := by linarith
         _ = (1/ρ)*ρ := by field_simp
         _ ≤ C*z := mul_le_mul cρ (le_of_not_gt localWindow) (by positivity) (by linarith)

theorem finite_window_pullback {I J : Type*} (s : Finset I) (d : Finset J)
    (p : I → ℝ) (w : J → ℝ) (X : I → ℝ) (Z : J → ℝ) (Y : I → J → ℝ)
    (x t C : ℝ) (ht : 0<t)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ j ∈ d, 0 ≤ w j)
    (shift : ∀ i ∈ s, ∀ j ∈ d, 0 ≤ X i-Y i j ∧ X i-Y i j ≤ Z j/t)
    (clean : 1/2 ≤ ∑ j ∈ d, if Z j≤1 then w j else 0)
    (mass : ∀ u : ℝ, 1≤u →
      t*(∑ i ∈ s, ∑ j ∈ d, if |Y i j-x|≤u/t then p i*w j else 0) ≤ C*u)
    (v : ℝ) (hv : 0≤v) :
    t*(∑ i ∈ s, if |X i-x|≤v/t then p i else 0) ≤ 2*C*(v+1) := by
  classical
  let a := ∑ i ∈ s, if |X i-x|≤v/t then p i else 0
  let b := ∑ j ∈ d, if Z j≤1 then w j else 0
  have ha : 0≤a := sum_nonneg fun i hi => by split_ifs <;> first | exact hp i hi | exact le_rfl
  have bound : a*b ≤ ∑ i ∈ s, ∑ j ∈ d, if |Y i j-x|≤(v+1)/t then p i*w j else 0 := by
    dsimp only [a,b]
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro j hj
    by_cases hx : |X i-x|≤v/t
    · by_cases hz : Z j≤1
      · have yy : |Y i j-x|≤(v+1)/t := by
          rw [abs_le] at hx ⊢
          have s₁ := shift i hi j hj
          have s₂ := (div_le_div_iff_of_pos_right ht).mpr hz
          rw [add_div]
          constructor <;> linarith
        simp [hx,hz,yy]
      · simp only [hx,hz,if_true,if_false,mul_zero]
        split_ifs <;> first | exact mul_nonneg (hp i hi) (hw j hj) | exact le_rfl
    · simp only [hx,if_false,zero_mul]
      split_ifs <;> first | exact mul_nonneg (hp i hi) (hw j hj) | exact le_rfl
  have joint := (mul_le_mul_of_nonneg_left bound ht.le).trans (mass (v+1) (by linarith))
  have half : a*(1/2)≤a*b := mul_le_mul_of_nonneg_left clean ha
  have final := (mul_le_mul_of_nonneg_left half ht.le).trans joint
  change t*a≤2*C*(v+1)
  linarith

theorem finite_near_bad_transport {I J : Type*} (s : Finset I) (d : Finset J)
    (p : I → ℝ) (w : J → ℝ) (X : I → ℝ) (Z : J → ℝ) (Y : I → J → ℝ)
    (x t C A ε : ℝ) (ht : 0<t) (hC : 0≤C) (hA : 0≤A) (he : 0<ε)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ j ∈ d, 0 ≤ w j)
    (hz : ∀ j ∈ d, 0 ≤ Z j)
    (shift : ∀ i ∈ s, ∀ j ∈ d, 0 ≤ X i-Y i j ∧ X i-Y i j ≤ Z j/t)
    (mass : ∀ v : ℝ, 0≤v →
      t*(∑ i ∈ s, if |X i-x|≤v/t then p i else 0) ≤ C*(v+1)) :
    t*(∑ i ∈ s, ∑ j ∈ d, if ε<Z j ∧ (|X i-x|≤A/t ∨ |Y i j-x|≤A/t)
      then p i*w j else 0) ≤
      C*((A+1)/ε+1)*(∑ j ∈ d,w j*Z j) := by
  classical
  rw [sum_comm,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  by_cases bad : ε<Z j
  · have compare : (∑ i ∈ s, if ε<Z j ∧ (|X i-x|≤A/t ∨ |Y i j-x|≤A/t)
          then p i*w j else 0) ≤
        (∑ i ∈ s, if |X i-x|≤(A+Z j)/t then p i else 0)*w j := by
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      by_cases close : |X i-x|≤A/t ∨ |Y i j-x|≤A/t
      · have wide : |X i-x|≤(A+Z j)/t := by
          rcases close with h|h
          · exact h.trans ((div_le_div_iff_of_pos_right ht).mpr (by linarith [hz j hj]))
          · rw [abs_le] at h ⊢
            have sh := shift i hi j hj
            have z₀ := div_nonneg (hz j hj) ht.le
            rw [add_div]
            constructor <;> linarith
        simp [bad,close,wide]
      · simp only [bad,close,and_false,if_false]
        split_ifs <;> simp [mul_nonneg (hp i hi) (hw j hj)]
    have cap := mul_le_mul_of_nonneg_right (mass (A+Z j) (by linarith [hz j hj])) (hw j hj)
    have step : A+Z j+1 ≤ ((A+1)/ε+1)*Z j := by
      have pos : 0 ≤ (A+1)/ε := div_nonneg (by linarith) he.le
      have one := mul_le_mul_of_nonneg_left bad.le pos
      rw [div_mul_cancel₀ _ he.ne'] at one
      linarith
    calc
      _ ≤ t*((∑ i ∈ s, if |X i-x|≤(A+Z j)/t then p i else 0)*w j) :=
        mul_le_mul_of_nonneg_left compare ht.le
      _ ≤ C*(A+Z j+1)*w j := by simpa only [←mul_assoc] using cap
      _ ≤ C*(((A+1)/ε+1)*Z j)*w j :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left step hC) (hw j hj)
      _ = _ := by ring
  · simp only [bad,false_and,if_false,sum_const_zero,mul_zero]
    exact mul_nonneg (mul_nonneg hC (by positivity)) (mul_nonneg (hw j hj) (hz j hj))

theorem finite_clean_mass {J : Type*} (d : Finset J) (w Z : J → ℝ)
    (hw : ∀ j ∈ d, 0 ≤ w j) (hz : ∀ j ∈ d, 0 ≤ Z j)
    (total : ∑ j ∈ d, w j = 1) :
    1-(∑ j ∈ d,w j*Z j) ≤ ∑ j ∈ d,if Z j≤1 then w j else 0 := by
  have h : (∑ j ∈ d, w j) ≤ ∑ j ∈ d,((if Z j≤1 then w j else 0)+w j*Z j) := by
    apply sum_le_sum
    intro j hj
    split_ifs with h
    · linarith [mul_nonneg (hw j hj) (hz j hj)]
    · simpa using le_mul_of_one_le_right (hw j hj) (le_of_not_ge h)
  rw [total,sum_add_distrib] at h
  linarith

theorem finite_transport_from_local_mass {I J : Type*} (s : Finset I) (d : Finset J)
    (p : I → ℝ) (w : J → ℝ) (X : I → ℝ) (Z : J → ℝ) (Y : I → J → ℝ)
    (x t C A ε : ℝ) (ht : 0<t) (hC : 0≤C) (hA : 0≤A) (he : 0<ε)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ j ∈ d, 0 ≤ w j)
    (hz : ∀ j ∈ d, 0 ≤ Z j)
    (total : ∑ j ∈ d,w j=1) (small : (∑ j ∈ d,w j*Z j)≤1/2)
    (shift : ∀ i ∈ s, ∀ j ∈ d, 0 ≤ X i-Y i j ∧ X i-Y i j ≤ Z j/t)
    (mass : ∀ u : ℝ, 1≤u →
      t*(∑ i ∈ s, ∑ j ∈ d, if |Y i j-x|≤u/t then p i*w j else 0) ≤ C*u) :
    t*(∑ i ∈ s, ∑ j ∈ d, if ε<Z j ∧ (|X i-x|≤A/t ∨ |Y i j-x|≤A/t)
      then p i*w j else 0) ≤
      2*C*((A+1)/ε+1)*(∑ j ∈ d,w j*Z j) := by
  have clean := finite_clean_mass d w Z hw hz total
  exact finite_near_bad_transport s d p w X Z Y x t (2*C) A ε ht (by positivity)
    hA he hp hw hz shift (finite_window_pullback s d p w X Z Y x t C ht hp hw shift (by linarith) mass)

theorem finite_interval_transport {I J : Type*} (s : Finset I) (d : Finset J)
    (p : I → ℝ) (w : J → ℝ) (X : I → ℝ) (Z : J → ℝ) (Y : I → J → ℝ)
    (x t a b ε : ℝ) (ht : 0<t) (he : 0<ε)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hw : ∀ j ∈ d, 0 ≤ w j) (total : ∑ j ∈ d,w j=1)
    (shift : ∀ i ∈ s, ∀ j ∈ d, 0 ≤ X i-Y i j ∧ X i-Y i j ≤ Z j/t) :
    let mx (l r : ℝ) := ∑ i ∈ s, if x+l/t ≤ X i ∧ X i < x+r/t then p i else 0
    let my (l r : ℝ) := ∑ i ∈ s, ∑ j ∈ d, if x+l/t ≤ Y i j ∧ Y i j < x+r/t
      then p i*w j else 0
    let A := |a|+|b|+2*ε+2
    let bad := ∑ i ∈ s, ∑ j ∈ d, if ε<Z j ∧ (|X i-x|≤A/t ∨ |Y i j-x|≤A/t)
      then p i*w j else 0
    my (a+ε) (b-ε)-bad ≤ mx a b ∧ mx a b ≤ my (a-ε) (b+ε)+bad := by
  classical
  intro mx my A bad
  let inside (u l r : ℝ) := x+l/t≤u ∧ u<x+r/t
  let big (i : I) (j : J) := ε<Z j ∧ (|X i-x|≤A/t ∨ |Y i j-x|≤A/t)
  have near {u : ℝ} (h : inside u a b) : |u-x|≤A/t := by
    obtain ⟨l,r⟩ := h
    have lo : -A≤a := by dsimp [A]; linarith [neg_abs_le a, abs_nonneg b]
    have hi : b≤A := by dsimp [A]; linarith [le_abs_self b, abs_nonneg a]
    have hlo := (div_le_div_iff_of_pos_right ht).mpr lo
    have hhi := (div_le_div_iff_of_pos_right ht).mpr hi
    rw [neg_div] at hlo
    rw [abs_le]
    constructor <;> linarith
  have ε₀ := div_pos he ht
  have inside_or_bad (i : I) (hi : i∈s) (j : J) (hj : j∈d) :
      (inside (Y i j) (a+ε) (b-ε) → inside (X i) a b ∨ big i j) ∧
      (inside (X i) a b → inside (Y i j) (a-ε) (b+ε) ∨ big i j) := by
    obtain ⟨sh₁,sh₂⟩ := shift i hi j hj
    constructor
    · rintro ⟨lo,up⟩
      rw [add_div] at lo
      rw [sub_div] at up
      by_cases z : Z j≤ε
      · left
        have := (div_le_div_iff_of_pos_right ht).mpr z
        constructor <;> linarith
      · exact Or.inr ⟨lt_of_not_ge z,Or.inr (near ⟨by linarith,by linarith⟩)⟩
    · intro h
      by_cases z : Z j≤ε
      · left
        have := (div_le_div_iff_of_pos_right ht).mpr z
        obtain ⟨lo,up⟩ := h
        dsimp [inside]
        rw [sub_div,add_div]
        constructor <;> linarith
      · exact Or.inr ⟨lt_of_not_ge z,Or.inl (near h)⟩
  have cover (U V W : Prop) [Decidable U] [Decidable V] [Decidable W]
      (h : U → V ∨ W) (r : ℝ) (hr : 0≤r) :
      (if U then r else 0) ≤ (if V then r else 0)+(if W then r else 0) := by
    by_cases u : U
    · rcases h u with v|w
      · simp [u,v]; split_ifs <;> linarith
      · simp [u,w]; split_ifs <;> linarith
    · simp [u]; split_ifs <;> linarith
  have expanded :
      (∑ i ∈ s, ∑ j ∈ d, if inside (X i) a b then p i*w j else 0)=mx a b := by
    apply sum_congr rfl
    intro i hi
    change (∑ j ∈ d, if inside (X i) a b then p i*w j else 0) =
      (if inside (X i) a b then p i else 0)
    by_cases h : inside (X i) a b <;> simp [h,←mul_sum,total]
  have L := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=d) fun j hj =>
    cover _ _ _ (inside_or_bad i hi j hj).1 (p i*w j) (mul_nonneg (hp i hi) (hw j hj))
  have R := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=d) fun j hj =>
    cover _ _ _ (inside_or_bad i hi j hj).2 (p i*w j) (mul_nonneg (hp i hi) (hw j hj))
  simp only [sum_add_distrib,expanded] at L R
  exact ⟨sub_le_iff_le_add.mpr (add_comm bad (mx a b) ▸ L),R⟩

theorem finite_scaled_window_limit {I J : ℕ → Type*}
    (s : (n : ℕ) → Finset (I n)) (d : (n : ℕ) → Finset (J n))
    (p : (n : ℕ) → I n → ℝ) (w : (n : ℕ) → J n → ℝ)
    (X : (n : ℕ) → I n → ℝ) (Z : (n : ℕ) → J n → ℝ)
    (Y : (n : ℕ) → I n → J n → ℝ) (t : ℕ → ℝ) (x C y : ℝ)
    (hC : 0≤C) (hy : 0≤y) :
    let μ (n : ℕ) := ∑ j ∈ d n,w n j*Z n j
    let mx (n : ℕ) (a b : ℝ) := ∑ i ∈ s n,
      if x+a/t n ≤ X n i ∧ X n i < x+b/t n then p n i else 0
    let my (n : ℕ) (a b : ℝ) := ∑ i ∈ s n, ∑ j ∈ d n,
      if x+a/t n ≤ Y n i j ∧ Y n i j < x+b/t n then p n i*w n j else 0
    (∀ᶠ n in atTop, 0<t n ∧ (∀ i ∈ s n, 0≤p n i) ∧
      (∀ j ∈ d n, 0≤w n j) ∧ (∀ j ∈ d n, 0≤Z n j) ∧
      (∑ j ∈ d n,w n j)=1 ∧
      ∀ i ∈ s n, ∀ j ∈ d n, 0≤X n i-Y n i j ∧ X n i-Y n i j≤Z n j/t n) →
    Tendsto μ atTop (𝓝 0) →
    (∀ᶠ n in atTop, ∀ u : ℝ, 1≤u →
      t n*(∑ i ∈ s n, ∑ j ∈ d n, if |Y n i j-x|≤u/t n then p n i*w n j else 0) ≤ C*u) →
    (∀ a b : ℝ, a<b → Tendsto (fun n => t n*my n a b) atTop (𝓝 ((b-a)*y))) →
    ∀ a b : ℝ, a<b → Tendsto (fun n => t n*mx n a b) atTop (𝓝 ((b-a)*y)) := by
  classical
  intro μ mx my basic mean growth fine a b hab
  let rad (e : ℝ) := |a|+|b|+2*e+2
  let err (e : ℝ) (n : ℕ) := t n*(∑ i ∈ s n, ∑ j ∈ d n, if e<Z n j ∧
    (|X n i-x|≤rad e/t n ∨ |Y n i j-x|≤rad e/t n) then p n i*w n j else 0)
  have small : ∀ᶠ n in atTop, μ n≤1/2 :=
    (mean.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ h => h.le
  have vanish (e : ℝ) (he : 0<e) : Tendsto (err e) atTop (𝓝 0) := by
    have hrad : 0≤rad e := by dsimp [rad]; positivity
    apply squeeze_zero' (g:=fun n => 2*C*((rad e+1)/e+1)*μ n)
    · filter_upwards [basic] with n hn
      obtain ⟨ht,hp,hw,_,_,_⟩ := hn
      apply mul_nonneg ht.le
      apply sum_nonneg
      intro i hi
      apply sum_nonneg
      intro j hj
      split_ifs <;> first | exact mul_nonneg (hp i hi) (hw j hj) | exact le_rfl
    · filter_upwards [basic,small,growth] with n hn hμ hl
      obtain ⟨ht,hp,hw,hz,total,shift⟩ := hn
      exact finite_transport_from_local_mass (s n) (d n) (p n) (w n) (X n) (Z n) (Y n)
        x (t n) C (rad e) e ht hC hrad he hp hw hz total hμ shift hl
    · simpa using (tendsto_const_nhds (x:=2*C*((rad e+1)/e+1))).mul mean
  have bracket (e : ℝ) (he : 0<e) :
      ∀ᶠ n in atTop, t n*my n (a+e) (b-e)-err e n ≤ t n*mx n a b ∧
        t n*mx n a b ≤ t n*my n (a-e) (b+e)+err e n := by
    filter_upwards [basic] with n hn
    obtain ⟨ht,hp,hw,_,total,shift⟩ := hn
    obtain ⟨lo,up⟩ := finite_interval_transport (s n) (d n) (p n) (w n) (X n)
      (Z n) (Y n) x (t n) a b e ht he hp hw total shift
    exact ⟨by simpa only [mul_sub] using mul_le_mul_of_nonneg_left lo ht.le,
      by simpa only [mul_add] using mul_le_mul_of_nonneg_left up ht.le⟩
  have choose (r : ℝ) (hr : 0<r) : ∃ e : ℝ, 0<e ∧ a+e<b-e ∧ 2*e*y<r := by
    have denom : 0<2*(y+1) := by positivity
    obtain ⟨e,he,hlim⟩ := exists_between (lt_min (by linarith : 0<(b-a)/2)
      (div_pos hr denom))
    obtain ⟨lim₁,lim₂⟩ := lt_min_iff.mp hlim
    have mag := (lt_div_iff₀ denom).mp lim₂
    exact ⟨e,he,by linarith,by nlinarith⟩
  apply tendsto_order.2
  constructor
  · intro l hl
    obtain ⟨e,he,gap,acc⟩ := choose ((b-a)*y-l) (by linarith)
    have hL : l<((b-e)-(a+e))*y-0 := by nlinarith
    have lim := (fine (a+e) (b-e) gap).sub (vanish e he)
    filter_upwards [lim.eventually (lt_mem_nhds hL),bracket e he] with n hn hb
    exact hn.trans_le hb.1
  · intro u hu
    obtain ⟨e,he,_,acc⟩ := choose (u-(b-a)*y) (by linarith)
    have hU : ((b+e)-(a-e))*y+0<u := by nlinarith
    have lim := (fine (a-e) (b+e) (by linarith)).add (vanish e he)
    filter_upwards [lim.eventually (gt_mem_nhds hU),bracket e he] with n hn hb
    exact hb.2.trans_lt hn

theorem ratio_times_weight :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  ∀ {Q D : Finset ℕ} (_hd : D⊆Q),
    g D*w Q D = g Q * ((∏ p ∈ D,p : ℕ):ℝ)⁻¹ := by
  intro g w Q D hd
  have swap := Finset.prod_sdiff hd (f:=fun p : ℕ=>1-1/(p:ℝ))
  have recip : (∏ p ∈ D,1/(p:ℝ))=((∏ p ∈ D,p : ℕ):ℝ)⁻¹ := by
    simp [one_div]
  unfold g w
  rw [recip,←swap]
  ring

theorem reciprocal_euler_product_limit :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {M k : ℕ} {x y a b : ℝ} (_hab : a<b) (_nonratio : ¬ ∃ d : ℕ, 0 < d ∧ x=(d.totient:ℝ)/d) (_window : ∀ t : ℕ, M≤t → ∀ u v : ℝ, u≤v →
      finiteCDF M t v-finiteCDF M t u =
        ∑ D ∈ (QK t).powerset, if (∀ p∈D, ¬p∣M) ∧ u≤g D ∧ g D<v then w (QK t) D else 0) (_tangent : Tendsto (fun t : ℕ => (t:ℝ)*(finiteCDF M t (x+b/t)-finiteCDF M t (x+a/t)))
      atTop (𝓝 ((b-a)*y))),
    Tendsto (fun t : ℕ => (t:ℝ)*g (QK t)*
          ∑ D ∈ (QK t).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧ x+a/t≤g D ∧
            g D<x+b/t ∧ k<D.card), ((∏ p ∈ D,p : ℕ):ℝ)⁻¹) atTop (𝓝 (x*((b-a)*y))) := by
  intro cnt status g w QK finiteCDF M k x y a b hab nonratio window tangent
  have one_sub_nonneg' (p : ℕ) : 0 ≤ 1 - 1 / (p : ℝ) := @CrossingTransfer.one_sub_nonneg' p
  have QK_prime (K : ℕ) : ∀ p ∈ QK K, p.Prime := @CrossingTransfer.QK_prime K
  have many_factors_near {x : ℝ} (nonratio : ¬ ∃ n : ℕ, 0<n ∧ x=(n.totient:ℝ)/n) (k : ℕ) : ∃ η>0, ∀ D : Finset ℕ, (∀ p∈D,Nat.Prime p) → |g D-x|<η → k<D.card := @CrossingTransfer.many_factors_near x nonratio k
  have ratio_times_weight {Q D : Finset ℕ} (hd : D⊆Q) : g D*w Q D = g Q * ((∏ p ∈ D,p : ℕ):ℝ)⁻¹ := @CrossingTransfer.ratio_times_weight Q D hd
  let S (t : ℕ) := (QK t).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧ x+a/t≤g D ∧ g D<x+b/t)
  let W (t : ℕ) := ∑ D ∈ S t, w (QK t) D
  let T (t : ℕ) := ∑ D ∈ S t, g D*w (QK t) D
  have wpos (Q D : Finset ℕ) : 0 ≤ w Q D :=
    mul_nonneg (Finset.prod_nonneg (fun _ _ => by positivity))
      (Finset.prod_nonneg (fun p _=>one_sub_nonneg' p))
  have wlim : Tendsto (fun t : ℕ => (t:ℝ)*W t) atTop (𝓝 ((b-a)*y)) := by
    apply tangent.congr'
    filter_upwards [eventually_ge_atTop M] with t ht
    have ord : x+a/(t:ℝ)≤x+b/t := by
      linarith [div_le_div_of_nonneg_right hab.le (Nat.cast_nonneg t : (0:ℝ) ≤ t)]
    rw [window t ht _ _ ord]
    simp only [W,S,Finset.sum_filter]
  have bound (t : ℕ) : (x+a/t)*W t≤T t ∧ T t≤(x+b/t)*W t := by
    simp only [W,T,Finset.mul_sum]
    constructor
    · apply sum_le_sum
      intro D hD
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hD).2.2.1 (wpos _ _)
    · apply sum_le_sum
      intro D hD
      exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hD).2.2.2.le (wpos _ _)
  have div0 (r : ℝ) : Tendsto (fun t : ℕ=>r/t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=r)).mul tendsto_one_div_atTop_nhds_zero_nat
  have addlim (r : ℝ) : Tendsto (fun t : ℕ => x+r/t) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add (div0 r)
  have tlim : Tendsto (fun t : ℕ => (t:ℝ)*T t) atTop (𝓝 (x*((b-a)*y))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((addlim a).mul wlim) ((addlim b).mul wlim)
    · filter_upwards with t
      have e := mul_le_mul_of_nonneg_left (bound t).1 (Nat.cast_nonneg t : (0:ℝ)≤t)
      linarith only [e]
    · filter_upwards with t
      have e := mul_le_mul_of_nonneg_left (bound t).2 (Nat.cast_nonneg t : (0:ℝ)≤t)
      linarith only [e]
  have exactT (t) : T t = g (QK t)*(∑ D ∈ S t,((∏ p ∈ D,p : ℕ):ℝ)⁻¹) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    exact ratio_times_weight (Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1)
  obtain ⟨δ,hd,avoid⟩ := many_factors_near nonratio k
  have lower := (div0 a).eventually (Ioi_mem_nhds (show -δ < 0 by linarith))
  have upper := (div0 b).eventually (Iio_mem_nhds hd)
  apply tlim.congr'
  filter_upwards [lower,upper] with t lo hi
  change -δ < a/(t:ℝ) at lo
  change b/(t:ℝ) < δ at hi
  have good : (QK t).powerset.filter (fun D => (∀ p∈D, ¬p∣M) ∧ x+a/t≤g D ∧ g D<x+b/t ∧ k<D.card)=S t := by
    ext D
    simp only [S,Finset.mem_filter]
    constructor
    · rintro ⟨sub,cp,l,h,cnt⟩; exact ⟨sub,cp,l,h⟩
    · rintro ⟨sub,cp,l,h⟩
      refine ⟨sub,cp,l,h,avoid D (fun p hp => QK_prime t p (mem_powerset.mp sub hp)) ?_⟩
      exact abs_lt.mpr ⟨by linarith,by linarith⟩
  simp only [good,exactT]
  ring

theorem medium_displacement :
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  Tendsto (fun t : ℕ => ∑ E∈(medium t).powerset,
        w (medium t) E*((t:ℝ)*∑ p∈E,1/(p:ℝ))) atTop (𝓝 0) := by
  intro w QK medium
  have weight_tail_mean (Q : Finset ℕ) (t : ℝ) : ∑ D∈Q.powerset, w Q D*(t*∑ p∈D,1/(p:ℝ)) = t*∑ p∈Q,1/(p:ℝ)^2 := @CrossingTransfer.weight_tail_mean Q t
  have prime_inverse_square_tail_tendsto (b : ℕ → ℕ) : Tendsto (fun t : ℕ => (t:ℝ) * ∑ p ∈ (Finset.Ioc t (b t)).filter Nat.Prime,1/(p:ℝ)^2)
        atTop (𝓝 0) := @CrossingTransfer.prime_inverse_square_tail_tendsto b
  have eqn (t : ℕ) : medium t = (Finset.Ioc t (t^4)).filter Nat.Prime := by
    ext p
    simp only [medium,QK,Finset.mem_sdiff,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioc]
    by_cases h : p.Prime
    · simp [h]; omega
    · simp [h]
  simpa only [weight_tail_mean,eqn] using prime_inverse_square_tail_tendsto (fun t => t^4)

theorem large_tangent :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let smallWeight (M t : ℕ) (D : Finset ℕ) : ℝ :=
    if ∀ p∈D, ¬p∣M then w (QK t) D else 0
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  ∀ {x y δ : ℝ} {M : ℕ} (_hm : 0 < M) (_hδ : 0 < δ) (f : ℝ → ℝ) (_dens : ∀ c ∈ Icc (x-δ) (x+δ),
      {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity (f c)) (_hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x) (a b : ℝ) (_hab : a<b),
    Tendsto (fun t : ℕ => (t:ℝ)*(∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
          if x+a/t ≤ g D*g E ∧ g D*g E < x+b/t then smallWeight M t D*w (medium t) E else 0))
          atTop (𝓝 ((b-a)*y)) := by
  intro g w QK smallWeight medium x y δ M hm hδ f dens hd a b hab
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  have finite_tangent {x y δ : ℝ} {M : ℕ} (hm : 0<M) (hδ : 0<δ) (f : ℝ → ℝ) (dens : ∀ c ∈ Icc (x-δ) (x+δ),
        {k : ℕ | k.Coprime M ∧ (k.totient:ℝ)<c*k}.HasDensity (f c)) (hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x) (a : ℝ) : Tendsto (fun n : ℕ => (n:ℝ)*(finiteCDF M (n^4) (x+a/(n:ℝ))-f x))
        atTop (𝓝 (a*y)) := @CrossingTransfer.finite_tangent x y δ M hm hδ f dens hd a
  have window_large {M t : ℕ} (hm : 0<M) (hmt : M≤t) {u v : ℝ} (huv : u≤v) : finiteCDF M (t^4) v - finiteCDF M (t^4) u =
      ∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
        if u≤g D*g E ∧ g D*g E<v then smallWeight M t D*w (medium t) E else 0 := @CrossingTransfer.window_large M t hm hmt u v huv
  rw [sub_mul]
  apply ((finite_tangent hm hδ f dens hd b).sub (finite_tangent hm hδ f dens hd a)).congr'
  filter_upwards [eventually_ge_atTop M] with t ht
  have ord : x+a/(t:ℝ) ≤ x+b/t := by gcongr
  rw [←window_large hm ht ord]
  ring

theorem large_bound :
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let smallWeight (M t : ℕ) (D : Finset ℕ) : ℝ :=
    if ∀ p∈D, ¬p∣M then w (QK t) D else 0
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  ∀ {x y δ : ℝ} {M : ℕ} (_hm : 0 < M) (_hδ : 0 < δ) (f : ℝ → ℝ) (_dens : ∀ c ∈ Icc (x-δ) (x+δ),
      {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity (f c)) (_hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x),
    ∃ C > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ u : ℝ, 1≤u →
          (t:ℝ)*(∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
            if |g D*g E-x|≤u/t then smallWeight M t D*w (medium t) E else 0) ≤ C*u := by
  intro g w QK smallWeight medium x y δ M hm hδ f dens hd
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  have small_weight_pos {M t : ℕ} (D : Finset ℕ) : 0 ≤ smallWeight M t D := @CrossingTransfer.small_weight_pos M t D
  have window_large {M t : ℕ} (hm : 0<M) (hmt : M≤t) {u v : ℝ} (huv : u≤v) : finiteCDF M (t^4) v - finiteCDF M (t^4) u =
      ∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
        if u≤g D*g E ∧ g D*g E<v then smallWeight M t D*w (medium t) E else 0 := @CrossingTransfer.window_large M t hm hmt u v huv
  have bernoulli_nonneg (Q D : Finset ℕ) : 0 ≤ w Q D := @CrossingTransfer.bernoulli_nonneg Q D
  have finiteCDF_uniform_bound {x y δ : ℝ} {M : ℕ} (hm : 0 < M) (hδ : 0 < δ) (f : ℝ → ℝ) (dens : ∀ c ∈ Icc (x-δ) (x+δ),
        {k : ℕ | k.Coprime M ∧ (k.totient:ℝ)<c*k}.HasDensity (f c)) (hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x) : ∃ C > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ v : ℝ, 0 ≤ v →
        finiteCDF M (t^4) (x+(v+1)/t)-finiteCDF M (t^4) (x-(v+1)/t) ≤ C*(v+1)/t := @CrossingTransfer.finiteCDF_uniform_bound x y δ M hm hδ f dens hd
  obtain ⟨C,hC,bd⟩ := finiteCDF_uniform_bound hm hδ f dens hd
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [bd,eventually_ge_atTop M] with t bound hmt
  have tp : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  intro u hu
  have rad : 0<(u+1)/(t:ℝ) := by positivity
  have wide : u/(t:ℝ)<(u+1)/t := by gcongr; linarith
  have incl : (∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
      if |g D*g E-x|≤u/t then smallWeight M t D*w (medium t) E else 0) ≤
      finiteCDF M (t^4) (x+(u+1)/t)-finiteCDF M (t^4) (x-(u+1)/t) := by
    rw [window_large hm hmt (by linarith)]
    apply Finset.sum_le_sum; intro D _
    apply Finset.sum_le_sum; intro E _
    by_cases h : |g D*g E-x|≤u/t
    · have lr := abs_le.mp h
      simp [h,show x-(u+1)/t ≤ g D*g E by linarith,show g D*g E < x+(u+1)/t by linarith]
    · rw [if_neg h]
      split_ifs
      · exact mul_nonneg (small_weight_pos D) (bernoulli_nonneg _ _)
      · rfl
  have est := (mul_le_mul_of_nonneg_left (incl.trans (bound u (by linarith))) tp.le)
  rw [show (t:ℝ)*(C*(u+1)/t)=C*(u+1) by field_simp] at est
  linarith [mul_le_mul_of_nonneg_left hu hC.le]

set_option maxHeartbeats 2000000 in
theorem natural_tangent :
  let cnt (S : Set ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter (· ∈ S)).card
  let status (Q : Finset ℕ) (n : ℕ) : Finset ℕ := Q.filter (· ∣ n)
  let g (D : Finset ℕ) : ℝ := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  let QK (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter Nat.Prime
  let finiteCDF (M K : ℕ) (c : ℝ) : ℝ :=
    let period := M*∏ p ∈ QK K,p
    (cnt {n | n.Coprime M ∧ g (status (QK K) n)<c} period : ℝ)/period
  ∀ {x y δ : ℝ} {M : ℕ} (_hm : 0<M) (_hδ : 0<δ) (_hy : 0≤y) (f : ℝ → ℝ) (_dens : ∀ c ∈ Icc (x-δ) (x+δ),
      {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity (f c)) (_hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x) (a b : ℝ) (_hab : a<b),
    Tendsto (fun t : ℕ => (t:ℝ)*(finiteCDF M t (x+b/t)-finiteCDF M t (x+a/t)))
          atTop (𝓝 ((b-a)*y)) := by
  intro cnt status g QK finiteCDF x y δ M hm hδ hy f dens hd a b hab
  let w (Q D : Finset ℕ) : ℝ :=
    (∏ p ∈ D, 1 / (p : ℝ)) * ∏ p ∈ Q \ D, (1 - 1 / (p : ℝ))
  let smallWeight (M t : ℕ) (D : Finset ℕ) : ℝ :=
    if ∀ p∈D, ¬p∣M then w (QK t) D else 0
  let medium (t : ℕ) : Finset ℕ := QK (t^4) \ QK t
  have sum_w (Q : Finset ℕ) : ∑ D ∈ Q.powerset, w Q D = 1 := @CrossingTransfer.sum_w Q
  have small_weight_pos {M t : ℕ} (D : Finset ℕ) : 0 ≤ smallWeight M t D := @CrossingTransfer.small_weight_pos M t D
  have window_small {M t : ℕ} (hm : 0<M) (hmt : M≤t) {u v : ℝ} (huv : u≤v) : finiteCDF M t v - finiteCDF M t u =
      ∑ D∈(QK t).powerset, if u≤g D ∧ g D<v then smallWeight M t D else 0 := @CrossingTransfer.window_small M t hm hmt u v huv
  have bernoulli_nonneg (Q D : Finset ℕ) : 0 ≤ w Q D := @CrossingTransfer.bernoulli_nonneg Q D
  have small_shift (t : ℕ) (ht : 0<t) (D E : Finset ℕ) : 0≤g D-g D*g E ∧ g D-g D*g E≤((t:ℝ)*∑ p∈E,1/(p:ℝ))/t := @CrossingTransfer.small_shift t ht D E
  have medium_displacement  : Tendsto (fun t : ℕ => ∑ E∈(medium t).powerset,
        w (medium t) E*((t:ℝ)*∑ p∈E,1/(p:ℝ))) atTop (𝓝 0) := @CrossingTransfer.medium_displacement 
  have large_tangent {x y δ : ℝ} {M : ℕ} (hm : 0 < M) (hδ : 0 < δ) (f : ℝ → ℝ) (dens : ∀ c ∈ Icc (x-δ) (x+δ),
        {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity (f c)) (hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x) (a b : ℝ) (hab : a<b) : Tendsto (fun t : ℕ => (t:ℝ)*(∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
        if x+a/t ≤ g D*g E ∧ g D*g E < x+b/t then smallWeight M t D*w (medium t) E else 0))
        atTop (𝓝 ((b-a)*y)) := @CrossingTransfer.large_tangent x y δ M hm hδ f dens hd a b hab
  have large_bound {x y δ : ℝ} {M : ℕ} (hm : 0 < M) (hδ : 0 < δ) (f : ℝ → ℝ) (dens : ∀ c ∈ Icc (x-δ) (x+δ),
        {n : ℕ | n.Coprime M ∧ (n.totient:ℝ)<c*n}.HasDensity (f c)) (hd : HasDerivWithinAt f y (Icc (x-δ) (x+δ)) x) : ∃ C > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ u : ℝ, 1≤u →
        (t:ℝ)*(∑ D∈(QK t).powerset, ∑ E∈(medium t).powerset,
          if |g D*g E-x|≤u/t then smallWeight M t D*w (medium t) E else 0) ≤ C*u := @CrossingTransfer.large_bound x y δ M hm hδ f dens hd
  obtain ⟨C,hC,bound⟩ := large_bound hm hδ f dens hd
  have transfer := finite_scaled_window_limit (I:=fun _=> Finset ℕ) (J:=fun _=> Finset ℕ)
    (fun t => (QK t).powerset) (fun t => (medium t).powerset) (smallWeight M)
    (fun t => w (medium t)) (fun _ => g) (fun t E => (t:ℝ)*∑ p∈E,1/(p:ℝ))
    (fun _ D E => g D*g E) (fun t => (t:ℝ)) x C y hC.le hy
  dsimp only at transfer
  have basic : ∀ᶠ t : ℕ in atTop, (0:ℝ)<t ∧ (∀ D∈(QK t).powerset, 0 ≤ smallWeight M t D) ∧
      (∀ E∈(medium t).powerset, 0 ≤ w (medium t) E) ∧
      (∀ E∈(medium t).powerset, 0 ≤ (t:ℝ)*∑ p∈E,1/(p:ℝ)) ∧
      (∑ E∈(medium t).powerset,w (medium t) E)=1 ∧
      ∀ D∈(QK t).powerset,∀ E∈(medium t).powerset,0≤g D-g D*g E ∧
        g D-g D*g E≤((t:ℝ)*∑ p∈E,1/(p:ℝ))/t := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have tp : 0<t := by omega
    refine ⟨by exact_mod_cast tp,fun D _ => small_weight_pos D,
      fun E _ => bernoulli_nonneg _ E,?_,sum_w _,fun D _ E _ => small_shift t tp D E⟩
    intro E _; positivity
  apply (transfer basic medium_displacement bound (large_tangent hm hδ f dens hd) a b hab).congr'
  filter_upwards [eventually_ge_atTop M] with t ht
  rw [window_small (show 0<M by omega) ht (show x+a/(t:ℝ)≤x+b/t by gcongr)]


end CrossingTransfer

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

/-- Summing an eventual inequality costs a fixed initial segment. -/
lemma sum_eventually_le {f g : ℕ → ℝ} (h : ∀ᶠ i in atTop, f i ≤ g i) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∑ i ∈ range n, f i ≤ C + ∑ i ∈ range n, g i := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  refine ⟨(∑ i ∈ range m, f i) - ∑ i ∈ range m, g i, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  rw [← sum_range_add_sum_Ico f hn, ← sum_range_add_sum_Ico g hn]
  linarith only [sum_le_sum (s:=Ico m n) (f:=f) (g:=g) fun i hi => hm i (mem_Ico.mp hi).1]

lemma weighted_zero {f g : ℕ → ℝ} (hg : ∀ᶠ i in atTop, 0 < g i)
    (divg : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop)
    (hf : Tendsto (fun i => f i / g i) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ range n, f i) / ∑ i ∈ range n, g i) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε/2 := by positivity
  obtain ⟨C,hC⟩ := sum_eventually_le (f:=fun i => |f i|) (g:=fun i => ε/2 * g i) (by
    filter_upwards [hg, (Metric.tendsto_nhds.mp hf) _ he] with i hi hb
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hi, div_lt_iff₀ hi] at hb
    exact hb.le)
  filter_upwards [hC,divg.eventually_gt_atTop 0,divg.eventually_gt_atTop (C/(ε/2))] with n h1 h2 h3
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos h2, div_lt_iff₀ h2]
  rw [div_lt_iff₀ he] at h3
  rw [← mul_sum] at h1
  linarith only [abs_sum_le_sum_abs f (range n),h1,h3]

lemma weighted_limit {f g : ℕ → ℝ} {a : ℝ} (hg : ∀ᶠ i in atTop, 0 < g i)
    (divg : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop)
    (hf : Tendsto (fun i => f i / g i) atTop (𝓝 a)) :
    Tendsto (fun n => (∑ i ∈ range n, f i) / ∑ i ∈ range n, g i) atTop (𝓝 a) := by
  have z := weighted_zero (f:=fun i => f i - a * g i) hg divg (by
    have h := hf.sub_const a
    rw [sub_self] at h
    apply h.congr'
    filter_upwards [hg] with i hi
    field_simp)
  have h := z.add_const a
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [divg.eventually_gt_atTop 0] with n hn
  rw [sum_sub_distrib, ← mul_sum]
  field_simp
  ring

end CrossingEstimates

open Filter Finset Topology
open scoped Classical
namespace CrossingEstimates
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos50.erdos_50.R2.lean (via LTS Wiki)
private lemma mem_smallPrimes {m p : ℕ} : p ∈ ((Finset.range (m + 1)).filter Nat.Prime) ↔ p ≤ m ∧ p.Prime := by
  simp

private lemma one_sub_inv_nonneg (p : ℕ) : 0 ≤ 1 - (p : ℝ)⁻¹ := by
  by_cases hp : p = 0
  · simp [hp]
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast Nat.pos_of_ne_zero hp
  have h := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp'
  simpa [one_div, sub_nonneg] using h

private lemma weighted_prime_reciprocals {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), Real.log (p : ℝ) / p) ≤ 2 * Real.log (m : ℝ) := by
  classical
  let P := ((Finset.range (m + 1)).filter Nat.Prime)
  let S := (Finset.range (m + 1)).filter (fun n => n ≠ 0)
  let w (p : ℕ) := Real.log (p : ℝ)
  have hupper : (∑ p ∈ P, ((m / p : ℕ) : ℝ) * w p) ≤ m * w m := by
    calc
      _ = ∑ p ∈ P, ∑ n ∈ S, if p ∣ n then w p else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter,
          Nat.card_multiples']
      _ = ∑ n ∈ S, ∑ p ∈ P, if p ∣ n then w p else 0 := Finset.sum_comm
      _ ≤ ∑ _n ∈ S, w m := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨hnm, hn0⟩ := Finset.mem_filter.mp hn
        have hnm' : n ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hnm)
        have hP : P.filter (fun p => p ∣ n) = n.primeFactors := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.mem_primeFactors, P]
          exact ⟨fun ⟨⟨_, hp⟩, hpd⟩ => ⟨hp, hpd, hn0⟩,
            fun ⟨hp, hpd, _⟩ => ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpd).trans hnm', hp⟩, hpd⟩⟩
        rw [← Finset.sum_filter, hP]
        have hprod : 0 < ∏ p ∈ n.primeFactors, p :=
          Finset.prod_pos fun p hp => (Nat.mem_primeFactors.mp hp).1.pos
        have hle : (∏ p ∈ n.primeFactors, p) ≤ m :=
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.prod_primeFactors_dvd n)).trans hnm'
        have hlog := Real.log_le_log (Nat.cast_pos.mpr hprod : 0 < (((∏ p ∈ n.primeFactors, p) : ℕ) : ℝ))
          (Nat.cast_le.mpr hle : (((∏ p ∈ n.primeFactors, p) : ℕ) : ℝ) ≤ m)
        push_cast at hlog
        rwa [Real.log_prod (fun p hp => by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)] at hlog
      _ = _ := by simp [S, Finset.filter_ne']
  have hlower : ((m : ℝ) / 2) * (∑ p ∈ P, w p / p) ≤
      ∑ p ∈ P, ((m / p : ℕ) : ℝ) * w p := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpm, hprime⟩ := mem_smallPrimes.mp hp
    have hp' : (0 : ℝ) < p := by exact_mod_cast hprime.pos
    have hfloor : (m : ℝ) ≤ 2 * ((m / p : ℕ) : ℝ) * p := by
      have hmod := Nat.mod_lt m hprime.pos
      have hquot : 1 ≤ m / p := (Nat.le_div_iff_mul_le hprime.pos).mpr (by simpa using hpm)
      have hmle : m ≤ 2 * (m / p) * p := by
        have hterm := Nat.mul_le_mul_right p hquot
        have hdiv := Nat.mod_add_div m p
        nlinarith only [hterm, hdiv, hmod]
      exact_mod_cast hmle
    have hbound := (div_le_iff₀ hp').mpr (show (m : ℝ) / 2 ≤ ((m / p : ℕ) : ℝ) * p by linarith)
    calc
      _ = ((m : ℝ) / 2 / p) * w p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound
        (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le : (1 : ℝ) ≤ p))
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  apply le_of_mul_le_mul_left ?_ (show 0 < (m : ℝ) / 2 by positivity)
  convert hlower.trans hupper using 1
  change (m : ℝ) / 2 * (2 * Real.log (m : ℝ)) = (m : ℝ) * Real.log (m : ℝ)
  ring

private lemma inverse_zeta_bound {t : ℝ} (ht : 0 < t) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (1 + t⁻¹)⁻¹ ≤ ∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - t)) := by
  let s : ℝ := -1 - t
  have hs : s < -1 := by dsimp [s]; linarith
  let F : ℕ →* ℝ :=
    { toFun := fun n => (n : ℝ) ^ s
      map_one' := by simp
      map_mul' := by intro a b; push_cast; exact Real.mul_rpow (by positivity) (by positivity) }
  have hsum : Summable F := by
    change Summable (fun n : ℕ => (n : ℝ) ^ s)
    have h := Real.summable_one_div_nat_rpow.mpr (show 1 < -s by linarith)
    simpa only [one_div, Real.rpow_neg (Nat.cast_nonneg _), neg_neg, inv_inv] using h
  have hnorm {p : ℕ} (hp : p.Prime) : ‖F p‖ < 1 := by
    rw [Real.norm_of_nonneg (by change 0 ≤ (p : ℝ) ^ s; positivity)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  have heq := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := F) hnorm P).2.tsum_eq
  rw [Finset.filter_eq_self.mpr hP] at heq
  have htsum : (∑' n : ℕ, F n) ≤ 1 + t⁻¹ := by
    have hant : AntitoneOn (fun x : ℝ => x ^ s) (Set.Ici ((1 : ℕ) : ℝ)) :=
      fun x hx y _ hxy => Real.rpow_le_rpow_of_nonpos
        (zero_lt_one.trans_le (by simpa only [Nat.cast_one] using Set.mem_Ici.mp hx)) hxy (by linarith)
    have htail := hant.tsum_comp_add_le_integral 1
      (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
      (fun x hx => Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) s)
    rw [integral_Ioi_rpow_of_lt hs (by norm_num)] at htail
    have hshift : Summable (fun n : ℕ => F (n + 1)) :=
      hsum.comp_injective (fun _ _ hab => Nat.add_right_cancel hab)
    rw [hsum.tsum_eq_zero_add, hshift.tsum_eq_zero_add]
    change ((0 : ℕ) : ℝ) ^ s +
      (((0 + 1 : ℕ) : ℝ) ^ s + ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ s) ≤ _
    rw [Nat.zero_add, Nat.cast_zero, Nat.cast_one, Real.zero_rpow (by linarith), Real.one_rpow, zero_add]
    have hs1 : s + 1 = -t := by dsimp [s]; ring
    rw [hs1] at htail
    exact add_le_add le_rfl (by
      simpa only [Nat.cast_one, Real.one_rpow, neg_div, div_neg, neg_neg, one_div] using htail)
  have hsub : (∑' n : Nat.factoredNumbers P, F n) ≤ ∑' n : ℕ, F n :=
    hsum.tsum_subtype_le F (Nat.factoredNumbers P) (fun n => by change 0 ≤ (n : ℝ) ^ s; positivity)
  have hp : ∀ p ∈ P, 0 < 1 - F p := by
    intro p hp
    have h := hnorm (hP p hp)
    rw [Real.norm_of_nonneg (by change 0 ≤ (p : ℝ) ^ s; positivity)] at h
    exact sub_pos.mpr h
  have hprod : 0 < ∏ p ∈ P, (1 - F p) := Finset.prod_pos hp
  have hle := hsub.trans htsum
  rw [heq, Finset.prod_inv_distrib] at hle
  exact (inv_le_comm₀ (by positivity) hprod).mpr hle

-- Compare with the absolutely convergent Euler product at 1 + t.
lemma prime_product_log_bound {m : ℕ} (hm : 0 < m) :
    Real.exp (-4) / (2 + Real.log (m : ℝ)) ≤
      ∏ p ∈ ((Finset.range (m + 1)).filter Nat.Prime), (1 - (p : ℝ)⁻¹) := by
  let P := ((Finset.range (m + 1)).filter Nat.Prime)
  let t := (1 + Real.log (m : ℝ))⁻¹
  let D := ∏ p ∈ P, (1 - (p : ℝ)⁻¹)
  let v (p : ℕ) := 2 * t * (Real.log (p : ℝ) / p)
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  have ht : 0 < t := by dsimp [t]; positivity
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_smallPrimes.mp hp).2
  have hlocal (p : ℕ) (hp : p ∈ P) :
      1 - (p : ℝ) ^ (-1 - t) ≤ (1 - (p : ℝ)⁻¹) * Real.exp (v p) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p hp).two_le
    have hpp : (0 : ℝ) < p := by linarith
    let a := (p : ℝ)⁻¹
    let b := t * Real.log (p : ℝ)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have ha2 : a ≤ 1 / 2 := by
      simpa [a, one_div] using inv_anti₀ (by norm_num : 0 < (2 : ℝ)) hp2
    have hb : 0 ≤ b := by
      exact mul_nonneg ht.le (Real.log_nonneg (by linarith))
    have hab : 0 ≤ a * b := mul_nonneg ha hb
    have hv : v p = 2 * (a * b) := by dsimp [v, a, b]; rw [div_eq_mul_inv]; ring
    have hpow : (p : ℝ) ^ (-1 - t) = a * Real.exp (-b) := by
      rw [sub_eq_add_neg, Real.rpow_add hpp, Real.rpow_neg_one, Real.rpow_def_of_pos hpp]
      congr 2
      dsimp [b]
      ring
    rw [hpow, hv]
    have hexp : 1 + 2 * (a * b) ≤ Real.exp (2 * (a * b)) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * (a * b))
    calc
      _ = 1 - a + a * (1 - Real.exp (-b)) := by ring
      _ ≤ 1 - a + a * b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (show 1 - Real.exp (-b) ≤ b by linarith [Real.one_sub_le_exp_neg b]) ha)
      _ ≤ (1 - a) * (1 + 2 * (a * b)) := by
        nlinarith only [mul_nonneg (show 0 ≤ 1 - 2 * a by linarith) hab]
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp
        (by linarith)
  have hsum : (∑ p ∈ P, v p) ≤ 4 := by
    dsimp only [v]
    rw [← Finset.mul_sum]
    have htlog : t * Real.log (m : ℝ) ≤ 1 := by
      rw [show t = (1 + Real.log (m : ℝ))⁻¹ by rfl, ← div_eq_inv_mul]
      exact (div_le_one₀ (by positivity)).mpr (by linarith)
    have h := mul_le_mul_of_nonneg_left (weighted_prime_reciprocals hm) (by positivity : 0 ≤ 2 * t)
    nlinarith only [h, htlog]
  have hD : 0 ≤ D := Finset.prod_nonneg fun p _ => one_sub_inv_nonneg p
  have hprod : (∏ p ∈ P, (1 - (p : ℝ) ^ (-1 - t))) ≤ D * Real.exp 4 := by
    calc
      _ ≤ ∏ p ∈ P, (1 - (p : ℝ)⁻¹) * Real.exp (v p) := by
        refine Finset.prod_le_prod (fun p hp => sub_nonneg.mpr ?_) hlocal
        have hp1 : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
        exact (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)).le
      _ = D * Real.exp (∑ p ∈ P, v p) := by rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum) hD
  have hz := (inverse_zeta_bound ht P hprime).trans hprod
  rw [show t⁻¹ = 1 + Real.log (m : ℝ) by simp [t],
    show (1 : ℝ) + (1 + Real.log (m : ℝ)) = 2 + Real.log (m : ℝ) by ring] at hz
  change Real.exp (-4) / (2 + Real.log (m : ℝ)) ≤ D
  rw [Real.exp_neg, div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ (Real.exp_pos 4)).mpr hz
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos50.erdos_50.R2.H2.R1.H2.R1.H1.R1.lean (via LTS Wiki)
theorem product_tendsto_zero :
    Tendsto (fun t : ℕ => ∏ p ∈ (range (t+1)).filter Nat.Prime, (1-1/(p:ℝ)))
      atTop (𝓝 0) := by
  let f := Set.indicator {p : ℕ | p.Prime} (fun p : ℕ => (1:ℝ)/p)
  have fpos (p : ℕ) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => by positivity) p
  have divg := (not_summable_iff_tendsto_nat_atTop_of_nonneg fpos).mp not_summable_one_div_on_primes
  have grow : Tendsto (fun t : ℕ => ∑ p ∈ (range (t+1)).filter Nat.Prime, (1:ℝ)/p)
      atTop atTop := by
    apply (divg.comp (tendsto_add_atTop_nat 1)).congr
    intro t
    change (∑ p ∈ range (t+1),f p) = _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p.Prime <;> simp [f, h]
  have ult := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp grow)
  apply squeeze_zero (fun t => Finset.prod_nonneg (fun p hp => ?_)) (fun t => ?_) ult
  · have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    exact sub_nonneg.mpr ((div_le_one₀ (lt_of_lt_of_le zero_lt_one hp')).mpr hp')
  · change _ ≤ Real.exp (-(∑ p ∈ (range (t+1)).filter Nat.Prime, (1:ℝ)/p))
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod _ (fun p _ => Real.one_sub_le_exp_neg _)
    intro p hp
    have hp' : (1:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    exact sub_nonneg.mpr ((div_le_one₀ (lt_of_lt_of_le zero_lt_one hp')).mpr hp')

end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

lemma wheel_pos (n : ℕ) :
    0 < ∏ p ∈ (range (n+1)).filter Nat.Prime, (1-1/(p:ℝ)) := by
  refine prod_pos fun p hp => ?_
  have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
  exact sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr h)

lemma scale_growth :
    let M (n : ℕ) := ∏ p ∈ (range (n+1)).filter Nat.Prime, (1-1/(p:ℝ))
    let g (n : ℕ) := ((n:ℝ)*M n)⁻¹
    let B (n : ℕ) := ∑ t ∈ range (n+1), g t
    Tendsto B atTop atTop ∧ Tendsto (fun n => (M n)⁻¹ / B n) atTop (𝓝 0) := by
  intro M g B
  have pos := wheel_pos
  have gpos : ∀ᶠ n in atTop, 0 < g n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_pos.mpr (mul_pos (by exact_mod_cast hn) (pos n))
  have hl (n : ℕ) : Real.log (n+1:ℝ) ≤ ∑ t ∈ range (n+1), (t:ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic n
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h.trans (sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_Icc.mp hi).2)) (fun _ _ _ => by positivity))
  have hB : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop_mono' atTop ?_ hlog
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.cast_succ]
    apply (hl k).trans
    apply sum_le_sum
    intro i hi
    have hle : M i ≤ 1 :=
      prod_le_one (fun p hp => by
        have h : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
        exact (sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr h)).le)
        (fun p _ => sub_le_self _ (by positivity))
    by_cases hz : i = 0
    · simp [g,hz]
    exact inv_anti₀ (mul_pos (by positivity) (pos i))
      (mul_le_of_le_one_right (Nat.cast_nonneg _) hle)
  have divB : Tendsto B atTop atTop := hB.comp (tendsto_add_atTop_nat 1)
  refine ⟨divB,?_⟩
  have hav := weighted_zero (f:=fun i => (i:ℝ)⁻¹) gpos hB (by
    apply product_tendsto_zero.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change M n = (n:ℝ)⁻¹ / ((n:ℝ) * M n)⁻¹
    rw [div_inv_eq_mul, inv_mul_cancel_left₀ (by positivity)])
  have hu := ((divB.const_div_atTop 2).add (hav.comp (tendsto_add_atTop_nat 1))).mul_const (Real.exp 4)
  simp only [zero_add, zero_mul] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [divB.eventually_gt_atTop 0] with n hn
    exact div_nonneg (inv_nonneg.mpr (pos n).le) hn.le
  filter_upwards [divB.eventually_gt_atTop 0,eventually_gt_atTop 0] with n hn hn'
  change (M n)⁻¹ / B n ≤ (2 / B n + (∑ i ∈ range (n+1), (i:ℝ)⁻¹) / B n)*Real.exp 4
  rw [← add_div, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hn.le
  have h := prime_product_log_bound hn'
  have ha : Real.exp (-4) / (2 + Real.log (n:ℝ)) ≤ M n := by simpa [M,one_div] using h
  have logpos : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn')
  have lower := inv_anti₀ (by positivity) ha
  rw [inv_div, Real.exp_neg, div_inv_eq_mul] at lower
  exact lower.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ((Real.log_le_log (by positivity) (by linarith : (n:ℝ)≤n+1)).trans (hl n)) _)
    (Real.exp_pos _).le)

end CrossingEstimates


open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

/-- Count integer observation times. Discarding unfinished intervals costs
at most N times the mass still active. Each completed interval costs at
most one unit of rounding. -/
lemma lifetime_bounds (p N : ℕ) (L w : ℝ) (hw : 0 ≤ w) :
    let S := ∑ t ∈ range (N+1), if p ≤ t ∧ (t:ℝ) ≤ L then w else 0
    let A := if (p:ℝ) ≤ L ∧ L ≤ N then (L-p)*w else 0
    let U := if p ≤ N ∧ (N:ℝ) ≤ L then w else 0
    A ≤ S ∧ S ≤ A + w + (N:ℝ)*U := by
  intro S A U
  have hS : 0 ≤ S := sum_nonneg fun i _ => by split <;> simp [hw]
  have hU : 0 ≤ U := by unfold U; split <;> simp [hw]
  have hA : 0 ≤ A := by
    unfold A
    split
    · exact mul_nonneg (sub_nonneg.mpr (by tauto)) hw
    · exact le_rfl
  by_cases hp : (p:ℝ) ≤ L ∧ L ≤ N
  · have hl : 0 ≤ L := (Nat.cast_nonneg _).trans hp.1
    have hpf : p ≤ ⌊L⌋₊ := Nat.le_floor hp.1
    have hf : ⌊L⌋₊ ≤ N := by exact_mod_cast (Nat.floor_le hl).trans hp.2
    have he : (range (N+1)).filter (fun t => p ≤ t ∧ (t:ℝ) ≤ L) = Icc p ⌊L⌋₊ := by
      ext t
      rw [mem_filter, mem_range, mem_Icc, ← Nat.le_floor_iff hl]
      omega
    have hs : S = (↑⌊L⌋₊ + 1 - (p:ℝ))*w := by
      unfold S
      rw [← sum_filter, he, sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.cast_sub (by omega)]
      push_cast
      rfl
    have ha : A = (L-p)*w := if_pos hp
    rw [hs, ha]
    constructor
    · exact mul_le_mul_of_nonneg_right (by linarith [Nat.lt_floor_add_one L]) hw
    · have h := mul_le_mul_of_nonneg_right (Nat.floor_le hl) hw
      nlinarith only [h, mul_nonneg (Nat.cast_nonneg N) hU]
  rw [show A = 0 from if_neg hp]
  refine ⟨hS, ?_⟩
  by_cases alive : p ≤ N ∧ (N:ℝ) ≤ L
  · rw [show U = w from if_pos alive]
    calc
      S ≤ ∑ _t ∈ range (N+1), w := by
        apply sum_le_sum; intro i hi; split <;> simp [hw]
      _ = 0 + w + (N:ℝ)*w := by simp [add_mul,add_comm]
  have zero : S = 0 := by
    apply sum_eq_zero
    intro i hi
    apply if_neg
    rintro ⟨hpi,hiL⟩
    have hin : i ≤ N := Nat.le_of_lt_succ (mem_range.mp hi)
    exact hp ⟨le_trans (by exact_mod_cast hpi) hiL, le_of_not_ge
      (fun h => alive ⟨hpi.trans hin,h⟩)⟩
  rw [zero]; positivity

lemma wheel_sum (Q : Finset ℕ) (hq : ∀ p ∈ Q, Nat.Prime p) :
    (∑ D ∈ Q.powerset, ((∏ p ∈ D, p : ℕ):ℝ)⁻¹) ≤
      (∏ p ∈ Q, (1-1/(p:ℝ)))⁻¹ := by
  simp only [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_one_add]
  apply Finset.prod_le_prod (fun p _ => by positivity)
  intro p hp
  have h : (1:ℝ)<p := by exact_mod_cast (hq p hp).one_lt
  have hpos := sub_pos.mpr ((div_lt_one (by linarith : (0:ℝ)<p)).mpr h)
  rw [← one_div (1-1/(p:ℝ)),le_div_iff₀ hpos,one_div]
  nlinarith [sq_nonneg ((p:ℝ)⁻¹)]

end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

/-- Count a window using a single fixed prime universe, even at time zero. -/
theorem at_time {x : ℝ} (hx : x<1) {t N : ℕ} (ht : t ≤ N) :
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let L (D : Finset ℕ) := x/(x-r D)
    (∑ D ∈ (Q t).powerset.filter (fun D => x-x/t ≤ r D ∧ r D < x), w D) =
      ∑ D ∈ (Q N).powerset.filter (fun D => r D < x),
        if D.sup id ≤ t ∧ (t:ℝ) ≤ L D then w D else 0 := by
  intro Q r w L
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext D
  simp only [mem_filter, mem_powerset, Finset.sup_le_iff, id_eq]
  have sub : D ⊆ Q t ↔ D ⊆ Q N ∧ ∀ z ∈ D, z ≤ t := by
    simp only [Finset.subset_iff, Q, mem_filter, mem_range, Nat.lt_succ_iff]
    exact ⟨fun h => ⟨fun z hz => ⟨(h hz).1.trans ht,(h hz).2⟩,fun z hz => (h hz).1⟩,
      fun h z hz => ⟨h.2 z hz,(h.1 hz).2⟩⟩
  rw [sub]
  by_cases hN : D ⊆ Q N
  case neg => simp [hN]
  by_cases hd : r D < x
  · by_cases bound : ∀ z ∈ D, z ≤ t
    · have hpos : 0 < t := by
        by_contra! h
        have empty : D = ∅ := eq_empty_of_forall_notMem fun z hz => by
          have := bound z hz
          have hz0 : z = 0 := by omega
          exact (mem_filter.mp (hN hz)).2.ne_zero hz0
        simp [empty,r] at hd
        linarith
      have ht' : 0 < (t:ℝ) := by exact_mod_cast hpos
      have equiv : x-x/t ≤ r D ↔ (t:ℝ) ≤ L D := by
        unfold L
        rw [le_div_iff₀ (sub_pos.mpr hd),sub_le_comm, le_div_iff₀ ht', mul_comm (x-r D)]
      simp [equiv,hd,and_assoc]
    · simp [bound]
  · simp [hd]

theorem completed_bounds {x : ℝ} (hx : x<1) (N : ℕ) :
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let L (D : Finset ℕ) := x/(x-r D)
    let S (t : ℕ) := ∑ D ∈ (Q t).powerset.filter (fun D => x-x/t ≤ r D ∧ r D < x), w D
    let A := ∑ D ∈ (Q N).powerset.filter (fun D =>
      r D < x ∧ ((D.sup id:ℕ):ℝ) ≤ L D ∧ L D ≤ N), (L D - (D.sup id : ℕ))*w D
    A ≤ ∑ t ∈ range (N+1), S t ∧
      (∑ t ∈ range (N+1), S t) ≤ A + (r (Q N))⁻¹ + (N:ℝ)*S N := by
  intro Q r w L S A
  let F := (Q N).powerset.filter (fun D => r D < x)
  let f (D : Finset ℕ) (i : ℕ) := if D.sup id ≤ i ∧ (i:ℝ) ≤ L D then w D else 0
  let a (D : Finset ℕ) := if ((D.sup id:ℕ):ℝ) ≤ L D ∧ L D ≤ N then (L D - (D.sup id : ℕ))*w D else 0
  have ha : A = ∑ D ∈ F, a D := by
    unfold A F a
    rw [← sum_filter, filter_filter]
  have hs : (∑ t ∈ range (N+1), S t) = ∑ D ∈ F, ∑ t ∈ range (N+1), f D t := by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun t ht => at_time hx (Nat.le_of_lt_succ (mem_range.mp ht))
  have hl (D : Finset ℕ) : a D ≤ ∑ t ∈ range (N+1), f D t ∧
      (∑ t ∈ range (N+1), f D t) ≤ a D + w D + N * f D N :=
    lifetime_bounds _ _ _ _ (by unfold w; positivity)
  have bound : (∑ D ∈ F, w D) ≤ (r (Q N))⁻¹ := by
    apply le_trans _ (wheel_sum (Q N) fun p hp => (mem_filter.mp hp).2)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold w; positivity)
  rw [ha,hs,show S N = ∑ D ∈ F, f D N from at_time hx le_rfl]
  refine ⟨sum_le_sum (fun D _ => (hl D).1),?_⟩
  have u := sum_le_sum (s:=F) (fun D _ => (hl D).2)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at u
  linarith only [u,bound]
end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

/-- A positive left histogram asymptotic survives integration in time,
even if only completed crossings are retained. -/
theorem accumulated {x v : ℝ} (hx : x<1) :
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let L (D : Finset ℕ) := x/(x-r D)
    let S (t : ℕ) := ∑ D ∈ (Q t).powerset.filter (fun D => x-x/t ≤ r D ∧ r D < x), w D
    let A (N : ℕ) := ∑ D ∈ (Q N).powerset.filter (fun D =>
      r D < x ∧ ((D.sup id:ℕ):ℝ) ≤ L D ∧ L D ≤ N), (L D - (D.sup id : ℕ))*w D
    let B (N : ℕ) := ∑ t ∈ range (N+1), ((t:ℝ)*r (Q t))⁻¹
    Tendsto (fun t : ℕ => (t:ℝ)*r (Q t)*S t) atTop (𝓝 v) →
      Tendsto (fun N => A N / B N) atTop (𝓝 v) := by
  intro Q r w L S A B hs
  let g (t : ℕ) := ((t:ℝ)*r (Q t))⁻¹
  have pos : ∀ᶠ n in atTop, 0 < g n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_pos.mpr (mul_pos (by exact_mod_cast hn) (wheel_pos n))
  have hb : Tendsto B atTop atTop := scale_growth.1
  have grow : Tendsto (fun n => ∑ i ∈ range n, g i) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨k,hk⟩ := eventually_atTop.1 (hb.eventually_ge_atTop b)
    filter_upwards [eventually_ge_atTop (k+1)] with n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    exact hk m (by omega)
  have first : Tendsto (fun N => (∑ i ∈ range (N+1), S i) / B N) atTop (𝓝 v) := by
    apply (weighted_limit (f:=S) (a:=v) pos grow ?_).comp (tendsto_add_atTop_nat 1)
    exact hs.congr fun i => by simp only [g,div_inv_eq_mul,mul_comm (S i)]
  have err : Tendsto (fun n => (r (Q n))⁻¹ / B n) atTop (𝓝 0) := scale_growth.2
  have tail : Tendsto (fun n : ℕ => n*S n / B n) atTop (𝓝 0) := by
    have lim := hs.mul err
    rw [mul_zero] at lim
    apply lim.congr
    intro n
    have hn : 0 < r (Q n) := wheel_pos n
    rw [← mul_div_assoc]
    congr 1
    field_simp
  have lower := (first.sub err).sub tail
  rw [sub_zero,sub_zero] at lower
  apply lower.squeeze' first
  · filter_upwards [hb.eventually_gt_atTop 0] with n hn
    change (∑ i ∈ range (n+1), S i) / B n - (r (Q n))⁻¹ / B n - n*S n / B n ≤ A n / B n
    rw [← sub_div, ← sub_div, div_le_div_iff_of_pos_right hn]
    have h : (∑ i ∈ range (n+1), S i) ≤ A n + (r (Q n))⁻¹ + n*S n :=
      (completed_bounds hx n).2
    linarith only [h]
  · filter_upwards [hb.eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (completed_bounds hx n).1 hn.le

end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates
open CrossingTransfer

/-- All window limits in the unsifted model. -/
theorem full_histogram {f : ℝ → ℝ} (hf : Erdos50.IsDistributionOfPhiRatio f)
    {x y : ℝ} (hx : 0 < x) (hx1 : x < 1) (hy : 0 < y)
    (hd : HasDerivWithinAt f y (Set.Icc 0 1) x)
    (hr : ¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d) (a b : ℝ) (hab : a<b) :
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    Tendsto (fun t : ℕ => (t:ℝ)*r (Q t) *
      ∑ D ∈ (Q t).powerset.filter (fun D => x+a/t ≤ r D ∧ r D < x+b/t),
        ((∏ p ∈ D,p : ℕ):ℝ)⁻¹) atTop (𝓝 (x*((b-a)*y))) := by
  intro Q r
  let δ := min x (1-x)
  have hδ : 0 < δ := lt_min hx (by linarith)
  have sub : Set.Icc (x-δ) (x+δ) ⊆ Set.Icc (0:ℝ) 1 := by
    intro z hz
    exact ⟨by linarith [hz.1,show δ ≤ x from min_le_left _ _],
      by linarith [hz.2,show δ ≤ 1-x from min_le_right _ _]⟩
  have dens : ∀ c ∈ Set.Icc (x-δ) (x+δ),
      {n : ℕ | n.Coprime 1 ∧ (n.totient:ℝ)<c*n}.HasDensity (f c) := by
    intro c hc
    simpa using hf c (sub hc)
  have h := reciprocal_euler_product_limit (M:=1) (k:=0) hab hr
    (fun _ ht _ _ huv => window_natural Nat.one_pos ht huv)
    (natural_tangent Nat.one_pos hδ hy.le f dens (hd.mono sub) a b hab)
  have lim : Tendsto (fun t : ℕ => x+b/t) atTop (𝓝 x) := by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).const_div_atTop b |>.const_add x
  apply h.congr'
  filter_upwards [lim.eventually (gt_mem_nhds hx1)] with t ht
  change x + b/(t:ℝ) < 1 at ht
  refine congrArg (fun z : ℝ => (t:ℝ)*r (Q t)*z) ?_
  apply sum_congr _ (fun _ _ => rfl)
  ext D
  simp only [mem_filter, mem_powerset]
  refine and_congr_right fun hD => ?_
  have hpr : ∀ p ∈ D, ¬p ∣ 1 := fun p hp =>
    (mem_filter.mp (hD hp)).2.not_dvd_one
  refine ⟨fun h => ⟨h.2.1,h.2.2.1⟩,fun h => ⟨hpr,h.1,h.2,?_⟩⟩
  apply card_pos.mpr
  by_contra! h0
  have hlt : r D < x + b/t := h.2
  simp [h0,r] at hlt
  linarith

end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos50.erdos_50.R2.H2.R1.H2.R1.H1.R1.lean (via LTS Wiki)

open Finset
open scoped Classical

theorem sum_erase_largest (Q : Finset ℕ) {p : ℕ} (hpQ : p ∈ Q)
    (S : Finset ℕ → Prop) (w : Finset ℕ → ℝ) :
    (∑ D ∈ (Q.powerset.filter S).filter (fun D => p ∈ D ∧ ∀ z ∈ D, z ≤ p), w D) =
      ∑ E ∈ (Q.filter (fun z => z < p)).powerset.filter (fun E => S (insert p E)),
        w (insert p E) := by
  classical
  refine Finset.sum_bij' (fun D _ => D.erase p) (fun E _ => insert p E) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hDS, hpD, hmax⟩
    rcases Finset.mem_filter.mp hDS with ⟨hsub, hS⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro z hz
      obtain ⟨hne, hzD⟩ := Finset.mem_erase.mp hz
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mp hsub hzD, lt_of_le_of_ne (hmax z hzD) hne⟩
    · simpa only [Finset.insert_erase hpD] using hS
  · intro E hE
    obtain ⟨hsub, hS⟩ := Finset.mem_filter.mp hE
    have hE' := Finset.mem_powerset.mp hsub
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hS⟩,
      Finset.mem_insert_self _ _, ?_⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact hpQ
      · exact (Finset.mem_filter.mp (hE' h)).1
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact le_rfl
      · exact (Finset.mem_filter.mp (hE' h)).2.le
  · intro D hD
    exact Finset.insert_erase (Finset.mem_filter.mp hD).2.1
  · intro E hE
    refine Finset.erase_insert ?_
    intro hp
    exact (lt_irrefl p) (Finset.mem_filter.mp
      ((Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1) hp)).2
  · intro D hD
    rw [Finset.insert_erase (Finset.mem_filter.mp hD).2.1]

open Finset
open scoped Classical

theorem sum_largest_shell (Q : Finset ℕ) (S : Finset ℕ → Prop)
    (w : Finset ℕ → ℝ) (hne : ∀ D, S D → D.Nonempty) :
    (∑ D ∈ Q.powerset.filter S, w D) =
      ∑ p ∈ Q, ∑ E ∈ (Q.filter (· < p)).powerset.filter
        (fun E => S (insert p E)), w (insert p E) := by
  let F := Q.powerset.filter S
  let largest (p : ℕ) (D : Finset ℕ) := p ∈ D ∧ ∀ z ∈ D, z ≤ p
  calc
    _ = ∑ D ∈ F, ∑ p ∈ Q, if largest p D then w D else 0 := by
      apply sum_congr rfl
      intro D hD
      have sub : D ⊆ Q := mem_powerset.mp (mem_filter.mp hD).1
      have ne := hne D (mem_filter.mp hD).2
      let p := D.max' ne
      have hp : p ∈ D := D.max'_mem ne
      have hm : ∀ z ∈ D, z ≤ p := fun z hz => D.le_max' z hz
      rw [sum_eq_single_of_mem p (sub hp)]
      · rw [if_pos (show largest p D from ⟨hp,hm⟩)]
      · intro q hq hqp
        apply if_neg
        rintro ⟨hqD,hqm⟩
        exact hqp (le_antisymm (hm q hqD) (hqm p hp))
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter]
      exact sum_erase_largest Q hp S w

theorem sum_determined_prime (Q P : Finset ℕ) (s : ℕ → Finset ℕ → Prop)
    (cand : Finset ℕ → ℕ) (w : ℕ → Finset ℕ → ℝ)
    (unique : ∀ p ∈ P, ∀ E ⊆ Q.filter (· < p), s p E → p = cand E) :
    (∑ p ∈ P, ∑ E ∈ (Q.filter (· < p)).powerset.filter (s p), w p E) =
      ∑ E ∈ Q.powerset.filter (fun E => cand E ∈ P ∧ E ⊆ Q.filter (· < cand E) ∧ s (cand E) E),
        w (cand E) E := by
  classical
  have lift_sets (p : ℕ) : (Q.filter (· < p)).powerset.filter (s p) =
      Q.powerset.filter (fun E => E ⊆ Q.filter (· < p) ∧ s p E) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => ⟨fun z hz => (Finset.mem_filter.mp (h.1 hz)).1,h⟩, And.right⟩
  simp_rw [lift_sets,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro E _
  by_cases good : cand E ∈ P ∧ E ⊆ Q.filter (· < cand E) ∧ s (cand E) E
  · rw [if_pos good, Finset.sum_eq_single_of_mem (cand E) good.1,
      if_pos good.2]
    intro p hp hne
    exact if_neg (fun h => hne (unique p hp E h.1 h.2))
  · rw [if_neg good]
    apply Finset.sum_eq_zero
    intro p hp
    apply if_neg
    rintro ⟨hsub,hs⟩
    obtain rfl := unique p hp E hsub hs
    exact good ⟨hp,hsub,hs⟩


/-- For an Euler product u of the cofactor, adjoining p crosses x exactly
when p is below z = u/(u-x). The lifetime beyond p is p(p-1)/(z-p). -/
lemma lifetime_formula {u p x : ℝ} (hp : 1<p) (hu : x<u) (hz : p<u/(u-x)) :
    x/(x-(1-1/p)*u) - p = p*(p-1)/(u/(u-x)-p) := by
  have hp0 : 0 < p := by linarith
  have hux : 0 < u-x := by linarith
  have h : p*(u-x)<u := (lt_div_iff₀ hux).mp hz
  have h1 : 0 < x-(1-1/p)*u := by
    field_simp
    linarith
  have h2 := sub_pos.mpr hz
  rw [sub_eq_iff_eq_add, div_eq_iff h1.ne']
  rw [add_mul, div_mul_eq_mul_div, ← sub_eq_iff_eq_add, eq_div_iff h2.ne']
  field_simp
  ring

lemma crossing_iff {u p x n : ℝ} (hp : 1<p) (hne : u ≠ x) :
    let z := u/(u-x)
    let L := x/(x-(1-1/p)*u)
    ((1-1/p)*u < x ∧ p ≤ L ∧ L ≤ n) ↔
      x < u ∧ p < z ∧ p+p*(p-1)/(z-p) ≤ n := by
  intro z L
  have hp0 : 0<p := by linarith
  have fact : p*(x-(1-1/p)*u)-x = (p-1)*(x-u) := by field_simp; ring
  have iff' (h : x<u) : (1-1/p)*u<x ↔ p<z := by
    unfold z
    rw [lt_div_iff₀ (sub_pos.mpr h)]
    field_simp
    constructor <;> intro H <;> linarith
  constructor
  · rintro ⟨hl,hpL,hn⟩
    have hh := (le_div_iff₀ (sub_pos.mpr hl)).mp hpL
    have hu : x < u := by
      by_contra! h
      have h' := mul_pos (sub_pos.mpr hp) (sub_pos.mpr (lt_of_le_of_ne h hne))
      linarith
    have hz := (iff' hu).mp hl
    have f : L-p=p*(p-1)/(z-p) := lifetime_formula hp hu hz
    exact ⟨hu,hz,by linarith⟩
  · rintro ⟨hu,hz,hn⟩
    have f : L-p=p*(p-1)/(z-p) := lifetime_formula hp hu hz
    have h := div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hp.le)) (sub_nonneg.mpr hz.le)
    exact ⟨(iff' hu).mpr hz,by linarith,by linarith⟩

end CrossingEstimates


open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

lemma product_ne {x : ℝ} (hr : ¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d)
    {D : Finset ℕ} (h : ∀ p ∈ D, Nat.Prime p) :
    (∏ p ∈ D, (1-1/(p:ℝ))) ≠ x := by
  intro he
  let d := ∏ p ∈ D, p
  have hd : 0 < d := prod_pos fun p hp => (h p hp).pos
  have hf : d.primeFactors = D := Nat.primeFactors_prod h
  apply hr
  refine ⟨d,hd,?_⟩
  rw [← he,CrossingTransfer.phi_eq hd.ne',hf]
  field_simp

lemma crossing_piece {x : ℝ} (hr : ¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d)
    {Q : Finset ℕ} (pr : ∀ p ∈ Q, Nat.Prime p)
    {p : ℕ} (hp : p ∈ Q) {E : Finset ℕ} (he : E ∈ (Q.filter (· < p)).powerset) (N : ℕ) :
    let r (D : Finset ℕ) := ∏ q ∈ D, (1-1/(q:ℝ))
    let w (D : Finset ℕ) := ((∏ q ∈ D,q : ℕ):ℝ)⁻¹
    let L (D : Finset ℕ) := x/(x-r D)
    let z := r E / (r E-x)
    let D := insert p E
    (if r D < x ∧ ((D.sup id:ℕ):ℝ) ≤ L D ∧ L D ≤ N then (L D - (D.sup id : ℕ))*w D else 0) =
      if x < r E ∧ (p:ℝ) < z ∧ (p:ℝ)+p*((p:ℝ)-1)/(z-p) ≤ N
      then ((p:ℝ)-1)/(z-p)*w E else 0 := by
  intro r w L z D
  have sub : ∀ q ∈ E, q ∈ Q ∧ q < p := fun q hq => mem_filter.mp (mem_powerset.mp he hq)
  have fresh : p ∉ E := fun h => (sub p h).2.false
  have hsup : D.sup id = p := by
    rw [show D = insert p E from rfl,Finset.sup_insert]
    exact sup_eq_left.mpr (Finset.sup_le_iff.mpr fun q hq => (sub q hq).2.le)
  have hne : r E ≠ x := product_ne hr fun q hq => pr q (sub q hq).1
  have hp1 : (1:ℝ) < p := by exact_mod_cast (pr p hp).one_lt
  have ins : r D = (1-1/(p:ℝ))*r E := Finset.prod_insert fresh
  have eqw : w D = (p:ℝ)⁻¹ * w E := by
    unfold w D
    rw [prod_insert fresh,Nat.cast_mul,mul_inv]
  rw [hsup]
  unfold L
  have iff' := crossing_iff (n:=(N:ℝ)) hp1 hne
  dsimp only at iff'
  simp only [ins, iff']
  split
  next h =>
    have hz : (p:ℝ) < z := h.2.1
    rw [lifetime_formula hp1 h.1 hz,eqw]
    have hp0 : 0 < (p:ℝ) := by linarith
    change (p:ℝ)*((p:ℝ)-1)/(z-p)*((p:ℝ)⁻¹*w E) = ((p:ℝ)-1)/(z-p)*w E
    have hpos := sub_pos.mpr hz
    field_simp
  next => rfl

set_option maxHeartbeats 1500000 in
theorem split_completed {x : ℝ} (hx : x<1)
    (hr : ¬∃ d : ℕ, 0 < d ∧ x = (d.totient : ℝ) / d)
    (N : ℕ) :
    let Q := (range (N+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let L (D : Finset ℕ) := x/(x-r D)
    let z (E : Finset ℕ) := r E/(r E-x)
    let good (p : ℕ) (E : Finset ℕ) := x < r E ∧ (p:ℝ) < z E ∧
      (p:ℝ)+p*((p:ℝ)-1)/(z E-p) ≤ N
    let W (p : ℕ) (E : Finset ℕ) := ((p:ℝ)-1)/(z E-p)*w E
    let c (E : Finset ℕ) := ⌈z E⌉₊ - 1
    (∑ D ∈ Q.powerset.filter (fun D =>
      r D < x ∧ ((D.sup id:ℕ):ℝ) ≤ L D ∧ L D ≤ N), (L D - (D.sup id : ℕ))*w D) =
      (∑ p ∈ Q, ∑ E ∈ (Q.filter (· < p)).powerset.filter
        (fun E => good p E ∧ (p:ℝ)+1 ≤ z E), W p E) +
      ∑ E ∈ Q.powerset.filter (fun E =>
        c E ∈ Q ∧ E ⊆ Q.filter (· < c E) ∧ good (c E) E ∧ z E < (c E:ℝ)+1),
        W (c E) E := by
  intro Q r w L z good W c
  let S (D : Finset ℕ) := r D < x ∧ ((D.sup id:ℕ):ℝ) ≤ L D ∧ L D ≤ N
  let F (D : Finset ℕ) := (L D - (D.sup id : ℕ))*w D
  let near (p : ℕ) (E : Finset ℕ) := good p E ∧ z E < (p:ℝ)+1
  have unique : ∀ p ∈ Q, ∀ E ⊆ Q.filter (· < p), near p E → p = c E := by
    intro p _ E _ h
    have low : p < ⌈z E⌉₊ := Nat.lt_ceil.mpr h.1.2.1
    have high : ⌈z E⌉₊ ≤ p+1 := Nat.ceil_le.mpr (by push_cast; exact h.2.le)
    unfold c
    omega
  have decomp := sum_largest_shell Q S F (by
    intro D hD
    have hlt : r D < x := hD.1
    by_contra! h
    simp [h,r] at hlt
    linarith)
  have candidate := sum_determined_prime Q Q near c W unique
  refine Eq.trans ?_ (decomp.trans ?_)
  · apply sum_congr _ fun _ _ => rfl
    ext D
    simp only [mem_filter,S]
  let far := ∑ p ∈ Q, ∑ E ∈ (Q.filter (· < p)).powerset.filter
    (fun E => good p E ∧ (p:ℝ)+1 ≤ z E), W p E
  refine Eq.trans ?_ ((congrArg (fun z' : ℝ => far + z') candidate).trans ?_)
  · unfold far
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro E he
    have heq := crossing_piece hr (Q:=Q) (fun q h => (mem_filter.mp h).2) hp he N
    change (if S (insert p E) then F (insert p E) else 0) =
      (if good p E then W p E else 0) at heq
    by_cases h : S (insert p E)
    · rw [if_pos h] at heq ⊢
      rw [heq]
      by_cases ht : (p:ℝ)+1 ≤ z E
      · simp [ht,not_lt.mpr ht,near]
      · simp [ht,lt_of_not_ge ht,near]
    · rw [if_neg h] at heq ⊢
      by_cases hgood : good p E
      · rw [if_pos hgood] at heq
        simp [near,← heq]
      · simp [near,hgood]

  refine congrArg (fun t : ℝ => far+t) ?_
  apply sum_congr _ fun _ _ => rfl
  ext E
  simp only [mem_filter,near]

end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

/-- Each prime contributes one increment of the inverse Euler product. -/
theorem wheel_telescopes (N : ℕ) :
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let M (n : ℕ) := ∏ p ∈ Q n,(1-1/(p:ℝ))
    (∑ p ∈ Q N, ((p:ℝ)*M p)⁻¹) = (M N)⁻¹-1 := by
  intro Q M
  induction N with
  | zero =>
    have hq : Q 0 = ∅ := by
      ext i
      simp only [Q, mem_filter, mem_range, notMem_empty, iff_false]
      rintro ⟨hi,h⟩
      exact h.ne_zero (by omega)
    simp [M,hq]
  | succ n ih =>
    by_cases h : Nat.Prime (n+1)
    · have hq : Q (n+1) = insert (n+1) (Q n) := by
        unfold Q; rw [range_add_one,filter_insert]; simp [h]
      have hp : n+1 ∉ Q n := by simp [Q]
      have step : M (n+1) = (1-1/((n+1:ℕ):ℝ))*M n := by
        unfold M
        rw [hq,prod_insert hp]
      rw [hq,sum_insert hp,ih]
      have hp1 : (1:ℝ) < ((n+1:ℕ):ℝ) := by exact_mod_cast h.one_lt
      have hp0 := lt_trans zero_lt_one hp1
      have hp2 := sub_pos.mpr ((div_lt_one hp0).mpr hp1)
      have hm : (M n)⁻¹ = (1-1/((n+1:ℕ):ℝ))*(M (n+1))⁻¹ := by
        rw [step,mul_inv,← mul_assoc,mul_inv_cancel₀ hp2.ne',one_mul]
      rw [hm,mul_inv,one_div]
      ring
    · have hq : Q (n+1) = Q n := by unfold Q; rw [range_add_one,filter_insert]; simp [h]
      have step : M (n+1) = M n := by unfold M; rw [hq]
      rw [hq,step,ih]

/-- On prime indices the right window mass is summable up to an error
of order the final reciprocal Euler product. -/
theorem prime_windows {R : ℕ → ℝ} {a : ℝ} (hR : ∀ t, 0 ≤ R t) :
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let M (n : ℕ) := ∏ p ∈ Q n,(1-1/(p:ℝ))
    let B (n : ℕ) := ∑ t ∈ range (n+1), ((t:ℝ)*M t)⁻¹
    Tendsto (fun t : ℕ => (t:ℝ)*M t*R t) atTop (𝓝 a) →
    Tendsto (fun n => (∑ p ∈ Q n, R p) / B n) atTop (𝓝 0) := by
  intro Q M B h
  have hh : ∀ᶠ i : ℕ in atTop,
      (if i.Prime then R i else 0) ≤
      if i.Prime then (a+1)*((i:ℝ)*M i)⁻¹ else 0 := by
    filter_upwards [h.eventually (gt_mem_nhds (by linarith : a<a+1))] with i hi
    by_cases hp : i.Prime
    · rw [if_pos hp,if_pos hp,← div_eq_mul_inv]
      have pos : 0 < (i:ℝ)*M i := mul_pos (by exact_mod_cast hp.pos) (wheel_pos i)
      rw [le_div_iff₀ pos,mul_comm]
      exact hi.le
    · simp [hp]
  obtain ⟨C,hC⟩ := sum_eventually_le hh
  have hb : Tendsto B atTop atTop := scale_growth.1
  have he : Tendsto (fun n => (M n)⁻¹ / B n) atTop (𝓝 0) := scale_growth.2
  have hu := (hb.const_div_atTop (C-(a+1))).add (he.const_mul (a+1))
  rw [mul_zero,add_zero] at hu
  apply squeeze_zero' _ _ hu
  · filter_upwards [hb.eventually_gt_atTop 0] with n hn
    exact div_nonneg (sum_nonneg fun p _ => hR p) hn.le
  filter_upwards [hb.eventually_gt_atTop 0,(tendsto_add_atTop_nat 1).eventually hC] with n hn hsum
  rw [← sum_filter,← sum_filter,← mul_sum] at hsum
  change (∑ p ∈ Q n, R p) ≤ C + (a+1)*(∑ p ∈ Q n, ((p:ℝ)*M p)⁻¹) at hsum
  have ht : (∑ p ∈ Q n, ((p:ℝ)*M p)⁻¹) = (M n)⁻¹-1 := wheel_telescopes n
  rw [ht] at hsum
  change _ ≤ (C-(a+1))/B n + (a+1)*((M n)⁻¹/B n)
  rw [← mul_div_assoc,← add_div,div_le_div_iff_of_pos_right hn]
  linarith only [hsum]

end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace CrossingEstimates

/- Inside the regular part, all terms beyond any fixed relative distance
from the critical prime have zero limiting contribution. -/
set_option maxHeartbeats 1500000 in
theorem distant_limit {x K v : ℝ} (hK : 0 < K) :
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let B (n : ℕ) := ∑ t ∈ range (n+1), ((t:ℝ)*r (Q t))⁻¹
    let z (E : Finset ℕ) := r E/(r E-x)
    let good (n p : ℕ) (E : Finset ℕ) := x < r E ∧ (p:ℝ) < z E ∧
      (p:ℝ)+p*((p:ℝ)-1)/(z E-p) ≤ n
    let W (p : ℕ) (E : Finset ℕ) := ((p:ℝ)-1)/(z E-p)*w E
    let R (t : ℕ) := ∑ D ∈ (Q t).powerset.filter (fun D => x ≤ r D ∧ r D < x+1/t), w D
    let F (n p : ℕ) := ((Q n).filter (· < p)).powerset.filter
      (fun E => good n p E ∧ (p:ℝ)+1 ≤ z E)
    Tendsto (fun t : ℕ => (t:ℝ)*r (Q t)*R t) atTop (𝓝 v) →
    Tendsto (fun n => (∑ p ∈ Q n, ∑ E ∈ (F n p).filter
      (fun E => (p:ℝ) ≤ K*(z E-p)), W p E) / B n) atTop (𝓝 0) := by
  intro Q r w B z good W R F hist
  have pos (E : Finset ℕ) : 0 ≤ w E := by unfold w; positivity
  have lim := (prime_windows (R:=R) (fun _ => sum_nonneg fun E _ => pos E) hist).const_mul K
  rw [mul_zero] at lim
  have hb : Tendsto B atTop atTop := scale_growth.1
  apply squeeze_zero' _ _ lim
  · filter_upwards [hb.eventually_gt_atTop 0] with n hn
    refine div_nonneg (sum_nonneg fun p hp => sum_nonneg fun E he => ?_) hn.le
    have low : (1:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.one_le
    have h : (p:ℝ)<z E := (mem_filter.mp (mem_filter.mp he).1).2.1.2.1
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr h.le)) (pos E)
  filter_upwards [hb.eventually_gt_atTop 0] with n hn
  change _ ≤ K*((∑ p ∈ Q n,R p)/B n)
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right hn,mul_sum]
  apply sum_le_sum
  intro p hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.pos
  unfold R
  rw [mul_sum]
  refine le_trans (sum_le_sum (g:=fun E => K*w E) ?_) (sum_le_sum_of_subset_of_nonneg ?_ (fun E _ _ => mul_nonneg hK.le (pos E)))
  · intro E he
    obtain ⟨he',hK'⟩ := mem_filter.mp he
    have hz : (p:ℝ)<z E := (mem_filter.mp he').2.1.2.1
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr hz)).mpr
      (le_trans (sub_le_self _ zero_le_one) hK')) (pos E)
  · intro E he
    obtain ⟨he',_⟩ := mem_filter.mp he
    obtain ⟨hs,⟨hu,hz,_⟩,_⟩ := mem_filter.mp he'
    have sm (i : ℕ) (hi : i ∈ E) := mem_filter.mp (mem_powerset.mp hs hi)
    have sub : E ⊆ Q p := by
      intro i hi
      have hh := sm i hi
      exact mem_filter.mpr ⟨mem_range.mpr (by have := hh.2; omega),(mem_filter.mp hh.1).2⟩
    have upper : r E ≤ 1 := prod_le_one (fun i _ => CrossingTransfer.one_sub_nonneg' i)
      (fun i _ => sub_le_self _ (by positivity))
    have hz' : (p:ℝ)*(r E-x) < r E := (lt_div_iff₀ (sub_pos.mpr hu)).mp hz
    refine mem_filter.mpr ⟨mem_powerset.mpr sub,hu.le,?_⟩
    rw [← sub_lt_iff_lt_add', lt_div_iff₀ hp0]
    nlinarith
end CrossingEstimates

open Finset Filter Topology
open scoped Classical
namespace OMA.R_Erdos50_erdos_50_R2_H2_R1_H1_R1
open CrossingEstimates

/-- The prime sum at distances at least one from the cofactor threshold.
Only distances below p/K for a fixed positive K need to be considered.
Under a common local density for the reciprocal sums, this part should
have a limiting contribution strictly below the full left-window mass. -/
def H1 : Prop :=
  ∀ q : ℚ, let x : ℝ := q
    x ∈ Set.Ioo (0:ℝ) (1/2) → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
      (∀ d∈D, 0<d) → (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
      (∀ d∈D, ∀ p∈d.primeFactors, h*(p:ℝ)<1) →
      (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
      (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let B (n : ℕ) := ∑ t ∈ range (n+1), ((t:ℝ)*r (Q t))⁻¹
    let z (E : Finset ℕ) := r E/(r E-x)
    let good (n p : ℕ) (E : Finset ℕ) := x < r E ∧ (p:ℝ) < z E ∧
      (p:ℝ)+p*((p:ℝ)-1)/(z E-p) ≤ n
    let W (p : ℕ) (E : Finset ℕ) := ((p:ℝ)-1)/(z E-p)*w E
    ∀ v : ℝ, 0<v → (∀ a b : ℝ, a<b →
      Tendsto (fun t : ℕ => (t:ℝ)*r (Q t) *
        ∑ D ∈ (Q t).powerset.filter (fun D => x+a/t ≤ r D ∧ r D < x+b/t), w D)
        atTop (𝓝 (v*(b-a)))) →
    ∃ K > (0:ℝ), ∃ b : ℝ, b < v*x ∧ Tendsto (fun n : ℕ =>
      (∑ p ∈ Q n, ∑ E ∈ (((Q n).filter (· < p)).powerset.filter
        (fun E => good n p E ∧ (p:ℝ)+1 ≤ z E)).filter
        (fun E => K*(z E-p) < (p:ℝ)), W p E) / B n) atTop (𝓝 b)

/-- Only one integer per cofactor can be closer than one to the threshold.
Exclude a finite positive limit for the resulting reciprocal distances. -/
def H2 : Prop :=
  ∀ q : ℚ, let x : ℝ := q
    x ∈ Set.Ioo (0:ℝ) (1/2) → (¬∃ d : ℕ, 0<d ∧ x=(d.totient:ℝ)/d) →
    (∃ C > (0:ℝ), ∃ δ > 0, ∀ h : ℝ, 0<h → h<δ → ∀ D : Finset ℕ,
      (∀ d∈D, 0<d) → (∀ d∈D, ∏ p∈d.primeFactors,p=d) →
      (∀ d∈D, ∀ p∈d.primeFactors, h*(p:ℝ)<1) →
      (∀ d∈D, |(d.totient:ℝ)/d-x|≤h) →
      (∑ d∈D,(d:ℝ)⁻¹)≤C*h*(1+Real.log h⁻¹)) →
    let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
    let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
    let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
    let B (n : ℕ) := ∑ t ∈ range (n+1), ((t:ℝ)*r (Q t))⁻¹
    let z (E : Finset ℕ) := r E/(r E-x)
    let good (n p : ℕ) (E : Finset ℕ) := x < r E ∧ (p:ℝ) < z E ∧
      (p:ℝ)+p*((p:ℝ)-1)/(z E-p) ≤ n
    let W (p : ℕ) (E : Finset ℕ) := ((p:ℝ)-1)/(z E-p)*w E
    let c (E : Finset ℕ) := ⌈z E⌉₊ - 1
    ∀ a : ℝ, 0<a → ¬Tendsto (fun n : ℕ =>
      (∑ E ∈ (Q n).powerset.filter (fun E =>
        c E ∈ Q n ∧ E ⊆ (Q n).filter (· < c E) ∧ good n (c E) E ∧ z E < (c E:ℝ)+1),
        W (c E) E) / B n) atTop (𝓝 a)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos50_erdos_50_R2_H2_R1.H1 := by
  intro h1 h2 f hf x hx hr hrat weights
  rintro ⟨y,hy,hd⟩
  obtain ⟨q,hq⟩ := (not_not.mp hrat : x ∈ Set.range ((↑) : ℚ → ℝ))
  have hx1 : x < 1 := by linarith [hx.2]
  let v := x*y
  have hv : 0 < v := mul_pos hx.1 hy
  let Q (n : ℕ) := (range (n+1)).filter Nat.Prime
  let r (D : Finset ℕ) := ∏ p ∈ D, (1-1/(p:ℝ))
  let w (D : Finset ℕ) := ((∏ p ∈ D,p : ℕ):ℝ)⁻¹
  let B (n : ℕ) := ∑ t ∈ range (n+1), ((t:ℝ)*r (Q t))⁻¹
  let z (E : Finset ℕ) := r E/(r E-x)
  let good (n p : ℕ) (E : Finset ℕ) := x < r E ∧ (p:ℝ) < z E ∧
    (p:ℝ)+p*((p:ℝ)-1)/(z E-p) ≤ n
  let W (p : ℕ) (E : Finset ℕ) := ((p:ℝ)-1)/(z E-p)*w E
  let c (E : Finset ℕ) := ⌈z E⌉₊ - 1
  let far (n : ℕ) := (∑ p ∈ Q n, ∑ E ∈ ((Q n).filter (· < p)).powerset.filter
        (fun E => good n p E ∧ (p:ℝ)+1 ≤ z E), W p E)
  let near (n : ℕ) := (∑ E ∈ (Q n).powerset.filter (fun E =>
        c E ∈ Q n ∧ E ⊆ (Q n).filter (· < c E) ∧ good n (c E) E ∧ z E < (c E:ℝ)+1),
        W (c E) E)
  have hist : ∀ a b : ℝ, a<b →
      Tendsto (fun t : ℕ => (t:ℝ)*r (Q t) *
        ∑ D ∈ (Q t).powerset.filter (fun D => x+a/t ≤ r D ∧ r D < x+b/t), w D)
        atTop (𝓝 (v*(b-a))) := by
    intro a b hab
    rw [show v*(b-a)=x*((b-a)*y) by unfold v; ring]
    exact full_histogram hf hx.1 hx1 hy hd hr a b hab
  have left := hist (-x) 0 (neg_lt_zero.mpr hx.1)
  simp only [neg_div,← sub_eq_add_neg,zero_div,add_zero,zero_sub,neg_neg] at left
  have tot : Tendsto (fun n => (far n + near n) / B n) atTop (𝓝 (v*x)) := by
    apply (accumulated (v:=v*x) hx1 left).congr
    intro n
    exact congrArg (fun a => a / B n) (split_completed hx1 hr n)
  have reg := h1 q
  have sing := h2 q
  dsimp only at reg sing
  rw [hq] at reg sing
  obtain ⟨K,hK,b,hb,narrow⟩ := reg hx hr weights v hv hist
  let F (n p : ℕ) := ((Q n).filter (· < p)).powerset.filter
    (fun E => good n p E ∧ (p:ℝ)+1 ≤ z E)
  let U (n : ℕ) := ∑ p ∈ Q n, ∑ E ∈ (F n p).filter
    (fun E => K*(z E-p) < (p:ℝ)), W p E
  let T (n : ℕ) := ∑ p ∈ Q n, ∑ E ∈ (F n p).filter
    (fun E => (p:ℝ) ≤ K*(z E-p)), W p E
  have right := hist 0 1 zero_lt_one
  simp only [zero_div, add_zero, sub_zero, mul_one] at right
  have distant : Tendsto (fun n => T n / B n) atTop (𝓝 0) :=
    distant_limit (x:=x) (v:=v) hK right
  change Tendsto (fun n => U n / B n) atTop (𝓝 b) at narrow
  have lim : Tendsto (fun n => far n / B n) atTop (𝓝 b) := by
    have both := narrow.add distant
    rw [add_zero] at both
    apply both.congr
    intro n
    rw [← add_div]
    refine congrArg (fun t => t / B n) ?_
    unfold U T far F
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro E _
    by_cases h : K*(z E-p) < (p:ℝ)
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]
  apply sing hx hr weights (v*x-b) (sub_pos.mpr hb)
  change Tendsto (fun n => near n / B n) atTop (𝓝 (v*x-b))
  apply (tot.sub lim).congr
  intro n
  rw [add_div, add_sub_cancel_left]

end OMA.R_Erdos50_erdos_50_R2_H2_R1_H1_R1

