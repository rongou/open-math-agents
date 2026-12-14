import FormalConjectures.ErdosProblems.«124»

open Finset

namespace OMA.E124

private lemma brown (u : ℕ → ℕ) (hu : ∀ T, u T ≤ 1 + ∑ s ∈ range T, u s) :
    ∀ T n, n ≤ ∑ s ∈ range T, u s → ∃ S ⊆ range T, ∑ s ∈ S, u s = n := by
  intro T; induction T with
  | zero => intro n hn; rw [sum_range_zero] at hn; exact ⟨∅, empty_subset _, by simp; omega⟩
  | succ T ih =>
    intro n hn; rw [sum_range_succ] at hn
    by_cases hle : n ≤ ∑ s ∈ range T, u s
    · obtain ⟨S, hS, hsum⟩ := ih n hle
      exact ⟨S, fun x hx => mem_range.2 (by have := mem_range.1 (hS hx); omega), hsum⟩
    · have h1 := hu T
      obtain ⟨S, hS, hsum⟩ := ih (n - u T) (by omega)
      have hT : T ∉ S := fun h => by have := mem_range.1 (hS h); omega
      refine ⟨insert T S, fun x hx => mem_range.2 ?_, by rw [sum_insert hT, hsum]; omega⟩
      rcases mem_insert.1 hx with rfl | hx
      · omega
      · have := mem_range.1 (hS hx); omega

private def u (K μ s : ℕ) : ℕ := if s < μ then 1 else (s - μ + 2) ^ K
private def gp (M μ : ℕ) : ℕ := 2 ^ (M * 2 ^ (μ - 1))
private def iota (M μ s : ℕ) : ℕ := if s < μ then 2 ^ (M * 2 ^ (μ - 1 - s)) else gp M μ * (s - μ + 2)
private def expo (k μ s : ℕ) : ℕ := if s < μ then k * 2 ^ s else k
private def fixIdx (g σ : ℕ) : ℕ := 1 + g * (σ + 1)
private def Rep (M k : ℕ) (I : Finset ℕ) (n : ℕ) : Prop :=
  ∃ a : ℕ → ℕ, (∀ i ∈ I, a i ∈ Erdos124.sumsOfDistinctPowers ((i + M) ^ 2) k) ∧ ∑ i ∈ I, a i = n

private lemma gp_gt (M μ : ℕ) : M < gp M μ :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right M (by positivity)))

private lemma iota_le (M μ s : ℕ) (hs : s < μ) : iota M μ s ≤ gp M μ := by
  rw [iota, if_pos hs, gp]
  exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by norm_num) (by omega)))

private lemma iota_ge (M μ s : ℕ) : M ≤ iota M μ s := by
  by_cases hs : s < μ
  · rw [iota, if_pos hs]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right M (by positivity)))
  · rw [iota, if_neg hs]; have := gp_gt M μ; have := Nat.mul_le_mul_left (gp M μ) (show 1 ≤ s - μ + 2 by omega); omega

private lemma rep_union {M k : ℕ} {I₁ I₂ : Finset ℕ} {n₁ n₂ : ℕ} (hd : Disjoint I₁ I₂)
    (h₁ : Rep M k I₁ n₁) (h₂ : Rep M k I₂ n₂) : Rep M k (I₁ ∪ I₂) (n₁ + n₂) := by
  obtain ⟨a₁, ha₁, hs₁⟩ := h₁; obtain ⟨a₂, ha₂, hs₂⟩ := h₂
  refine ⟨fun i => if i ∈ I₁ then a₁ i else a₂ i, fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ I₁
    · simp only [if_pos h]; exact ha₁ i h
    · simp only [if_neg h]; exact (mem_union.1 hi).elim (fun h' => absurd h' h) (ha₂ i)
  · rw [sum_union hd, ← hs₁, ← hs₂]
    exact congrArg₂ (· + ·) (sum_congr rfl fun i hi => by simp [hi])
      (sum_congr rfl fun i hi => by have hn : i ∉ I₁ := fun h => disjoint_left.1 hd h hi; simp [hn])

private lemma rep_family {M k : ℕ} (ι J : ℕ → ℕ) (hM : ∀ s, M ≤ ι s) (hJ : ∀ s, k ≤ J s)
    (hinj : Function.Injective ι) (S : Finset ℕ) :
    Rep M k (S.image fun s => ι s - M) (∑ s ∈ S, (ι s ^ 2) ^ J s) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | insert s S hs ih =>
    rw [image_insert, sum_insert hs, insert_eq]
    refine rep_union ?_ ?_ ih
    · rw [disjoint_singleton_left, mem_image]
      rintro ⟨s', hs', heq⟩; have := hM s; have := hM s'; exact hs (hinj (by omega : ι s' = ι s) ▸ hs')
    · refine ⟨fun _ => (ι s ^ 2) ^ J s, fun i hi => ?_, by simp⟩
      rw [mem_singleton] at hi; subst hi
      exact ⟨{J s}, fun j hj => by rw [mem_singleton.1 hj]; exact hJ s, by rw [sum_singleton, Nat.sub_add_cancel (hM s)]⟩

private lemma complete (M k : ℕ) (hM : 2 ≤ M) (hk : k ≠ 0) : ∃ N₀, ∀ n ≥ N₀, ∃ I, Rep M k I n := by
  let K' := 2 * k - 1; have hK' : 2 * k = K' + 1 := by omega
  let μ := (2 * (K' + 1) + 1) ^ (K' + 1)
  let g := gp M μ ^ (2 * k)
  have hgp := gp_gt M μ
  have hgg : gp M μ ≤ g := Nat.le_self_pow (by omega) _
  have hgpos : 0 < g := by omega
  let Φ ρ := ∑ σ ∈ range ρ, (fixIdx g σ ^ 2) ^ k
  refine ⟨Φ g, fun n hn => ?_⟩
  have hρ : n % g < g := Nat.mod_lt _ hgpos
  have hΦle : Φ (n % g) ≤ Φ g := sum_le_sum_of_subset (range_mono hρ.le)
  have hfm : ∀ ρ, Φ ρ ≡ ρ [MOD g] := fun ρ => by
    induction ρ with
    | zero => simp [Φ, Nat.ModEq]
    | succ ρ ih =>
      rw [show Φ (ρ + 1) = Φ ρ + (fixIdx g ρ ^ 2) ^ k from sum_range_succ _ _]
      have h0 : fixIdx g ρ ≡ 1 [MOD g] := Nat.add_mul_mod_self_left 1 g (ρ + 1)
      exact ih.add (by simpa using (h0.pow 2).pow k)
  obtain ⟨q, hq⟩ : g ∣ n - Φ (n % g) := (Nat.modEq_iff_dvd' (by omega)).1 ((hfm (n % g)).trans (Nat.mod_modEq n g))
  have hpow (K t : ℕ) : (t + 1) ^ (K + 1) ≤ t ^ (K + 1) + (K + 1) * (t + 1) ^ K := by
    induction K with
    | zero => simp
    | succ K ih =>
      have h1 : t ^ (K + 1) ≤ (t + 1) ^ (K + 1) := Nat.pow_le_pow_left (Nat.le_succ t) _
      have h2 : (t + 1) ^ (K + 1 + 1) = (t + 1) ^ (K + 1) * (t + 1) := pow_succ _ _
      have h3 := Nat.mul_le_mul_right (t + 1) ih
      have h4 : (t ^ (K + 1) + (K + 1) * (t + 1) ^ K) * (t + 1) = t ^ (K + 1 + 1) + t ^ (K + 1) + (K + 1) * (t + 1) ^ (K + 1) := by ring
      have h5 : (K + 1 + 1) * (t + 1) ^ (K + 1) = (K + 1) * (t + 1) ^ (K + 1) + (t + 1) ^ (K + 1) := by ring
      omega
  have hcl : ∀ t, (t + 2) ^ (K' + 1) ≤ 1 + μ + ∑ s ∈ range t, (s + 2) ^ (K' + 1) := fun t => by
    induction t with
    | zero => have : 2 ^ (K' + 1) ≤ μ := Nat.pow_le_pow_left (by omega) _; simp; omega
    | succ t ih =>
      rw [sum_range_succ]
      by_cases h : t + 3 ≤ 2 * (K' + 1) + 1
      · have : (t + 1 + 2) ^ (K' + 1) ≤ μ := Nat.pow_le_pow_left (by omega) _; omega
      · have h1 := hpow K' (t + 2)
        have h2 : 2 * ((K' + 1) * (t + 2 + 1) ^ K') ≤ (t + 2 + 1) * (t + 2 + 1) ^ K' := by
          rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        have h3 : (t + 2 + 1) ^ (K' + 1) = (t + 2 + 1) * (t + 2 + 1) ^ K' := by ring
        rw [show t + 1 + 2 = t + 2 + 1 by omega]; omega
  have hcrit T : u (K' + 1) μ T ≤ 1 + ∑ s ∈ range T, u (K' + 1) μ s := by
    by_cases hT : T < μ
    · rw [u, if_pos hT]; omega
    · obtain ⟨t, rfl⟩ : ∃ t, T = μ + t := ⟨T - μ, by omega⟩
      rw [sum_range_add, sum_congr rfl fun s hs => show u (K' + 1) μ s = 1 by rw [u, if_pos (mem_range.1 hs)],
        sum_congr rfl fun s _ => show u (K' + 1) μ (μ + s) = (s + 2) ^ (K' + 1) by rw [u, if_neg (by omega), Nat.add_sub_cancel_left],
        u, if_neg (by omega), Nat.add_sub_cancel_left]
      simp only [sum_const, card_range, smul_eq_mul, mul_one]; have := hcl t; omega
  have hq' : q ≤ ∑ s ∈ range q, u (K' + 1) μ s := by
    have hup s : 1 ≤ u (K' + 1) μ s := by
      by_cases hs : s < μ
      · rw [u, if_pos hs]
      · rw [u, if_neg hs]; exact Nat.pow_pos (by omega)
    simpa using sum_le_sum (s := range q) (f := fun _ => 1) fun s _ => hup s
  obtain ⟨S, -, hS⟩ := brown (u (K' + 1) μ) hcrit q q hq'
  have hval : ∑ s ∈ S, (iota M μ s ^ 2) ^ expo k μ s = g * q := by
    rw [← hS, mul_sum]; refine sum_congr rfl fun s _ => ?_
    rw [← hK']; by_cases hs : s < μ
    · rw [iota, if_pos hs, expo, if_pos hs, u, if_pos hs, mul_one, ← pow_mul, ← pow_mul]
      dsimp [g]; rw [gp, ← pow_mul]; congr 1
      have : 2 ^ (μ - 1 - s) * 2 ^ s = 2 ^ (μ - 1) := by rw [← pow_add]; congr 1; omega
      rw [← this]; ring
    · rw [iota, if_neg hs, expo, if_neg hs, u, if_neg hs, ← pow_mul, mul_pow]
  have hinj : Function.Injective (iota M μ) := fun s s' h => by
    by_cases hs : s < μ <;> by_cases hs' : s' < μ
    · rw [iota, if_pos hs, iota, if_pos hs'] at h
      have h1 := Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) (Nat.pow_right_injective (le_refl 2) h))
      omega
    · have h1 := iota_le M μ s hs; rw [h, iota, if_neg hs'] at h1
      have := Nat.mul_le_mul_left (gp M μ) (show 2 ≤ s' - μ + 2 by omega); omega
    · have h1 := iota_le M μ s' hs'; rw [← h, iota, if_neg hs] at h1
      have := Nat.mul_le_mul_left (gp M μ) (show 2 ≤ s - μ + 2 by omega); omega
    · rw [iota, if_neg hs, iota, if_neg hs'] at h
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < gp M μ) h; omega
  have hrep1 : Rep M k (S.image fun s => iota M μ s - M) (g * q) :=
    hval ▸ rep_family (iota M μ) (expo k μ) (iota_ge M μ) (fun s => by by_cases hs : s < μ; rw [expo, if_pos hs]; exact Nat.le_mul_of_pos_right k (by positivity); rw [expo, if_neg hs]) hinj S
  have hfixM σ : M ≤ fixIdx g σ := by have := Nat.mul_le_mul_left g (show 1 ≤ σ + 1 by omega); rw [fixIdx]; omega
  have hfixinj : Function.Injective (fixIdx g) := fun σ σ' h => by
    rw [fixIdx, fixIdx] at h; have := Nat.eq_of_mul_eq_mul_left hgpos (by omega : g * (σ + 1) = g * (σ' + 1)); omega
  have hrep2 : Rep M k ((range (n % g)).image fun σ => fixIdx g σ - M) (Φ (n % g)) :=
    rep_family (fixIdx g) (fun _ => k) hfixM (fun _ => le_rfl) hfixinj (range (n % g))
  have hdisj : Disjoint ((range (n % g)).image fun σ => fixIdx g σ - M) (S.image fun s => iota M μ s - M) :=
    disjoint_left.2 fun i hi1 hi2 => by
      obtain ⟨σ, -, rfl⟩ := mem_image.1 hi1; obtain ⟨s, -, hs⟩ := mem_image.1 hi2
      have := hfixM σ; have := iota_ge M μ s
      have heq : 1 + g * (σ + 1) = iota M μ s := by change fixIdx g σ = _; omega
      by_cases hlt : s < μ
      · have := iota_le M μ s hlt; have := Nat.mul_le_mul_left g (show 1 ≤ σ + 1 by omega); omega
      · rw [iota, if_neg hlt] at heq
        have hd1 : gp M μ ∣ g * (σ + 1) := Dvd.dvd.mul_right (dvd_pow_self _ (by omega)) _
        have := Nat.le_of_dvd one_pos ((Nat.dvd_add_left hd1).1 (heq ▸ dvd_mul_right _ _)); omega
  exact ⟨_, (show Φ (n % g) + g * q = n by omega) ▸ rep_union hdisj hrep2 hrep1⟩

end OMA.E124

open Finset OMA.E124 in
theorem OMA.solution : type_of% @Erdos124.erdos124.melfi_construction := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  let M := m + 2
  have hM' : (2 : ℝ) ≤ M := by exact_mod_cast (by omega : 2 ≤ M)
  have hMε : 1 / ((M : ℝ) - 1) ≤ ε := by
    have h1 : 1 < (m : ℝ) * ε := (div_lt_iff₀ hε).1 hm
    rw [div_le_iff₀ (by linarith)]; dsimp [M]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hnn i : 0 ≤ ((((i + M) ^ 2 : ℕ) : ℝ) - 1)⁻¹ := inv_nonneg.2 <| by
    have : (1 : ℝ) ≤ (((i + M) ^ 2 : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow 2 (i + M) (by omega)
    linarith
  have hbd n : ∑ i ∈ range n, ((((i + M) ^ 2 : ℕ) : ℝ) - 1)⁻¹ ≤ ε := by
    have hp : ∑ i ∈ range n, ((((i + M) ^ 2 : ℕ) : ℝ) - 1)⁻¹ ≤ 1 / ((M : ℝ) - 1) - 1 / ((n : ℝ) + M - 1) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ]
        have hx1 : (0 : ℝ) < (n : ℝ) + M - 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hx0 : (0 : ℝ) < (n : ℝ) + M := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hstep : ((((n + M) ^ 2 : ℕ) : ℝ) - 1)⁻¹ ≤ 1 / ((n : ℝ) + M - 1) - 1 / ((n : ℝ) + M) := by
          rw [div_sub_div _ _ hx1.ne' hx0.ne', show (1 : ℝ) * ((n : ℝ) + M) - ((n : ℝ) + M - 1) * 1 = 1 by ring, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by push_cast; nlinarith)
        rw [show (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + M - 1) = 1 / ((n : ℝ) + M) by congr 1; push_cast; ring]; linarith
    have : (0 : ℝ) ≤ 1 / ((n : ℝ) + M - 1) := div_nonneg zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  refine ⟨fun i => (i + M) ^ 2, strictMono_nat_of_lt_succ fun i => Nat.pow_lt_pow_left (by omega) (by norm_num),
    by have := Nat.le_self_pow (by norm_num : 2 ≠ 0) M; simp; omega,
    summable_of_sum_range_le hnn hbd, Real.tsum_le_of_sum_range_le hnn hbd, fun k hk => ?_⟩
  obtain ⟨N₀, h⟩ := complete M k (by omega) hk
  exact Filter.eventually_atTop.2 ⟨N₀, h⟩
