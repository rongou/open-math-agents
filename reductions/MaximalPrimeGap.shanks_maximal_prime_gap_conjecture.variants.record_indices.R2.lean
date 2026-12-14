import FormalConjectures.Wikipedia.MaximalPrimeGap

-- Credit: @bigdegenenergy

open Filter Asymptotics MaximalPrimeGap
open scoped Topology Asymptotics

namespace OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2

/-- Shanks's global asymptotic, the open input to this conditional reduction. -/
def H1 : Prop :=
  (fun x : ℝ => (sup_primeGap x : ℝ)) ~[atTop] (fun x : ℝ => (Real.log x) ^ 2)

/-- The strict cutoff at `p_n + 1` includes the gap starting at `p_n`. -/
def H2 : Prop :=
  ∀ n : ℕ, IsMaximalPrimeGapIndex n →
    sup_primeGap ((Nat.nth Nat.Prime n : ℝ) + 1) = primeGap n

/-- Record gaps occur beyond every finite prefix. -/
def H3 : Prop :=
  ∀ N : ℕ, ∃ n, N < n ∧ IsMaximalPrimeGapIndex n

theorem cutoff_at_record : H2 := by
  intro n hn
  have hc : Nat.primeCounting' (Nat.nth Nat.Prime n + 1) = n + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime n
  rw [sup_primeGap, ← Nat.cast_succ, Nat.ceil_natCast, hc]
  refine le_antisymm (Finset.sup_le ?_)
    (Finset.le_sup (f := primeGap) (Finset.mem_range.mpr (Nat.lt_succ_self n)))
  intro i hi
  rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).lt_or_eq with h | rfl
  · exact (hn i h).le
  · exact le_rfl

private theorem gaps_unbounded (M : ℕ) : ∃ n, M < primeGap n := by
  let B := (M + 2).factorial
  have hB : 0 < B := Nat.factorial_pos _
  have composite (q : ℕ) (hq₁ : B + 2 ≤ q) (hq₂ : q ≤ B + (M + 2)) :
      ¬ Nat.Prime q := by
    intro hq
    let d := q - B
    have hd₁ : 2 ≤ d := by dsimp [d]; omega
    have hd₂ : d ≤ M + 2 := by dsimp [d]; omega
    have hq' : B + d = q := by dsimp [d]; omega
    have hdiv : d ∣ q :=
      hq' ▸ dvd_add (Nat.dvd_factorial (by omega) hd₂) (dvd_refl d)
    rcases hq.eq_one_or_self_of_dvd d hdiv with hd | hd <;> omega
  have e : ∃ n, B + 2 ≤ Nat.nth Nat.Prime n :=
    ⟨_, Nat.le_nth_count Nat.infinite_setOfPred_prime _⟩
  have hmin := Nat.find_spec e
  cases hj : Nat.find e with
  | zero =>
      rw [hj, Nat.nth_prime_zero_eq_two] at hmin
      omega
  | succ n =>
      rw [hj] at hmin
      have hbefore : Nat.nth Nat.Prime n < B + 2 :=
        lt_of_not_ge (Nat.find_min e (by rw [hj]; omega))
      have hafter : B + (M + 2) < Nat.nth Nat.Prime (n + 1) :=
        lt_of_not_ge (fun h => composite _ hmin h (Nat.prime_nth_prime _))
      exact ⟨n, by unfold primeGap; omega⟩

private theorem records_cofinal : H3 := by
  intro N
  let B := (Finset.range (N + 1)).sup primeGap
  have e : ∃ n, B < primeGap n := gaps_unbounded B
  have hmin := Nat.find_spec e
  refine ⟨Nat.find e, ?_, ?_⟩
  · by_contra! h
    have hmem : Nat.find e ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact hmin.not_ge (Finset.le_sup (f := primeGap) hmem)
  · intro m hm
    exact (le_of_not_gt (Nat.find_min e hm)).trans_lt hmin

theorem main : H1 → H2 → H3 → type_of% @MaximalPrimeGap.shanks_maximal_prime_gap_conjecture.variants.record_indices := by
  intro hS hcut hrec
  have hv : Tendsto (fun k : {n : ℕ // IsMaximalPrimeGapIndex n} => k.1) atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨n, hn, hr⟩ := hrec N
    exact (eventually_ge_atTop (⟨n, hr⟩ : {n : ℕ // IsMaximalPrimeGapIndex n})).mono
      fun k hk => hn.le.trans (show n ≤ k.1 from hk)
  let p := fun k : {n : ℕ // IsMaximalPrimeGapIndex n} => (Nat.nth Nat.Prime k.1 : ℝ)
  have hp : Tendsto p atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop.comp hv)
  have hp' : Tendsto (fun k => p k + 1) atTop atTop := tendsto_atTop_add_const_right _ _ hp
  have hshift : (fun x : ℝ => x + 1) ~[atTop] (fun x : ℝ => x) :=
    IsEquivalent.refl.add_const_of_norm_tendsto_atTop tendsto_norm_atTop_atTop
  have hlog : (fun x : ℝ => Real.log (x + 1) ^ 2) ~[atTop] (fun x : ℝ => Real.log x ^ 2) :=
    (hshift.log tendsto_id).pow 2
  have heq : (fun k : {n : ℕ // IsMaximalPrimeGapIndex n} => (primeGap k.1 : ℝ)) =ᶠ[atTop]
      ((fun x : ℝ => (sup_primeGap x : ℝ)) ∘ (fun k => p k + 1)) :=
    Eventually.of_forall fun k => congrArg (fun n : ℕ => (n : ℝ)) (hcut k.1 k.2).symm
  have hs : (fun x : ℝ => (sup_primeGap x : ℝ)) ~[atTop] (fun x : ℝ => Real.log x ^ 2) := hS
  have hg : (fun k : {n : ℕ // IsMaximalPrimeGapIndex n} => (primeGap k.1 : ℝ)) ~[atTop]
      (fun k => Real.log (p k) ^ 2) :=
    heq.isEquivalent.trans ((hs.comp_tendsto hp').trans (hlog.comp_tendsto hp))
  have hz : ∀ᶠ k in atTop, (fun k => Real.log (p k) ^ 2) k ≠ 0 :=
    (hp.eventually_gt_atTop 1).mono fun _ hk => pow_ne_zero _ (Real.log_pos hk).ne'
  exact (isEquivalent_iff_tendsto_one hz).mp hg

end OMA.R_MaximalPrimeGap_shanks_maximal_prime_gap_conjecture_variants_record_indices_R2
