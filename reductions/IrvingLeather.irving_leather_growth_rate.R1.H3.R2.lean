import OMAReductions.R_IrvingLeather_irving_leather_growth_rate_R1

/-! Independent blocks amplify a fixed market. An additive error of ε times
the market size in the logarithm is therefore permitted on an arbitrarily
sparse subsequence of dyadic sizes. The block-product ingredient is the
merged growth-rate H1 theorem by @tatashbar. -/
namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R2
open IrvingLeather StableMarriage

def H1 : Prop := ∀ m n : ℕ, maxStableMatchings m * maxStableMatchings n ≤ maxStableMatchings (m + n)

def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ k : ℕ, B ≤ 2^k ∧
  Real.log (maxStableMatchings (2^k) : ℝ) ≤ Real.log (irvingLeatherCount k : ℝ) + ε*(2:ℝ)^k


/-- A superadditive nonnegative log-count is controlled at every size by upper
bounds, with arbitrary slack in the rate, on an unbounded set of sizes. -/
theorem sparse_rate_bound (f : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hf : ∀ n, 0 ≤ f n) (add : ∀ m n, f m + f n ≤ f (m+n))
    (sparse : ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ N ≥ B, f N ≤ (c+ε)*N)
    (n : ℕ) (hn : 0 < n) : f n ≤ c*n := by
  by_contra! bad
  let ε := (f n-c*n)/(2*n)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hε : 0 < ε := div_pos (sub_pos.mpr bad) (by positivity)
  have gap : 0 < f n-(c+ε)*n := by
    have eq : ε*(2*n) = f n-c*n := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨Q,hQ⟩ := exists_nat_gt ((c+ε)*n/(f n-(c+ε)*n))
  have debt := (div_lt_iff₀ gap).mp hQ
  obtain ⟨N,hN,upper⟩ := sparse ε hε (Q*n)
  let q := N/n
  let r := N%n
  have hq : Q ≤ q := (Nat.le_div_iff_mul_le hn).mpr hN
  have hr : r ≤ n := (Nat.mod_lt _ hn).le
  have decomp : q*n+r=N := by simpa [q,r,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div N n
  have block (j : ℕ) : (j:ℝ)*f n ≤ f (j*n) := by
    induction j with
    | zero => simpa using hf 0
    | succ j ih =>
      rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
      exact (add_le_add ih (le_refl (f n))).trans (add (j*n) n)
  have lower : (q:ℝ)*f n ≤ f N := by
    rw [← decomp]
    linarith [block q,add (q*n) r,hf r]
  have dec : (q:ℝ)*n+r=N := by exact_mod_cast decomp
  have qlarge := mul_le_mul_of_nonneg_right (show (Q:ℝ) ≤ q by exact_mod_cast hq) gap.le
  have rem := mul_le_mul_of_nonneg_left (show (r:ℝ) ≤ n by exact_mod_cast hr) (add_nonneg hc hε.le)
  rw [← dec] at upper
  nlinarith



private theorem market_pos (n : ℕ) : 1 ≤ maxStableMatchings n := by
  classical
  let p : Profile n := ⟨fun _ => Equiv.refl _,fun _ => Equiv.refl _⟩
  have stab : IsStable p (Equiv.refl _) := fun m w h => lt_asymm (show w < m from h.2.1) h.2.2
  have inst : Nonempty {μ : Matching n // IsStable p μ} := ⟨⟨_,stab⟩⟩
  have hp : 0 < numStableMatchings p := Fintype.card_pos
  exact hp.trans_le (Finset.le_sup (f := fun q => numStableMatchings q) (Finset.mem_univ p))

open OMA.R_IrvingLeather_irving_leather_growth_rate_R1 in
theorem main : H1 → H2 → OMA.R_IrvingLeather_irving_leather_growth_rate_R1.H3 := by
  intro blocks near n
  let c := ⨆ k : ℕ, (irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k)
  have bdd : BddAbove (Set.range (fun k : ℕ => (irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k))) :=
    ⟨3, by rintro _ ⟨k,rfl⟩; exact il_rpow_le_three k⟩
  have at_k (k : ℕ) : (irvingLeatherCount k : ℝ) ^ (1/(2:ℝ)^k) ≤ c := le_ciSup bdd k
  have c1 : 1 ≤ c := by simpa [irvingLeatherCount] using at_k 0
  have pos (j : ℕ) : (0:ℝ) < maxStableMatchings j := by exact_mod_cast market_pos j
  let f := fun j : ℕ => Real.log (maxStableMatchings j : ℝ)
  have add (i j : ℕ) : f i + f j ≤ f (i+j) := by
    have h := Real.log_le_log (mul_pos (pos i) (pos j)) (show
      (maxStableMatchings i : ℝ)*maxStableMatchings j ≤ maxStableMatchings (i+j) by exact_mod_cast blocks i j)
    simpa [f,Real.log_mul (pos i).ne' (pos j).ne'] using h
  have sparse (ε : ℝ) (he : 0 < ε) (B : ℕ) : ∃ N ≥ B, f N ≤ (Real.log c+ε)*N := by
    obtain ⟨k,hk,upper⟩ := near ε he B
    have pk : (0:ℝ) < irvingLeatherCount k := by exact_mod_cast (il_bounds k).1
    have t := Real.log_le_log (Real.rpow_pos_of_pos pk _) (at_k k)
    rw [Real.log_rpow pk,one_div,← div_eq_inv_mul] at t
    have v := (div_le_iff₀ (by positivity)).mp t
    refine ⟨2^k,hk,?_⟩
    dsimp [f]; push_cast; linarith
  have rate := sparse_rate_bound f (Real.log c) (Real.log_nonneg c1)
    (fun j => Real.log_nonneg (by exact_mod_cast market_pos j)) add sparse (n+1) (by omega)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (pos (n+1)) _) (lt_of_lt_of_le zero_lt_one c1)).mp
  rw [Real.log_rpow (pos (n+1)),one_div,← div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa [f] using rate
end OMA.R_IrvingLeather_irving_leather_growth_rate_R1_H3_R2

