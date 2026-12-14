import OMAReductions.R_mo_437727_R1

-- Reduction mo-437727.R1.H2.R1 of step mo-437727.R1.H2
-- Credit: @mrcoven94
-- The known home primes of seeds 50 through 60 are listed in OEIS A037274.
-- Each witness below is the number of iterations to reach that prime.

namespace OMA.R_mo_437727_R1_H2_R1

open OMA.S_mo_437727

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/proofs/mo-437727.R1.H1.lean#L510-L521 (via LTS Wiki)
private theorem prepend_step {x y : ℕ} (ps : List ℕ)
    (primes : ps.all (fun p => decide p.Prime) = true)
    (product : ps.prod = x) (ordered : ps.Pairwise (· ≤ ·))
    (digits : ps.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0 = y)
    (tail : ∃ n : ℕ, (step^[n] y).Prime) : ∃ n : ℕ, (step^[n] x).Prime := by
  have perm := Nat.primeFactorsList_unique product
    (fun p hp => of_decide_eq_true (List.all_eq_true.mp primes p hp))
  have eqf : ps = x.primeFactorsList :=
    perm.eq_of_sortedLE ordered.sortedLE (Nat.primeFactorsList_sorted x)
  have hstep : step x = y := by simpa only [step, ← eqf] using digits
  obtain ⟨n, hn⟩ := tail
  exact ⟨n + 1, by rwa [Function.iterate_succ_apply, hstep]⟩

set_option maxRecDepth 4096 in
private theorem reaches_prime_from_50_to_60 (x : ℕ) (lo : 50 ≤ x) (hi : x ≤ 60) :
    ∃ n : ℕ, (step^[n] x).Prime := by
  interval_cases x
  · refine prepend_step (y := 255) [2, 5, 5] (by decide) (by decide) (by decide) (by decide) ?_
    refine prepend_step (y := 3517) [3, 5, 17] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 317) [3, 17] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 2213) [2, 2, 13] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 2333) [2, 3, 3, 3] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 511) [5, 11] (by decide) (by decide) (by decide) (by decide) ?_
    refine prepend_step (y := 773) [7, 73] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 2227) [2, 2, 2, 7] (by decide) (by decide) (by decide) (by decide) ?_
    refine prepend_step (y := 17131) [17, 131] (by decide) (by decide) (by decide) (by decide) ?_
    refine prepend_step (y := 37463) [37, 463] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 319) [3, 19] (by decide) (by decide) (by decide) (by decide) ?_
    refine prepend_step (y := 1129) [11, 29] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 229) [2, 29] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · exact ⟨0, by norm_num [Function.iterate_zero]⟩
  · refine prepend_step (y := 2235) [2, 2, 3, 5] (by decide) (by decide) (by decide) (by decide) ?_
    refine prepend_step (y := 35149) [3, 5, 149] (by decide) (by decide) (by decide) (by decide) ?_
    exact ⟨0, by norm_num [Function.iterate_zero]⟩

/-- The first seed whose orbit has no known prime. -/
def H1 : Prop := ∃ n : ℕ, (step^[n] 49).Prime

/-- The remaining composite seeds beyond the checked interval. -/
def H2 : Prop := ∀ x : ℕ, 60 < x → ¬ x.Prime → ∃ n : ℕ, (step^[n] x).Prime

theorem main : H1 → H2 → OMA.R_mo_437727_R1.H2 := by
  intro seed tail x hx
  by_cases h49 : x = 49
  · subst x
    exact seed
  by_cases h60 : x ≤ 60
  · exact reaches_prime_from_50_to_60 x (by omega) h60
  by_cases hp : x.Prime
  · exact ⟨0, hp⟩
  · exact tail x (Nat.lt_of_not_ge h60) hp

end OMA.R_mo_437727_R1_H2_R1
