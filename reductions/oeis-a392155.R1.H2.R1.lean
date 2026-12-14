import OMAReductions.R_oeis_a392155_R1

/-! Even coverage forces odd coverage by using a late even term whose sum with the trial is prime. -/

namespace OMA.R_oeis_a392155_R1_H2_R1

open OMA.S_oeis_a392155 OMA.R_oeis_a392155_R1 Filter

private theorem pref_membership {m n : ℕ} : m ∈ pref n ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ n ∧ a i = m := by
  constructor
  · intro member
    induction n with
    | zero => simp [pref] at member
    | succ n ih =>
      rw [pref_succ] at member
      rcases List.mem_append.mp member with old | fresh
      · obtain ⟨i, hi, hn, eq⟩ := ih old
        exact ⟨i, hi, by omega, eq⟩
      · exact ⟨n+1, by omega, le_rfl, by
          rw [a_succ]
          exact (List.mem_singleton.mp fresh).symm⟩
  · rintro ⟨i, hi, hn, eq⟩
    have mem := a_mem_pref (i := i-1) (j := n) (by omega)
    simpa only [show i-1+1=i by omega, eq] using mem

private theorem next_le_after {i m : ℕ} (hi : 1 ≤ i) (hm : 0 < m)
    (prime : Nat.Prime (a i+m)) (new : m ∉ pref i) : a (i+1) ≤ m := by
  obtain ⟨j,rfl⟩ : ∃ j, i=j+1 := ⟨i-1, by omega⟩
  rw [a_succ (n := j+1)]
  apply Nat.sInf_le
  refine ⟨hm,new,j,?_,?_⟩
  · rw [pref_length]
    omega
  · have drop : List.drop j (pref j ++ [next (pref j)]) = [next (pref j)] := by
      simpa only [pref_length] using
        (show List.drop (pref j).length (pref j ++ [next (pref j)]) = [next (pref j)] by
          rw [List.drop_left])
    rw [pref_succ, drop, List.sum_singleton, ← a_succ]
    exact prime

private theorem even_coverage_suffices
    (evens : ∀ e : ℕ, 100 < e → e % 2 = 0 → ∃ i : ℕ, 1 ≤ i ∧ a i = e) :
    OMA.R_oeis_a392155_R1.H2 := by
  intro m hm
  rcases Nat.mod_two_eq_zero_or_one m with even | odd
  · exact evens m hm even
  · classical
    by_contra! missing
    have injective : Function.Injective (fun n : ℕ => a (n+1)) := by
      intro i j h
      have := a_inj (by omega : 1 ≤ i+1) (by omega : 1 ≤ j+1) h
      omega
    obtain ⟨N,large⟩ := eventually_atTop.mp
      (injective.nat_tendsto_atTop.eventually_gt_atTop m)
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes ((pref N).sum+m+103)
    have p_odd : p % 2 = 1 := by
      rcases prime.eq_two_or_odd with two | oddp
      · omega
      · exact oddp
    let e := p-m
    have even_e : e % 2 = 0 := by dsimp [e]; omega
    have big_e : e > 100 := by dsimp [e]; omega
    have above : (pref N).sum < e := by dsimp [e]; omega
    obtain ⟨i,hi,equality⟩ := evens e big_e even_e
    have later : N < i := by
      by_contra! early
      have mem : e ∈ pref N := pref_membership.mpr ⟨i,hi,early,equality⟩
      have bound := List.le_sum_of_mem mem
      omega
    have fresh : m ∉ pref i := by
      intro mem
      obtain ⟨j,hj,_,eq⟩ := pref_membership.mp mem
      exact missing j hj eq
    have pair : Nat.Prime (a i+m) := by rwa [equality, show e+m=p by dsimp [e]; omega]
    have small := next_le_after hi (by omega : 0 < m) pair fresh
    exact (not_lt_of_ge small) (large i later.le)

def H1 : Prop := ∀ m : ℕ, 100 < m → m % 4 = 0 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

def H2 : Prop := ∀ m : ℕ, 100 < m → m % 4 = 2 → ∃ n : ℕ, 1 ≤ n ∧ a n = m

theorem main : H1 → H2 → OMA.R_oeis_a392155_R1.H2 := by
  intro multiples twice_odd
  apply even_coverage_suffices
  intro m hm even
  by_cases rem : m % 4 = 0
  · exact multiples m hm rem
  · exact twice_odd m hm (by omega)

end OMA.R_oeis_a392155_R1_H2_R1
