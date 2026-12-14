import OMAReductions.R_Erdos677_erdos_677_R2_H2_R3

/-!
Reflection of the interval about `t`.

Let `t ∣ lcm(n+1, …, n+k)` with `n + k < t`. Take a prime power `p^e ∣ t` with `e ≥ 1`.
Then `p^e` divides the lcm, so (comparing `p`-adic valuations) it divides some `x` with
`n < x ≤ n + k`. Hence `p^e ∣ t - x`, and `t - x` lies in the reflected interval
`(t-n-k-1, t-n-1]`. So `p^e` divides the reflected lcm for every prime power `p^e ∣ t`,
and therefore `t` divides it.
-/

namespace OMA.P_Erdos677_R2_H2_R3_H1

/-- A prime power dividing the lcm of a finite set of nonzero naturals divides one of them. -/
theorem pp_dvd_lcm {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    ∀ s : Finset ℕ, (∀ x ∈ s, x ≠ 0) → p ^ e ∣ s.lcm id → ∃ x ∈ s, p ^ e ∣ x := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ h
    rw [Finset.lcm_empty] at h
    have h1 : p ^ e = 1 := Nat.dvd_one.mp h
    rcases (Nat.pow_eq_one.mp h1) with h2 | h2
    · exact absurd h2 hp.one_lt.ne'
    · omega
  | insert a s ha ih =>
    intro hne h
    rw [Finset.lcm_insert] at h
    have ha0 : a ≠ 0 := hne a (Finset.mem_insert_self a s)
    have hs0 : s.lcm id ≠ 0 := by
      apply Finset.lcm_ne_zero_iff.mpr
      intro x hx
      exact hne x (Finset.mem_insert_of_mem hx)
    have hl : GCDMonoid.lcm (id a) (s.lcm id) = Nat.lcm a (s.lcm id) := rfl
    rw [hl] at h
    have hlcm0 : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 hs0
    have hle := (hp.pow_dvd_iff_le_factorization hlcm0).mp h
    rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply] at hle
    rcases le_max_iff.mp hle with h1 | h1
    · exact ⟨a, Finset.mem_insert_self a s, (hp.pow_dvd_iff_le_factorization ha0).mpr h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih (fun x hx => hne x (Finset.mem_insert_of_mem hx))
        ((hp.pow_dvd_iff_le_factorization hs0).mpr h1)
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

end OMA.P_Erdos677_R2_H2_R3_H1

open OMA.P_Erdos677_R2_H2_R3_H1 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R3.H1 := by
  intro t n k hlt hdvd
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p e hp hpe
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  have h1 : p ^ e ∣ Finset.lcmInterval n k := hpe.trans hdvd
  unfold Finset.lcmInterval at h1 ⊢
  obtain ⟨x, hx, hpx⟩ := pp_dvd_lcm hp he _
    (by intro x hx; have := (Finset.mem_Ioc.mp hx).1; omega) h1
  have hx' := Finset.mem_Ioc.mp hx
  have hmem : t - x ∈ Finset.Ioc (t - n - k - 1) (t - n - k - 1 + k) := by
    rw [Finset.mem_Ioc]; omega
  have hsub : p ^ e ∣ t - x :=
    (Nat.dvd_add_right hpx).mp (by rw [Nat.add_sub_of_le (by omega : x ≤ t)]; exact hpe)
  exact hsub.trans (Finset.dvd_lcm (f := id) hmem)
