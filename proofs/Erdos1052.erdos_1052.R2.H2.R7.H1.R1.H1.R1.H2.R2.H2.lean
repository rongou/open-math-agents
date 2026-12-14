import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R1_H1_R1_H2_R2.H2 := by
  classical
  intro c b S R hc sub hp hd hw
  clear sub
  induction R using Finset.induction_on generalizing S c with
  | empty => exact ⟨∅, by simp, id, Set.injOn_id _, by simp, by simp⟩
  | @insert p R hpr ih =>
    rw [Finset.prod_insert hpr] at hd
    obtain ⟨q, hq, hodd⟩ := hw p (Finset.mem_insert_self ..)
    have prime := Nat.prime_of_mem_primeFactors hq
    have divides := Nat.dvd_of_mem_primeFactors hq
    have small := (Nat.mul_dvd_mul_right divides (∏ x ∈ R, (x+1))).trans hd
    have occur := (dvd_mul_right q (∏ x ∈ R, (x+1))).trans small
    have rest : ∀ x ∈ R, ∃ r ∈ (x+1).primeFactors, r ≠ 2 :=
      fun x hx => hw x (Finset.mem_insert_of_mem hx)
    by_cases core : q ∣ c
    · obtain ⟨d, rfl⟩ := core
      have hn : d ≠ 0 := fun h => hc (by simp [h])
      have red : (∏ x ∈ R, (x+1)) ∣ (2^b*d)*(∏ x ∈ S, x) := by
        apply Nat.dvd_of_mul_dvd_mul_left prime.pos
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using small
      obtain ⟨T, ht, f, inj, hf, card⟩ := ih d S hn hp red rest
      refine ⟨T, ht.trans (Finset.subset_insert _ _), f, inj, hf, ?_⟩
      have len := (Nat.perm_primeFactorsList_mul prime.ne_zero hn).length_eq
      simp [Nat.primeFactorsList_prime prime] at len
      rw [Finset.card_insert_of_notMem hpr]
      omega
    · have hprod : q ∣ ∏ x ∈ S, x := by
        rcases prime.dvd_mul.mp occur with h | h
        · rcases prime.dvd_mul.mp h with h | h
          · exact (hodd ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp
              (prime.dvd_of_dvd_pow h))).elim
          · exact (core h).elim
        · exact h
      obtain ⟨s, hs, hdvd⟩ := (prime.prime.dvd_finsetProd_iff id).mp hprod
      have eqs : q = s := (Nat.prime_dvd_prime_iff_eq prime (hp s hs)).mp hdvd
      subst s
      have red : (∏ x ∈ R, (x+1)) ∣ (2^b*c)*(∏ x ∈ S.erase q, x) := by
        apply Nat.dvd_of_mul_dvd_mul_left prime.pos
        rw [← Finset.mul_prod_erase S (fun x => x) hs] at small
        simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using small
      obtain ⟨T, ht, f, inj, hf, card⟩ := ih c (S.erase q) hc
        (fun x hx => hp x (Finset.mem_of_mem_erase hx)) red rest
      have hpt : p ∉ T := fun h => hpr (ht h)
      let g := fun x => if x = p then q else f x
      have old : ∀ x ∈ T, g x = f x := fun x hx => if_neg (fun (h : x = p) => hpt (h ▸ hx))
      refine ⟨insert p T, Finset.insert_subset_insert _ ht, g, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.injOn_insert hpt]
        constructor
        · intro x hx y hy he
          exact inj hx hy (by simpa only [old x hx, old y hy] using he)
        · intro h
          obtain ⟨x, hx, he⟩ := h
          exact (Finset.mem_erase.mp (hf x hx).1).1 (by simpa [old x hx, g] using he)
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · simpa [g] using And.intro hs (And.intro divides hodd)
        · rw [old x hx]
          exact ⟨Finset.mem_of_mem_erase (hf x hx).1, (hf x hx).2⟩
      · simp only [Finset.card_insert_of_notMem hpt, Finset.card_insert_of_notMem hpr]
        omega
