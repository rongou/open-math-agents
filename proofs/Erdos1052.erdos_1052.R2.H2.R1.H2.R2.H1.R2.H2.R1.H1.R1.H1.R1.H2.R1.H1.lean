import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  intro b u S primes balance r hr p hp t ht q _ path₁ path₂
  let E := fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1
  have unique {x y z} (hy : E x y) (hz : E x z) : y = z := by
    by_contra h
    obtain ⟨hx, hyS, _, hxy⟩ := hy
    obtain ⟨_, hzS, _, hxz⟩ := hz
    obtain ⟨pr, cop⟩ := primes x hx
    have hm : z ∈ S.erase y := Finset.mem_erase.mpr ⟨Ne.symm h, hzS⟩
    have twice : x*x ∣ u * ∏ a ∈ S, (1+a) := by
      rw [← Finset.mul_prod_erase S _ hyS, ← Finset.mul_prod_erase (S.erase y) _ hm]
      apply dvd_mul_of_dvd_right
      rw [← mul_assoc]
      apply dvd_mul_of_dvd_left
      exact Nat.mul_dvd_mul (by simpa [Nat.add_comm] using hxy) (by simpa [Nat.add_comm] using hxz)
    rw [balance, ← Finset.mul_prod_erase S (fun a => a) hx] at twice
    change x*x ∣ 2*b*(x * ∏ a ∈ S.erase x, a) at twice
    rw [mul_left_comm, Nat.mul_dvd_mul_iff_left pr.pos] at twice
    rcases pr.dvd_mul.mp twice with dv | dv
    · exact cop dv
    · obtain ⟨a, ha, hd⟩ := (pr.prime.dvd_finsetProd_iff _).mp dv
      obtain ⟨hne, haS⟩ := Finset.mem_erase.mp ha
      exact hne (((Nat.dvd_prime (primes a haS).1).mp hd).resolve_left pr.ne_one).symm
  have mono {x y} (h : Relation.ReflTransGen E x y) : x ≤ y := by
    induction h with
    | refl => rfl
    | tail _ e ih => exact ih.trans (le_of_lt e.2.2.1)
  obtain ⟨hpS, hpr, hpd⟩ := Finset.mem_filter.mp hp
  obtain ⟨htS, htr, htd⟩ := Finset.mem_filter.mp ht
  have ep : E p r := ⟨hpS, hr, hpr, hpd⟩
  have et : E t r := ⟨htS, hr, htr, htd⟩
  change Relation.ReflTransGen E q p at path₁
  change Relation.ReflTransGen E q t at path₂
  revert path₂
  induction path₁ using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro path
    rcases path.cases_head with eq | ⟨c, ec, tail⟩
    · exact eq
    · exact (htr.not_ge (unique ep ec ▸ mono tail)).elim
  | head ec tail ih =>
    intro path
    rcases path.cases_head with rfl | ⟨d, ed, rest⟩
    · exact (hpr.not_ge (unique et ec ▸ mono tail)).elim
    · exact ih ec.2.1 (unique ec ed ▸ rest)
