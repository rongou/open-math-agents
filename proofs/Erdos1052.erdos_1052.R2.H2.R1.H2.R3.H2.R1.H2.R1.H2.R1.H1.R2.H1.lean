import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H1
namespace E1052CmpH1

open scoped BigOperators

theorem not_dvd_succ_of_le {x M : ℕ} (hx : x.Prime) (hx2 : x ≠ 2) (hM : M.Prime) (hM2 : M ≠ 2)
    (hle : x ≤ M) : ¬ M ∣ 1 + x := by
  rintro ⟨k, hk⟩
  have ho1 := Nat.odd_iff.mp (hx.odd_of_ne_two hx2)
  have ho2 := Nat.odd_iff.mp (hM.odd_of_ne_two hM2)
  have h3 := hM.two_le
  rcases k with _ | _ | k
  · omega
  · omega
  · have : 2 * M ≤ 1 + x := by rw [hk]; nlinarith
    omega

theorem solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2.H1 := by
  classical
  intro d c A T hd hd2 hdT hc hT hcT heq
  set P := ∏ p ∈ T, p with hP
  have hPpos : 0 < P := Finset.prod_pos fun p hp => (hT p hp).1.pos
  have hsqP : Squarefree P := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      fun p hp => (hT p hp).1.squarefree
    simp only [Function.onFun, ← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hT p hp).1 (hT q hq).1).mpr hpq
  have hpfP : P.primeFactors = T := Nat.primeFactors_prod fun p hp => (hT p hp).1
  obtain ⟨u, hu⟩ := hcT
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; omega
  have hsq : Squarefree (c * u) := hu ▸ hsqP
  have hcu : Nat.Coprime c u := Nat.coprime_of_squarefree_mul hsq
  have hpf : T = c.primeFactors ∪ u.primeFactors := by
    rw [← hpfP, hu, Nat.primeFactors_mul hc.ne' hu0]
  have hdisj : Disjoint c.primeFactors u.primeFactors := hcu.disjoint_primeFactors
  have hdu : Nat.Coprime u d := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hd]
    intro h
    apply hdT
    rw [hpf, Finset.mem_union]
    right
    exact Nat.mem_primeFactors.mpr ⟨hd, h, hu0⟩
  have hcop : Nat.Coprime u (d * c) := Nat.Coprime.mul_right hdu hcu.symm
  have hsplit : ∏ p ∈ T, (1 + p) = (∏ p ∈ c.primeFactors, (1 + p)) * ∏ p ∈ u.primeFactors, (1 + p) := by
    rw [hpf, Finset.prod_union hdisj]
  refine ⟨u, Squarefree.of_mul_right hsq, hcop, ?_, hu.symm, ?_⟩
  · -- the largest prime of insert d T divides d * c
    set S := insert d T with hS
    have hSne : S.Nonempty := ⟨d, Finset.mem_insert_self d T⟩
    set M := S.max' hSne with hM
    have hMS : M ∈ S := S.max'_mem hSne
    have hSprime : ∀ x ∈ S, x.Prime ∧ x ≠ 2 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨hd, hd2⟩
      · exact hT x hx
    have hdc0 : d * c ≠ 0 := Nat.mul_ne_zero hd.ne_zero hc.ne'
    have hMdc : M ∈ (d * c).primeFactors := by
      rw [Nat.primeFactors_mul hd.ne_zero hc.ne', Finset.mem_union]
      rcases Finset.mem_insert.mp hMS with h | h
      · left; rw [h]; exact Nat.mem_primeFactors.mpr ⟨hd, dvd_rfl, hd.ne_zero⟩
      · right
        have hMp := hT M h
        by_contra hnc
        have hMc : ¬ M ∣ c := fun h' => hnc (Nat.mem_primeFactors.mpr ⟨hMp.1, h', hc.ne'⟩)
        have hMP : M ∣ P := Finset.dvd_prod_of_mem _ h
        have hML : M ∣ c * (1 + d) * ∏ p ∈ T, (1 + p) := by
          rw [heq]; exact Dvd.dvd.mul_left hMP A
        rcases (Nat.Prime.dvd_mul hMp.1).mp hML with h1 | h1
        · rcases (Nat.Prime.dvd_mul hMp.1).mp h1 with h2 | h2
          · exact hMc h2
          · exact not_dvd_succ_of_le hd hd2 hMp.1 hMp.2
              (S.le_max' d (Finset.mem_insert_self d T)) h2
        · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff hMp.1.prime _).mp h1
          exact not_dvd_succ_of_le (hT p hp).1 (hT p hp).2 hMp.1 hMp.2
              (S.le_max' p (Finset.mem_insert_of_mem hp)) hpd
    intro p hp
    refine ⟨M, hMdc, ?_⟩
    have hpT : p ∈ T := by rw [hpf]; exact Finset.mem_union_right _ hp
    have hle : p ≤ M := S.le_max' p (Finset.mem_insert_of_mem hpT)
    have hne : p ≠ M := by
      intro hpM
      have h1 : p ∣ u := Nat.dvd_of_mem_primeFactors hp
      have h2 : p ∣ d * c := hpM ▸ Nat.dvd_of_mem_primeFactors hMdc
      have h3 : p ∣ Nat.gcd u (d * c) := Nat.dvd_gcd h1 h2
      rw [hcop] at h3
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp h3)
    omega
  · have h2 : c * ((1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) * ∏ p ∈ u.primeFactors, (1 + p))
        = c * (A * u) := by
      calc c * ((1 + d) * (∏ p ∈ c.primeFactors, (1 + p)) * ∏ p ∈ u.primeFactors, (1 + p))
          = c * (1 + d) * ∏ p ∈ T, (1 + p) := by rw [hsplit]; ring
        _ = A * P := heq
        _ = c * (A * u) := by rw [hu]; ring
    exact Nat.eq_of_mul_eq_mul_left hc h2

end E1052CmpH1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R2.H1 := E1052CmpH1.solution
