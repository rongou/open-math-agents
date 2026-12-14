import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2_H2_R1

/-!
For the mixed edge 1 + t = m * s, cancellation forces every odd prime divisor
of m to divide the fixed core c or to be a second prime of S dividing 1 + t.
When s is the only such child, t determines s and hence q. Summing the
prime valuations in c bounds all those q, independent of the cutoff.
For the remaining parents the two steps bound their number and the number
of qualifying q per parent. Their product bounds the remaining union.
-/

-- Credit: @peters

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1

open scoped Classical BigOperators

/-- Uniform number of parents with two distinct children and a qualifying mixed edge. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      let eligible := T.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6)
      let branching := fun t : ℕ => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∣ 1 + t ∧ y ∣ 1 + t
      let fiber := fun cutoff t : ℕ => eligible.filter (fun q => branching t ∧
        ∃ s ∈ S, ∃ j m : ℕ, j % 4 = 3 ∧ 8 ∣ 1 + s ∧ s % 120 = 103 ∧
          s % 7 ≠ 0 ∧ s % 7 ≠ 6 ∧ cutoff < m ∧ ordCompl[2] m ≠ 1 ∧
          1 + s = 2 ^ j * q ∧ 1 + t = m * s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun t => (fiber L t).Nonempty)).card ≤ K

/-- Uniform number of qualifying prime chains through one branching parent. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ L K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let T := S.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        r ∈ S ∧ 32 ∣ 1 + q ∧ (1 + q).factorization 2 % 4 = 3 ∧
        r % 3 = 1 ∧ q % 3 = 1 ∧ (r % 5 = 1 ∨ r % 5 = 3))
      let eligible := T.filter (fun q =>
        let r := ordCompl[2] (1 + q)
        128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6)
      let branching := fun t : ℕ => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∣ 1 + t ∧ y ∣ 1 + t
      let fiber := fun cutoff t : ℕ => eligible.filter (fun q => branching t ∧
        ∃ s ∈ S, ∃ j m : ℕ, j % 4 = 3 ∧ 8 ∣ 1 + s ∧ s % 120 = 103 ∧
          s % 7 ≠ 0 ∧ s % 7 ≠ 6 ∧ cutoff < m ∧ ordCompl[2] m ≠ 1 ∧
          1 + s = 2 ^ j * q ∧ 1 + t = m * s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ t ∈ S, (fiber L t).card ≤ K

theorem cofactor_dvd {a c u t s m : ℕ} {S : Finset ℕ}
    (hspos : 0 < s) (ht : t ∈ S) (hs : s ∈ S)
    (bal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (edge : 1 + t = m * s) :
    m ∣ (2 * (2 ^ a * c)) * ∏ p ∈ S.erase s, p := by
  have hleft := Finset.prod_erase_mul S (fun p : ℕ => 1 + p) ht
  have hright := Finset.prod_erase_mul S (fun p : ℕ => p) hs
  rw [← hleft, edge, ← hright] at bal
  simp only [← Nat.mul_assoc] at bal
  have cancel := Nat.eq_of_mul_eq_mul_right hspos bal
  rw [← Nat.mul_assoc 2 (2 ^ a) c, ← cancel]
  exact dvd_mul_left _ _

theorem mixed_witness_has_support {a c u t s m : ℕ} {S : Finset ℕ}
    (pr : ∀ p ∈ S, p.Prime) (ht : t ∈ S) (hs : s ∈ S)
    (bal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (edge : 1 + t = m * s) (mix : ordCompl[2] m ≠ 1) :
    ∃ z : ℕ, z.Prime ∧ z ≠ 2 ∧ z ∣ m ∧ (z ∣ c ∨ z ∈ S.erase s) := by
  have hm : m ≠ 0 := by rintro rfl; simp at edge
  obtain ⟨z, hz, hd⟩ := Nat.exists_prime_and_dvd mix
  have h2 : z ≠ 2 := by rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_two hm hd
  have hzm := hd.trans (Nat.ordCompl_dvd m 2)
  refine ⟨z, hz, h2, hzm, ?_⟩
  have hd2 : ¬ z ∣ 2 := fun h => h2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h)
  rcases hz.dvd_mul.mp (hzm.trans (cofactor_dvd (pr s hs).pos ht hs bal edge)) with hb | hP
  · rcases hz.dvd_mul.mp ((hz.dvd_mul.mp hb).resolve_left hd2) with hpow | hc
    · exact (hd2 (hz.dvd_of_dvd_pow hpow)).elim
    · exact Or.inl hc
  · obtain ⟨p, hp, hzp⟩ := (hz.prime.dvd_finsetProd_iff _).mp hP
    have eq := (Nat.prime_dvd_prime_iff_eq hz (pr p (Finset.mem_of_mem_erase hp))).mp hzp
    exact Or.inr (eq ▸ hp)

theorem core_fed_card {c : ℕ} {S : Finset ℕ} (hc : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ c)
    (bal : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ c * ∏ p ∈ S, p) :
    (S.filter (fun t => ∃ z ∈ c.primeFactors, z ∣ 1 + t)).card ≤
      ∑ z ∈ c.primeFactors, c.factorization z := by
  classical
  let D := fun z : ℕ => S.filter (fun t => z ∣ ordCompl[2] (1 + t))
  have cover : S.filter (fun t => ∃ z ∈ c.primeFactors, z ∣ 1 + t) ⊆
      c.primeFactors.biUnion D := by
    intro t ht
    obtain ⟨htS, z, hz, hd⟩ := Finset.mem_filter.mp ht
    have hzOdd : ¬ 2 ∣ z := by
      intro h
      have h2 := h.trans (Nat.dvd_of_mem_primeFactors hz)
      obtain ⟨k, hk⟩ := hc
      omega
    exact Finset.mem_biUnion.mpr ⟨z, hz, Finset.mem_filter.mpr
      ⟨htS, Nat.dvd_ordCompl_of_dvd_not_dvd hd hzOdd⟩⟩
  have bound : ∀ z ∈ c.primeFactors, (D z).card ≤ c.factorization z := by
    intro z hz
    have hzS : z ∉ S := fun h => (pr z h).2 (Nat.dvd_of_mem_primeFactors hz)
    have b := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget hc.pos.ne'
      (fun p hp => (pr p hp).1)
      (fun t (_ : t ∈ S) => (Nat.ordCompl_pos 2 (by omega : 1 + t ≠ 0)).ne')
      bal (Nat.prime_of_mem_primeFactors hz)
    simpa [D, hzS] using b
  exact (Finset.card_le_card cover).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum bound))

theorem single_child_count {a c u : ℕ} {S Q : Finset ℕ} (hc : Odd c)
    (pr : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ c)
    (bal : u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hodd : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ c * ∏ p ∈ S, p)
    (witness : ∀ q ∈ Q, ∃ s ∈ S, ∃ t ∈ S, ∃ m : ℕ,
      q = ordCompl[2] (1 + s) ∧ 1 + t = m * s ∧ ordCompl[2] m ≠ 1 ∧
      ∀ y ∈ S, y ∣ 1 + t → y = s) :
    Q.card ≤ ∑ z ∈ c.primeFactors, c.factorization z := by
  classical
  let fed := S.filter (fun t => ∃ z ∈ c.primeFactors, z ∣ 1 + t)
  let recover := fun t : ℕ => ordCompl[2] (1 + ∑ y ∈ S.filter (fun y => y ∣ 1 + t), y)
  have sub : Q ⊆ fed.image recover := by
    intro q hq
    obtain ⟨s, hs, t, ht, m, hqs, hedge, hmix, uniq⟩ := witness q hq
    obtain ⟨z, hz, _, hzm, hclass⟩ :=
      mixed_witness_has_support (fun p h => (pr p h).1) ht hs bal hedge hmix
    have hzt : z ∣ 1 + t := hedge ▸ dvd_mul_of_dvd_left hzm s
    have hzc : z ∣ c := hclass.resolve_right fun h => (Finset.mem_erase.mp h).1
      (uniq z (Finset.mem_of_mem_erase h) hzt)
    have hfed : t ∈ fed := Finset.mem_filter.mpr
      ⟨ht, z, Nat.mem_primeFactors.mpr ⟨hz, hzc, hc.pos.ne'⟩, hzt⟩
    have one : S.filter (fun y => y ∣ 1 + t) = {s} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · exact fun h => uniq y h.1 h.2
      · rintro rfl
        exact ⟨hs, hedge ▸ dvd_mul_left _ _⟩
    exact Finset.mem_image.mpr ⟨t, hfed, by simpa [recover, one] using hqs.symm⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (core_fed_card hc pr hodd))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2_H2_R1.H2 := by
  classical
  intro parentBound fiberBound c hc powerful
  obtain ⟨L₁, B, hB⟩ := parentBound c hc powerful
  obtain ⟨L₂, D, hD⟩ := fiberBound c hc powerful
  refine ⟨max L₁ L₂, (∑ z ∈ c.primeFactors, c.factorization z) + B * D, ?_⟩
  intro a S b u T ha hfour hbox hpr hbal
  let eligible := T.filter (fun q =>
    let r := ordCompl[2] (1 + q)
    128 ∣ 1 + q ∧ r % 30 = 13 ∧ q % 120 = 103 ∧ r % 7 ≠ 0 ∧ r % 7 ≠ 6)
  let branching := fun t : ℕ => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ x ∣ 1 + t ∧ y ∣ 1 + t
  let fiber := fun cutoff t : ℕ => eligible.filter (fun q => branching t ∧
    ∃ s ∈ S, ∃ j m : ℕ, j % 4 = 3 ∧ 8 ∣ 1 + s ∧ s % 120 = 103 ∧
      s % 7 ≠ 0 ∧ s % 7 ≠ 6 ∧ cutoff < m ∧ ordCompl[2] m ≠ 1 ∧
      1 + s = 2 ^ j * q ∧ 1 + t = m * s)
  let parents := S.filter (fun t => (fiber L₁ t).Nonempty)
  have parents_le : parents.card ≤ B := hB a S ha hfour hbox hpr hbal
  have per_parent : ∀ t ∈ parents, (fiber L₂ t).card ≤ D :=
    fun t ht => hD a S ha hfour hbox hpr hbal t (Finset.mem_filter.mp ht).1
  let solo := eligible.filter (fun q => ∃ s ∈ S, ∃ t ∈ S, ∃ m : ℕ,
    q = ordCompl[2] (1 + s) ∧ 1 + t = m * s ∧ ordCompl[2] m ≠ 1 ∧
    ∀ y ∈ S, y ∣ 1 + t → y = s)
  have hodd := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1.odd_demands_divide hbal
  have solo_le : solo.card ≤ ∑ z ∈ c.primeFactors, c.factorization z :=
    single_child_count hc
      (fun p hp => ⟨(hpr p hp).1, fun hd => (hpr p hp).2 (dvd_mul_of_dvd_right hd _)⟩)
      hbal hodd (fun q hq => (Finset.mem_filter.mp hq).2)
  have multi_le : (parents.biUnion (fiber L₂)).card ≤ B * D :=
    (Finset.card_biUnion_le_card_mul parents (fiber L₂) D per_parent).trans
      (Nat.mul_le_mul_right D parents_le)
  apply le_trans (Finset.card_le_card (t := solo ∪ parents.biUnion (fiber L₂)) ?_)
    ((Finset.card_union_le _ _).trans (Nat.add_le_add solo_le multi_le))
  intro q hq
  obtain ⟨hqT, h128, hr30, hq120, hr7a, hr7b, s, hs, j, t, ht, m,
    hj, hs8, hs120, hs7a, hs7b, hL, hmix, hqs, hst⟩ := Finset.mem_filter.mp hq
  have he : q ∈ eligible := Finset.mem_filter.mpr ⟨hqT, h128, hr30, hq120, hr7a, hr7b⟩
  by_cases unique : ∀ y ∈ S, y ∣ 1 + t → y = s
  · have recover : ordCompl[2] (1 + s) = q := by
      rw [hqs, Nat.ordCompl_self_pow_mul q j Nat.prime_two]
      exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd q Nat.prime_two).mpr (Or.inr (by omega))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨he, s, hs, t, ht, m, recover.symm, hst, hmix, unique⟩)
  · push Not at unique
    obtain ⟨y, hy, hyd, hne⟩ := unique
    have fork : branching t := ⟨y, hy, s, hs, hne, hyd, hst ▸ dvd_mul_left _ _⟩
    have hf (cutoff : ℕ) (hcut : cutoff < m) : q ∈ fiber cutoff t :=
      Finset.mem_filter.mpr
        ⟨he, fork, s, hs, j, m, hj, hs8, hs120, hs7a, hs7b, hcut, hmix, hqs, hst⟩
    have hp : t ∈ parents := Finset.mem_filter.mpr ⟨ht, q, hf L₁ (by omega)⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, hp, hf L₂ (by omega)⟩)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
