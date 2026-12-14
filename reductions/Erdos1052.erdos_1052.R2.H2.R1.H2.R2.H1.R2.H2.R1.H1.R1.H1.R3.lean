import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3

open scoped BigOperators

private theorem q_leaf_budget {a q e u : ℕ} {S : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hS : ∀ x ∈ S, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : u * (∏ x ∈ S, (1 + x)) =
      2 * (2 ^ a * q ^ e) * ∏ x ∈ S, x) :
    (S.filter (fun p => q ∣ p + 1)).card ≤ e := by
  set Qq := S.filter (fun p => q ∣ p + 1)
  have hsub : Qq ⊆ S := Finset.filter_subset _ S
  have hqpow : q ^ Qq.card ∣ ∏ p ∈ Qq, (1 + p) := by
    have : ∏ _p ∈ Qq, q ∣ ∏ p ∈ Qq, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
        have := (Finset.mem_filter.mp hp).2
        rwa [add_comm]
    simpa using this
  have hqprod : q ^ Qq.card ∣ ∏ p ∈ S, (1 + p) :=
    hqpow.trans (Finset.prod_dvd_prod_of_subset Qq S (fun p => 1 + p) hsub)
  have hqrhs : q ^ Qq.card ∣ (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e := by
    have hrhs : (2 * 2 ^ a * ∏ p ∈ S, p) * q ^ e = 2 * (2 ^ a * q ^ e) * ∏ p ∈ S, p := by ring
    rw [hrhs, ← hbal]
    exact dvd_mul_of_dvd_right hqprod _
  have hcop2 : Nat.Coprime q (2 * 2 ^ a) :=
    ((Nat.coprime_primes hq Nat.prime_two).mpr hq2).mul_right
      (((Nat.coprime_primes hq Nat.prime_two).mpr hq2).pow_right a)
  have hcopS : Nat.Coprime q (∏ p ∈ S, p) :=
    Nat.coprime_prod_right_iff.mpr fun p hp =>
      (Nat.coprime_primes hq (hS p hp).1).mpr (Ne.symm (hS p hp).2.2)
  have hcop : Nat.Coprime (q ^ Qq.card) (2 * 2 ^ a * ∏ p ∈ S, p) :=
    (hcop2.mul_right hcopS).pow_left _
  exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp (hcop.dvd_of_dvd_mul_left hqrhs)

/- Downward branches end at distinct primes. A terminal prime has successor
   divisible by three or equal to a power of two. -/
def H1 : Prop :=
  ∀ (a e u : ℕ) (S : Finset ℕ), 0 < a → 0 < e →
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * 3 ^ e) →
    u * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * 3 ^ e)) * ∏ p ∈ S, p →
    ∀ r ∈ S, ∃ f : ℕ → ℕ,
      let D := S.filter (fun p => p < r ∧ p ∣ r + 1)
      Set.InjOn f (↑D : Set ℕ) ∧
      ∀ p ∈ D, f p ∈ S ∧ (3 ∣ f p + 1 ∨ ∃ k : ℕ, f p + 1 = 2 ^ k) ∧
        Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) (f p) p

/- Bound the size of a matching from Mersenne primes to distinct branches. -/
def H2 : Prop :=
  ∀ e : ℕ, 3 ≤ e →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 3 → ¬ r ^ 2 ∣ 1 + 3 ^ e) →
    ∃ M2 : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * 3 ^ e
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      ∀ r ∈ S, 3 ∣ r + 1 → ∀ (T : Finset ℕ) (f : ℕ → ℕ),
        T ⊆ S.filter (fun p => p < r ∧ p ∣ r + 1) →
        Set.InjOn f (↑T : Set ℕ) →
        (∀ p ∈ T, f p ∈ S ∧ (∃ k : ℕ, f p + 1 = 2 ^ k) ∧
          Relation.ReflTransGen (fun x y : ℕ => x ∈ S ∧ y ∈ S ∧ x < y ∧ x ∣ y + 1) (f p) p) →
        T.card ≤ M2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1.H1 := by
  classical
  intro branches matching e he hs
  obtain ⟨K, hK⟩ := matching e he hs
  refine ⟨e + K, ?_⟩
  intro a S
  dsimp only
  intro ha ho hc hi hp hb r hr hd
  obtain ⟨f, hinj, hf⟩ := branches a e _ S (by omega) (by omega) hp hb r hr
  let D := S.filter (fun p => p < r ∧ p ∣ r + 1)
  let A := D.filter (fun p => 3 ∣ f p + 1)
  let B := D.filter (fun p => ¬ 3 ∣ f p + 1)
  have hA : A.card ≤ (S.filter (fun x => 3 ∣ x + 1)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hpA
      obtain ⟨hm, hdv⟩ := Finset.mem_filter.mp hpA
      exact Finset.mem_filter.mpr ⟨(hf p hm).1, hdv⟩
    · exact hinj.mono (Finset.filter_subset _ D)
  have hQ : (S.filter (fun x => 3 ∣ x + 1)).card ≤ e := by
    apply q_leaf_budget (q := 3) (by decide) (by decide) _ hb
    intro p hm
    obtain ⟨hpr, hn⟩ := hp p hm
    refine ⟨hpr, ?_, ?_⟩
    · rintro rfl
      exact hn (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
    · rintro rfl
      exact hn (dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _)
  have hB : B.card ≤ K := by
    apply hK a S ha ho hc hi hp hb r hr hd B f (Finset.filter_subset _ D)
      (hinj.mono (Finset.filter_subset _ D))
    intro p hm
    obtain ⟨hmD, hn⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmS, hor, hpath⟩ := hf p hmD
    exact ⟨hmS, hor.resolve_left hn, hpath⟩
  change D.card ≤ e + K
  have hsum : A.card + B.card = D.card := Finset.card_filter_add_card_filter_not ..
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H1_R2_H2_R1_H1_R1_H1_R3
