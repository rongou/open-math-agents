import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0b255468236cc12885629528c3dc5ada1aa75e68/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R1.H1.R3.H1.R1.H3.R1.H1.lean (via LTS Wiki)

open Finset

namespace OMA

def part (n : ℕ) (T : Finset ℕ) : ℕ := ∏ p ∈ T, p ^ n.factorization p

lemma part_pos (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) : 0 < part n T :=
  prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _

lemma part_primeFactors (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (part n T).primeFactors = T := by
  ext q
  constructor
  · intro hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hp, h⟩ := (hq'.prime.dvd_finsetProd_iff _).mp hd
    have := (Nat.prime_dvd_prime_iff_eq hq' (Nat.prime_of_mem_primeFactors (hT hp))).mp
      (hq'.dvd_of_dvd_pow h)
    rwa [this]
  · intro hq
    have hq' := Nat.prime_of_mem_primeFactors (hT hq)
    have hn := Nat.mem_primeFactors.mp (hT hq)
    refine Nat.mem_primeFactors.mpr ⟨hq', ?_, (part_pos n T hT).ne'⟩
    refine dvd_trans (dvd_pow_self q ?_) (dvd_prod_of_mem _ hq)
    exact (hq'.factorization_pos_of_dvd hn.2.2 hn.2.1).ne'

lemma part_compl (n : ℕ) (hn : n ≠ 0) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    part n T * part n (n.primeFactors \ T) = n := by
  unfold part
  rw [mul_comm, prod_sdiff hT]
  exact (Nat.prod_factorization_pow_eq_self hn)

lemma part_coprime (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (part n T).Coprime (part n (n.primeFactors \ T)) := by
  have h2 : n.primeFactors \ T ⊆ n.primeFactors := sdiff_subset
  rw [← Nat.disjoint_primeFactors (part_pos n T hT).ne' (part_pos n _ h2).ne',
    part_primeFactors n T hT, part_primeFactors n _ h2]
  exact disjoint_sdiff

lemma unitary_eq (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hc : d.Coprime (n / d)) :
    part n d.primeFactors = d := by
  have hd0 : d ≠ 0 := fun h => hn (by simpa [h] using hd)
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
  unfold part Finsupp.prod
  rw [Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  congr 1
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have he0 : n / d ≠ 0 := fun h => hn (by rw [hnd, h, mul_zero])
  have : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hp'.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
  conv_lhs => rw [hnd]
  rw [Nat.factorization_mul hd0 he0, Finsupp.add_apply, this, add_zero]

lemma sum_unitary (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [prod_one_add]
  symm
  refine sum_bij (fun T _ => part n T) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_powerset] at hT
    have h := part_compl n hn T hT
    have hdiv : n / part n T = part n (n.primeFactors \ T) :=
      Nat.div_eq_of_eq_mul_right (part_pos n T hT) h.symm
    rw [mem_filter, Nat.mem_divisors, hdiv]
    exact ⟨⟨Dvd.intro _ h, hn⟩, part_coprime n T hT⟩
  · intro A hA B hB h
    rw [mem_powerset] at hA hB
    rw [← part_primeFactors n A hA, ← part_primeFactors n B hB, h]
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 hn), ?_⟩
    exact unitary_eq n d hn hd.1.1 hd.2
  · intro T _
    rfl


lemma key (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_insert, Nat.mem_divisors, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hpos hd) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, h⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn⟩, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right _⟩
      · exact ⟨⟨hd, hn⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [← sum_unitary n hn, hset, sum_insert hnot, hs, two_mul]

end OMA

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2.H1 := by
  intro n hn
  refine ⟨hn.2, ?_⟩
  rw [← OMA.key n hn]
  exact Finset.prod_congr rfl fun p _ => by ring
