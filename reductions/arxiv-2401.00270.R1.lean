import OMAStatements.S_arxiv_2401_00270
import Mathlib

/-!
# A cube-root sieve and exact switching for BCC primes

With cutoff X and shifted values up to X cubed, a sifted value has at most two
distinct prime factors congruent to 1 modulo 4. Counting large factors through
their cofactors gives the first two terms of inclusion-exclusion exactly.

The small-prime count follows on paper from the half-dimensional lower sieve
and the Bombieri–Vinogradov theorem. A positive gap between that count and
the switched count is the remaining hypothesis.
-/

namespace OMA.R_arxiv_2401_00270_R1

open Nat Finset Filter
open scoped Classical Topology

noncomputable section

private def smallClean (X n : ℕ) : Prop :=
  ∀ q ∈ n.primeFactors, q ≤ X → q % 4 ≠ 1

private def noSplit (n : ℕ) : Prop := ∀ q ∈ n.primeFactors, q % 4 ≠ 1

/-- Shift the ambient primes by two and remove the forbidden primes up to `X`. -/
private def sifted (X : ℕ) : Finset ℕ :=
  (range (X ^ 3 + 1)).filter (fun n ↦ (n - 2).Prime ∧ n ≠ 4 ∧ smallClean X n)

private def largeFactors (X n : ℕ) : Finset ℕ :=
  n.primeFactors.filter (fun q ↦ X < q ∧ q % 4 = 1)

private def increasingPairs (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S ×ˢ S).filter (fun qr ↦ qr.1 < qr.2)

private def clean (X : ℕ) : Finset ℕ := (sifted X).filter (fun n ↦ largeFactors X n = ∅)

theorem mem_sifted {X n : ℕ} :
    n ∈ sifted X ↔ n ≤ X ^ 3 ∧ (n - 2).Prime ∧ n ≠ 4 ∧ smallClean X n := by
  simp [sifted]

theorem mem_largeFactors {X q n : ℕ} :
    q ∈ largeFactors X n ↔ q.Prime ∧ q ∣ n ∧ n ≠ 0 ∧ X < q ∧ q % 4 = 1 := by
  simp only [largeFactors, mem_filter, Nat.mem_primeFactors, and_assoc]

theorem mem_increasingPairs {S : Finset ℕ} {u : ℕ × ℕ} :
    u ∈ increasingPairs S ↔ u.1 ∈ S ∧ u.2 ∈ S ∧ u.1 < u.2 := by
  simp [increasingPairs, and_assoc]

theorem sifted_pos {X n : ℕ} (hn : n ∈ sifted X) : 0 < n := by
  have hh := (mem_sifted.mp hn).2.1.two_le
  omega

theorem smallClean_mul_large {X q m : ℕ} (hq : q.Prime) (hX : X < q) (hm : m ≠ 0) :
    smallClean X (q * m) ↔ smallClean X m := by
  unfold smallClean
  rw [Nat.primeFactors_mul hq.ne_zero hm, hq.primeFactors]
  constructor
  · intro h r hr hrX
    exact h r (mem_union_right _ hr) hrX
  · intro h r hr hrX
    rcases mem_union.mp hr with hr | hr
    · have he := mem_singleton.mp hr
      omega
    · exact h r hr hrX

theorem smallClean_iff_noSplit {X m : ℕ} (hm : m ≤ X) :
    smallClean X m ↔ noSplit m := by
  constructor
  · intro h q hq
    have H := Nat.mem_primeFactors.mp hq
    exact h q hq ((Nat.le_of_dvd (Nat.pos_of_ne_zero H.2.2) H.2.1).trans hm)
  · exact fun h q hq _ ↦ h q hq

theorem largeFactors_card_le_two {X n : ℕ} (hn : n ∈ sifted X) :
    (largeFactors X n).card ≤ 2 := by
  by_contra hb
  have hc : 3 ≤ (largeFactors X n).card := by omega
  let S := largeFactors X n
  have hdiv : (∏ q ∈ S, q) ∣ n :=
    (prod_dvd_prod_of_subset S n.primeFactors id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have hlo : (X + 1) ^ S.card ≤ ∏ q ∈ S, q := by
    rw [← prod_const]
    apply prod_le_prod'
    intro q hq
    exact (mem_largeFactors.mp hq).2.2.2.1
  have hpow : (X + 1) ^ 3 ≤ (X + 1) ^ S.card :=
    Nat.pow_le_pow_right (by omega) hc
  have hup := (Nat.le_of_dvd (sifted_pos hn) hdiv).trans (mem_sifted.mp hn).1
  have hh : X ^ 3 < (X + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
  exact (not_lt_of_ge (hpow.trans (hlo.trans hup))) hh

private theorem increasingPairs_card_of_two {S : Finset ℕ} (hc : S.card = 2) :
    (increasingPairs S).card = 1 := by
  obtain ⟨q, r, hne, hS⟩ := card_eq_two.mp hc
  have aux {a b : ℕ} (hl : a < b) :
      increasingPairs ({a, b} : Finset ℕ) = {(a, b)} := by
    ext z
    rcases z with ⟨u,v⟩
    simp only [mem_increasingPairs, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, h⟩
      rcases hu with hu | hu <;> rcases hv with hv | hv <;> omega
    · rintro ⟨rfl,rfl⟩
      exact ⟨Or.inl rfl, Or.inr rfl, hl⟩
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hS, aux h, card_singleton]
  · rw [hS, show ({q,r} : Finset ℕ) = {r,q} by ext z; simp [or_comm], aux h, card_singleton]

private theorem increasingPairs_card_of_small {S : Finset ℕ} (hc : S.card ≤ 1) :
    (increasingPairs S).card = 0 := by
  rw [Finset.card_eq_zero]
  apply eq_empty_iff_forall_notMem.mpr
  intro u hu
  obtain ⟨h₁, h₂, hlt⟩ := mem_increasingPairs.mp hu
  exact hlt.ne (card_le_one.mp hc _ h₁ _ h₂)

theorem count_point {S : Finset ℕ} (h : S.card ≤ 2) :
    (if S = ∅ then 1 else 0) + S.card = 1 + (increasingPairs S).card := by
  by_cases h0 : S = ∅
  · simp [h0, increasingPairs]
  have hpos : 1 ≤ S.card := Nat.one_le_iff_ne_zero.mpr (Finset.card_eq_zero.not.mpr h0)
  by_cases h1 : S.card = 1
  · simp [h0, h1, increasingPairs_card_of_small h1.le]
  · have h2 : S.card = 2 := by omega
    simp [h0, h2, increasingPairs_card_of_two h2]

theorem clean_is_BCC {X n : ℕ} (hn : n ∈ clean X) :
    (n - 2).Prime ∧ ∀ q ∈ ((n - 2) + 2).primeFactors, q % 4 = 3 := by
  obtain ⟨hnS, hlarge⟩ := mem_filter.mp hn
  obtain ⟨_, hp, hne, hsmall⟩ := mem_sifted.mp hnS
  have hn2 : 2 ≤ n := by have := hp.two_le; omega
  have hp2 : n - 2 ≠ 2 := by omega
  have ho : Odd n := by
    have h := (hp.eq_two_or_odd').resolve_left hp2
    exact Nat.sub_add_cancel hn2 ▸ h.add_even (by decide : Even (2 : ℕ))
  constructor
  · exact hp
  · rw [Nat.sub_add_cancel hn2]
    intro q hq
    obtain ⟨hqp, hqd, hnn⟩ := Nat.mem_primeFactors.mp hq
    have hqodd : Odd q := ho.of_dvd_nat hqd
    have hr : q % 4 ≠ 1 := by
      intro hr
      by_cases hqX : q ≤ X
      · exact hsmall q hq hqX hr
      · have hb := mem_largeFactors.mpr ⟨hqp, hqd, hnn, lt_of_not_ge hqX, hr⟩
        rw [hlarge] at hb
        exact notMem_empty _ hb
    have hmod := Nat.odd_iff.mp hqodd
    omega

end

end OMA.R_arxiv_2401_00270_R1

namespace OMA.R_arxiv_2401_00270_R1

open Nat Finset Filter
open scoped Classical Topology

noncomputable section

private def largeSplit (X : ℕ) : Finset ℕ :=
  (Ioc X (X ^ 3)).filter (fun q ↦ q.Prime ∧ q % 4 = 1)

/-- Count each chosen large forbidden divisor through its cofactor. -/
private def oneSwitch (X : ℕ) : ℕ :=
  ∑ q ∈ largeSplit X, ((Icc 1 (X ^ 2)).filter (fun m ↦
    q * m ≤ X ^ 3 ∧ (q * m - 2).Prime ∧ q * m ≠ 4 ∧ smallClean X m)).card

/-- Count a pair of distinct large forbidden divisors through its clean cofactor. -/
private def twoSwitch (X : ℕ) : ℕ :=
  ∑ qr ∈ increasingPairs (largeSplit X), ((Icc 1 X).filter (fun m ↦
    qr.1 * qr.2 * m ≤ X ^ 3 ∧ (qr.1 * qr.2 * m - 2).Prime ∧
      qr.1 * qr.2 * m ≠ 4 ∧ noSplit m)).card

private theorem mem_largeSplit {X q : ℕ} :
    q ∈ largeSplit X ↔ X < q ∧ q ≤ X ^ 3 ∧ q.Prime ∧ q % 4 = 1 := by
  simp [largeSplit, and_assoc]

private theorem largeFactors_eq_filter {X n : ℕ} (hn : n ∈ sifted X) :
    (largeSplit X).filter (fun q ↦ q ∣ n) = largeFactors X n := by
  ext q
  rw [mem_filter, mem_largeSplit, mem_largeFactors]
  have hpos := sifted_pos hn
  constructor
  · rintro ⟨⟨hqX, _, hqp, hq4⟩, hqd⟩
    exact ⟨hqp, hqd, hpos.ne', hqX, hq4⟩
  · rintro ⟨hqp, hqd, _, hqX, hq4⟩
    exact ⟨⟨hqX, (Nat.le_of_dvd hpos hqd).trans (mem_sifted.mp hn).1, hqp, hq4⟩, hqd⟩

private theorem pairFactors_eq_filter {X n : ℕ} (hn : n ∈ sifted X) :
    (increasingPairs (largeSplit X)).filter (fun qr ↦ qr.1 * qr.2 ∣ n) =
      increasingPairs (largeFactors X n) := by
  ext qr
  rcases qr with ⟨q,r⟩
  rw [mem_filter, mem_increasingPairs, mem_increasingPairs, ← largeFactors_eq_filter hn]
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hq,hr,hlt⟩, hd⟩
    exact ⟨⟨hq,(dvd_mul_right q r).trans hd⟩,⟨hr,(dvd_mul_left r q).trans hd⟩,hlt⟩
  · rintro ⟨⟨hq,hqd⟩,⟨hr,hrd⟩,hlt⟩
    have hc : q.Coprime r := (coprime_primes (mem_largeSplit.mp hq).2.2.1
      (mem_largeSplit.mp hr).2.2.1).mpr hlt.ne
    exact ⟨⟨hq,hr,hlt⟩,hc.mul_dvd_of_dvd_of_dvd hqd hrd⟩

/-- For one divisor, multiplication identifies cofactors with the corresponding sifted multiples. -/
private theorem count_multiples_by_cofactor {X d B : ℕ} (hd : 0 < d)
    (hB : X ^ 3 ≤ B * d) :
    ((Icc 1 B).filter (fun m ↦ d * m ∈ sifted X)).card =
      ((sifted X).filter (fun n ↦ d ∣ n)).card := by
  refine card_bij (fun m _ ↦ d * m) ?_ ?_ ?_
  · intro m hm
    exact mem_filter.mpr ⟨(mem_filter.mp hm).2, dvd_mul_right _ _⟩
  · intro m _ n _ he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hnS, hnd⟩ := mem_filter.mp hn
    have hpos := sifted_pos hnS
    have hm : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd hpos hnd) hd
    have hmB : n / d ≤ B := Nat.div_le_of_le_mul ((mem_sifted.mp hnS).1.trans (by simpa only [mul_comm] using hB))
    have he : d * (n / d) = n := by rw [Nat.mul_comm, Nat.div_mul_cancel hnd]
    exact ⟨n / d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm,hmB⟩, he.symm ▸ hnS⟩, he⟩

private theorem swap_multiples_and_divisors {ι : Type*} (X : ℕ) (Q : Finset ι) (d : ι → ℕ) :
    (∑ q ∈ Q, ((sifted X).filter (fun n ↦ d q ∣ n)).card) =
      ∑ n ∈ sifted X, (Q.filter (fun q ↦ d q ∣ n)).card := by
  simp_rw [card_eq_sum_ones, sum_filter]
  exact sum_comm

theorem oneSwitch_eq (X : ℕ) :
    oneSwitch X = ∑ n ∈ sifted X, (largeFactors X n).card := by
  unfold oneSwitch
  calc
    _ = ∑ q ∈ largeSplit X, ((sifted X).filter (fun n ↦ q ∣ n)).card := by
      apply sum_congr rfl
      intro q hq
      obtain ⟨hqX, _, hqp, _⟩ := mem_largeSplit.mp hq
      have hB : X ^ 3 ≤ X ^ 2 * q := by
        rw [show X ^ 3 = X ^ 2 * X by ring]
        exact Nat.mul_le_mul_left _ hqX.le
      rw [← count_multiples_by_cofactor hqp.pos hB]
      congr 1
      ext m
      simp only [mem_filter, mem_Icc, mem_sifted, and_congr_right_iff]
      intro hm _
      simp [smallClean_mul_large hqp hqX (by omega : m ≠ 0)]
    _ = _ := by
      rw [swap_multiples_and_divisors X (largeSplit X) (fun q : ℕ ↦ q)]
      apply sum_congr rfl
      intro n hn
      rw [largeFactors_eq_filter hn]

theorem twoSwitch_eq (X : ℕ) :
    twoSwitch X = ∑ n ∈ sifted X, (increasingPairs (largeFactors X n)).card := by
  unfold twoSwitch
  calc
    _ = ∑ qr ∈ increasingPairs (largeSplit X),
        ((sifted X).filter (fun n ↦ qr.1 * qr.2 ∣ n)).card := by
      apply sum_congr rfl
      intro qr hqr
      obtain ⟨hq,hr,_⟩ := mem_increasingPairs.mp hqr
      obtain ⟨hqX, _, hqp, _⟩ := mem_largeSplit.mp hq
      obtain ⟨hrX, _, hrp, _⟩ := mem_largeSplit.mp hr
      have hB : X ^ 3 ≤ X * (qr.1 * qr.2) := by
        rw [show X ^ 3 = X * (X * X) by ring]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hqX.le hrX.le)
      rw [← count_multiples_by_cofactor (Nat.mul_pos hqp.pos hrp.pos) hB]
      congr 1
      ext m
      simp only [mem_filter, mem_Icc, mem_sifted, and_congr_right_iff]
      intro hm _
      have hm0 : m ≠ 0 := by omega
      simp only [mul_assoc, smallClean_mul_large hqp hqX (mul_ne_zero hrp.ne_zero hm0),
        smallClean_mul_large hrp hrX hm0, smallClean_iff_noSplit hm.2, iff_self, implies_true]
    _ = _ := by
      rw [swap_multiples_and_divisors X _ (fun qr : ℕ × ℕ ↦ qr.1 * qr.2)]
      apply sum_congr rfl
      intro n hn
      rw [pairFactors_eq_filter hn]

/-- At the cube-root cutoff inclusion-exclusion stops after two forbidden divisors. -/
theorem exact_count (X : ℕ) :
    (clean X).card + oneSwitch X = (sifted X).card + twoSwitch X := by
  rw [oneSwitch_eq, twoSwitch_eq]
  have hclean : (clean X).card =
      ∑ n ∈ sifted X, if largeFactors X n = ∅ then 1 else 0 := by
    unfold clean
    rw [card_eq_sum_ones, sum_filter]
  rw [hclean, ← sum_add_distrib, show (sifted X).card = ∑ _n ∈ sifted X, 1
    from card_eq_sum_ones (sifted X), ← sum_add_distrib]
  exact sum_congr rfl fun n hn ↦ count_point (largeFactors_card_le_two hn)

end

end OMA.R_arxiv_2401_00270_R1

namespace OMA.R_arxiv_2401_00270_R1

open Nat Finset Filter
open scoped Classical Topology

noncomputable section

/-- A lower half-dimensional sieve at the cube-root cutoff. -/
def H1 : Prop :=
  Tendsto (fun X : ℕ ↦ (sifted X).card) atTop atTop

/-- The switched counts leave a fixed positive fraction of the sifted primes
along an unbounded sequence of cutoffs. The two-factor correction is exact. -/
def H2 : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ∃ᶠ X : ℕ in atTop, (oneSwitch X : ℝ) ≤ (twoSwitch X : ℝ) + (1 - ε) * (sifted X).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2401_00270.main := by
  intro h1 h2
  by_contra hneg
  have hf : {p : ℕ | p.Prime ∧ ∀ q ∈ (p + 2).primeFactors, q % 4 = 3}.Finite :=
    Set.not_infinite.mp hneg
  let F := hf.toFinset
  have hcard (X : ℕ) : (clean X).card ≤ F.card := by
    refine card_le_card_of_injOn (fun n ↦ n - 2) ?_ ?_
    · intro n hn
      exact hf.mem_toFinset.mpr (clean_is_BCC hn)
    · intro n hn m hm he
      have hnp := (clean_is_BCC hn).1.two_le
      have hmp := (clean_is_BCC hm).1.two_le
      dsimp at he
      omega
  obtain ⟨ε, hε, hgap⟩ := h2
  have hgrow : Tendsto (fun X : ℕ ↦ ε * ((sifted X).card : ℝ)) atTop atTop :=
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop).comp h1).const_mul_atTop hε
  obtain ⟨X, hX, hlarge⟩ := (hgap.and_eventually (hgrow.eventually_gt_atTop (F.card : ℝ))).exists
  have hcount : ((clean X).card : ℝ) + (oneSwitch X : ℝ) =
      ((sifted X).card : ℝ) + (twoSwitch X : ℝ) := by
    exact_mod_cast exact_count X
  have hup : ((clean X).card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard X
  linarith

end

end OMA.R_arxiv_2401_00270_R1
