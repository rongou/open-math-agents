import OMAStatements.S_oeis_a260409

open OMA.S_oeis_a260409

lemma oma260409_prime_lt {n : ℕ} (hn : Nat.Prime n) :
    quotientSum n < primeSum n := by
  simpa [primeSum, quotientSum, hn.primeFactors, Nat.div_self hn.pos] using hn.one_lt

lemma oma260409_le_div {n p q : ℕ} (hn : 0 < n)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q) :
    p ≤ n / q := by
  have hd := Nat.dvd_of_mem_primeFactors hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hpp := Nat.prime_of_mem_primeFactors hp
  have h : p ∣ (n / q) * q := by
    rw [Nat.div_mul_cancel hd]
    exact Nat.dvd_of_mem_primeFactors hp
  have h' := (hpp.dvd_mul.mp h).resolve_right
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp h))
  exact Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hd) hqp.pos) h'

lemma oma260409_composite_le {n : ℕ} (hn : 2 ≤ n) (hc : ¬ Nat.Prime n) :
    primeSum n ≤ quotientSum n := by
  have hn0 : 0 < n := by omega
  let s := n.primeFactors
  let a := n.minFac
  have ha : a ∈ s :=
    (Nat.minFac_prime (by omega : n ≠ 1)).mem_primeFactors (Nat.minFac_dvd n) (by omega)
  let b := s.max' ⟨a, ha⟩
  have hb : b ∈ s := s.max'_mem _
  have hbmax (p : ℕ) (hp : p ∈ s) : p ≤ b := s.le_max' p hp
  change (∑ p ∈ s, p) ≤ (∑ p ∈ s, n / p)
  by_cases hab : a = b
  · apply Finset.sum_le_sum
    intro p hp
    by_cases hpb : p = b
    · rw [hpb, ← hab]
      exact Nat.minFac_le_div hn0 hc
    · exact (hbmax p hp).trans (oma260409_le_div hn0 hb hp (Ne.symm hpb))
  · have hae : a ∈ s.erase b := Finset.mem_erase.mpr ⟨hab, ha⟩
    rw [← Finset.sum_erase_add s (fun p => p) hb,
        ← Finset.sum_erase_add s (fun p => n / p) hb,
        ← Finset.sum_erase_add (s.erase b) (fun p => p) hae,
        ← Finset.sum_erase_add (s.erase b) (fun p => n / p) hae]
    have hrest : (∑ p ∈ (s.erase b).erase a, p) ≤ (∑ p ∈ (s.erase b).erase a, n / p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hpb, hps⟩ := Finset.mem_erase.mp (Finset.mem_erase.mp hp).2
      exact (hbmax p hps).trans (oma260409_le_div hn0 hb hps hpb.symm)
    have h₁ := oma260409_le_div hn0 ha hb hab
    have h₂ := oma260409_le_div hn0 hb ha (Ne.symm hab)
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a260409.main := by
  intro x y h
  obtain ⟨hx, hxy, hsum, hne⟩ := h
  have hnotbb (nx : ¬ Nat.Prime x) (ny : ¬ Nat.Prime y) : False := by
    have hxle := oma260409_composite_le hx nx
    have hyle := oma260409_composite_le (by omega : 2 ≤ y) ny
    omega
  have hnotpp (px : Nat.Prime x) (py : Nat.Prime y) : False := by
    have hxl := oma260409_prime_lt px
    have hyl := oma260409_prime_lt py
    omega
  constructor
  · intro ny
    by_contra nx
    exact hnotbb nx ny
  · exact hnotpp
