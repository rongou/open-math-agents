import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1

/-! Average over translates: `∑_c #{a < L : a + c ∈ B} = L |B|` in `ZMod q`, so some `c` gives
`A = {a < L : a + c ∈ B}` with `L |B| ≤ q |A|`, hence `L ≤ m |A|`. A progression `a + i d`
(`0 < d`) in `A` gives `x + i t ∈ B` with `x = a + c`, `t = d ≠ 0` because `d < L < q`. -/

open Real Filter

namespace OMA.ProverW31

theorem avg (p n : ℕ) [NeZero p] (B : Finset (ZMod p)) :
    ∃ c : ZMod p, n * B.card ≤
      p * ((Finset.range n).filter (fun a : ℕ => ((a : ZMod p) + c) ∈ B)).card := by
  have hsum : ∑ c : ZMod p, ((Finset.range n).filter (fun a : ℕ => ((a : ZMod p) + c) ∈ B)).card
      = n * B.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hrow : ∀ a : ℕ, ∑ c : ZMod p, (if (a : ZMod p) + c ∈ B then 1 else 0) = B.card := by
      intro a
      rw [Fintype.sum_equiv (Equiv.addLeft (a : ZMod p))
        (fun c => if (a : ZMod p) + c ∈ B then 1 else 0)
        (fun c => if c ∈ B then 1 else 0) (fun c => rfl)]
      simp
    rw [Finset.sum_congr rfl (fun a _ => hrow a), Finset.sum_const, Finset.card_range,
      smul_eq_mul]
  by_contra h
  push_neg at h
  have hlt : ∑ c : ZMod p, p * ((Finset.range n).filter (fun a : ℕ => ((a : ZMod p) + c) ∈ B)).card
      < ∑ _c : ZMod p, n * B.card :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => h c)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul,
    mul_comm] at hlt
  exact lt_irrefl _ hlt

theorem t48 : ∀ p n k : ℕ, p.Prime → n ≤ p → 3 ≤ k → ∀ B : Finset (ZMod p),
    (∀ xy ∈ B.offDiag, ¬ ∀ i : Fin k, xy.1 + (i.val : ZMod p) * (xy.2 - xy.1) ∈ B) →
    ∃ A ⊆ Finset.range n, n * B.card ≤ p * A.card ∧
      ∀ a d : ℕ, 0 < d → ¬ ∀ i : Fin k, a + i.val * d ∈ A := by
  intro p n k hp hnp hk B hB
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc⟩ := avg p n B
  refine ⟨(Finset.range n).filter (fun a : ℕ => ((a : ZMod p) + c) ∈ B),
    Finset.filter_subset _ _, hc, ?_⟩
  intro a d hd hall
  have h0 : a + 0 * d ∈ (Finset.range n).filter (fun a : ℕ => ((a : ZMod p) + c) ∈ B) :=
    hall ⟨0, by omega⟩
  have h1 : a + 1 * d ∈ (Finset.range n).filter (fun a : ℕ => ((a : ZMod p) + c) ∈ B) :=
    hall ⟨1, by omega⟩
  rw [Finset.mem_filter, Finset.mem_range] at h0 h1
  have hdp : d < p := by omega
  apply hB ((a : ZMod p) + c, (a : ZMod p) + c + (d : ZMod p))
  · rw [Finset.mem_offDiag]
    refine ⟨?_, ?_, ?_⟩
    · show (a : ZMod p) + c ∈ B
      simpa using h0.2
    · show (a : ZMod p) + c + (d : ZMod p) ∈ B
      have := h1.2
      push_cast at this
      convert this using 1
      ring
    · show (a : ZMod p) + c ≠ (a : ZMod p) + c + (d : ZMod p)
      intro he
      have hd0 : (d : ZMod p) = 0 := by linear_combination -he
      rw [ZMod.natCast_eq_zero_iff] at hd0
      have := Nat.le_of_dvd hd hd0
      omega
  · intro i
    have := (Finset.mem_filter.mp (hall i)).2
    push_cast at this
    show (a : ZMod p) + c + (i.val : ZMod p) * ((a : ZMod p) + c + (d : ZMod p) - ((a : ZMod p) + c)) ∈ B
    convert this using 1
    ring

theorem t32 : ∀ q L m k : ℕ, q.Prime → 0 < L → L < q → 3 ≤ k → ∀ B : Finset (ZMod q),
    q ≤ m * B.card → ∃ A ⊆ Finset.range L, L ≤ m * A.card ∧
      ∀ a d : ℕ, 0 < d → (∀ i : ℕ, i < k → a + i * d ∈ A) →
        ∃ x t : ZMod q, t ≠ 0 ∧ ∀ i : ℕ, i < k → x + i * t ∈ B := by
  intro q L m k hq hL hLq hk B hB
  haveI : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨c, hc⟩ := avg q L B
  refine ⟨(Finset.range L).filter (fun a : ℕ => ((a : ZMod q) + c) ∈ B),
    Finset.filter_subset _ _, ?_, ?_⟩
  · by_contra hlt
    push_neg at hlt
    have hq0 : 0 < q := hq.pos
    have h1 : q * L ≤ m * B.card * L := Nat.mul_le_mul_right L hB
    have h2 : m * (L * B.card) ≤ m * (q * ((Finset.range L).filter
        (fun a : ℕ => ((a : ZMod q) + c) ∈ B)).card) := Nat.mul_le_mul_left m hc
    have h3 := mul_lt_mul_of_pos_left hlt hq0
    nlinarith [h1, h2, h3]
  · intro a d hd hall
    have h1 : a + 1 * d ∈ (Finset.range L).filter (fun a : ℕ => ((a : ZMod q) + c) ∈ B) :=
      hall 1 (by omega)
    rw [Finset.mem_filter, Finset.mem_range] at h1
    refine ⟨(a : ZMod q) + c, (d : ZMod q), ?_, ?_⟩
    · intro h
      rw [ZMod.natCast_eq_zero_iff] at h
      have := Nat.le_of_dvd hd h
      omega
    · intro i hi
      have := (Finset.mem_filter.mp (hall i hi)).2
      push_cast at this
      convert this using 1
      ring

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1.H3 := OMA.ProverW31.t32
