import OMAReductions.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2

namespace OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1

open Finset

/-- A positive proportion of blocks avoid witnesses above the logarithmic cutoff. -/
def H1 : Prop :=
  ∀ w : ℕ, 0 < w → ∃ C : ℕ, 0 < C ∧ ∀ M : ℕ, w < M → ∀ N : ℕ,
    ∃ T ≥ N, T ≤ C * ((Icc 1 T).filter fun t =>
      ∀ u ∈ Ico (M*t-w) (M*t), ¬ ∃ p ∈ u.primeFactors,
        Nat.log 2 T < p ∧ ∀ d ∈ p.digits (u/p), 2*d < p).card

/-- Blocks hit by a small prime with restricted quotient digits have density zero. -/
def H2 : Prop :=
  ∀ w M A : ℕ, w < M → ∃ N : ℕ, ∀ T ≥ N,
    A * ((Icc 1 T).filter fun t => ∃ u ∈ Ico (M*t-w) (M*t),
      ∃ p ∈ u.primeFactors, p ≤ Nat.log 2 T ∧ ∀ d ∈ p.digits (u/p), 2*d < p).card ≤ T

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2.H1 := by
  classical
  intro large small k
  let w := k+1
  obtain ⟨C,hC,h⟩ := large w (by dsimp [w]; omega)
  let B := 8*C*w
  refine ⟨B, by dsimp [B,w]; nlinarith [Nat.mul_le_mul_right (k+1) hC], ?_⟩
  intro M hM _
  obtain ⟨N,hN⟩ := small w M (4*C) hM
  obtain ⟨T,hT,hm⟩ := h M hM (N + (M+1)*(B+1)^2)
  have hs := hN T (by omega)
  let L := (Icc 1 T).filter fun t =>
    ∀ u ∈ Ico (M*t-w) (M*t), ¬ ∃ p ∈ u.primeFactors,
      Nat.log 2 T < p ∧ ∀ d ∈ p.digits (u/p), 2*d < p
  let S := (Icc 1 T).filter fun t => ∃ u ∈ Ico (M*t-w) (M*t),
    ∃ p ∈ u.primeFactors, p ≤ Nat.log 2 T ∧ ∀ d ∈ p.digits (u/p), 2*d < p
  change T ≤ C * L.card at hm
  change 4*C*S.card ≤ T at hs
  refine ⟨T, ?_⟩
  apply lt_of_lt_of_le (b := (L \ S).card)
  · rw [card_sdiff, inter_comm S L]
    have hi := card_le_card (show L ∩ S ⊆ S from inter_subset_right)
    have hd := Nat.div_mul_le_self T B
    have hr := Nat.sqrt_le (M*T)
    have ht : M * B^2 < T := by nlinarith
    have hroot : B * Nat.sqrt (M*T) ≤ T := by
      by_contra! hn
      have ha := Nat.mul_self_lt_mul_self hn
      nlinarith [Nat.mul_le_mul_left (B^2) hr, Nat.mul_le_mul_right T ht.le]
    have hsum : 4*C*(L.card - (L ∩ S).card) ≥ 3*T := by
      have hh := Nat.sub_add_cancel (card_le_card (show L ∩ S ⊆ L from inter_subset_left))
      nlinarith [congrArg (fun n : ℕ => 4*C*n) hh, Nat.mul_le_mul_left (4*C) hi]
    change w * (T/B + Nat.sqrt (M*T) + 1) < _
    by_contra! hn
    have hh := Nat.mul_le_mul_left (8*C) hn
    dsimp [B] at hd hroot hh ⊢
    have hb : B < T := by nlinarith [Nat.zero_le (M*(B+1)^2)]
    dsimp [B] at hb
    nlinarith
  · apply card_le_card
    intro t ht
    obtain ⟨hl,hs'⟩ := mem_sdiff.mp ht
    obtain ⟨ht',hl'⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨ht', ?_⟩
    intro u hu hp
    obtain ⟨p,hp,_,hd⟩ := hp
    by_cases hc : p ≤ Nat.log 2 T
    · exact hs' (mem_filter.mpr ⟨ht',u,hu,p,hp,hc,hd⟩)
    · exact hl' u hu ⟨p,hp,by omega,hd⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R4_H2_R1_H2_R2_H1_R1
