import OMAStatements.S_arxiv_2609_31330
import Mathlib
open OMA.S_arxiv_2609_31330 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31330.main := by
  intro p hp hp3 a ha
  have hpa : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  set u : (ZMod p)ˣ := Units.mk0 _ hpa with hu
  have hp2 := hp.out.two_le
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
  have hcube : (∃ b : ZMod p, b ^ 3 = a) ↔
      u ∈ (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range := by
    constructor
    · rintro ⟨b, hb⟩
      have hb0 : b ≠ 0 := by rintro rfl; apply hpa; rw [← hb]; ring
      exact ⟨Units.mk0 b hb0, by ext; simp [hu, hb]⟩
    · rintro ⟨c, hc⟩
      refine ⟨(c : ZMod p), ?_⟩
      have := congrArg Units.val hc
      simpa [hu] using this
  rw [hcube]
  unfold cubicSymbol
  split_ifs with h1
  · set d := (p - 1) / 3 with hd
    have hp1 : p - 1 = 3 * d := by omega
    have hle : (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range ≤ (powMonoidHom d).ker := by
      rintro _ ⟨c, rfl⟩
      rw [MonoidHom.mem_ker, powMonoidHom_apply, powMonoidHom_apply, ← pow_mul, ← hp1]
      exact ZMod.units_pow_card_sub_one_eq_one p c
    have hcr := IsCyclic.card_powMonoidHom_range (G := (ZMod p)ˣ) 3
    have hck := IsCyclic.card_powMonoidHom_ker (G := (ZMod p)ˣ) d
    rw [hcard] at hcr hck
    have g1 : (p - 1).gcd 3 = 3 := Nat.gcd_eq_right ⟨d, hp1⟩
    have g2 : (p - 1).gcd d = d := Nat.gcd_eq_right ⟨3, by rw [hp1]; ring⟩
    rw [g1] at hcr
    rw [g2] at hck
    have heq : (powMonoidHom 3 : (ZMod p)ˣ →* (ZMod p)ˣ).range = (powMonoidHom d).ker :=
      Subgroup.eq_of_le_of_card_ge hle (by rw [hcr, hck])
    rw [heq, MonoidHom.mem_ker, powMonoidHom_apply]
    constructor
    · intro h
      have := congrArg Units.val h
      simpa [hu] using this
    · intro h
      ext
      simpa [hu] using h
  · simp only [iff_true]
    have h3 : ¬ 3 ∣ p - 1 := by omega
    have hg : (p - 1).gcd 3 = 1 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3)
    have hcr := IsCyclic.card_powMonoidHom_range (G := (ZMod p)ˣ) 3
    rw [hcard, hg, Nat.div_one, ← hcard] at hcr
    rw [Subgroup.eq_top_of_card_eq _ hcr]
    trivial
