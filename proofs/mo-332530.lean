import OMAStatements.S_mo_332530

namespace OMA_mo_332530_Proof

private lemma neg_one_ne_one_of_prime_odd (p : Nat) (hp : Nat.Prime p) (hodd : p % 2 = 1) :
    (-1 : ZMod p) ≠ (1 : ZMod p) := by
  intro h
  have h2zero : ((2 : Nat) : ZMod p) = 0 := by
    have hadd : (1 : ZMod p) + (-1 : ZMod p) = 0 := add_neg_cancel (1 : ZMod p)
    rw [h] at hadd
    simpa [Nat.cast_ofNat, one_add_one_eq_two] using hadd
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hge : 2 ≤ p := hp.two_le
  omega

private lemma two_mul_half_succ (p : Nat) (hodd : p % 2 = 1) :
    (2 : ZMod p) * (((p + 1) / 2 : Nat) : ZMod p) = 1 := by
  have hnat : 2 * ((p + 1) / 2) = p + 1 := by omega
  have hcast : ((2 * ((p + 1) / 2) : Nat) : ZMod p) = ((p + 1 : Nat) : ZMod p) := by
    rw [hnat]
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add] at hcast
  exact hcast

private lemma zmod2_unit_eq_one (u : ZMod 2) (hu : ∃ v : ZMod 2, u * v = 1) : u = 1 := by
  revert u hu
  decide

end OMA_mo_332530_Proof

open OMA_mo_332530_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_332530.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) 𝔽_pˣ has a nontrivial element iff p is an odd prime
    intro p hp
    constructor
    · rintro ⟨u, ⟨v, huv⟩, hne⟩
      have hp2 : p ≠ 2 := by
        intro h2
        subst h2
        exact hne (zmod2_unit_eq_one u ⟨v, huv⟩)
      have hnotdvd : ¬ (2 ∣ p) := by
        intro hd
        rcases hp.eq_one_or_self_of_dvd 2 hd with h1 | h2
        · omega
        · exact hp2 h2.symm
      omega
    · intro hodd
      refine ⟨(-1 : ZMod p), ⟨(-1 : ZMod p), by simp⟩, neg_one_ne_one_of_prime_odd p hp hodd⟩
  · -- (1b) Every unit in 𝔽_2ˣ equals 1
    exact zmod2_unit_eq_one
  · -- (2)-(4) Inertia action on E[p] with unramified quotient Ẽ[p] and Weil pairing determinant
    intro p hp I ρ χ act detM π hunram hdet
    have hker : ∀ σ : I, ∀ x : ZMod p, act (ρ σ) (x, 0) = (χ σ * x, 0) := by
      intro σ x
      have hc : (ρ σ).2.2.1 = 0 := by
        have h := hunram σ (1, 0)
        simpa [act, π] using h
      have hd : (ρ σ).2.2.2 = 1 := by
        have h := hunram σ (0, 1)
        simpa [act, π] using h
      have ha : (ρ σ).1 = χ σ := by
        have h := hdet σ
        simpa [detM, hc, hd] using h
      simp [act, ha, hc]
    refine ⟨hker, ?_⟩
    intro hodd hsurj
    have hneg : ∃ σ : I, χ σ = (-1 : ZMod p) := hsurj (-1 : ZMod p) ⟨(-1 : ZMod p), by simp⟩
    have haug : ∀ w : ZMod p × ZMod p,
        π w = 0 ↔
          ∃ σ : I, ∃ v : ZMod p × ZMod p,
            ((act (ρ σ) v).1 - v.1, (act (ρ σ) v).2 - v.2) = w := by
      intro w
      constructor
      · intro hw
        rcases hneg with ⟨σ, hχ⟩
        let k : ZMod p := (((p + 1) / 2 : Nat) : ZMod p)
        refine ⟨σ, (-(k * w.1), 0), ?_⟩
        have hact := hker σ (-(k * w.1))
        rw [hact, hχ]
        apply Prod.ext
        · change (-1 : ZMod p) * -(k * w.1) - -(k * w.1) = w.1
          have h1 : (-1 : ZMod p) * -(k * w.1) - -(k * w.1) = ((2 : ZMod p) * k) * w.1 := by
            rw [neg_mul_neg, one_mul, sub_neg_eq_add, ← two_mul, mul_assoc]
          rw [h1, two_mul_half_succ p hodd, one_mul]
        · change (0 : ZMod p) - 0 = w.2
          rw [sub_zero]
          exact hw.symm
      · rintro ⟨σ, v, h⟩
        have h2 : (act (ρ σ) v).2 - v.2 = w.2 := congrArg Prod.snd h
        have hu : (act (ρ σ) v).2 = v.2 := hunram σ v
        rw [hu, sub_self] at h2
        exact h2.symm
    refine ⟨?_, haug, ?_⟩
    · -- (3a) Nontrivial inertia action on ker(π)
      rcases hneg with ⟨σ, hχ⟩
      refine ⟨σ, (1, 0), rfl, ?_⟩
      intro heq
      have h1 := hker σ 1
      rw [hχ, mul_one] at h1
      rw [h1] at heq
      exact neg_one_ne_one_of_prime_odd p hp hodd (congrArg Prod.fst heq)
    · -- (4) Universal property of the maximal unramified quotient π : E[p] → Ẽ[p]
      intro W addW zeroW hzero hcancel f hf
      constructor
      · intro hinv
        have hfker : ∀ x : ZMod p, f (x, 0) = zeroW := by
          intro x
          rcases (haug (x, 0)).mp rfl with ⟨σ, v, hv⟩
          have hv1 : (act (ρ σ) v).1 = v.1 + x := by
            have h1 : (act (ρ σ) v).1 - v.1 = x := congrArg Prod.fst hv
            calc (act (ρ σ) v).1 = ((act (ρ σ) v).1 - v.1) + v.1 := (sub_add_cancel _ _).symm
              _ = x + v.1 := by rw [h1]
              _ = v.1 + x := add_comm _ _
          have hv2 : (act (ρ σ) v).2 = v.2 + 0 := by
            rw [add_zero]
            exact hunram σ v
          have hpair : act (ρ σ) v = (v.1 + x, v.2 + 0) := Prod.ext hv1 hv2
          have hfv := hinv σ v
          rw [hpair, hf v (x, 0)] at hfv
          exact hcancel (f v) (f (x, 0)) hfv
        refine ⟨fun y => f (0, y), ?_, ?_, ?_⟩
        · intro y₁ y₂
          have h := hf (0, y₁) (0, y₂)
          simpa using h
        · intro v
          have hv : v = (v.1 + 0, 0 + v.2) := by
            apply Prod.ext <;> simp
          conv_lhs => rw [hv]
          rw [hf (v.1, 0) (0, v.2), hfker v.1, hzero]
        · intro g' hg' y
          have h := hg' (0, y)
          exact h.symm
      · rintro ⟨g, _, hfac, _⟩ σ v
        rw [hfac (act (ρ σ) v), hunram σ v, ← hfac v]
  · -- (5a) At p = 2, inertia is forced to act trivially on ker(π)
    intro I ρ χ act detM π hunram hdet hunit σ x
    have hc : (ρ σ).2.2.1 = 0 := by
      have h := hunram σ (1, 0)
      simpa [act, π] using h
    have hd : (ρ σ).2.2.2 = 1 := by
      have h := hunram σ (0, 1)
      simpa [act, π] using h
    have ha : (ρ σ).1 = χ σ := by
      have h := hdet σ
      simpa [detM, hc, hd] using h
    have hχ1 : χ σ = 1 := zmod2_unit_eq_one (χ σ) (hunit σ)
    simp [act, ha, hc, hχ1]
  · -- (5b) At p = 2, split unramified E[2] shows Ẽ[2] is strictly smaller than (E[2])_{I_2}
    refine ⟨Unit, fun _ => (1, 0, 0, 1), fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro _ v; simp
    · intro _; simp
    · intro u hu
      exact ⟨(), (zmod2_unit_eq_one u hu).symm⟩
    · intro _ v; simp
    · rintro ⟨g, hg⟩
      have h0 := hg (0, 0)
      have h1 := hg (1, 0)
      have h01 : ((0 : ZMod 2), (0 : ZMod 2)) = (1, 0) := h0.trans h1.symm
      have hf : (0 : ZMod 2) = 1 := congrArg Prod.fst h01
      exact absurd hf (by decide)
