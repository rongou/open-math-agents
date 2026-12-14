import OMAStatements.S_mo_303923
import Mathlib

-- Problem: mo-303923
-- Upstream: https://mathoverflow.net/questions/303923
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_303923

open scoped Padic

private theorem unit_one_add_pow (p n : ℕ) [Fact p.Prime] (hn : n ≠ 0) :
    IsUnit (1 + (p : ℤ_[p]) ^ n) := by
  have hp : ¬ IsUnit (p : ℤ_[p]) := by
    rw [PadicInt.not_isUnit_iff, PadicInt.norm_def, PadicInt.coe_natCast]
    exact Padic.norm_p_lt_one
  apply IsLocalRing.isUnit_of_mem_nonunits_one_sub_self
  rw [show (1 : ℤ_[p]) - (1 + (p : ℤ_[p]) ^ n) = -((p : ℤ_[p]) ^ n) by ring]
  simpa [mem_nonunits_iff, isUnit_pow_iff hn] using hp

end OMA.Aux_mo_303923

open scoped Padic in
theorem OMA.solution : type_of% @OMA.S_mo_303923.main := by
  intro p _ R _ ι β N hβ hsep hp F G a hexpand
  constructor
  · intro hconstant
    obtain ⟨γ, hγ⟩ := hβ
    have hpRegular : IsLeftRegular (p : R) := hp
    have hcoeff : ∀ (u : ℤ_[p]ˣ) (i : ℕ), a u i = 0 := by
      intro u i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        apply hsep
        intro m
        let k := N + (m + 1)
        let x : R := γ * (p : R) ^ (m + 1)
        have hβx : β * x = (p : R) ^ k := by
          rw [show β * x = (β * γ) * (p : R) ^ (m + 1) by simp [x, mul_assoc],
            ← hγ, ← pow_add]
        have hxRegular : IsLeftRegular x :=
          IsLeftRegular.of_mul (a := β) (hβx ▸ hpRegular.pow k)
        have hxDvd : (p : R) ^ m ∣ x :=
          (pow_dvd_pow _ (Nat.le_succ m)).trans (dvd_mul_left _ _)
        obtain ⟨v, hv⟩ := OMA.Aux_mo_303923.unit_one_add_pow p k (by dsimp [k]; omega)
        have ht : ι (u * v : ℤ_[p]ˣ) = ι u * (1 + β * x) := by
          rw [Units.val_mul, map_mul, hv, map_add, map_one, map_pow, map_natCast, ← hβx]
        have heval : F R (RingHom.id R) (ι u * (1 + β * x)) =
            G R (RingHom.id R) (ι u * (1 + β * x)) := by
          rw [← ht]
          exact hconstant (u * v)
        obtain ⟨L, hL⟩ := hexpand R hsep (RingHom.id R) u x (k * i + m)
        have hsum : (p : R) ^ (k * i + m) ∣
            ∑ j ∈ Finset.range (i + 1 + L), a u j * x ^ j := by
          have h := hL (i + 1 + L) (by omega)
          simpa [heval] using h
        have hfactor : x ^ i * (p : R) ^ m ∣ (p : R) ^ (k * i + m) := by
          rw [pow_add, pow_mul, ← hβx, mul_pow]
          exact ⟨β ^ i, by ring⟩
        have hprefix : ∑ j ∈ Finset.range i, a u j * x ^ j = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [ih j (Finset.mem_range.mp hj), zero_mul]
        have htail : x ^ i * (p : R) ^ m ∣
            ∑ j ∈ Finset.range L, a u (i + 1 + j) * x ^ (i + 1 + j) := by
          apply Finset.dvd_sum
          intro j _
          obtain ⟨c, hc⟩ := hxDvd
          refine ⟨a u (i + 1 + j) * c * x ^ j, ?_⟩
          rw [pow_add, pow_succ, hc]
          ring
        have hterm := hfactor.trans hsum
        rw [Finset.sum_range_add, Finset.sum_range_succ, hprefix, zero_add] at hterm
        obtain ⟨b, hb⟩ := (dvd_add_left htail).mp hterm
        refine ⟨b, (hxRegular.pow i) ?_⟩
        calc
          x ^ i * a u i = a u i * x ^ i := mul_comm _ _
          _ = (x ^ i * (p : R) ^ m) * b := hb
          _ = x ^ i * ((p : R) ^ m * b) := mul_assoc _ _ _
    refine ⟨hcoeff, ?_⟩
    intro S _ hsepS φ t ht
    obtain ⟨u, x, rfl⟩ := ht
    apply sub_eq_zero.mp
    apply hsepS
    intro m
    obtain ⟨L, hL⟩ := hexpand S hsepS φ u x m
    simpa [hcoeff] using hL L le_rfl
  · rintro ⟨_, hcharts⟩ u
    exact hcharts R hsep (RingHom.id R) (ι u) ⟨u, 0, by simp⟩
