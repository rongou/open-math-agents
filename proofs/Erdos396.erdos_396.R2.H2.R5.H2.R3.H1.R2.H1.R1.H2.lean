import OMAReductions.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1

/-! Since `p` is a prime above `M`, `M` is a unit mod `p`, so all `t` with `p ∣ M t + b` share one residue
mod `p`. Then `t ↦ t / p` is injective on them and lands in `range (T / p + 1)`. -/

open Finset
open scoped Classical

namespace OMA.ProverW31

theorem rescount : ∀ M b p T : ℕ, b < M → 0 < M → M < p → p.Prime →
    ((range T).filter (fun t => p ∣ M * t + b)).card ≤ T / p + 1 := by
  intro M b p T hbM hM hMp hp
  haveI := Fact.mk hp
  have hp0 : 0 < p := hp.pos
  have hMne : (M : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd hM hd
    omega
  have key : ∀ t1 t2 : ℕ, p ∣ M * t1 + b → p ∣ M * t2 + b → t1 % p = t2 % p := by
    intro t1 t2 h1 h2
    have e1 : ((M * t1 + b : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
    have e2 : ((M * t2 + b : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    push_cast at e1 e2
    have e3 : (M : ZMod p) * ((t1 : ZMod p) - t2) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.mp e3 with h | h
    · exact absurd h hMne
    · rw [← ZMod.natCast_eq_natCast_iff']
      exact sub_eq_zero.mp h
  calc ((range T).filter (fun t => p ∣ M * t + b)).card ≤ (range (T / p + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun t => t / p)
        · intro t ht
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
          rw [Finset.mem_coe, Finset.mem_range]
          have : t / p ≤ T / p := Nat.div_le_div_right ht.1.le
          show t / p < T / p + 1
          omega
        · intro t1 ht1 t2 ht2 heq
          rw [Finset.mem_coe, Finset.mem_filter] at ht1 ht2
          have hmod := key t1 t2 ht1.2 ht2.2
          have heq' : t1 / p = t2 / p := heq
          rw [← Nat.div_add_mod t1 p, ← Nat.div_add_mod t2 p, heq', hmod]
    _ = T / p + 1 := Finset.card_range _

end OMA.ProverW31

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R5_H2_R3_H1_R2_H1_R1.H2 := OMA.ProverW31.rescount
