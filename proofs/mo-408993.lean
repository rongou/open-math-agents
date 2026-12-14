import OMAStatements.S_mo_408993
import Mathlib
open OMA.S_mo_408993 Filter

lemma aux (T : ℕ) (hT : 0 < T) : (T+1)*(T+1) ≤ (latticeAtoms T).card := by
  have h : (Finset.Icc (T:ℤ) (2*T) ×ˢ Finset.Icc (0:ℤ) T) ⊆ latticeAtoms T := by
    intro z hz
    simp only [Finset.mem_product, Finset.mem_Icc] at hz
    obtain ⟨⟨a,b⟩,c,d⟩ := hz
    simp only [latticeAtoms, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have h1 : z.1^2 ≤ 4*(T:ℤ)^2 := by nlinarith
    have h2 : z.2^2 ≤ (T:ℤ)^2 := by nlinarith
    have h3 : (T:ℤ)^2 ≤ z.1^2 := by nlinarith
    have h4 : (0:ℤ) ≤ z.2^2 := sq_nonneg _
    have h5 : (1:ℤ) ≤ (T:ℤ) := by exact_mod_cast hT
    refine ⟨⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  have := Finset.card_le_card h
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at this
  have e1 : ((2*(T:ℤ)+1 - T).toNat) = T+1 := by omega
  have e2 : (((T:ℤ)+1 - 0).toNat) = T+1 := by omega
  rw [e1, e2] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_408993.main := by
  refine tendsto_atTop_mono (fun n : ℕ => ?_) tendsto_natCast_atTop_atTop
  have h := aux (n+1) (by omega)
  unfold totalMass
  rw [le_div_iff₀ (by positivity)]
  have : (((n+1+1)*(n+1+1) : ℕ) : ℝ) ≤ ((latticeAtoms (n+1)).card : ℝ) := by exact_mod_cast h
  push_cast at this ⊢
  nlinarith
