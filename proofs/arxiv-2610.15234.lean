import OMAStatements.S_arxiv_2610_15234

namespace OMA.Q261015234

lemma den_of_norm (p : ℕ) [Fact p.Prime] (b : ℚ) (h : ‖(b : ℚ_[p])‖ ≤ 1) : ¬ p ∣ b.den := by
  intro hd
  have hnum : ¬ (p : ℤ) ∣ b.num := by
    intro hn
    have h1 : p ∣ b.num.natAbs := Int.natCast_dvd.mp hn
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 b.reduced) hd
    exact (Fact.out : p.Prime).one_lt.ne' this
  have hden_lt : ‖((b.den : ℤ) : ℚ_[p])‖ < 1 :=
    Padic.norm_intCast_lt_one_iff.2 (by exact_mod_cast hd)
  have hnum_eq : ‖((b.num : ℤ) : ℚ_[p])‖ = 1 :=
    le_antisymm (Padic.norm_int_le_one _)
      (not_lt.1 (fun hl => hnum (Padic.norm_intCast_lt_one_iff.1 hl)))
  have hb : (b : ℚ_[p]) = ((b.num : ℤ) : ℚ_[p]) / ((b.den : ℤ) : ℚ_[p]) := by
    rw [Int.cast_natCast]
    exact_mod_cast (Rat.num_div_den b).symm
  have hden_pos : 0 < ‖((b.den : ℤ) : ℚ_[p])‖ := by
    rw [norm_pos_iff, Int.cast_natCast]
    exact_mod_cast b.den_nz
  rw [hb, norm_div, hnum_eq, div_le_one hden_pos] at h
  linarith

end OMA.Q261015234

open OMA.Q261015234 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_15234.main := by
  intro p _ a n ha
  apply den_of_norm p
  let a' : ℤ_[p] := ⟨(a : ℚ_[p]), Padic.norm_rat_le_one ha⟩
  have h1 : ((Ring.choose a' n : ℤ_[p]) : ℚ_[p]) = Ring.choose (a : ℚ_[p]) n :=
    Ring.map_choose PadicInt.Coe.ringHom a' n
  have h2 : ((Ring.choose a n : ℚ) : ℚ_[p]) = Ring.choose (a : ℚ_[p]) n :=
    Ring.map_choose (Rat.castHom ℚ_[p]) a n
  rw [h2, ← h1]
  exact PadicInt.norm_le_one _
