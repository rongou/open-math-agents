import OMAStatements.S_mo_374497
import Mathlib
open scoped Padic
open OMA.S_mo_374497
noncomputable section
abbrev F := PadicAlgCl 2
private def g (x : F) := 2*x^2+x^4
private def c (i : ℕ) : F := (if i = 2 then 2 else 0) + (if i = 4 then 1 else 0)
private lemma small : ‖(2:F)‖ < 1 := by
  have h := Padic.norm_p_lt_one (p := 2)
  change ‖algebraMap ℚ_[2] F 2‖ < 1
  simpa using h
private lemma fixed (x : preFixed 2 g 1) : x.val = 0 := by
  obtain ⟨hx, he⟩ := x.property
  change g x.val = x.val at he
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have hb : ‖g x.val‖ ≤ max (‖(2:F)‖*‖x.val‖^2) (‖x.val‖^4) := by
    rw [← norm_pow, ← norm_mul, ← norm_pow]
    exact IsUltrametricDist.norm_add_le_max _ _
  rw [he] at hb
  have h2 := mul_lt_mul_of_pos_right hx hp
  have h3 := mul_lt_mul_of_pos_right small (sq_pos_of_pos hp)
  have h4 := sq_lt_sq' (by nlinarith : -(‖x.val‖) < ‖x.val‖^2) (by nlinarith : ‖x.val‖^2 < ‖x.val‖)
  rcases le_max_iff.mp hb with h | h <;> nlinarith

set_option maxHeartbeats 2400000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_374497.main) := by
  intro H
  have hc : ∀ i, c i ∈ (⊥ : IntermediateField ℚ_[2] F) ∧ ‖c i‖ ≤ 1 := by
    intro i
    by_cases a : i = 2
    · subst i; simpa [c] using And.intro (show (2:F) ∈ (⊥ : IntermediateField ℚ_[2] F) from ofNat_mem _ 2) small.le
    · by_cases b : i = 4 <;> simp [c,a,b]
  obtain ⟨e⟩ := H 2 ⊥ c g 2 hc (by simp [c]) ⟨2, by norm_num [c], by simpa [c] using small, by intro j hj; simp [c, show j ≠ 2 by omega, show j ≠ 4 by omega]⟩ (by norm_num [c]) (by intro i hi; norm_num at hi; by_cases h : i = 2 <;> simp [c,h,show i ≠ 4 by omega,small]) (by
    intro x hx
    convert (hasSum_ite_eq 2 ((2:F)*x^2)).add (hasSum_ite_eq 4 (x^4)) using 1 <;> try rfl
    funext i
    by_cases a : i = 2 <;> by_cases b : i = 4 <;> simp_all [c]) 1 (by decide)
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq (-2:F) (show 0 < 2 by decide)
  have yn : y ≠ 0 := by intro h; subst y; norm_num at hy
  have ys : ‖y‖ < 1 := by
    have hh := congrArg norm hy
    rw [norm_pow, norm_neg] at hh
    nlinarith [small, sq_nonneg (‖y‖-1)]
  have mk (z : F) (hz : z^2 = -2) (hn : z ≠ 0) (hs : ‖z‖ < 1) : z ∈ torsion 2 g 1 := by
    refine ⟨hs, ?_, hn⟩
    change 2*z^2+z^4 = 0
    linear_combination z^2 * hz
  let a := (⟨y,mk y hy yn ys⟩ : torsion 2 g 1)
  let b := (⟨-y,mk (-y) (by simpa using hy) (neg_ne_zero.mpr yn) (by simpa using ys)⟩ : torsion 2 g 1)
  have eq := e.injective (show e a = e b from Subtype.ext ((fixed _).trans (fixed _).symm))
  have : y = -y := congrArg Subtype.val eq
  exact yn (by linear_combination this / 2)
