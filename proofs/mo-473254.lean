import OMAStatements.S_mo_473254
import Mathlib

noncomputable section
open OMA.S_mo_473254

private abbrev G := Subgroup.zpowers translation

private def seq (n : ℕ) : G := ⟨translation ^ (n : ℤ), ⟨n, rfl⟩⟩

private lemma seq_apply (n : ℕ) : (seq n).val.val UpperHalfPlane.I =
    (n : ℝ) +ᵥ UpperHalfPlane.I := by
  change ((translation ^ (n : ℤ) : Modular).val) UpperHalfPlane.I = _
  rw [Subgroup.coe_zpow]
  change ((MulAction.toPermHom _ _ ModularGroup.T) ^ (n : ℤ)) UpperHalfPlane.I = _
  rw [← map_zpow]
  simpa using UpperHalfPlane.modular_T_zpow_smul UpperHalfPlane.I (n : ℤ)

private lemma seq_injective : Function.Injective seq := by
  intro m n h
  have hh := congrArg (fun g : G => (g.val.val UpperHalfPlane.I).re) h
  exact_mod_cast (show (m : ℝ) = n by simpa [seq_apply] using hh)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473254.main) := by
  intro h
  have heq := (h G UpperHalfPlane.I).1
  have htop : cusp G = ⊤ := by ext g; simp [cusp, G]
  letI : Subsingleton (G ⧸ cusp G) := by rw [htop]; exact QuotientGroup.subsingleton_quotient_top
  letI : Finite (G ⧸ cusp G) := Finite.of_subsingleton
  have hq : Summable (qTerm G UpperHalfPlane.I (-1)) := summable_of_hasFiniteSupport
    (Set.toFinite _)
  have hqle : abscissa (qTerm G UpperHalfPlane.I) ≤ ((-1 : ℝ) : EReal) :=
    sInf_le ⟨-1, rfl, hq⟩
  have hple : (0 : EReal) ≤ abscissa (pTerm G UpperHalfPlane.I) := by
    apply le_sInf
    rintro x ⟨s, rfl, hs⟩
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra! hn
    have hseq := hs.comp_injective seq_injective
    have hc : Summable (fun _ : ℕ => (1 : ℝ)) :=
      hseq.of_nonneg_of_le (fun _ => zero_le_one) (fun n =>
        Real.one_le_exp (mul_nonneg (neg_nonneg.mpr hn.le) dist_nonneg))
    have hone : (1 : ℝ) = 0 := (summable_const_iff (1 : ℝ)).mp hc
    norm_num at hone
  have hbad : ((0 : ℝ) : EReal) ≤ ((-1 : ℝ) : EReal) := hple.trans (heq ▸ hqle)
  rw [EReal.coe_le_coe_iff] at hbad
  linarith

