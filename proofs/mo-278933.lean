import OMAStatements.S_mo_278933
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BellOrbit

open OMA.S_mo_278933

private lemma activeMass_nonneg (state : BellState) : 0 ≤ activeMass state :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

private def activeOverlap (target : BellState) (u v : ℂ) : ℂ :=
  star target.phiPlus * u + star target.psiPlus * v

private lemma activeOverlap_neg (target : BellState) (u v : ℂ) :
    activeOverlap target (-u) (-v) = -activeOverlap target u v := by
  unfold activeOverlap
  ring

private lemma active_can_align (initial target : BellState) :
    ∃ u v : ℂ, Complex.normSq u + Complex.normSq v = activeMass initial ∧
      Complex.normSq (activeOverlap target u v) = activeMass initial * activeMass target := by
  by_cases h : activeMass target = 0
  · have hsum : Complex.normSq target.phiPlus + Complex.normSq target.psiPlus = 0 := h
    have hphi : target.phiPlus = 0 := Complex.normSq_eq_zero.mp
      (by linarith [Complex.normSq_nonneg target.phiPlus, Complex.normSq_nonneg target.psiPlus])
    have hpsi : target.psiPlus = 0 := Complex.normSq_eq_zero.mp
      (by linarith [Complex.normSq_nonneg target.phiPlus, Complex.normSq_nonneg target.psiPlus])
    exact ⟨initial.phiPlus, initial.psiPlus, rfl, by simp [activeOverlap, hphi, hpsi, h]⟩
  · let scale := Real.sqrt (activeMass initial / activeMass target)
    have htarget : 0 ≤ activeMass target := activeMass_nonneg target
    have hscale : scale * scale = activeMass initial / activeMass target :=
      Real.mul_self_sqrt (div_nonneg (activeMass_nonneg initial) htarget)
    have hcancel : (activeMass initial / activeMass target) * activeMass target = activeMass initial :=
      div_mul_cancel₀ _ h
    refine ⟨(scale : ℂ) * target.phiPlus, (scale : ℂ) * target.psiPlus, ?_, ?_⟩
    · simp only [Complex.normSq_mul, Complex.normSq_ofReal, ← mul_add]
      rw [hscale]
      exact hcancel
    · have align (x : ℂ) :
          star x * ((scale : ℂ) * x) = (scale : ℂ) * (Complex.normSq x : ℂ) := by
        rw [mul_left_comm, mul_comm (star x), Complex.star_def, Complex.mul_conj]
      unfold activeOverlap
      rw [align, align, ← mul_add, ← Complex.ofReal_add, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_ofReal, hscale]
      change (activeMass initial / activeMass target) * (activeMass target * activeMass target) =
        activeMass initial * activeMass target
      rw [← mul_assoc, hcancel]

private def rotate (initial : BellState) (u v phase : ℂ) : BellState :=
  ⟨u, v, phase * initial.phiMinus, star phase * initial.psiMinus⟩

private lemma rotated_inOrbit (initial : BellState) (u v phase : ℂ)
    (hactive : Complex.normSq u + Complex.normSq v = activeMass initial)
    (hphase : Complex.normSq phase = 1) :
    inOrbit initial (rotate initial u v phase) :=
  ⟨hactive, phase, hphase, rfl, rfl⟩

private lemma fidelity_rotated (initial target : BellState) (u v phase : ℂ) :
    fidelity target (rotate initial u v phase) =
      Complex.normSq (activeOverlap target u v +
        phase * (star target.phiMinus * initial.phiMinus) +
        star phase * (star target.psiMinus * initial.psiMinus)) := by
  unfold fidelity rotate activeOverlap
  congr 1
  ring

private lemma four_fidelity_sum (x c d : ℂ) :
    Complex.normSq (x + c + d) + Complex.normSq (-x + c + d) +
      Complex.normSq (x + Complex.I * c + -Complex.I * d) +
      Complex.normSq (-x + Complex.I * c + -Complex.I * d) =
        4 * (Complex.normSq x + Complex.normSq c + Complex.normSq d) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  ring

private lemma leastMass_lower_bound (initial target : BellState) (ht : unitState target) :
    ∃ out, inOrbit initial out ∧ leastMass initial ≤ fidelity target out := by
  obtain ⟨u, v, hmass, hmul⟩ := active_can_align initial target
  have hnegmass : Complex.normSq (-u) + Complex.normSq (-v) = activeMass initial := by
    simpa only [Complex.normSq_neg] using hmass
  have hlowA : leastMass initial ≤ activeMass initial := min_le_left _ _
  have hlowP : leastMass initial ≤ Complex.normSq initial.phiMinus :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hlowM : leastMass initial ≤ Complex.normSq initial.psiMinus :=
    (min_le_right _ _).trans (min_le_right _ _)
  let x := activeOverlap target u v
  let c := star target.phiMinus * initial.phiMinus
  let d := star target.psiMinus * initial.psiMinus
  have hnormC : Complex.normSq c = Complex.normSq initial.phiMinus * Complex.normSq target.phiMinus := by
    simp [c, Complex.normSq_mul, Complex.star_def, mul_comm]
  have hnormD : Complex.normSq d = Complex.normSq initial.psiMinus * Complex.normSq target.psiMinus := by
    simp [d, Complex.normSq_mul, Complex.star_def, mul_comm]
  have hbound : leastMass initial ≤ Complex.normSq x + Complex.normSq c + Complex.normSq d := by
    change activeMass target + Complex.normSq target.phiMinus + Complex.normSq target.psiMinus = 1 at ht
    change Complex.normSq x = _ at hmul
    rw [hmul, hnormC, hnormD]
    calc
      leastMass initial = leastMass initial * 1 := by ring
      _ = leastMass initial * activeMass target +
        leastMass initial * Complex.normSq target.phiMinus +
        leastMass initial * Complex.normSq target.psiMinus := by rw [← ht]; ring
      _ ≤ _ := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right hlowA (activeMass_nonneg target))
          (mul_le_mul_of_nonneg_right hlowP (Complex.normSq_nonneg _)))
        (mul_le_mul_of_nonneg_right hlowM (Complex.normSq_nonneg _))
  by_contra! h
  have h1 := h _ (rotated_inOrbit initial u v 1 hmass Complex.normSq_one)
  have h2 := h _ (rotated_inOrbit initial (-u) (-v) 1 hnegmass Complex.normSq_one)
  have h3 := h _ (rotated_inOrbit initial u v Complex.I hmass Complex.normSq_I)
  have h4 := h _ (rotated_inOrbit initial (-u) (-v) Complex.I hnegmass Complex.normSq_I)
  rw [fidelity_rotated, one_mul, star_one, one_mul] at h1
  rw [fidelity_rotated, activeOverlap_neg, one_mul, star_one, one_mul] at h2
  rw [fidelity_rotated, Complex.star_def, Complex.conj_I] at h3
  rw [fidelity_rotated, activeOverlap_neg, Complex.star_def, Complex.conj_I] at h4
  change Complex.normSq (x + c + d) < _ at h1
  change Complex.normSq (-x + c + d) < _ at h2
  change Complex.normSq (x + Complex.I * c + -Complex.I * d) < _ at h3
  change Complex.normSq (-x + Complex.I * c + -Complex.I * d) < _ at h4
  linarith [four_fidelity_sum x c d]

private lemma leastMass_attained (initial : BellState) :
    ∃ target, unitState target ∧ ∀ out, inOrbit initial out → fidelity target out ≤ leastMass initial := by
  by_cases hA : activeMass initial ≤
      min (Complex.normSq initial.phiMinus) (Complex.normSq initial.psiMinus)
  · have hmin : leastMass initial = activeMass initial := min_eq_left hA
    let target : BellState := ⟨1, 0, 0, 0⟩
    refine ⟨target, by simp [target, unitState, activeMass], ?_⟩
    intro out h
    calc
      fidelity target out = Complex.normSq out.phiPlus := by simp [target, fidelity]
      _ ≤ activeMass out := le_add_of_nonneg_right (Complex.normSq_nonneg _)
      _ = leastMass initial := h.1.trans hmin.symm
  · have hmin : leastMass initial =
      min (Complex.normSq initial.phiMinus) (Complex.normSq initial.psiMinus) :=
      min_eq_right (le_of_not_ge hA)
    by_cases hP : Complex.normSq initial.phiMinus ≤ Complex.normSq initial.psiMinus
    · let target : BellState := ⟨0, 0, 1, 0⟩
      refine ⟨target, by simp [target, unitState, activeMass], ?_⟩
      intro out h
      obtain ⟨phase, hphase, hp, _⟩ := h.2
      simp [fidelity, target, hp, Complex.normSq_mul, hphase, hmin, min_eq_left hP]
    · let target : BellState := ⟨0, 0, 0, 1⟩
      refine ⟨target, by simp [target, unitState, activeMass], ?_⟩
      intro out h
      obtain ⟨phase, hphase, _, hm⟩ := h.2
      simp [fidelity, target, hm, Complex.normSq_mul, Complex.star_def, hphase,
        hmin, min_eq_right (le_of_not_ge hP)]

end BellOrbit

open BellOrbit in
theorem OMA.solution : type_of% @OMA.S_mo_278933.main := by
  intro initial _
  exact ⟨leastMass_lower_bound initial, leastMass_attained initial⟩
