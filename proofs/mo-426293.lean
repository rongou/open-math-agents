-- Upstream: statements/mo-426293.lean (declaration OMA.S_mo_426293.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_426293
import Mathlib

open OMA.S_mo_426293

theorem OMA.solution : type_of% @OMA.S_mo_426293.main := by
  refine ⟨fun {F V} _ _ _ _ _ H g => ?_, fun {Hh} _ c₀ n => ?_, ?_⟩
  · have JI : ∀ v, H.J (H.I v) = -H.K v := by intro v; rw [← H.JK_eq_I, H.J_sq]
    have KJ : ∀ v, H.K (H.J v) = -H.I v := by intro v; rw [← H.KI_eq_J, H.K_sq]
    have IK : ∀ v, H.I (H.K v) = -H.J v := by intro v; rw [← H.IJ_eq_K, H.I_sq]
    have Ineg : ∀ u, H.I (-u) = -H.I u := by intro u; rw [← neg_one_smul F u, H.I_smul, neg_one_smul]
    have Jneg : ∀ u, H.J (-u) = -H.J u := by intro u; rw [← neg_one_smul F u, H.J_smul, neg_one_smul]
    have Kneg : ∀ u, H.K (-u) = -H.K u := by intro u; rw [← neg_one_smul F u, H.K_smul, neg_one_smul]
    have gneg : ∀ u v, g.eval (-u) v = -g.eval u v := by
      intro u v; rw [← neg_one_smul F u, g.smul_left]; ring
    have gnegr : ∀ u v, g.eval u (-v) = -g.eval u v := by
      intro u v; rw [g.symm, gneg, g.symm]
    have g00 : g.eval 0 0 = 0 := by
      have := g.smul_left 0 0 0
      rwa [zero_smul, zero_mul] at this
    have g0 : ∀ v, 0 ≤ g.eval v v := by
      intro v
      by_cases h : v = 0
      · rw [h, g00]
      · exact (g.pos_def v h).le
    have Qs : ∀ u v, quatAvg H g u v = quatAvg H g v u := by
      intro u v; simp only [quatAvg]
      rw [g.symm u v, g.symm (H.I u), g.symm (H.J u), g.symm (H.K u)]
    have Qpos : ∀ v, v ≠ 0 → 0 < quatAvg H g v v := by
      intro v hv; simp only [quatAvg]
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (g.pos_def v hv) (g0 _)) (g0 _)) (g0 _)
    have QI : ∀ u v, quatAvg H g (H.I u) (H.I v) = quatAvg H g u v := by
      intro u v; simp only [quatAvg, H.I_sq, JI, H.KI_eq_J, gneg, gnegr]; ring
    have QJ : ∀ u v, quatAvg H g (H.J u) (H.J v) = quatAvg H g u v := by
      intro u v; simp only [quatAvg, H.IJ_eq_K, H.J_sq, KJ, gneg, gnegr]; ring
    have QK : ∀ u v, quatAvg H g (H.K u) (H.K v) = quatAvg H g u v := by
      intro u v; simp only [quatAvg, IK, H.JK_eq_I, H.K_sq, gneg, gnegr]; ring
    have Qneg : ∀ u v, quatAvg H g (-u) v = -quatAvg H g u v := by
      intro u v; simp only [quatAvg, Ineg, Jneg, Kneg, gneg]; ring
    have Qnegr : ∀ u v, quatAvg H g u (-v) = -quatAvg H g u v := by
      intro u v; rw [Qs, Qneg, Qs]
    refine ⟨Qs, Qpos, fun u v => ⟨QI u v, QJ u v, QK u v⟩, fun u v => ⟨?_, ?_, ?_⟩,
      fun u v => ⟨?_, ?_, ?_, ?_⟩, fun u hu => ?_⟩
    · simp only [omegaI]; rw [← QI (H.I u) v, H.I_sq, Qneg, Qs u]
    · simp only [omegaJ]; rw [← QJ (H.J u) v, H.J_sq, Qneg, Qs u]
    · simp only [omegaK]; rw [← QK (H.K u) v, H.K_sq, Qneg, Qs u]
    · simp only [omegaJ, omegaK, JI, Qneg]
    · simp only [omegaJ, omegaK, H.KI_eq_J]
    · simp only [omegaJ, omegaK]; rw [← QI (H.J u) (H.I v), H.IJ_eq_K, H.I_sq, Qnegr]
    · simp only [omegaJ, omegaK]; rw [← QI (H.K u) (H.I v), IK, H.I_sq, Qneg, Qnegr, neg_neg]
    · simp only [omegaJ]
      apply Qpos
      intro h
      apply hu
      have J0 : H.J 0 = 0 := by
        have := H.J_smul 0 0
        rwa [zero_smul, zero_smul] at this
      have := H.J_sq u
      rw [h, J0] at this
      exact neg_eq_zero.mp this.symm
  · have h2 : ∀ c : Hh, (twistorCanonicalClass c n).2 = -(2 * (n : ℤ)) - 2 := by
      intro c
      simp [twistorCanonicalClass, detDeg, dualBundle, twistorNormal, twistorPullback]
      ring
    refine ⟨h2 c₀, fun h => ?_, ?_⟩
    · have := congrArg Prod.snd h
      rw [h2, Prod.snd_zero] at this
      omega
    · ext
      · simp [twistorCanonicalClass, twistorPullback]
      · rw [h2]; simp [twistorPullback]
  · refine ⟨⟨{ I := fun v => (-v.2.1, v.1, -v.2.2.2, v.2.2.1),
                J := fun v => (-v.2.2.1, v.2.2.2, v.1, -v.2.1),
                K := fun v => (-v.2.2.2, -v.2.2.1, v.2.1, v.1),
                I_add := ?_, J_add := ?_, K_add := ?_, I_smul := ?_, J_smul := ?_, K_smul := ?_,
                I_sq := ?_, J_sq := ?_, K_sq := ?_, IJ_eq_K := ?_, JK_eq_I := ?_, KI_eq_J := ?_ },
              { eval := fun u v => u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2,
                symm := ?_, add_left := ?_, smul_left := ?_, pos_def := ?_ }⟩⟩
    all_goals try (intros; ext <;> (try simp) <;> ring)
    · intro u v; ring
    · intro u₁ u₂ v; simp; ring
    · intro a u v; simp; ring
    · rintro ⟨a, b, c, d⟩ hv
      by_contra hc
      apply hv
      have ha : a * a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      have hb : b * b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      have hc' : c * c = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      have hd : d * d = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b, mul_self_nonneg c, mul_self_nonneg d]
      simp only [mul_self_eq_zero] at ha hb hc' hd
      simp [ha, hb, hc', hd]
