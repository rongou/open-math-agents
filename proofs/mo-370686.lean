import OMAStatements.S_mo_370686

open OMA.S_mo_370686

namespace OMA.P_mo_370686

noncomputable def Kd : Bool → Bool → ℝ := fun x y => if x = y then 1 else 0

noncomputable def p0 : Bool → ℝ := fun x => if x then 0 else 1

lemma lawp : IsLaw p0 := by
  refine ⟨fun a => ?_, ?_⟩
  · cases a <;> simp [p0]
  · rw [tsum_fintype]; simp [p0]

lemma lawhalf (x : Bool) : IsLaw (fun _ : Bool => (1/2 : ℝ)) := by
  refine ⟨fun a => by norm_num, ?_⟩
  rw [tsum_fintype]; norm_num

lemma lawK (x : Bool) : IsLaw (Kd x) := by
  refine ⟨fun a => ?_, ?_⟩
  · unfold Kd; split_ifs <;> norm_num
  · rw [tsum_fintype]; cases x <;> simp [Kd]

lemma h1 (z : Bool) : push p0 (fun _ _ => (1/2 : ℝ)) z = 1/2 := by
  simp [push, tsum_fintype, p0]

lemma hR : divergence (Kd false) (push p0 Kd) = 0 := by
  have hpK : ∀ b, push p0 Kd b = Kd false b := by
    intro b; cases b <;> simp [push, tsum_fintype, p0, Kd]
  unfold divergence
  refine ENNReal.tsum_eq_zero.2 (fun b => ?_)
  cases b <;> simp [hpK, Kd]

lemma hL (r : Bool → ℝ) (hr : ∀ z, r z = 1/2) : 0 < divergence (Kd false) (push r Kd) := by
  have hp : ∀ b, push r Kd b = 1/2 := by
    intro b; cases b <;> simp [push, tsum_fintype, hr, Kd]
  unfold divergence
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum true)
  simp [hp, Kd]

end OMA.P_mo_370686

open OMA.P_mo_370686 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_370686.main) := by
  intro h
  obtain ⟨mix, _, hq⟩ := h Bool Bool p0 (fun _ _ => 1/2) (fun _ _ => 1/2) Kd lawp lawhalf
    lawhalf lawK
  dsimp only at hq
  have key := hq false false (by simp [p0]) (by simp only [h1]; linarith)
  have := (hL _ (fun z => by simp only [h1]; ring)).trans_le (key.trans_eq hR)
  exact lt_irrefl _ this
