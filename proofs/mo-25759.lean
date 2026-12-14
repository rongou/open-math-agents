import OMAStatements.S_mo_25759

open OMA.S_mo_25759

namespace OMA.P_mo_25759

lemma logi_inj {a b : ℝ} (h : 1 / (1 + Real.exp a) = 1 / (1 + Real.exp b)) : a = b := by
  have ha : (0 : ℝ) < 1 + Real.exp a := by positivity
  have hb : (0 : ℝ) < 1 + Real.exp b := by positivity
  rw [one_div, one_div, inv_inj] at h
  exact Real.exp_injective (by linarith)

end OMA.P_mo_25759

theorem OMA.solution : type_of% @OMA.S_mo_25759.main := by
  intro V G x y
  constructor
  · rintro ⟨p⟩ s t hst
    induction p with
    | nil => simp
    | cons hadj p ih =>
      have := OMA.P_mo_25759.logi_inj (hst hadj)
      linarith
  · intro h
    classical
    by_contra hn
    have key := h (fun z => if G.Reachable x z then 1 else 0) (fun _ => 0) (by
      intro u v huv
      by_cases hu : G.Reachable x u
      · have hv : G.Reachable x v := hu.trans huv.reachable
        simp [hu, hv]
      · have hv : ¬ G.Reachable x v := fun hv => hu (hv.trans huv.symm.reachable)
        simp [hu, hv])
    simp [hn] at key
