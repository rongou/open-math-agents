import OMAStatements.S_mo_32345

open OMA.S_mo_32345

namespace OMA.P_mo_32345

lemma sense_sub {V F : Type} {C : Finset (Finset V)} (p : Finset V → E F) (z w : E C) :
    sense p (z - w) = sense p z - sense p w := by
  unfold sense
  simp [sub_smul, Finset.sum_sub_distrib]

lemma sparse_sub {I : Type} [DecidableEq I] (k : ℕ) (z w : E I) (hz : Sparse k z) (hw : Sparse k w) :
    Sparse (2 * k) (z - w) := by
  obtain ⟨s, hs, hs0⟩ := hz
  obtain ⟨u, hu, hu0⟩ := hw
  refine ⟨s ∪ u, ?_, ?_⟩
  · calc (s ∪ u).card ≤ s.card + u.card := Finset.card_union_le _ _
      _ ≤ 2 * k := by omega
  · intro i hi
    simp only [Finset.mem_union, not_or] at hi
    simp [hs0 i hi.1, hu0 i hi.2]

lemma sense_single {V F : Type} {C : Finset (Finset V)} [DecidableEq C] (p : Finset V → E F) (c : C) :
    sense p (WithLp.toLp 2 (Pi.single c (1 : ℝ))) = p c.val := by
  unfold sense
  simp [Pi.single_apply, ite_smul]

lemma sparse_single {I : Type} [DecidableEq I] (c : I) :
    Sparse 1 (WithLp.toLp 2 (Pi.single c (1 : ℝ)) : E I) := by
  refine ⟨{c}, by simp, ?_⟩
  intro i hi
  simp only [Finset.mem_singleton] at hi
  simp [Pi.single_apply, hi]

end OMA.P_mo_32345

open OMA.P_mo_32345 in
theorem OMA.solution : type_of% @OMA.S_mo_32345.main := by
  intro V F T _ _ C profile
  classical
  refine ⟨?_, ?_⟩
  · intro k a ha hrip x est data ε hx hest hdata hopt t
    have h1 := hrip t (est t - x t) (sparse_sub k _ _ (hest t) (hx t))
    rw [sense_sub] at h1
    have h2 : ‖sense (profile t) (est t) - sense (profile t) (x t)‖ ≤ 2 * ε t := by
      rw [← dist_eq_norm]
      calc dist (sense (profile t) (est t)) (sense (profile t) (x t))
          ≤ dist (sense (profile t) (est t)) (data t) + dist (data t) (sense (profile t) (x t)) :=
            dist_triangle _ _ _
        _ ≤ dist (sense (profile t) (x t)) (data t) + dist (sense (profile t) (x t)) (data t) := by
            rw [dist_comm (data t)]
            linarith [hopt t (x t) (hx t)]
        _ ≤ 2 * ε t := by linarith [hdata t]
    rw [dist_eq_norm, le_div_iff₀ ha]
    linarith
  · intro t c d hcd hp ⟨decode, hdec⟩
    have hc := hdec _ (sparse_single c)
    have hd := hdec _ (sparse_single d)
    rw [sense_single, hp, ← sense_single (profile t) d, hd] at hc
    have := congrArg (fun v : E C => v.ofLp d) hc
    simp [Pi.single_apply, Ne.symm hcd] at this
