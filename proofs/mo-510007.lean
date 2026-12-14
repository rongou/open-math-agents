import OMAStatements.S_mo_510007
import Mathlib

namespace OMA.W2690e

open OMA.S_mo_510007

noncomputable def sg (n : ℕ) (x : NonzeroVec n) : Fin n → Bool := fun i => decide (0 < x.1 i)

theorem sg_cont (n : ℕ) : Continuous (sg n) := by
  apply continuous_pi
  intro i
  rw [continuous_discrete_rng]
  have hc : Continuous fun z : NonzeroVec n => z.1 i := (continuous_apply i).comp continuous_subtype_val
  intro b
  cases b
  · have : (fun z : NonzeroVec n => sg n z i) ⁻¹' {false} = {z | z.1 i < 0} := by
      ext z
      simp only [sg, Set.mem_preimage, Set.mem_singleton_iff, decide_eq_false_iff_not, not_lt,
        Set.mem_ofPred_eq]
      exact ⟨fun h => lt_of_le_of_ne h (z.2 i), fun h => h.le⟩
    rw [this]
    exact isOpen_lt hc continuous_const
  · have : (fun z : NonzeroVec n => sg n z i) ⁻¹' {true} = {z | 0 < z.1 i} := by
      ext z
      simp [sg]
    rw [this]
    exact isOpen_lt continuous_const hc

theorem fiber_img (n : ℕ) (x : NonzeroVec n) :
    Subtype.val '' {z : NonzeroVec n | sg n z = sg n x} =
      Set.pi Set.univ (fun i => if 0 < x.1 i then Set.Ioi (0 : ℝ) else Set.Iio 0) := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩ i _
    have hzi := congrFun hz i
    have hne := z.2 i
    have hxne := x.2 i
    simp only [sg] at hzi
    dsimp only
    split_ifs with h
    · simp only [h, decide_true, decide_eq_true_eq] at hzi
      exact hzi
    · simp only [h, decide_false, decide_eq_false_iff_not, not_lt] at hzi
      exact lt_of_le_of_ne hzi hne
  · intro hw
    have hw' : ∀ i, w i ≠ 0 := by
      intro i
      have := hw i (Set.mem_univ i)
      dsimp only at this
      split_ifs at this
      · exact ne_of_gt this
      · exact ne_of_lt this
    refine ⟨⟨w, hw'⟩, ?_, rfl⟩
    funext i
    have := hw i (Set.mem_univ i)
    simp only [sg]
    dsimp only at this
    split_ifs at this with h
    · simp only [h, decide_true, decide_eq_true_eq]
      exact this
    · simp only [h, decide_false, decide_eq_false_iff_not, not_lt]
      exact this.le

theorem fiber_conn (n : ℕ) (x : NonzeroVec n) :
    IsPreconnected {z : NonzeroVec n | sg n z = sg n x} := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.mp ?_
  rw [fiber_img]
  apply Convex.isPreconnected
  apply convex_pi
  intro i _
  split_ifs
  · exact convex_Ioi 0
  · exact convex_Iio 0

theorem lift_bij (n : ℕ) : Function.Bijective (sg_cont n).connectedComponentsLift := by
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    simp only [Continuous.connectedComponentsLift_apply_coe] at hab
    rw [ConnectedComponents.coe_eq_coe']
    exact (fiber_conn n y).subset_connectedComponent (show sg n y = sg n y from rfl) hab
  · intro b
    refine ⟨ConnectedComponents.mk ⟨fun i => if b i then 1 else -1, fun i => by
      dsimp only
      split_ifs <;> norm_num⟩, ?_⟩
    change sg n _ = b
    funext i
    simp only [sg]
    rcases Bool.eq_false_or_eq_true (b i) with h | h <;> simp [h]

end OMA.W2690e

open OMA.S_mo_510007 OMA.W2690e in
theorem OMA.solution : type_of% @OMA.S_mo_510007.main := by
  intro n
  let e := Equiv.ofBijective _ (lift_bij n)
  have he : ∀ x : NonzeroVec n, e (ConnectedComponents.mk x) = fun i => decide (0 < x.1 i) :=
    fun x => rfl
  refine ⟨⟨e, he⟩, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
