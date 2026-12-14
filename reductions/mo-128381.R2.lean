import OMAStatements.S_mo_128381
import Mathlib

namespace OMA.R_mo_128381_R2

open OMA.S_mo_128381 Set Classical

noncomputable section

def H1 : Prop :=
  ∀ (ι : Type) [Fintype ι] [Nonempty ι] (X : ι → ℚ × ℚ),
    (∀ i, X i ∈ Icc (0:ℚ × ℚ) (1,1)) →
    ∃ G : SimpleGraph ι, G.IsTree ∧ (∑ i, ∑ j, if G.Adj i j then d ((X i).1,(X i).2) ((X j).1,(X j).2) else 0) / 2 ≤ 3

def H2 : Prop := f S = 3

theorem main : H1 → H2 → type_of% @OMA.S_mo_128381.main := by
  classical
  intro grid corners
  constructor
  · refine ⟨S,?_,corners.symm⟩
    intro p hp
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [Set.mem_Icc,Prod.le_def]
  rintro _ ⟨P,hP,rfl⟩
  cases isEmpty_or_nonempty P with
  | inl he =>
    have empty : {w : ℝ | ∃ G : SimpleGraph P, G.IsTree ∧ w = len P G} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro w ⟨G,tree,_⟩
      exact he.false tree.connected.nonempty.some
    simp [f,empty]
  | inr ne =>
    let clip (x : ℝ) : ℝ := max 0 (min 1 x)
    let energy (G : SimpleGraph P) (X : P → ℝ × ℝ) : ℝ := (∑ i, ∑ j, if G.Adj i j then d (X i) (X j) else 0) / 2
    let crop (X : P → ℝ × ℝ) (i : P) := (clip (X i).1,clip (X i).2)
    let ok (X : P → ℝ × ℝ) := ∃ G : SimpleGraph P, G.IsTree ∧ energy G (crop X) ≤ 3
    have closed : IsClosed {X | ok X} := by
      have eq : {X | ok X} = ⋃ G : {g : SimpleGraph P // g.IsTree},
          {X | energy G.val (crop X) ≤ 3} := by
        ext X
        simp [ok]
      rw [eq]
      apply isClosed_iUnion_of_finite
      intro G
      apply isClosed_le _ continuous_const
      unfold energy
      apply Continuous.div_const
      apply continuous_finsetSum
      intro i _
      apply continuous_finsetSum
      intro j _
      split
      · unfold crop clip d
        fun_prop
      · exact continuous_const
    let embed : (P → ℚ × ℚ) → P → ℝ × ℝ := fun X i => ((X i).1,(X i).2)
    have dense : DenseRange embed :=
      DenseRange.piMap (fun _ => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).prodMap Rat.denseRange_cast)
    have every := isClosed_property dense closed (fun Y => by
      let Q (i : P) := (max 0 (min 1 (Y i).1),max 0 (min 1 (Y i).2))
      have inside (i : P) : Q i ∈ Icc (0:ℚ × ℚ) (1,1) := by simp [Q,Set.mem_Icc,Prod.le_def]
      obtain ⟨G,hG,b⟩ := grid P Q inside
      refine ⟨G,hG,?_⟩
      simpa [energy,Q,crop,embed,clip] using b)
    obtain ⟨G,hG,b⟩ := every (fun x => x.val)
    have hc (i : P) : crop (fun x : P => x.val) i = i.val := by
      obtain ⟨lo,hi⟩ := hP i i.property
      simp [crop,clip,min_eq_right hi.1,min_eq_right hi.2,max_eq_right lo.1,max_eq_right lo.2]
    change energy G _ ≤ 3 at b
    simp_rw [show crop (fun x : P => x.val) = (fun x => x.val) from funext hc] at b
    change sInf {w : ℝ | ∃ T : SimpleGraph P, T.IsTree ∧ w = len P T} ≤ 3
    apply le_trans (csInf_le (s := {w : ℝ | ∃ T : SimpleGraph P, T.IsTree ∧ w = len P T}) (a := len P G) ?_ ⟨G,hG,rfl⟩) b
    refine ⟨0,?_⟩
    rintro _ ⟨g,_,rfl⟩
    unfold len d
    positivity

end
end OMA.R_mo_128381_R2
