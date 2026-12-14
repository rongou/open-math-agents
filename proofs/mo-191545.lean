import OMAStatements.S_mo_191545
import Mathlib

-- Problem: mo-191545
-- Upstream: https://mathoverflow.net/questions/191545
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_191545

open Cardinal Function OMA.S_mo_191545

theorem adequateNonempty {S : Baire → Baire → Prop} {X : Set Baire}
    (h : IsAdequate S X) : X.Nonempty := by
  obtain ⟨y, hy, _⟩ := h (fun _ => 0)
  exact ⟨y, hy⟩

theorem charLower {S : Baire → Baire → Prop} {X : Set Baire}
    (h : IsAdequate S X) : charNum S ≤ #X := by
  apply csInf_le'
  exact ⟨X, h, rfl⟩

theorem charGreatest {S : Baire → Baire → Prop} (h : ∃ X, IsAdequate S X)
    {c : Cardinal} (hc : ∀ X : Set Baire, IsAdequate S X → c ≤ #X) :
    c ≤ charNum S := by
  obtain ⟨X, hX⟩ := h
  apply le_csInf (show {k : Cardinal | ∃ X : Set Baire, IsAdequate S X ∧ #X = k}.Nonempty from
    ⟨#X, X, hX, rfl⟩)
  rintro k ⟨Y, hY, rfl⟩
  exact hc Y hY

theorem charPos {S : Baire → Baire → Prop} (h : ∃ X, IsAdequate S X) :
    charNum S ≠ 0 := by
  apply Cardinal.one_le_iff_ne_zero.mp
  apply charGreatest h
  intro X hX
  exact Cardinal.one_le_iff_ne_zero.mpr (mk_ne_zero_iff.mpr (adequateNonempty hX).to_subtype)

theorem thetaBoth (S : Baire → Baire → Prop) (h : ∃ X, IsAdequate S X) :
    thetaSurj S = charNum S ∧ thetaInj S = charNum S := by
  have hs : ∀ c, CardSurjOnAdequate S c → c ≤ charNum S := by
    intro c hc
    apply charGreatest h
    intro X hX
    obtain ⟨f, hf⟩ := hc X hX
    simpa only [mk_out] using mk_le_of_surjective hf
  have hi : ∀ c, CardInjOnAdequate S c → c ≤ charNum S := by
    intro c hc
    apply charGreatest h
    intro X hX
    obtain ⟨f, hf⟩ := hc X hX
    simpa only [mk_out] using mk_le_of_injective hf
  have hc : CardInjOnAdequate S (charNum S) := by
    intro X hX
    have hle : #(charNum S).out ≤ #X := by
      rw [mk_out]
      exact charLower hX
    obtain ⟨e⟩ := (le_def _ _).mp hle
    exact ⟨e, e.injective⟩
  have hcs : CardSurjOnAdequate S (charNum S) := by
    intro X hX
    obtain ⟨f, hf⟩ := hc X hX
    let _ : Nonempty (charNum S).out := mk_ne_zero_iff.mp (by
      rw [mk_out]
      exact charPos h)
    exact ⟨invFun f, invFun_surjective hf⟩
  constructor
  · apply le_antisymm
    · apply csSup_le'
      exact hs
    · exact le_csSup ⟨charNum S, hs⟩ hcs
  · apply le_antisymm
    · apply csSup_le'
      exact hi
    · exact le_csSup ⟨charNum S, hi⟩ hc

theorem tukeyBoth (S T : Baire → Baire → Prop) (h : TukeyReduction S T) :
    (∀ α : Type, SurjOnAdequate S α → SurjOnAdequate T α) ∧
      ((∃ Y, IsAdequate T Y) → thetaSurj S ≤ thetaSurj T) := by
  obtain ⟨m, p, hp⟩ := h
  have hImage (Y : Set Baire) (hY : IsAdequate T Y) : IsAdequate S (p '' Y) := by
    intro x
    obtain ⟨y, hy, hxy⟩ := hY (m x)
    exact ⟨p y, ⟨y, hy, rfl⟩, hp x y hxy⟩
  have hs : ∀ α : Type, SurjOnAdequate S α → SurjOnAdequate T α := by
    intro α ha Y hY
    obtain ⟨f, hf⟩ := ha _ (hImage Y hY)
    exact ⟨f ∘ Set.imageFactorization p Y, hf.comp Set.imageFactorization_surjective⟩
  refine ⟨hs, ?_⟩
  intro hT
  obtain ⟨Y, hY⟩ := hT
  have hT : ∃ Y, IsAdequate T Y := ⟨Y, hY⟩
  have hS : ∃ X, IsAdequate S X := ⟨_, hImage Y hY⟩
  rw [(thetaBoth S hS).1, (thetaBoth T hT).1]
  apply charGreatest hT
  intro X hX
  exact (charLower (hImage X hX)).trans Cardinal.mk_image_le

theorem trueEval : thetaSurj (fun _ _ => True) = 1 := by
  let X : Set Baire := {fun _ => 0}
  have hX : IsAdequate (fun _ _ => True) X := fun _ => ⟨fun _ => 0, rfl, trivial⟩
  rw [(thetaBoth _ ⟨X, hX⟩).1]
  apply le_antisymm
  · simpa [X] using charLower hX
  · apply Cardinal.one_le_iff_ne_zero.mpr
    exact charPos ⟨X, hX⟩

theorem eqEval : thetaSurj Eq = Cardinal.continuum := by
  have hU : IsAdequate Eq Set.univ := fun x => ⟨x, Set.mem_univ _, rfl⟩
  have hcard : #Baire = Cardinal.continuum := by
    simp [Baire, aleph0_power_aleph0]
  rw [(thetaBoth _ ⟨_, hU⟩).1, ← hcard]
  apply le_antisymm
  · simpa only [mk_univ] using charLower hU
  · apply charGreatest ⟨_, hU⟩
    intro X hX
    have he : X = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      obtain ⟨y, hy, rfl⟩ := hX x
      exact hy
    rw [he, mk_univ]

theorem tukeyUD : TukeyReduction unboundedRel domRel := by
  refine ⟨fun x n => x n + 1, id, ?_⟩
  intro x y h
  obtain ⟨N, hN⟩ := h
  intro h'
  obtain ⟨M, hM⟩ := h'
  have h1 := hN (max N M) (le_max_left _ _)
  have h2 := hM (max N M) (le_max_right _ _)
  change x (max N M) + 1 ≤ y (max N M) at h1
  change y (max N M) ≤ x (max N M) at h2
  omega

theorem tukeyDE : TukeyReduction domRel Eq := by
  refine ⟨id, id, ?_⟩
  intro x y h
  change x = y at h
  subst y
  exact ⟨0, fun _ _ => le_rfl⟩

theorem noCountable (X : Set Baire) (hX : IsAdequate unboundedRel X) :
    ¬ X.Countable := by
  intro hc
  obtain ⟨f, hf⟩ := (Set.countable_iff_exists_subset_range.mp hc)
  let g : Baire := fun n => (Finset.range (n+1)).sup (fun i => f i n)
  obtain ⟨y, hy, hgy⟩ := hX g
  obtain ⟨i, rfl⟩ := hf hy
  apply hgy
  refine ⟨i, fun n hn => ?_⟩
  exact Finset.le_sup (f := fun j => f j n) (Finset.mem_range.mpr (by omega))

theorem adequateDom : IsAdequate domRel Set.univ := by
  intro x
  exact ⟨x, Set.mem_univ _, ⟨0, fun _ _ => le_rfl⟩⟩

theorem adequateUnb : IsAdequate unboundedRel Set.univ := by
  intro x
  refine ⟨fun n => x n + 1, Set.mem_univ _, ?_⟩
  intro h
  obtain ⟨N, hN⟩ := h
  have hh := hN N le_rfl
  change x N + 1 ≤ x N at hh
  omega

theorem alephBound : Cardinal.aleph 1 ≤ thetaSurj unboundedRel := by
  rw [(thetaBoth _ ⟨_, adequateUnb⟩).1]
  apply charGreatest ⟨_, adequateUnb⟩
  intro X hX
  exact le_of_not_gt (fun h => noCountable X hX (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h)))

end OMA.Aux_mo_191545

open OMA.S_mo_191545 OMA.Aux_mo_191545 in
theorem OMA.solution : type_of% @OMA.S_mo_191545.main := by
  refine ⟨tukeyBoth, thetaBoth, trueEval, eqEval, tukeyUD, tukeyDE, noCountable, alephBound, ?_, ?_⟩
  · exact (tukeyBoth _ _ tukeyUD).2 ⟨_, adequateDom⟩
  · rw [← eqEval]
    exact (tukeyBoth _ _ tukeyDE).2 ⟨Set.univ, fun x => ⟨x, Set.mem_univ _, rfl⟩⟩
