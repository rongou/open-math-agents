import OMAStatements.S_arxiv_2112_08886
import Mathlib

theorem OMA.swap_2112 (a : ℝ) (b c : EReal) (h : (a : EReal) - b ≤ c) : (a : EReal) - c ≤ b := by
  induction b using EReal.rec with
  | bot =>
    rw [EReal.coe_sub_bot, top_le_iff] at h
    subst h; rw [EReal.sub_top]
  | top => exact le_top
  | coe b =>
    induction c using EReal.rec with
    | bot =>
      rw [← EReal.coe_sub] at h
      exact absurd h (not_le.2 (EReal.bot_lt_coe _))
    | top => rw [EReal.sub_top]; exact bot_le
    | coe c =>
      rw [← EReal.coe_sub] at h ⊢
      norm_cast at h ⊢
      linarith

open OMA.S_arxiv_2112_08886 in
theorem OMA.env_2112 {X Y : Type} (Φ : X → Y → ℝ) (h : Y → EReal) :
    rightConj Φ h = envelope Φ {p : Y × ℝ | h p.1 ≤ p.2} := by
  funext x
  apply le_antisymm
  · apply iSup_le
    intro y
    induction hy : h y using EReal.rec with
    | bot =>
      rw [EReal.coe_sub_bot]
      rw [top_le_iff, EReal.eq_top_iff_forall_lt]
      intro c
      have hmem : ((y, Φ x y - c - 1) : Y × ℝ) ∈ {p : Y × ℝ | h p.1 ≤ p.2} := by
        simp [hy]
      calc (c : EReal) < ((Φ x y - (Φ x y - c - 1) : ℝ) : EReal) := by
            norm_cast; linarith
        _ ≤ envelope Φ {p : Y × ℝ | h p.1 ≤ p.2} x :=
            le_iSup (fun p : {p : Y × ℝ | h p.1 ≤ p.2} =>
              ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨_, hmem⟩
    | top => rw [EReal.sub_top]; exact bot_le
    | coe r =>
      have hmem : ((y, r) : Y × ℝ) ∈ {p : Y × ℝ | h p.1 ≤ p.2} := by simp [hy]
      rw [← EReal.coe_sub]
      exact le_iSup (fun p : {p : Y × ℝ | h p.1 ≤ p.2} =>
        ((Φ x p.val.1 - p.val.2 : ℝ) : EReal)) ⟨_, hmem⟩
  · apply iSup_le
    rintro ⟨⟨y, t⟩, hyt⟩
    simp only [Set.mem_setOf_eq] at hyt
    calc ((Φ x y - t : ℝ) : EReal) = (Φ x y : EReal) - t := EReal.coe_sub _ _
      _ ≤ (Φ x y : EReal) - h y := EReal.sub_le_sub le_rfl hyt
      _ ≤ rightConj Φ h x := le_iSup (fun y => (Φ x y : EReal) - h y) y

open OMA.S_arxiv_2112_08886 in
theorem OMA.dle_2112 {X Y : Type} (Φ : X → Y → ℝ) (f : X → EReal) :
    rightConj Φ (leftConj Φ f) ≤ f := by
  intro x
  apply iSup_le
  intro y
  apply OMA.swap_2112
  exact le_iSup (fun x => (Φ x y : EReal) - f x) x

open OMA.S_arxiv_2112_08886 in
theorem OMA.envd_2112 {X Y : Type} (Φ : X → Y → ℝ) (S : Set (Y × ℝ)) :
    envelope Φ S ≤ rightConj Φ (leftConj Φ (envelope Φ S)) := by
  intro x
  apply iSup_le
  rintro ⟨⟨y, t⟩, hyt⟩
  have h1 : leftConj Φ (envelope Φ S) y ≤ t := by
    apply iSup_le
    intro x'
    apply OMA.swap_2112
    rw [← EReal.coe_sub]
    exact le_iSup (fun p : S => ((Φ x' p.val.1 - p.val.2 : ℝ) : EReal)) ⟨_, hyt⟩
  calc ((Φ x y - t : ℝ) : EReal) = (Φ x y : EReal) - t := EReal.coe_sub _ _
    _ ≤ (Φ x y : EReal) - leftConj Φ (envelope Φ S) y := EReal.sub_le_sub le_rfl h1
    _ ≤ _ := le_iSup (fun y => (Φ x y : EReal) - leftConj Φ (envelope Φ S) y) y

open OMA.S_arxiv_2112_08886 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_08886.main := by
  intro X Y _ _ Φ f
  have conv_iff : leftConvex Φ f ↔ rightConj Φ (leftConj Φ f) = f := by
    constructor
    · rintro ⟨S, rfl⟩
      exact le_antisymm (OMA.dle_2112 Φ _) (OMA.envd_2112 Φ S)
    · intro h
      exact ⟨_, by rw [← OMA.env_2112, h]⟩
  refine ⟨conv_iff, ?_, ?_⟩
  · intro h
    exact ⟨leftConj Φ f, h.symm⟩
  · rintro ⟨g, rfl⟩
    apply conv_iff.1
    exact ⟨_, OMA.env_2112 Φ g⟩
