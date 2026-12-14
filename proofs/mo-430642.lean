import OMAStatements.S_mo_430642
import Mathlib

namespace OMA.P430642

lemma pre_diff (n : ℕ) : ∀ t : ℝ, -1 ≤ t → t ≤ 1 →
    ∃ a ∈ preCantorSet n, ∃ b ∈ preCantorSet n, a - b = t := by
  induction n with
  | zero =>
    intro t h1 h2
    rcases le_total 0 t with h | h
    · exact ⟨t, ⟨h, h2⟩, 0, ⟨le_refl _, zero_le_one⟩, by ring⟩
    · exact ⟨0, ⟨le_refl _, zero_le_one⟩, -t, ⟨by linarith, by linarith⟩, by ring⟩
  | succ n ih =>
    intro t h1 h2
    rw [preCantorSet_succ]
    by_cases hA : 3 * t ≤ -1
    · obtain ⟨a, ha, b, hb, hab⟩ := ih (3 * t + 2) (by linarith) (by linarith)
      refine ⟨a / 3, Or.inl ⟨a, ha, rfl⟩, (2 + b) / 3, Or.inr ⟨b, hb, rfl⟩, ?_⟩
      linarith
    by_cases hB : 1 ≤ 3 * t
    · obtain ⟨a, ha, b, hb, hab⟩ := ih (3 * t - 2) (by linarith) (by linarith)
      refine ⟨(2 + a) / 3, Or.inr ⟨a, ha, rfl⟩, b / 3, Or.inl ⟨b, hb, rfl⟩, ?_⟩
      linarith
    · obtain ⟨a, ha, b, hb, hab⟩ := ih (3 * t) (by linarith) (by linarith)
      refine ⟨a / 3, Or.inl ⟨a, ha, rfl⟩, b / 3, Or.inl ⟨b, hb, rfl⟩, ?_⟩
      linarith

lemma cantor_diff (t : ℝ) (h1 : -1 ≤ t) (h2 : t ≤ 1) :
    ∃ a ∈ cantorSet, ∃ b ∈ cantorSet, a - b = t := by
  let F : ℕ → Set ℝ := fun n => preCantorSet n ∩ (fun a => a - t) ⁻¹' preCantorSet n
  have hcl : ∀ n, IsClosed (F n) := fun n =>
    (isClosed_preCantorSet n).inter
      ((isClosed_preCantorSet n).preimage (continuous_id.sub continuous_const))
  have hne : ∀ n, (F n).Nonempty := by
    intro n
    obtain ⟨a, ha, b, hb, hab⟩ := pre_diff n t h1 h2
    refine ⟨a, ha, ?_⟩
    show a - t ∈ preCantorSet n
    have : a - t = b := by linarith
    rw [this]; exact hb
  have hdec : ∀ n, F (n + 1) ⊆ F n := by
    intro n x hx
    exact ⟨preCantorSet_antitone (Nat.le_succ n) hx.1,
      preCantorSet_antitone (Nat.le_succ n) hx.2⟩
  have hc0 : IsCompact (F 0) :=
    isCompact_Icc.of_isClosed_subset (hcl 0) (fun x hx => hx.1)
  obtain ⟨a, ha⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hdec hne
    hc0 hcl
  rw [Set.mem_iInter] at ha
  refine ⟨a, Set.mem_iInter.mpr (fun n => (ha n).1), a - t,
    Set.mem_iInter.mpr (fun n => (ha n).2), by ring⟩

lemma stage_ge (n : ℕ) : Set.Ioo (0 : ℝ) 1 ⊆ OMA.S_mo_430642.stage (n + 2) := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨a, ha, b, hb, hab⟩ := cantor_diff t (by linarith [ht.1]) ht.2.le
    refine ⟨a, ha, b, hb, ?_, ?_⟩
    · intro h; rw [h] at hab; linarith [ht.1]
    · rw [hab]; exact abs_of_pos ht.1
  | succ n ih =>
    intro t ht
    obtain ⟨h0, h1⟩ := ht
    show t ∈ OMA.S_mo_430642.unequalDistances (OMA.S_mo_430642.stage (n + 2))
    refine ⟨(1 + t) / 2, ih ⟨by linarith, by linarith⟩, (1 - t) / 2,
      ih ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · intro h; linarith
    · rw [abs_of_pos (by linarith)]; ring

lemma sub_limit : Set.Ioo (0 : ℝ) 1 ⊆ OMA.S_mo_430642.limitSet := by
  intro t ht
  unfold OMA.S_mo_430642.limitSet
  rw [Filter.mem_liminf_iff_eventually_mem, Filter.eventually_atTop]
  refine ⟨2, fun m hm => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact stage_ge k ht

end OMA.P430642

theorem OMA.solution : type_of% @OMA.S_mo_430642.main := by
  refine ⟨?_, ⟨1 / 2, ?_⟩⟩
  · calc (0 : ENNReal) < MeasureTheory.volume (Set.Ioo (0 : ℝ) 1) := by simp
      _ ≤ _ := MeasureTheory.measure_mono OMA.P430642.sub_limit
  · apply OMA.P430642.sub_limit
    constructor <;> norm_num
