import OMAStatements.S_mo_444289

open OMA.S_mo_444289

theorem OMA.solution : type_of% @OMA.S_mo_444289.main := by
  have c1 : cubic false false = some true := rfl
  have c2 : cubic false true = none := rfl
  have hbdsingle : ∀ (w : List Bool) (c : ℚ),
      bd cubic (Finsupp.single w c) = c • bdWord cubic w := by
    intro w c
    unfold bd
    rw [Finsupp.sum_single_index]
    exact zero_smul _ _
  have hpush : ∀ (x : Bool) (w : List Bool) (c : ℚ),
      push x (Finsupp.single w c) = Finsupp.single (x :: w) c := by
    intro x w c
    unfold push
    rw [Finsupp.sum_single_index]
    exact Finsupp.single_zero _
  have hpush0 : ∀ x : Bool, push x (0 : Chains Bool) = 0 := by
    intro x
    unfold push
    exact Finsupp.sum_zero_index
  have w1 : ∀ x : Bool, bdWord cubic [x] = 0 := by
    intro x
    first | rfl | simp [bdWord]
  have wft : bdWord cubic [false, true] = 0 := by
    simp [bdWord, c2, w1, hpush0]
  have wfff : bdWord cubic [false, false, false]
      = Finsupp.single [true, false] 1 - Finsupp.single [false, true] 1 := by
    simp [bdWord, c1, w1, hpush, hpush0]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n j hnj v hv hbd
    have hv0 : v = 0 := by
      ext w
      by_contra h
      have hw : w ∈ v.support := Finsupp.mem_support_iff.mpr (by simpa using h)
      obtain ⟨h1, h2⟩ := hv w hw
      have h3 : (w.map (fun _ => (1 : ℕ))).sum = w.length := by simp
      rw [h3] at h2
      omega
    refine ⟨0, ?_, ?_⟩
    · intro w hw
      simp at hw
    · rw [hv0]
      unfold bd
      exact Finsupp.sum_zero_index
  · intro hK
    have hpure : pureDeg degree 2 3 (Finsupp.single [false, true] (1 : ℚ)) := by
      intro w hw
      have hw' := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
      subst hw'
      exact ⟨rfl, by first | rfl | decide | simp [degree]⟩
    have hcyc : bd cubic (Finsupp.single [false, true] (1 : ℚ)) = 0 := by
      rw [hbdsingle, wft, smul_zero]
    obtain ⟨u, hu, hbu⟩ := hK 2 3 (by decide) _ hpure hcyc
    have hsupp : ∀ w ∈ u.support, w = [false, false, false] := by
      intro w hw
      obtain ⟨h1, h2⟩ := hu w hw
      rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, t⟩⟩⟩⟩
      · simp at h1
      · simp at h1
      · simp at h1
      · revert h2
        cases a <;> cases b <;> cases c <;> first | decide | simp [degree]
      · exfalso
        simp only [List.length_cons] at h1
        omega
    have hu' : u = Finsupp.single [false, false, false] (u [false, false, false]) := by
      ext w
      by_cases hw : w = [false, false, false]
      · subst hw
        simp
      · rw [Finsupp.single_apply, if_neg (Ne.symm hw)]
        by_contra h
        exact hw (hsupp w (Finsupp.mem_support_iff.mpr h))
    obtain ⟨c, hc⟩ : ∃ c : ℚ, u = Finsupp.single [false, false, false] c := ⟨_, hu'⟩
    rw [hc, hbdsingle, wfff] at hbu
    have e1 := DFunLike.congr_fun hbu [true, false]
    have e2 := DFunLike.congr_fun hbu [false, true]
    simp [Finsupp.single_apply] at e1
    simp [Finsupp.single_apply] at e2
    linarith
  · intro B m d hd hK
    have hg : gr m d = m := by
      funext x y
      unfold gr
      cases h : m x y with
      | none => rfl
      | some z =>
        show (if d z = d x + d y then some z else none) = some z
        exact if_pos (hd x y z h)
    rw [hg] at hK
    exact hK
