import OMAStatements.S_arxiv_2607_19172

open OMA.S_arxiv_2607_19172

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A
  dsimp only
  have hleft : (∀ b, A.comp (leftMul h b) ∈ Set.range (leftMul h)) ↔
      ∃ a, A = leftMul h a ∧ ∀ b c, a * (b * c) = a * b * c := by
    constructor
    · intro hL
      obtain ⟨a, ha⟩ := hL 1
      have hA : A = leftMul h a := by
        ext x
        have := LinearMap.congr_fun ha x
        simpa [leftMul] using this.symm
      refine ⟨a, hA, fun b c => ?_⟩
      obtain ⟨x, hx⟩ := hL b
      have hx1 : x = a * b := by
        have := LinearMap.congr_fun hx 1
        simpa [leftMul, hA] using this
      have hxc := LinearMap.congr_fun hx c
      simpa [leftMul, hA, hx1] using hxc.symm
    · rintro ⟨a, rfl, hassoc⟩ b
      refine ⟨a * b, ?_⟩
      ext c
      simpa [leftMul] using (hassoc b c).symm
  have hmiddle : (∀ b, (leftMul h b).comp A ∈ Set.range (leftMul h)) ↔
      ∃ a, A = leftMul h a ∧ ∀ b c, b * (a * c) = b * a * c := by
    constructor
    · intro hM
      obtain ⟨a, ha⟩ := hM 1
      have hA : A = leftMul h a := by
        ext x
        have := LinearMap.congr_fun ha x
        simpa [leftMul] using this.symm
      refine ⟨a, hA, fun b c => ?_⟩
      obtain ⟨x, hx⟩ := hM b
      have hx1 : x = b * a := by
        have := LinearMap.congr_fun hx 1
        simpa [leftMul, hA] using this
      have hxc := LinearMap.congr_fun hx c
      simpa [leftMul, hA, hx1] using hxc.symm
    · rintro ⟨a, rfl, hassoc⟩ b
      refine ⟨b * a, ?_⟩
      ext c
      simpa [leftMul] using (hassoc b c).symm
  have hright : (∀ b, A.comp (leftMul h b) = (leftMul h b).comp A) ↔
      ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = b * c * a := by
    constructor
    · intro hR
      refine ⟨A 1, ?_, ?_⟩
      · intro b
        have := LinearMap.congr_fun (hR b) 1
        simpa [leftMul] using this
      · intro b c
        have hAb : ∀ x, A x = x * A 1 := fun x => by
          have := LinearMap.congr_fun (hR x) 1
          simpa [leftMul] using this
        have h1 := LinearMap.congr_fun (hR b) c
        simp only [LinearMap.comp_apply, leftMul, LinearMap.coe_mk, AddHom.coe_mk] at h1
        rw [hAb (b * c), hAb c] at h1
        exact h1.symm
    · rintro ⟨a, hA, hassoc⟩ b
      ext c
      simp only [LinearMap.comp_apply, leftMul, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hA (b * c), hA c]
      exact (hassoc b c).symm
  refine ⟨hleft, hmiddle, hright, ?_⟩
  constructor
  · rintro ⟨hL, hR⟩
    obtain ⟨a, hA, hassL⟩ := hleft.1 hL
    obtain ⟨a', hA', hassR⟩ := hright.1 hR
    have haa' : a = a' := by
      have h1 : A 1 = a := by simp [hA, leftMul]
      have h2 : A 1 = a' := by simpa using hA' 1
      exact h1.symm.trans h2
    subst haa'
    have hcomm : ∀ b, a * b = b * a := fun b => by
      have h1 : A b = a * b := by simp [hA, leftMul]
      exact h1.symm.trans (hA' b)
    refine ⟨a, hA, hcomm, hassL, ?_, hassR⟩
    intro b c
    calc
      b * (a * c) = b * (c * a) := by rw [hcomm c]
      _ = (b * c) * a := hassR b c
      _ = a * (b * c) := (hcomm (b * c)).symm
      _ = (a * b) * c := hassL b c
      _ = (b * a) * c := by rw [hcomm b]
  · rintro ⟨a, hA, hcomm, hassL, _, hassR⟩
    refine ⟨hleft.2 ⟨a, hA, hassL⟩, hright.2 ⟨a, ?_, hassR⟩⟩
    intro b
    rw [hA]; exact hcomm b

