import OMAReductions.R_oeis_a055171_R1

open OMA.S_oeis_a055171

namespace A055171H1Proof

theorem stage_succ (k : ℕ) : stage (k+1) = stage k ++ nextSegment (stage k) := rfl

theorem mono {n t : ℕ} (h : n ≤ t) (v : ℕ) :
    (stage n).count v ≤ (stage t).count v := by
  induction t, h using Nat.le_induction with
  | base => exact le_refl _
  | succ k _ ih =>
    rw [stage_succ k, List.count_append]
    omega

theorem mem_next {xs : List ℕ} {x : ℕ} (h : x ∈ xs) : x ∈ nextSegment xs := by
  unfold nextSegment
  exact List.mem_flatMap.mpr ⟨x, List.mem_eraseDups.mpr h, by simp⟩

theorem grows {n x : ℕ} (h : x ∈ stage n) :
    (stage n).count x < (stage (n+1)).count x := by
  have h2 : 0 < (nextSegment (stage n)).count x := List.count_pos_iff.mpr (mem_next h)
  rw [stage_succ n, List.count_append]
  omega

theorem persists {s t v : ℕ} (hst : s ≤ t) (h : v ∈ stage s) : v ∈ stage t :=
  List.count_pos_iff.mp ((List.count_pos_iff.mpr h).trans_le (mono hst v))

theorem step {m v : ℕ} (hv : v ∈ stage (m+1)) :
    v ∈ stage m ∨ ∃ a ∈ stage m, v = (stage m).count a := by
  rw [stage_succ m] at hv
  rcases List.mem_append.mp hv with hv | hv
  · exact Or.inl hv
  · unfold nextSegment at hv
    obtain ⟨a, ha, hva⟩ := List.mem_flatMap.mp hv
    have ha' : a ∈ stage m := List.mem_eraseDups.mp ha
    rcases List.mem_cons.mp hva with e | hva
    · left
      rw [e]
      exact ha'
    · right
      exact ⟨a, ha', by simpa using hva⟩

theorem rep (m : ℕ) :
    ∀ v ∈ stage (m+1), ∃ k ≤ m, ∃ y ∈ stage k, v = (stage k).count y := by
  induction m with
  | zero =>
    intro v hv
    rcases step hv with h | ⟨a, ha, e⟩
    · have h1 : v = 1 := by simpa [stage] using h
      subst h1
      exact ⟨0, le_refl 0, 1, by simp [stage], by simp [stage]⟩
    · exact ⟨0, le_refl 0, a, ha, e⟩
  | succ m ih =>
    intro v hv
    rcases step hv with h | ⟨a, ha, e⟩
    · obtain ⟨k, hk, y, hy, e⟩ := ih v h
      exact ⟨k, by omega, y, hy, e⟩
    · exact ⟨m+1, le_refl _, a, ha, e⟩

end A055171H1Proof

theorem OMA.solution : OMA.R_oeis_a055171_R1.H1 := by
  intro n hn x hx hmax hmem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, hk, y, hy, e⟩ := A055171H1Proof.rep m _ hmem
  have hy1 : y ∈ stage (m+1) := A055171H1Proof.persists (by omega) hy
  have hym : y ∈ stage m := A055171H1Proof.persists hk hy
  have h1 := A055171H1Proof.mono hk y
  have h2 := A055171H1Proof.grows hym
  have h3 := hmax y hy1
  omega
