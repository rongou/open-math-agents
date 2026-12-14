import OMAStatements.S_arxiv_1807_02627
import Mathlib

open OMA.S_arxiv_1807_02627

theorem OMA.uniq_1807 {A : Type*} [AddCommGroup A] (G : Globular A) (c : Composition G) (i : ℕ)
    (x y z z' : A) (h : Composes G c i x y z) (h' : Composes G c i x y z') : z = z' := by
  obtain ⟨h1, rfl⟩ := h
  obtain ⟨h2, rfl⟩ := h'
  rfl

theorem OMA.form_1807 {A : Type*} [AddCommGroup A] (G : Globular A) (c : Composition G)
    (hc : Strict G c) (i : ℕ) (p : {p : A × A // Matching G i p.1 p.2}) :
    c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  obtain ⟨⟨x, y⟩, hm⟩ := p
  have hm' : G.boundary true i x = G.boundary false i y := hm
  have h1 : Composes G c i x (G.boundary true i x) x := hc.rightUnit i x
  have h2 : Composes G c i (G.boundary false i y) y y := hc.leftUnit i y
  have h3 : Composes G c i (G.boundary true i x) (G.boundary true i x) (G.boundary true i x) := by
    have := hc.leftUnit i (G.boundary true i x)
    rwa [G.above false true (le_refl i) x] at this
  have h12 := hc.add _ _ _ _ _ _ _ h1 h2
  have h0 : Composes G c i x y (c i ⟨(x, y), hm⟩) := ⟨hm, rfl⟩
  have h03 := hc.add _ _ _ _ _ _ _ h0 h3
  rw [← hm', add_comm (G.boundary true i x) y] at h12
  have := OMA.uniq_1807 G c i _ _ _ _ h12 h03
  simp only
  rw [this]; abel

theorem OMA.comp_1807 {A : Type*} [AddCommGroup A] (G : Globular A) (i : ℕ) (x y z : A) :
    Composes G (fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1) i x y z ↔
      (G.boundary true i x = G.boundary false i y ∧ z = x + y - G.boundary true i x) := by
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨h, rfl⟩

theorem OMA.strict_1807 {A : Type*} [AddCommGroup A] (G : Globular A) :
    Strict G (fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1) := by
  have ab : ∀ ε δ i x, G.boundary ε i (G.boundary δ i x) = G.boundary δ i x :=
    fun ε δ i x => G.above ε δ (le_refl i) x
  constructor
  · intro i x
    rw [OMA.comp_1807]
    refine ⟨ab _ _ _ _, ?_⟩
    rw [ab]; abel
  · intro i x
    rw [OMA.comp_1807]
    refine ⟨(ab _ _ _ _).symm, ?_⟩
    abel
  · intro i x y z h
    rw [OMA.comp_1807] at h
    obtain ⟨hm, rfl⟩ := h
    simp only [map_add, map_sub, ab]
    rw [hm]; abel
  · intro i x y z h
    rw [OMA.comp_1807] at h
    obtain ⟨hm, rfl⟩ := h
    simp only [map_add, map_sub, ab]
    abel
  · intro ε i j x y z hij h
    rw [OMA.comp_1807] at h ⊢
    obtain ⟨hm, rfl⟩ := h
    refine ⟨?_, ?_⟩
    · rw [G.below _ _ hij, G.below _ _ hij, hm]
    · simp only [map_add, map_sub]
      rw [G.above _ _ hij.le, G.below _ _ hij]
  · intro i x y z u v hyz hxu
    rw [OMA.comp_1807] at hyz hxu
    obtain ⟨hm1, rfl⟩ := hyz
    obtain ⟨hm2, rfl⟩ := hxu
    simp only [map_add, map_sub, ab] at hm2
    have hm2' : G.boundary true i x = G.boundary false i y := by rw [hm2, hm1]; abel
    refine ⟨x + y - G.boundary true i x, ?_, ?_⟩
    · rw [OMA.comp_1807]; exact ⟨hm2', rfl⟩
    · rw [OMA.comp_1807]
      refine ⟨?_, ?_⟩
      · simp only [map_add, map_sub, ab]; rw [hm2', hm1]; abel
      · simp only [map_add, map_sub, ab]; rw [hm2']; abel
  · intro i j x y z w a b d hij hxy hzw hab
    rw [OMA.comp_1807] at hxy hzw hab
    obtain ⟨m1, rfl⟩ := hxy
    obtain ⟨m2, rfl⟩ := hzw
    obtain ⟨m3, rfl⟩ := hab
    have bx : G.boundary true i x = G.boundary true i y := by
      rw [← G.below true true hij x, m1, G.below true false hij y]
    have bz : G.boundary false i z = G.boundary false i w := by
      rw [← G.below false true hij z, m2, G.below false false hij w]
    simp only [map_add, map_sub, ab, G.below _ _ hij] at m3
    have m3' : G.boundary true i x = G.boundary false i z := by
      rw [← sub_eq_zero]; rw [← sub_eq_zero] at m3; rw [← m3, bx, ← bz]; abel
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y, ?_, ?_, ?_⟩
    · rw [OMA.comp_1807]; exact ⟨m3', rfl⟩
    · rw [OMA.comp_1807]; exact ⟨by rw [← bx, m3', bz], rfl⟩
    · rw [OMA.comp_1807]
      refine ⟨?_, ?_⟩
      · simp only [map_add, map_sub, G.above _ _ hij.le]
        rw [m1, m2, bx]
      · simp only [map_add, map_sub, G.above _ _ hij.le, G.below _ _ hij]
        rw [← bx]; abel
  · intro i x y z x' y' z' h h'
    rw [OMA.comp_1807] at h h' ⊢
    obtain ⟨hm, rfl⟩ := h
    obtain ⟨hm', rfl⟩ := h'
    refine ⟨by simp only [map_add]; rw [hm, hm'], ?_⟩
    simp only [map_add]; abel

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨⟨_, OMA.strict_1807 G, fun c hc => ?_⟩, fun c hc i p => OMA.form_1807 G c hc i p, ?_⟩
  · funext i p
    exact OMA.form_1807 G c hc i p
  · intro c d hc hd f hf i x y z h
    obtain ⟨hm, rfl⟩ := h
    have hm' : G.boundary true i x = G.boundary false i y := hm
    have hmH : H.boundary true i (f x) = H.boundary false i (f y) := by
      rw [← hf, ← hf, hm']
    refine ⟨hmH, ?_⟩
    rw [OMA.form_1807 H d hd, OMA.form_1807 G c hc]
    simp only [map_add, map_sub, hf]
