import OMAStatements.S_mo_361180

open OMA.S_mo_361180

namespace OMA.P_mo_361180

lemma rp_inj {m : ℕ} (a a' : Bool ⊕ Fin m)
    (h : ∀ x : Fin m → Bool, readPointer x a = readPointer x a') : a = a' := by
  cases a with
  | inl b =>
    cases a' with
    | inl b' =>
      have := h (fun _ => true)
      simp only [readPointer] at this
      rw [this]
    | inr i =>
      have := h (fun _ => !b)
      simp only [readPointer] at this
      cases b <;> simp at this
  | inr i =>
    cases a' with
    | inl b =>
      have := h (fun _ => !b)
      simp only [readPointer] at this
      cases b <;> simp at this
    | inr i' =>
      have := h (fun t => decide (t = i))
      simp only [readPointer] at this
      simp at this
      rw [this]

lemma uniq {n m : ℕ} (p1 p2 : Bool ⊕ Fin n → Bool ⊕ Fin m)
    (h1 : orderedPointer p1) (h2 : orderedPointer p2)
    (he : evaluate p1 = evaluate p2) : p1 = p2 := by
  funext a
  cases a with
  | inl b => rw [h1.1 b, h2.1 b]
  | inr j =>
    apply rp_inj
    intro x
    have := congrFun (congrFun he x) j
    simpa only [evaluate] using this

lemma part1 (m n : ℕ) (f : (Fin m → Bool) → (Fin n → Bool)) :
    ordinaryCubeMorphism f ↔
      ∃! p : Bool ⊕ Fin n → Bool ⊕ Fin m, orderedPointer p ∧ evaluate p = f := by
  classical
  constructor
  · intro hf
    let p : Bool ⊕ Fin n → Bool ⊕ Fin m := fun a =>
      match a with
      | .inl b => .inl b
      | .inr j =>
        if h : ∃ i, ∀ x, f x j = x i then .inr (Classical.choose h)
        else .inl (f (fun _ => false) j)
    have hp : orderedPointer p := by
      refine ⟨fun b => rfl, ?_⟩
      intro j k x y hjk hx hy
      simp only [p] at hx hy
      by_cases h1 : ∃ i, ∀ x, f x j = x i
      · by_cases h2 : ∃ i, ∀ x, f x k = x i
        · rw [dif_pos h1] at hx
          rw [dif_pos h2] at hy
          cases hx
          cases hy
          exact hf.2 j k _ _ hjk (Classical.choose_spec h1) (Classical.choose_spec h2)
        · rw [dif_neg h2] at hy
          cases hy
      · rw [dif_neg h1] at hx
        cases hx
    have he : evaluate p = f := by
      funext x j
      simp only [evaluate, p]
      by_cases h1 : ∃ i, ∀ x, f x j = x i
      · rw [dif_pos h1]
        simp only [readPointer]
        exact (Classical.choose_spec h1 x).symm
      · rw [dif_neg h1]
        simp only [readPointer]
        rcases hf.1 j with ⟨b, hb⟩ | hc
        · rw [hb, hb]
        · exact absurd hc h1
    exact ⟨p, ⟨hp, he⟩, fun p' ⟨hp', he'⟩ => uniq p' p hp' hp (he'.trans he.symm)⟩
  · rintro ⟨p, ⟨hp, rfl⟩, _⟩
    refine ⟨?_, ?_⟩
    · intro j
      cases h : p (.inr j) with
      | inl b => exact Or.inl ⟨b, fun x => by simp [evaluate, h, readPointer]⟩
      | inr i => exact Or.inr ⟨i, fun x => by simp [evaluate, h, readPointer]⟩
    · intro j k i l hjk hj hk
      have e1 : p (.inr j) = .inr i := rp_inj _ _ (fun x => by
        have := hj x
        simpa only [evaluate, readPointer] using this)
      have e2 : p (.inr k) = .inr l := rp_inj _ _ (fun x => by
        have := hk x
        simpa only [evaluate, readPointer] using this)
      exact hp.2 j k i l hjk e1 e2

end OMA.P_mo_361180

theorem OMA.solution : type_of% @OMA.S_mo_361180.main := by
  refine ⟨OMA.P_mo_361180.part1, ?_, ?_⟩
  · intro m n k p q hp hq
    refine ⟨⟨fun b => by simp [hq.1 b, hp.1 b], ?_⟩, ?_⟩
    · intro j k' x y hjk hx hy
      simp only [Function.comp] at hx hy
      cases h1 : q (.inr j) with
      | inl b => rw [h1, hp.1 b] at hx; cases hx
      | inr j' =>
        cases h2 : q (.inr k') with
        | inl b => rw [h2, hp.1 b] at hy; cases hy
        | inr k'' =>
          rw [h1] at hx
          rw [h2] at hy
          exact hp.2 j' k'' x y (hq.2 j k' j' k'' hjk h1 h2) hx hy
    · funext x j
      simp only [evaluate, Function.comp]
      cases h1 : q (.inr j) with
      | inl b => simp [hp.1 b, readPointer]
      | inr j' => simp [readPointer, evaluate]
  · intro n
    refine ⟨⟨fun b => rfl, fun j k x y hjk hx hy => ?_⟩, ?_⟩
    · simp only [id] at hx hy
      cases hx
      cases hy
      exact hjk
    · funext x j
      rfl
