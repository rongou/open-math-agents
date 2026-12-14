import OMAStatements.S_mo_139549

open OMA.S_mo_139549

namespace OMA.P_mo_139549

lemma exists_plan {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (s : Finset V), Fintype.card V - s.card = n → ∃ vs, Plan G s vs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    by_cases h : ∃ v, Frontier G s v
    · obtain ⟨v, hv⟩ := h
      have hc : (insert v s).card = s.card + 1 := Finset.card_insert_of_notMem hv.1
      have hle : (insert v s).card ≤ Fintype.card V := Finset.card_le_univ _
      obtain ⟨vs, hvs⟩ := ih (Fintype.card V - (insert v s).card) (by omega) (insert v s) rfl
      exact ⟨v :: vs, hv, hvs⟩
    · push_neg at h
      exact ⟨[], h⟩

lemma plan_length {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (start : V) :
    ∀ (vs : List V) (s : Finset V), start ∈ s → Plan G s vs →
      vs.length + s.card = Fintype.card V := by
  intro vs
  induction vs with
  | nil =>
    intro s hs hp
    simp only [List.length_nil, zero_add]
    have : s = Finset.univ := by
      by_contra hne
      obtain ⟨w, hw⟩ : ∃ w, w ∉ s := by
        by_contra hall
        push_neg at hall
        exact hne (Finset.eq_univ_of_forall hall)
      obtain ⟨p⟩ := hG.preconnected start w
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (s : Set V) hs hw
      exact hp d.snd ⟨hd2, d.fst, hd1, d.adj⟩
    rw [this, Finset.card_univ]
  | cons v vs ih =>
    intro s hs hp
    obtain ⟨hf, hp'⟩ := hp
    have := ih (insert v s) (Finset.mem_insert_of_mem hs) hp'
    rw [Finset.card_insert_of_notMem hf.1] at this
    simp only [List.length_cons]
    omega

lemma map_fst (L : List (ℚ × ℕ)) :
    ((L.map (fun (p, n) => (p / 2, 1 + 2 * n))).map Prod.fst).sum = (L.map Prod.fst).sum / 2 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨p, n⟩ := a
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    ring

lemma map_w (L : List (ℚ × ℕ)) :
    ((L.map (fun (p, n) => (p / 2, 1 + 2 * n))).map (fun x : ℚ × ℕ => x.1 * (x.2 : ℚ))).sum
      = (L.map Prod.fst).sum / 2 + (L.map (fun x : ℚ × ℕ => x.1 * (x.2 : ℚ))).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨p, n⟩ := a
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    push_cast
    ring

lemma law_sums {α : Type*} (l : List α) :
    ((law l).map Prod.fst).sum = 1 ∧
    ((law l).map (fun x : ℚ × ℕ => x.1 * (x.2 : ℚ))).sum = (l.length : ℚ) + 1 := by
  induction l with
  | nil => simp [law]
  | cons v vs ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [law, List.map_cons, List.sum_cons, List.length_cons]
    rw [map_fst, map_w, h1, h2]
    push_cast
    constructor <;> ring

end OMA.P_mo_139549

theorem OMA.solution : type_of% @OMA.S_mo_139549.main := by
  intro V _ _ G hG start
  refine ⟨OMA.P_mo_139549.exists_plan G _ {start} rfl, ?_⟩
  intro vs hvs
  have hl := OMA.P_mo_139549.plan_length G hG start vs {start} (Finset.mem_singleton_self _) hvs
  rw [Finset.card_singleton] at hl
  obtain ⟨h1, h2⟩ := OMA.P_mo_139549.law_sums (α := V) vs
  refine ⟨h1, ?_⟩
  rw [h2, ← hl]
  push_cast
  ring
