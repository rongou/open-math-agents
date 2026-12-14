import OMAStatements.S_mo_290014
import Mathlib.Data.Nat.Basic

open OMA.S_mo_290014

private lemma cubic_pad_len_inj {a b : ℕ} (h : a ^ 3 + a = b ^ 3 + b) : a = b := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : a ^ 3 < b ^ 3 := Nat.pow_lt_pow_left hlt (by decide)
    omega
  · have hpow : b ^ 3 < a ^ 3 := Nat.pow_lt_pow_left hgt (by decide)
    omega

private lemma cubic_pad_unique {b₁ b₂ : Bool} {x₁ x₂ : List Bool}
    (hx₁ : 1 ≤ x₁.length) (hx₂ : 1 ≤ x₂.length)
    (heq : List.replicate (x₁.length ^ 3) b₁ ++ x₁ = List.replicate (x₂.length ^ 3) b₂ ++ x₂) :
    b₁ = b₂ ∧ x₁ = x₂ := by
  have hlen : x₁.length ^ 3 + x₁.length = x₂.length ^ 3 + x₂.length := by
    have := congrArg List.length heq
    simpa [List.length_append, List.length_replicate] using this
  have hxlen : x₁.length = x₂.length := cubic_pad_len_inj hlen
  have hx : x₁ = x₂ := by
    have hdrop := congrArg (List.drop (x₁.length ^ 3)) heq
    rw [hxlen] at hdrop
    simpa [List.drop_append, List.length_replicate] using hdrop
  have hpos : 1 ≤ x₁.length ^ 3 := Nat.one_le_pow 3 x₁.length (by omega)
  have hhead := congrArg List.head? heq
  have hl1 : (List.replicate (x₁.length ^ 3) b₁ ++ x₁).head? = some b₁ := by
    cases hk : x₁.length ^ 3 with
    | zero => omega
    | succ m => simp [List.replicate_succ]
  have hl2 : (List.replicate (x₂.length ^ 3) b₂ ++ x₂).head? = some b₂ := by
    cases hk : x₂.length ^ 3 with
    | zero => rw [← hxlen] at hk; omega
    | succ m => simp [List.replicate_succ]
  rw [hl1, hl2] at hhead
  exact ⟨Option.some.inj hhead, hx⟩

private lemma not_both_cubicPad {z : List Bool} (h0 : IsCubicPad false z) (h1 : IsCubicPad true z) :
    False := by
  obtain ⟨x₀, hx₀, hz₀⟩ := h0
  obtain ⟨x₁, hx₁, hz₁⟩ := h1
  have := (cubic_pad_unique hx₀ hx₁ (hz₀.symm.trans hz₁)).1
  cases this

private lemma milovanovF_zeroPad (g : List Bool → Bool) {x : List Bool} (hx : 1 ≤ x.length) :
    milovanovF g (List.replicate (x.length ^ 3) false ++ x) =
      (if g x then [true, true] else [false, false]) ++ x := by
  have h0 : IsCubicPad false (List.replicate (x.length ^ 3) false ++ x) := ⟨x, hx, rfl⟩
  unfold milovanovF
  rw [dif_pos h0]
  have hspec := Classical.choose_spec h0
  have heq : Classical.choose h0 = x := (cubic_pad_unique hspec.1 hx hspec.2.symm).2
  rw [heq]

private lemma milovanovF_onePad (g : List Bool → Bool) {x : List Bool} (hx : 1 ≤ x.length) :
    milovanovF g (List.replicate (x.length ^ 3) true ++ x) =
      (if g x then [false, false] else [true, true]) ++ x := by
  have h1 : IsCubicPad true (List.replicate (x.length ^ 3) true ++ x) := ⟨x, hx, rfl⟩
  have hn0 : ¬ IsCubicPad false (List.replicate (x.length ^ 3) true ++ x) :=
    fun h0 => not_both_cubicPad h0 h1
  unfold milovanovF
  rw [dif_neg hn0, dif_pos h1]
  have hspec := Classical.choose_spec h1
  have heq : Classical.choose h1 = x := (cubic_pad_unique hspec.1 hx hspec.2.symm).2
  rw [heq]

theorem OMA.solution : type_of% @OMA.S_mo_290014.main := by
  intro g
  have hinj : Function.Injective (milovanovF g) := by
    intro z₁ z₂ heq
    unfold milovanovF at heq
    by_cases h0₁ : IsCubicPad false z₁ <;> by_cases h0₂ : IsCubicPad false z₂
    · rw [dif_pos h0₁, dif_pos h0₂] at heq
      have hs₁ := Classical.choose_spec h0₁
      have hs₂ := Classical.choose_spec h0₂
      have hx : Classical.choose h0₁ = Classical.choose h0₂ := by
        have hdrop := congrArg (List.drop 2) heq
        cases hg₁ : g (Classical.choose h0₁) <;> cases hg₂ : g (Classical.choose h0₂) <;>
          simp [hg₁, hg₂] at hdrop <;> exact hdrop
      rw [hs₁.2, hs₂.2, hx]
    · by_cases h1₂ : IsCubicPad true z₂
      · rw [dif_pos h0₁, dif_neg h0₂, dif_pos h1₂] at heq
        have hx : Classical.choose h0₁ = Classical.choose h1₂ := by
          have hdrop := congrArg (List.drop 2) heq
          cases hg₁ : g (Classical.choose h0₁) <;> cases hg₂ : g (Classical.choose h1₂) <;>
            simp [hg₁, hg₂] at hdrop <;> exact hdrop
        rw [hx] at heq
        cases hg : g (Classical.choose h1₂) <;> simp [hg] at heq
      · rw [dif_pos h0₁, dif_neg h0₂, dif_neg h1₂] at heq
        cases hg₁ : g (Classical.choose h0₁) <;> simp [hg₁] at heq
    · by_cases h1₁ : IsCubicPad true z₁
      · rw [dif_neg h0₁, dif_pos h1₁, dif_pos h0₂] at heq
        have hx : Classical.choose h1₁ = Classical.choose h0₂ := by
          have hdrop := congrArg (List.drop 2) heq
          cases hg₁ : g (Classical.choose h1₁) <;> cases hg₂ : g (Classical.choose h0₂) <;>
            simp [hg₁, hg₂] at hdrop <;> exact hdrop
        rw [hx] at heq
        cases hg : g (Classical.choose h0₂) <;> simp [hg] at heq
      · rw [dif_neg h0₁, dif_neg h1₁, dif_pos h0₂] at heq
        cases hg₂ : g (Classical.choose h0₂) <;> simp [hg₂] at heq
    · by_cases h1₁ : IsCubicPad true z₁ <;> by_cases h1₂ : IsCubicPad true z₂
      · rw [dif_neg h0₁, dif_pos h1₁, dif_neg h0₂, dif_pos h1₂] at heq
        have hs₁ := Classical.choose_spec h1₁
        have hs₂ := Classical.choose_spec h1₂
        have hx : Classical.choose h1₁ = Classical.choose h1₂ := by
          have hdrop := congrArg (List.drop 2) heq
          cases hg₁ : g (Classical.choose h1₁) <;> cases hg₂ : g (Classical.choose h1₂) <;>
            simp [hg₁, hg₂] at hdrop <;> exact hdrop
        rw [hs₁.2, hs₂.2, hx]
      · rw [dif_neg h0₁, dif_pos h1₁, dif_neg h0₂, dif_neg h1₂] at heq
        cases hg₁ : g (Classical.choose h1₁) <;> simp [hg₁] at heq
      · rw [dif_neg h0₁, dif_neg h1₁, dif_neg h0₂, dif_pos h1₂] at heq
        cases hg₂ : g (Classical.choose h1₂) <;> simp [hg₂] at heq
      · rw [dif_neg h0₁, dif_neg h1₁, dif_neg h0₂, dif_neg h1₂] at heq
        have hdrop := congrArg (List.drop 2) heq
        simpa using hdrop
  refine ⟨hinj, ?_, ?_⟩
  · intro z
    unfold milovanovF
    by_cases h0 : IsCubicPad false z
    · rw [dif_pos h0]
      have hs := Classical.choose_spec h0
      have hlen_z : z.length = (Classical.choose h0).length ^ 3 + (Classical.choose h0).length := by
        have := congrArg List.length hs.2
        simpa [List.length_append, List.length_replicate] using this
      have hlen_f : ((if g (Classical.choose h0) then [true, true] else [false, false]) ++
          Classical.choose h0).length = (Classical.choose h0).length + 2 := by
        cases g (Classical.choose h0) <;> simp <;> omega
      rw [hlen_z, hlen_f]
      have hpow : (Classical.choose h0).length ^ 3 ≤ ((Classical.choose h0).length + 2) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      omega
    · by_cases h1 : IsCubicPad true z
      · rw [dif_neg h0, dif_pos h1]
        have hs := Classical.choose_spec h1
        have hlen_z : z.length = (Classical.choose h1).length ^ 3 + (Classical.choose h1).length := by
          have := congrArg List.length hs.2
          simpa [List.length_append, List.length_replicate] using this
        have hlen_f : ((if g (Classical.choose h1) then [false, false] else [true, true]) ++
            Classical.choose h1).length = (Classical.choose h1).length + 2 := by
          cases g (Classical.choose h1) <;> simp <;> omega
        rw [hlen_z, hlen_f]
        have hpow : (Classical.choose h1).length ^ 3 ≤ ((Classical.choose h1).length + 2) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
        omega
      · rw [dif_neg h0, dif_neg h1]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
  · intro x hx
    let z₀ : List Bool := List.replicate (x.length ^ 3) (!g x) ++ x
    have hf₀ : milovanovF g z₀ = [true, true] ++ x := by
      dsimp only [z₀]
      cases hgx : g x
      · simp only [Bool.not_false]
        rw [milovanovF_onePad g hx, hgx]
        rfl
      · simp only [Bool.not_true]
        rw [milovanovF_zeroPad g hx, hgx]
        rfl
    have hhead₀ : z₀.head? = some (!g x) := by
      dsimp only [z₀]
      have hpos : 1 ≤ x.length ^ 3 := Nat.one_le_pow 3 x.length (by omega)
      cases hk : x.length ^ 3 with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    refine ⟨z₀, ⟨hf₀, hhead₀⟩, ?_⟩
    intro z hf
    exact hinj (hf.trans hf₀.symm)
