import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1
import Mathlib

/-! Compiled support for the finite n=4,5 cases and the extreme-edge case.
The shared `inPair` and `bstar` machinery follows @dynamicwebpaige's checked parent reduction. -/
namespace OMA.SendovH2R2Support

section Helpers

private def inPair (M x t : ℕ) : Bool :=
  decide (t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M])

private lemma inPair_iff (M x t : ℕ) :
    inPair M x t = true ↔ t ≡ x [MOD 2 * M] ∨ t ≡ x + 1 [MOD 2 * M] := by
  simp [inPair]

private lemma inPair_add_period (M x t : ℕ) : inPair M x (t + 2 * M) = inPair M x t := by
  simp only [inPair]
  have h : t + 2 * M ≡ t [MOD 2 * M] := by simp [Nat.ModEq]
  exact decide_eq_decide.mpr ⟨fun ht => ht.imp h.symm.trans h.symm.trans,
    fun ht => ht.imp h.trans h.trans⟩

private lemma inPair_mod (M x t₁ t₂ : ℕ) (h : t₁ % (2 * M) = t₂ % (2 * M)) :
    inPair M x t₁ = inPair M x t₂ := by
  simp only [inPair]
  apply decide_eq_decide.mpr
  simp only [Nat.ModEq, h]

private lemma inPair_shift (M x t : ℕ) : inPair M (x + M) (t + M) = inPair M x t := by
  simp only [inPair]
  refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | h
    · exact Or.inl (Nat.ModEq.add_right_cancel' M h)
    · rw [show x + M + 1 = x + 1 + M by omega] at h
      exact Or.inr (Nat.ModEq.add_right_cancel' M h)
  · rcases h with h | h
    · exact Or.inl (h.add_right M)
    · rw [show x + M + 1 = x + 1 + M by omega]
      exact Or.inr (h.add_right M)

private lemma inPair_shift_left (M x t : ℕ) : inPair M (x + M) t = inPair M x (t + M) := by
  rw [← inPair_add_period M (x + M) t, show t + 2 * M = t + M + M by omega, inPair_shift]

private lemma inPair_self (M x : ℕ) : inPair M x x = true ∧ inPair M x (x + 1) = true :=
  ⟨(inPair_iff M x x).mpr (Or.inl rfl), (inPair_iff M x (x + 1)).mpr (Or.inr rfl)⟩

private lemma inPair_step (M x s : ℕ) (hs : 1 ≤ s) (hin : inPair M x s = true) :
    inPair M x (s - 1) = true ∨ inPair M x (s + 1) = true := by
  simp only [inPair_iff] at hin ⊢
  rcases hin with h | h
  · right; right; exact h.add_right 1
  · left; left
    have h' : s - 1 + 1 ≡ x + 1 [MOD 2 * M] := by simpa [Nat.sub_add_cancel hs] using h
    exact Nat.ModEq.add_right_cancel' 1 h'

private lemma inPair_disjoint_same (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M y t = true) :
    x = y ∨ x + 1 = y ∨ y + 1 = x := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : y % (2 * M) = y := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + 1) % (2 * M) = y + 1 := Nat.mod_eq_of_lt (by omega)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have := h1.symm.trans h2 <;> simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this <;> omega

private lemma inPair_disjoint_opp (M x y t : ℕ) (hx : x < M) (hy : y < M)
    (h1 : inPair M x t = true) (h2 : inPair M (y + M) t = true) :
    (x = 0 ∧ y = M - 1) ∨ (x = M - 1 ∧ y = 0) := by
  rw [inPair_iff] at h1 h2
  have hm1 : x % (2 * M) = x := Nat.mod_eq_of_lt (by omega)
  have hm2 : (x + 1) % (2 * M) = x + 1 := Nat.mod_eq_of_lt (by omega)
  have hn1 : (y + M) % (2 * M) = y + M := Nat.mod_eq_of_lt (by omega)
  have hn2 : (y + M + 1) % (2 * M) = if y + 1 = M then 0 else y + M + 1 := by
    by_cases hy1 : y + 1 = M
    · rw [if_pos hy1, show y + M + 1 = 2 * M by omega, Nat.mod_self]
    · rw [if_neg hy1, Nat.mod_eq_of_lt (by omega)]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (have := h1.symm.trans h2
     simp only [Nat.ModEq, hm1, hm2, hn1, hn2] at this
     try split_ifs at this) <;>
    omega

open Classical in
private noncomputable def forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    Option Bool :=
  if ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true then some false
  else if ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true then some true
  else if ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true then some true
  else if ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true then some false
  else none

private lemma forced_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    forced M N a j (t + 2 * M) = forced M N a j t := by
  simp [forced, inPair_add_period]

private lemma no_p1_p2 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) : False := by
  rcases h1 with ⟨i, hij, hi⟩
  rcases h2 with ⟨k, hjk, hk⟩
  have hd := inPair_disjoint_same M (a i j).val (a j k).val t (a i j).isLt (a j k).isLt hi hk
  have hn := hNZ i j k hij hjk
  omega

private lemma no_p1_p3 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h1 : ∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true)
    (h3 : ∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) : False := by
  rcases h1 with ⟨i1, hi1, h1'⟩
  rcases h3 with ⟨i2, hi2, h3'⟩
  rcases inPair_disjoint_opp M (a i1 j).val (a i2 j).val t (a i1 j).isLt (a i2 j).isLt h1' h3' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAL i1 i2 j hi1 hi2 ⟨ha, hb⟩
  · exact hWAL i2 i1 j hi2 hi1 ⟨hb, ha⟩

private lemma no_p2_p4 {M N : ℕ} {a : Fin N → Fin N → Fin M}
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    {j : Fin N} {t : ℕ}
    (h2 : ∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true)
    (h4 : ∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) : False := by
  rcases h2 with ⟨k1, hk1, h2'⟩
  rcases h4 with ⟨k2, hk2, h4'⟩
  rcases inPair_disjoint_opp M (a j k1).val (a j k2).val t (a j k1).isLt (a j k2).isLt h2' h4' with
    ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hWAR j k1 k2 hk1 hk2 ⟨ha, hb⟩
  · exact hWAR j k2 k1 hk2 hk1 ⟨hb, ha⟩

private lemma forced_false_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some false ↔
      (∃ i : Fin N, i < j ∧ inPair M (a i j).val t = true) ∨
      (∃ k : Fin N, j < k ∧ inPair M ((a j k).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp [h1]
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ hc h2, fun hc => no_p2_p4 hWAR h2 hc⟩
  · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_or]
    refine ⟨fun hc => absurd hc h1, ?_⟩
    rintro ⟨k, hjk, hk⟩
    rcases h3 with ⟨i, hij, hi⟩
    rw [inPair_shift_left] at hi hk
    exact no_p1_p2 hNZ ⟨i, hij, hi⟩ ⟨k, hjk, hk⟩
  · simp [h4]
  · simp [h1, h4]

private lemma forced_true_iff (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j t = some true ↔
      (∃ k : Fin N, j < k ∧ inPair M (a j k).val t = true) ∨
      (∃ i : Fin N, i < j ∧ inPair M ((a i j).val + M) t = true) := by
  classical
  unfold forced
  split_ifs with h1 h2 h3 h4
  · simp only [Option.some.injEq, Bool.false_eq_true, false_iff, not_or]
    exact ⟨fun hc => no_p1_p2 hNZ h1 hc, fun hc => no_p1_p3 hWAL h1 hc⟩
  · simp [h2]
  · simp [h3]
  · simp [h2, h3]
  · simp [h2, h3]

private lemma forced_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (t : ℕ) :
    forced M N a j (t + M) = (forced M N a j t).map not := by
  cases h : forced M N a j t with
  | none =>
    by_contra hne
    cases h' : forced M N a j (t + M) with
    | none => simp [h'] at hne
    | some b =>
      cases b
      · rw [forced_false_iff M N a hNZ hWAR] at h'
        have ht : forced M N a j t = some true := by
          rw [forced_true_iff M N a hNZ hWAL]
          rcases h' with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
          · right; exact ⟨i, hij, by rwa [inPair_shift_left]⟩
          · left; exact ⟨k, hjk, by rwa [← inPair_shift]⟩
        simp [h] at ht
      · rw [forced_true_iff M N a hNZ hWAL] at h'
        have ht : forced M N a j t = some false := by
          rw [forced_false_iff M N a hNZ hWAR]
          rcases h' with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
          · right; exact ⟨k, hjk, by rwa [inPair_shift_left]⟩
          · left; exact ⟨i, hij, by rwa [← inPair_shift]⟩
        simp [h] at ht
  | some b =>
    cases b
    · rw [forced_false_iff M N a hNZ hWAR] at h
      simp only [Option.map_some, Bool.not_false]
      rw [forced_true_iff M N a hNZ hWAL]
      rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
      · right; exact ⟨i, hij, by rwa [inPair_shift]⟩
      · left; exact ⟨k, hjk, by rwa [← inPair_shift_left]⟩
    · rw [forced_true_iff M N a hNZ hWAL] at h
      simp only [Option.map_some, Bool.not_true]
      rw [forced_false_iff M N a hNZ hWAR]
      rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
      · right; exact ⟨k, hjk, by rwa [inPair_shift]⟩
      · left; exact ⟨i, hij, by rwa [← inPair_shift_left]⟩

private lemma forced_pair (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (j : Fin N) (s : ℕ) (hs : 1 ≤ s) (b : Bool) (h : forced M N a j s = some b) :
    forced M N a j (s - 1) = some b ∨ forced M N a j (s + 1) = some b := by
  cases b
  · simp only [forced_false_iff M N a hNZ hWAR] at h ⊢
    rcases h with ⟨i, hij, hi⟩ | ⟨k, hjk, hk⟩
    · rcases inPair_step M (a i j).val s hs hi with hpre | hsuc
      · left; left; exact ⟨i, hij, hpre⟩
      · right; left; exact ⟨i, hij, hsuc⟩
    · rcases inPair_step M ((a j k).val + M) s hs hk with hpre | hsuc
      · left; right; exact ⟨k, hjk, hpre⟩
      · right; right; exact ⟨k, hjk, hsuc⟩
  · simp only [forced_true_iff M N a hNZ hWAL] at h ⊢
    rcases h with ⟨k, hjk, hk⟩ | ⟨i, hij, hi⟩
    · rcases inPair_step M (a j k).val s hs hk with hpre | hsuc
      · left; left; exact ⟨k, hjk, hpre⟩
      · right; left; exact ⟨k, hjk, hsuc⟩
    · rcases inPair_step M ((a i j).val + M) s hs hi with hpre | hsuc
      · left; right; exact ⟨i, hij, hpre⟩
      · right; right; exact ⟨i, hij, hsuc⟩

private def walk (f : ℕ → Option Bool) : ℕ → ℕ → Option Bool
  | _, 0 => none
  | s, k + 1 => match f s with
    | some b => some b
    | none => walk f (s - 1) k

private lemma walk_mono (f : ℕ → Option Bool) (k s : ℕ) (b : Bool)
    (h : walk f s k = some b) : walk f s (k + 1) = some b := by
  induction k generalizing s with
  | zero => simp [walk] at h
  | succ k ih =>
    unfold walk at h ⊢
    cases hs : f s with
    | some b' => simp [hs] at h ⊢; exact h
    | none => simp [hs] at h ⊢; exact ih (s - 1) h

private lemma walk_eq_pred (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (hnone : f s = none) (hw : walk f s k = some b) : walk f (s - 1) k = some b := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold walk at hw
    rw [hnone] at hw
    exact walk_mono f k' (s - 1) b hw

private lemma walk_period (f : ℕ → Option Bool) (P : ℕ)
    (hf : ∀ x, f (x + P) = f x) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + P) k = walk f s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + P - 1 = (s - 1) + P := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_antipodal (f : ℕ → Option Bool) (M : ℕ)
    (hf : ∀ x, f (x + M) = (f x).map not) (k s : ℕ) (hs : k ≤ s) :
    walk f (s + M) k = (walk f s k).map not := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    unfold walk
    rw [hf s]
    cases hs' : f s with
    | some b => rfl
    | none =>
      have hsub : s + M - 1 = (s - 1) + M := by omega
      rw [hsub]
      exact ih (s - 1) (by omega)

private lemma walk_of_self (f : ℕ → Option Bool) (k s : ℕ) (hk : 0 < k) (b : Bool)
    (h : f s = some b) : walk f s k = some b := by
  cases k with
  | zero => omega
  | succ k' => simp [walk, h]

private noncomputable def bstar (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) : Bool :=
  match walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => b
  | none => decide (t % (2 * M) < M)

private lemma bstar_period (M N : ℕ) (a : Fin N → Fin N → Fin M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + 2 * M) = bstar M N a j t := by
  unfold bstar
  rw [show t + 2 * M + 2 * M = (t + 2 * M) + 2 * M by omega]
  rw [walk_period (forced M N a j) (2 * M) (forced_period M N a j) (2 * M) (t + 2 * M) (by omega)]
  simp

private lemma bstar_antipodal (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (j : Fin N) (t : ℕ) :
    bstar M N a j (t + M) = !(bstar M N a j t) := by
  unfold bstar
  rw [show t + M + 2 * M = (t + 2 * M) + M by omega]
  rw [walk_antipodal (forced M N a j) M (forced_antipodal M N a hNZ hWAR hWAL j) (2 * M) (t + 2 * M) (by omega)]
  cases hw : walk (forced M N a j) (t + 2 * M) (2 * M) with
  | some b => rfl
  | none =>
    simp only [Option.map_none]
    have hlt := Nat.mod_lt t (by omega : 0 < 2 * M)
    have hm : (t + M) % (2 * M) = if t % (2 * M) < M then t % (2 * M) + M else t % (2 * M) - M := by
      rw [Nat.add_mod]
      have hMmod : M % (2 * M) = M := Nat.mod_eq_of_lt (by omega)
      rw [hMmod]
      split_ifs with hc
      · exact Nat.mod_eq_of_lt (by omega)
      · have h1 : t % (2 * M) + M = (t % (2 * M) - M) + 2 * M := by omega
        rw [h1, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hm]
    by_cases h1 : t % (2 * M) < M
    · simp [h1, show ¬ (t % (2 * M) + M < M) by omega]
    · simp [h1, show t % (2 * M) - M < M by omega]

private lemma bstar_of_forced (M N : ℕ) (a : Fin N → Fin N → Fin M) (hM : 0 < M)
    (j : Fin N) (t : ℕ) (b : Bool) (hf : forced M N a j t = some b) :
    bstar M N a j t = b := by
  unfold bstar
  have hf2 : forced M N a j (t + 2 * M) = some b := by rw [forced_period]; exact hf
  rw [walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hf2]

private lemma bstar_left (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a i (a i j).val = true ∧ bstar M N a i ((a i j).val + 1) = true := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_true_iff M N a hNZ hWAL]
    exact Or.inl ⟨j, hij, hs.2⟩

private lemma bstar_right (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hM : 0 < M) {i j : Fin N} (hij : i < j) :
    bstar M N a j (a i j).val = false ∧ bstar M N a j ((a i j).val + 1) = false := by
  have hs := inPair_self M (a i j).val
  constructor
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.1⟩
  · apply bstar_of_forced M N a hM
    rw [forced_false_iff M N a hNZ hWAR]
    exact Or.inl ⟨i, hij, hs.2⟩

private lemma bstar_no_island (M N : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 2 ≤ M) (j : Fin N) (t : ℕ)
    (hflip : bstar M N a j t ≠ bstar M N a j (t + 1)) :
    bstar M N a j (t + 1) = bstar M N a j (t + 2) := by
  have h1 : bstar M N a j (t + 1) = bstar M N a j (t + 1) := rfl
  -- Check walk at (t + 1 + 2*M)
  unfold bstar at hflip ⊢
  cases hw : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) with
  | none =>
    -- If walk is none at t+1+2M, could it be some at t+2M?
    -- Actually walk=none at s means forced(s)=none, forced(s-1)=none, ..., forced(s-2M+1)=none => forced is identically none!
    have hnone_all : ∀ d < 2 * M, forced M N a j (t + 1 + 2 * M - d) = none := by
      intro d hd
      by_contra hne
      cases hfd : forced M N a j (t + 1 + 2 * M - d) with
      | none => exact hne hfd
      | some b =>
        have hstep : ∀ m ≤ d, ∃ bm, walk (forced M N a j) (t + 1 + 2 * M - (d - m)) (m + 1) = some bm := by
          intro m hm
          induction m with
          | zero =>
            simp only [Nat.sub_zero]
            exact ⟨b, by simp [walk, hfd]⟩
          | succ m ih =>
            rcases ih (by omega) with ⟨bm, hbm⟩
            have hlt : t + 1 + 2 * M - (d - m) = (t + 1 + 2 * M - (d - (m + 1))) - 1 := by omega
            cases hfcur : forced M N a j (t + 1 + 2 * M - (d - (m + 1))) with
            | some b' => exact ⟨b', by simp [walk, hfcur]⟩
            | none =>
              refine ⟨bm, ?_⟩
              unfold walk
              rw [hfcur, ← hlt]
              exact hbm
        rcases hstep d (le_refl d) with ⟨bm, hbm⟩
        simp only [Nat.sub_self, Nat.sub_zero] at hbm
        have hle : d + 1 ≤ 2 * M := by omega
        have hreach : ∀ k, d + 1 ≤ k → walk (forced M N a j) (t + 1 + 2 * M) k = some bm := by
          intro k hk
          induction k with
          | zero => omega
          | succ k ihk =>
            by_cases heq : d + 1 = k + 1
            · have hkd : k = d := by omega
              subst hkd
              exact hbm
            · exact walk_mono _ k _ bm (ihk (by omega))
        rw [hreach (2 * M) hle] at hw
        simp at hw
    -- Since forced is 2M-periodic and none on 2M consecutive integers, forced is none everywhere!
    have hnone_t : walk (forced M N a j) (t + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt : walk (forced M N a j) (t + 2 * M) (2 * M) with
      | none => exact hne hwt
      | some b =>
        have hex : ∃ d < 2 * M, (forced M N a j (t + 2 * M - d)).isSome := by
          have : ∀ k s, (walk (forced M N a j) s k).isSome → ∃ d < k, (forced M N a j (s - d)).isSome := by
            intro k
            induction k with
            | zero => intro s hs; simp [walk] at hs
            | succ k ih =>
              intro s hs
              unfold walk at hs
              cases hfs : forced M N a j s with
              | some b' => exact ⟨0, by omega, by simp [hfs]⟩
              | none =>
                rw [hfs] at hs
                rcases ih (s - 1) hs with ⟨d, hd, hfd⟩
                exact ⟨d + 1, by omega, by rwa [show s - (d + 1) = s - 1 - d by omega]⟩
          exact this (2 * M) (t + 2 * M) (by simp [hwt])
        rcases hex with ⟨d, hd, hfd⟩
        cases hval : forced M N a j (t + 2 * M - d) with
        | none => simp [hval] at hfd
        | some b' =>
          have h0 := hnone_all (d + 1)
          by_cases hd1 : d + 1 < 2 * M
          · have heq : t + 1 + 2 * M - (d + 1) = t + 2 * M - d := by omega
            rw [heq, hval] at h0
            specialize h0 hd1
            simp at h0
          · have hdM : d = 2 * M - 1 := by omega
            have hper : forced M N a j (t + 1 + 2 * M - 0) = forced M N a j (t + 2 * M - d) := by
              rw [hdM, show t + 1 + 2 * M - 0 = (t + 2 * M - (2 * M - 1)) + 2 * M by omega, forced_period]
            have h00 := hnone_all 0 (by omega)
            rw [hper, hval] at h00
            simp at h00
    have hnone_t2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) = none := by
      by_contra hne
      cases hwt2 : walk (forced M N a j) (t + 2 + 2 * M) (2 * M) with
      | none => exact hne hwt2
      | some b =>
        have hf_all_none : ∀ s, forced M N a j s = none := by
          intro s
          have hmod : s % (2 * M) < 2 * M := Nat.mod_lt s (by omega)
          have hrange : ∃ d < 2 * M, (t + 1 + 2 * M - d) % (2 * M) = s % (2 * M) := by
            let r1 := (t + 1) % (2 * M)
            let r2 := s % (2 * M)
            have hr1_lt : r1 < 2 * M := Nat.mod_lt (t + 1) (by omega)
            have hr2_lt : r2 < 2 * M := Nat.mod_lt s (by omega)
            have hr1_le : r1 ≤ t + 1 := Nat.mod_le (t + 1) (2 * M)
            have hdiv : t + 1 = (t + 1) / (2 * M) * (2 * M) + r1 := by
              rw [mul_comm]
              exact (Nat.div_add_mod (t + 1) (2 * M)).symm
            by_cases hle : r2 ≤ r1
            · refine ⟨r1 - r2, by omega, ?_⟩
              have hmul_eq : ((t + 1) / (2 * M) + 1) * (2 * M) = (t + 1) / (2 * M) * (2 * M) + 2 * M := by ring
              have hfull : t + 1 + 2 * M - (r1 - r2) = ((t + 1) / (2 * M) + 1) * (2 * M) + r2 := by
                rw [hmul_eq]; omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
            · refine ⟨2 * M + r1 - r2, by omega, ?_⟩
              have hfull : t + 1 + 2 * M - (2 * M + r1 - r2) = ((t + 1) / (2 * M)) * (2 * M) + r2 := by omega
              rw [hfull, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hmod]
          rcases hrange with ⟨d, hd, hmod_eq⟩
          have hmod_fn : ∀ x y, x % (2 * M) = y % (2 * M) → forced M N a j x = forced M N a j y := by
            intro x y hxy
            unfold forced
            simp only [inPair_mod M _ x y hxy]
          rw [← hmod_fn _ _ hmod_eq]
          exact hnone_all d hd
        have : ∀ k s, walk (forced M N a j) s k = none := by
          intro k
          induction k with
          | zero => intro s; rfl
          | succ k ih => intro s; simp [walk, hf_all_none s, ih]
        rw [this] at hwt2
        simp at hwt2
    rw [hw, hnone_t] at hflip
    rw [hnone_t2]
    set r := t % (2 * M)
    have hr_lt : r < 2 * M := Nat.mod_lt t (by omega)
    have hmod1 : (t + 1) % (2 * M) = (r + 1) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
    have hmod2 : (t + 2) % (2 * M) = (r + 2) % (2 * M) := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < 2 * M)]
    dsimp only at hflip ⊢
    simp only [ne_eq, decide_eq_decide] at hflip ⊢
    rw [hmod1] at hflip ⊢
    rw [hmod2]
    rcases lt_trichotomy (r + 1) M with hlt | heq | hgt
    · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm1] at hflip
      exact absurd (iff_of_true (by omega) (by omega)) hflip
    · have hm1 : (r + 1) % (2 * M) = M := by rw [heq, Nat.mod_eq_of_lt (by omega)]
      have hm2 : (r + 2) % (2 * M) = M + 1 := by
        rw [show r + 2 = M + 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hm1, hm2]
      exact ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    · by_cases htop : r + 1 = 2 * M
      · have hm1 : (r + 1) % (2 * M) = 0 := by rw [htop, Nat.mod_self]
        have hm2 : (r + 2) % (2 * M) = 1 := by
          rw [show r + 2 = 1 + 2 * M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm1, hm2]
        exact ⟨fun _ => by omega, fun _ => by omega⟩
      · have hm1 : (r + 1) % (2 * M) = r + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hm1] at hflip
        exact absurd (iff_of_false (by omega) (by omega)) hflip
  | some b =>
    have hft1 : forced M N a j (t + 1 + 2 * M) = some b := by
      by_contra hne
      cases hfc : forced M N a j (t + 1 + 2 * M) with
      | some b' =>
        have hws : walk (forced M N a j) (t + 1 + 2 * M) (2 * M) = some b' :=
          walk_of_self _ (2 * M) _ (by omega) b' hfc
        rw [hws] at hw
        injection hw with hbb
        rw [hbb] at hfc
        exact hne hfc
      | none =>
        have hpred := walk_eq_pred (forced M N a j) (2 * M) (t + 1 + 2 * M) (by omega) b hfc hw
        rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpred
        rw [hpred, hw] at hflip
        exact hflip rfl
    have hpair := forced_pair M N a hNZ hWAR hWAL j (t + 1 + 2 * M) (by omega) b hft1
    rcases hpair with hpre | hsuc
    · rw [show t + 1 + 2 * M - 1 = t + 2 * M by omega] at hpre
      have hwt := walk_of_self (forced M N a j) (2 * M) (t + 2 * M) (by omega) b hpre
      rw [hwt, hw] at hflip
      exact False.elim (hflip rfl)
    · rw [show t + 1 + 2 * M + 1 = t + 2 + 2 * M by omega] at hsuc
      have hwt2 := walk_of_self (forced M N a j) (2 * M) (t + 2 + 2 * M) (by omega) b hsuc
      rw [hwt2]

private lemma card_le_two_pow_of_sep (M N d off : ℕ) (a : Fin N → Fin N → Fin M)
    (hNZ : ∀ i j k : Fin N, i < j → j < k → (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ → ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j → ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1))
    (hM : 0 < M) (S : Finset (Fin N))
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i < j →
      ∃ k : Fin d, off + 2 * k.val = (a i j).val ∨ off + 2 * k.val = (a i j).val + 1) :
    S.card ≤ 2 ^ d := by
  let f : Fin N → (Fin d → Bool) := fun j k => bstar M N a j (off + 2 * k.val)
  have hinj : Set.InjOn f S := by
    intro x hx y hy hxy
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases hsep x hx y hy hlt with ⟨k, hk | hk⟩
      · have h1 := (bstar_left M N a hNZ hWAL hM hlt).1
        have h2 := (bstar_right M N a hNZ hWAR hM hlt).1
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
      · have h1 := (bstar_left M N a hNZ hWAL hM hlt).2
        have h2 := (bstar_right M N a hNZ hWAR hM hlt).2
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
    · rcases hsep y hy x hx hgt with ⟨k, hk | hk⟩
      · have h1 := (bstar_left M N a hNZ hWAL hM hgt).1
        have h2 := (bstar_right M N a hNZ hWAR hM hgt).1
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
      · have h1 := (bstar_left M N a hNZ hWAL hM hgt).2
        have h2 := (bstar_right M N a hNZ hWAR hM hgt).2
        have hk' := congr_fun hxy k
        simp only [f, hk] at hk'
        rw [h1, h2] at hk'
        simp at hk'
  have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

/-- A boundary edge with an extreme label forces the claimed vertex bound. -/
theorem boundary_edge_bound {n N : ℕ} (hn : 4 ≤ n) (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (hedge : (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 0 ∨
      (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 2 * n - 2) :
    N ≤ 2 + 2 ^ (n - 1) := by
  let M := 2 * n - 1
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨N - 1, by omega⟩
  have hpq : p < q := by
    change 0 < N - 1
    omega
  have hM0 : 0 < M := by dsimp [M]; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = M - 1) := by
    intro j k₁ k₂ hj₁ hj₂
    rw [show M - 1 = 2 * n - 2 by dsimp [M]; omega]
    exact hWAR j k₁ k₂ hj₁ hj₂
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = M - 1) := by
    intro i₁ i₂ j hi₁ hi₂
    rw [show M - 1 = 2 * n - 2 by dsimp [M]; omega]
    exact hWAL i₁ i₂ j hi₁ hi₂
  have hedge' : (a p q : ℕ) = 0 ∨ (a p q : ℕ) = M - 1 := by
    rcases hedge with h0 | hmax
    · left
      simpa [p, q] using h0
    · right
      have hm : M - 1 = 2 * n - 2 := by dsimp [M]; omega
      rw [hm]
      simpa [p, q] using hmax
  let I : Finset (Fin N) := Finset.univ.filter (fun v => p < v ∧ v < q)
  let L : Finset (Fin N) := I.filter (fun v => (a p v : ℕ) = (a p q : ℕ))
  let R : Finset (Fin N) := I.filter (fun v => (a v q : ℕ) = (a p q : ℕ))
  have getL : ∀ v, v ∈ L → p < v ∧ v < q ∧ (a p v : ℕ) = (a p q : ℕ) := by
    intro v hv
    have hv' : v ∈ I ∧ (a p v : ℕ) = (a p q : ℕ) := by
      simpa only [L, Finset.mem_filter] using hv
    have hvI : p < v ∧ v < q := by
      simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hv'.1
    exact ⟨hvI.1, hvI.2, hv'.2⟩
  have getR : ∀ v, v ∈ R → p < v ∧ v < q ∧ (a v q : ℕ) = (a p q : ℕ) := by
    intro v hv
    have hv' : v ∈ I ∧ (a v q : ℕ) = (a p q : ℕ) := by
      simpa only [R, Finset.mem_filter] using hv
    have hvI : p < v ∧ v < q := by
      simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hv'.1
    exact ⟨hvI.1, hvI.2, hv'.2⟩
  have hside : ∀ v, p < v → v < q → v ∈ I → v ∈ L ∨ v ∈ R := by
    intro v hpv hvq hvI
    have ht := hTB p v q hpv hvq
    have htval : (a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∨
        (a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) := by
      rcases ht with h | h
      · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases htval with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rcases hedge' with he0 | heM
      · have hlabel : (a p v : ℕ) = (a p q : ℕ) := by omega
        left
        simpa only [L, Finset.mem_filter] using And.intro hvI hlabel
      · have hlabel : (a v q : ℕ) = (a p q : ℕ) := by
          have hlt : (a v q : ℕ) < M := (a v q).isLt
          omega
        right
        simpa only [R, Finset.mem_filter] using And.intro hvI hlabel
    · rcases hedge' with he0 | heM
      · have hlabel : (a v q : ℕ) = (a p q : ℕ) := by omega
        right
        simpa only [R, Finset.mem_filter] using And.intro hvI hlabel
      · have hlabel : (a p v : ℕ) = (a p q : ℕ) := by
          have hlt : (a p v : ℕ) < M := (a p v).isLt
          omega
        left
        simpa only [L, Finset.mem_filter] using And.intro hvI hlabel
  have hcover : (Finset.univ : Finset (Fin N)) ⊆ insert p (insert q (L ∪ R)) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_union]
    by_cases hvp : v = p
    · exact Or.inl hvp
    · by_cases hvq : v = q
      · exact Or.inr (Or.inl hvq)
      · have hpv : p < v := by
          change 0 < v.val
          have hv0 : v.val ≠ 0 := by
            intro hz
            apply hvp
            apply Fin.ext
            simp [p, hz]
          omega
        have hvq' : v < q := by
          change v.val < N - 1
          have hvlast : v.val ≠ N - 1 := by
            intro hz
            apply hvq
            apply Fin.ext
            simp [q, hz]
          omega
        have hvI : v ∈ I := by
          simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpv, hvq'⟩
        rcases hside v hpv hvq' hvI with hL | hR
        · exact Or.inr (Or.inr (Or.inl hL))
        · exact Or.inr (Or.inr (Or.inr hR))
  have hdisjoint : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro v hvL hvR
    rcases getL v hvL with ⟨hpv, hvq, hL⟩
    rcases getR v hvR with ⟨_, _, hR⟩
    rcases hNZ p v q hpv hvq with h | h
    · rcases hedge' with he0 | heM <;> omega
    · rcases hedge' with he0 | heM <;> omega
  have hLpair : ∀ i, i ∈ L → ∀ j, j ∈ L → i < j →
      ((a p q : ℕ) = 0 ∧ 2 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 2) ∨
      ((a p q : ℕ) = M - 1 ∧ 1 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 3) := by
    intro i hi j hj hij
    rcases getL i hi with ⟨hpi, _, hei⟩
    rcases getL j hj with ⟨hpj, _, hej⟩
    have hnz := hNZ p i j hpi hij
    rcases hedge' with he0 | heM
    · have hlow : 2 ≤ (a i j : ℕ) := by omega
      have hhigh : (a i j : ℕ) ≤ M - 2 := by
        by_contra hbad
        have heq : (a i j : ℕ) = M - 1 := by omega
        exact hWAL' p i j hpj hij ⟨by omega, heq⟩
      exact Or.inl ⟨he0, hlow, hhigh⟩
    · have hhigh : (a i j : ℕ) ≤ M - 3 := by
        have hlt : (a i j : ℕ) < M := (a i j).isLt
        omega
      have hlow : 1 ≤ (a i j : ℕ) := by
        by_contra hbad
        have heq : (a i j : ℕ) = 0 := by omega
        exact hWAL' i p j hij hpj ⟨heq, by omega⟩
      exact Or.inr ⟨heM, hlow, hhigh⟩
  have hRpair : ∀ i, i ∈ R → ∀ j, j ∈ R → i < j →
      ((a p q : ℕ) = 0 ∧ 2 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 2) ∨
      ((a p q : ℕ) = M - 1 ∧ 1 ≤ (a i j : ℕ) ∧ (a i j : ℕ) ≤ M - 3) := by
    intro i hi j hj hij
    rcases getR i hi with ⟨_, hiq, hei⟩
    rcases getR j hj with ⟨_, hjq, hej⟩
    have hnz := hNZ i j q hij hjq
    rcases hedge' with he0 | heM
    · have hlow : 2 ≤ (a i j : ℕ) := by omega
      have hhigh : (a i j : ℕ) ≤ M - 2 := by
        by_contra hbad
        have heq : (a i j : ℕ) = M - 1 := by omega
        exact hWAR' i q j hiq hij ⟨by omega, heq⟩
      exact Or.inl ⟨he0, hlow, hhigh⟩
    · have hhigh : (a i j : ℕ) ≤ M - 3 := by
        have hlt : (a i j : ℕ) < M := (a i j).isLt
        omega
      have hlow : 1 ≤ (a i j : ℕ) := by
        by_contra hbad
        have heq : (a i j : ℕ) = 0 := by omega
        exact hWAR' i j q hij hiq ⟨heq, by omega⟩
      exact Or.inr ⟨heM, hlow, hhigh⟩
  have hM0' : 0 < M := by dsimp [M]; omega
  have hLcard : L.card ≤ 2 ^ (n - 2) := by
    rcases hedge' with he0 | heM
    · apply card_le_two_pow_of_sep M N (n - 2) 3 a hNZ hWAR' hWAL' hM0' L
      intro i hi j hj hij
      rcases hLpair i hi j hj hij with ⟨_, hlo, hhi⟩ | ⟨heq, _, _⟩
      · refine ⟨⟨((a i j : ℕ) - 2) / 2, by omega⟩, ?_⟩
        dsimp
        omega
      · omega
    · apply card_le_two_pow_of_sep M N (n - 2) 2 a hNZ hWAR' hWAL' hM0' L
      intro i hi j hj hij
      rcases hLpair i hi j hj hij with ⟨heq, _, _⟩ | ⟨_, hlo, hhi⟩
      · omega
      · refine ⟨⟨((a i j : ℕ) - 1) / 2, by omega⟩, ?_⟩
        dsimp
        omega
  have hRcard : R.card ≤ 2 ^ (n - 2) := by
    rcases hedge' with he0 | heM
    · apply card_le_two_pow_of_sep M N (n - 2) 3 a hNZ hWAR' hWAL' hM0' R
      intro i hi j hj hij
      rcases hRpair i hi j hj hij with ⟨_, hlo, hhi⟩ | ⟨heq, _, _⟩
      · refine ⟨⟨((a i j : ℕ) - 2) / 2, by omega⟩, ?_⟩
        dsimp
        omega
      · omega
    · apply card_le_two_pow_of_sep M N (n - 2) 2 a hNZ hWAR' hWAL' hM0' R
      intro i hi j hj hij
      rcases hRpair i hi j hj hij with ⟨heq, _, _⟩ | ⟨_, hlo, hhi⟩
      · omega
      · refine ⟨⟨((a i j : ℕ) - 1) / 2, by omega⟩, ?_⟩
        dsimp
        omega
  have hcard : N ≤ (insert p (insert q (L ∪ R))).card := by
    have hh := Finset.card_le_card hcover
    simpa using hh
  have hcard' : N ≤ 2 + L.card + R.card := by
    have hq : (insert q (L ∪ R)).card ≤ (L ∪ R).card + 1 := Finset.card_insert_le q (L ∪ R)
    have hp : (insert p (insert q (L ∪ R))).card ≤ (insert q (L ∪ R)).card + 1 :=
      Finset.card_insert_le p (insert q (L ∪ R))
    have hu : (L ∪ R).card ≤ L.card + R.card := Finset.card_union_le L R
    omega
  have hpow : 2 ^ (n - 2) + 2 ^ (n - 2) = 2 ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
    omega
  omega

/-- The extreme-edge case therefore gives the target H2 inequality. -/
theorem H2_boundary_branch {n N : ℕ} (hn : 4 ≤ n) (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (hedge : (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 0 ∨
      (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 2 * n - 2) :
    N ≤ 2 ^ (n - 1) + 2 ^ (n - 3) := by
  have hb := boundary_edge_bound hn hN a hTB hNZ hWAR hWAL hedge
  have hpow : 2 ≤ 2 ^ (n - 3) := by
    rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
    have hp : 0 < 2 ^ (n - 4) := by positivity
    omega
  omega

/-- In a counterexample to H2, the endpoint label is strictly interior. -/
theorem H2_counterexample_endpoint_interior {n N : ℕ} (hn : 4 ≤ n) (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2))
    (hlarge : 2 ^ (n - 1) + 2 ^ (n - 3) < N) :
    1 ≤ (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) ∧
      (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) ≤ 2 * n - 3 := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨N - 1, by omega⟩
  have hnot : ¬((a p q : ℕ) = 0 ∨ (a p q : ℕ) = 2 * n - 2) := by
    intro hext
    have hb := H2_boundary_branch hn hN a hTB hNZ hWAR hWAL hext
    omega
  have hlt : (a p q : ℕ) < 2 * n - 1 := (a p q).isLt
  have hne0 : (a p q : ℕ) ≠ 0 := by
    intro h0
    exact hnot (Or.inl h0)
  have hneM : (a p q : ℕ) ≠ 2 * n - 2 := by
    intro hM
    exact hnot (Or.inr hM)
  change 1 ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ 2 * n - 3
  constructor <;> omega

/-- The edge label 1 or 2 imposes these endpoint B* signature restrictions. -/
theorem endpoint_signature_constraints_n4 {N : ℕ} (hN : 2 ≤ N)
    (a : Fin N → Fin N → Fin 7)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) :
    (((a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 1) →
      (bstar 7 N a (⟨0, by omega⟩ : Fin N) 1 = true ∧
       bstar 7 N a (⟨N - 1, by omega⟩ : Fin N) 1 = false)) ∧
    (((a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 2) →
      (¬(bstar 7 N a (⟨0, by omega⟩ : Fin N) 0 = true ∧
         bstar 7 N a (⟨0, by omega⟩ : Fin N) 1 = false) ∧
       ¬(bstar 7 N a (⟨N - 1, by omega⟩ : Fin N) 0 = false ∧
         bstar 7 N a (⟨N - 1, by omega⟩ : Fin N) 1 = true))) := by
  let p : Fin N := ⟨0, by omega⟩
  let q : Fin N := ⟨N - 1, by omega⟩
  have hpq : p < q := by change 0 < N - 1; omega
  have hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 7 - 1) := by
    simpa using hWAR
  have hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 7 - 1) := by
    simpa using hWAL
  have hL := bstar_left 7 N a hNZ hWAL' (by norm_num) hpq
  have hR := bstar_right 7 N a hNZ hWAR' (by norm_num) hpq
  have hno (j : Fin N) (t : ℕ) (hflip : bstar 7 N a j t ≠ bstar 7 N a j (t + 1)) :
      bstar 7 N a j (t + 1) = bstar 7 N a j (t + 2) :=
    bstar_no_island 7 N a hNZ hWAR' hWAL' (by norm_num) j t hflip
  constructor
  · intro h1
    constructor
    · simpa [p, q, h1] using hL.1
    · simpa [p, q, h1] using hR.1
  · intro h2
    have hp2 : bstar 7 N a p 2 = true := by simpa [p, q, h2] using hL.1
    have hq2 : bstar 7 N a q 2 = false := by simpa [p, q, h2] using hR.1
    constructor
    · intro hFm
      have hf : bstar 7 N a p 0 ≠ bstar 7 N a p 1 := by
        rw [hFm.1, hFm.2]
        decide
      have h := hno p 0 hf
      have hbad : false = true := by
        calc
          false = bstar 7 N a p 1 := hFm.2.symm
          _ = bstar 7 N a p 2 := h
          _ = true := hp2
      cases hbad
    · intro hFp
      have hf : bstar 7 N a q 0 ≠ bstar 7 N a q 1 := by
        rw [hFp.1, hFp.2]
        decide
      have h := hno q 0 hf
      have hbad : true = false := by
        calc
          true = bstar 7 N a q 1 := hFp.2.symm
          _ = bstar 7 N a q 2 := h
          _ = false := hq2
      cases hbad

/-- TB and NZ orient the two endpoint labels around the endpoint-edge label. -/
theorem endpoint_triangle_orientation {n N : ℕ}
    (a : Fin N → Fin N → Fin (2 * n - 1))
    (p v q : Fin N) (hpv : p < v) (hvq : v < q)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) :
    (((a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∧
        (a p v : ℕ) + 2 ≤ (a v q : ℕ)) ∨
      ((a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) ∧
        (a v q : ℕ) + 2 ≤ (a p v : ℕ))) := by
  have ht := hTB p v q hpv hvq
  have hnz := hNZ p v q hpv hvq
  have htval : (a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∨
      (a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) := by
    rcases ht with h | h
    · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  rcases htval with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases hnz with hgap | hgap
    · exact Or.inl ⟨h₁, h₂, hgap⟩
    · omega
  · rcases hnz with hgap | hgap
    · omega
    · exact Or.inr ⟨h₁, h₂, hgap⟩

/-- At endpoint label 1, every interior vertex has exactly one small endpoint label. -/
theorem endpoint_one_vertex_split {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (p v q : Fin N) (hpv : p < v) (hvq : v < q)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hedge : (a p q : ℕ) = 1) :
    (((a p v : ℕ) ≤ 1 ∧ 2 ≤ (a v q : ℕ)) ∨
      ((a v q : ℕ) ≤ 1 ∧ 2 ≤ (a p v : ℕ))) := by
  have ht := hTB p v q hpv hvq
  have htval : (a p v : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a v q : ℕ) ∨
      (a v q : ℕ) ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ (a p v : ℕ) := by
    rcases ht with h | h
    · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  rcases htval with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rcases hNZ p v q hpv hvq with hgap | hgap
    · exact Or.inl ⟨by omega, by omega⟩
    · omega
  · rcases hNZ p v q hpv hvq with hgap | hgap
    · omega
    · exact Or.inr ⟨by omega, by omega⟩

/-- The labels from the first endpoint are nondecreasing inside the low-left part. -/
theorem endpoint_one_left_labels_mono {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (p i j : Fin N) (hpi : p < i) (hij : i < j)
    (hTB : ∀ x y z : Fin N, x < y → y < z →
      (a x y ≤ a x z ∧ a x z ≤ a y z) ∨ (a y z ≤ a x z ∧ a x z ≤ a x y))
    (hNZ : ∀ x y z : Fin N, x < y → y < z →
      (a x y : ℕ) + 2 ≤ a y z ∨ (a y z : ℕ) + 2 ≤ a x y)
    (hpiSmall : (a p i : ℕ) ≤ 1) (hpjSmall : (a p j : ℕ) ≤ 1) :
    (a p i : ℕ) ≤ (a p j : ℕ) := by
  have hgap : (a p i : ℕ) + 2 ≤ (a i j : ℕ) := by
    rcases hNZ p i j hpi hij with h | h
    · exact h
    · omega
  rcases hTB p i j hpi hij with h | h
  · exact_mod_cast h.1
  · have hrev : (a i j : ℕ) ≤ (a p j : ℕ) := by exact_mod_cast h.1
    omega

/-- The labels to the last endpoint are nonincreasing inside the low-right part. -/
theorem endpoint_one_right_labels_antitone {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (i j q : Fin N) (hij : i < j) (hjq : j < q)
    (hTB : ∀ x y z : Fin N, x < y → y < z →
      (a x y ≤ a x z ∧ a x z ≤ a y z) ∨ (a y z ≤ a x z ∧ a x z ≤ a x y))
    (hNZ : ∀ x y z : Fin N, x < y → y < z →
      (a x y : ℕ) + 2 ≤ a y z ∨ (a y z : ℕ) + 2 ≤ a x y)
    (hiqSmall : (a i q : ℕ) ≤ 1) (hjqSmall : (a j q : ℕ) ≤ 1) :
    (a j q : ℕ) ≤ (a i q : ℕ) := by
  have hgap : (a j q : ℕ) + 2 ≤ (a i j : ℕ) := by
    rcases hNZ i j q hij hjq with h | h
    · omega
    · exact h
  rcases hTB i j q hij hjq with h | h
  · have hdown : (a i j : ℕ) ≤ (a j q : ℕ) := by
      exact_mod_cast le_trans h.1 h.2
    rcases hNZ i j q hij hjq with hgap' | hgap'
    · have hgap'' : (a i j : ℕ) + 2 ≤ (a j q : ℕ) := by exact_mod_cast hgap'
      omega
    · have hgap'' : (a j q : ℕ) + 2 ≤ (a i j : ℕ) := by exact_mod_cast hgap'
      omega
  · exact_mod_cast h.1

/-- A low-left vertex before a low-right vertex has a high edge; the reverse order has a low edge. -/
theorem endpoint_one_cross_label {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (p i j q : Fin N) (hpi : p < i) (hpj : p < j) (hiq : i < q) (hjq : j < q)
    (hTB : ∀ x y z : Fin N, x < y → y < z →
      (a x y ≤ a x z ∧ a x z ≤ a y z) ∨ (a y z ≤ a x z ∧ a x z ≤ a x y))
    (hNZ : ∀ x y z : Fin N, x < y → y < z →
      (a x y : ℕ) + 2 ≤ a y z ∨ (a y z : ℕ) + 2 ≤ a x y)
    (hedge : (a p q : ℕ) = 1)
    (hiSmall : (a p i : ℕ) ≤ 1) (hjSmall : (a j q : ℕ) ≤ 1) :
    (i < j → 2 ≤ (a i j : ℕ)) ∧ (j < i → (a j i : ℕ) ≤ 1) := by
  have hsplitI := endpoint_one_vertex_split a p i q hpi hiq hTB hNZ hedge
  have hsplitJ := endpoint_one_vertex_split a p j q hpj hjq hTB hNZ hedge
  have hiHigh : 2 ≤ (a i q : ℕ) := by
    rcases hsplitI with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  have hjHigh : 2 ≤ (a p j : ℕ) := by
    rcases hsplitJ with ⟨h, _⟩ | ⟨_, h⟩ <;> omega
  constructor
  · intro hij
    have hmono := hTB p i j hpi hij
    have hmono' :
        ((a p i : ℕ) ≤ (a p j : ℕ) ∧ (a p j : ℕ) ≤ (a i j : ℕ)) ∨
        ((a i j : ℕ) ≤ (a p j : ℕ) ∧ (a p j : ℕ) ≤ (a p i : ℕ)) := by
      rcases hmono with h | h
      · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases hmono' with ⟨_, h⟩ | ⟨h, _⟩
    · omega
    · omega
  · intro hji
    have hmono := hTB p j i hpj hji
    have hmono' :
        ((a p j : ℕ) ≤ (a p i : ℕ) ∧ (a p i : ℕ) ≤ (a j i : ℕ)) ∨
        ((a j i : ℕ) ≤ (a p i : ℕ) ∧ (a p i : ℕ) ≤ (a p j : ℕ)) := by
      rcases hmono with h | h
      · exact Or.inl ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
      · exact Or.inr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
    rcases hmono' with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · omega

end Helpers

private def word14_one (u t : Fin 14) : Bool :=
  decide ((t.val + 14 - u.val) % 14 < 7)

private def word14_three (u t : Fin 14) : Bool :=
  let r := (t.val + 14 - u.val) % 14
  decide (r = 3 ∨ r = 4 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 12 ∨ r = 13)

private def word14_bad (u v : Fin 14) : Prop :=
  ((u.val + 14 - v.val) % 14 = 1 ∨ (u.val + 14 - v.val) % 14 = 4 ∨
   (u.val + 14 - v.val) % 14 = 5 ∨ (u.val + 14 - v.val) % 14 = 9 ∨
   (u.val + 14 - v.val) % 14 = 10 ∨ (u.val + 14 - v.val) % 14 = 13)

private lemma word14_bad_symm : ∀ u v : Fin 14, word14_bad u v → word14_bad v u := by
  unfold word14_bad
  decide

private def extend14 (b : Fin 7 → Bool) (t : Fin 14) : Bool :=
  if h : t.val < 7 then b ⟨t.val, h⟩ else !(b ⟨t.val - 7, by omega⟩)

private lemma bool14_classify :
    ∀ b : Fin 7 → Bool,
      (∀ t : Fin 14, extend14 b t ≠ extend14 b ⟨(t.val + 1) % 14, by omega⟩ →
        extend14 b ⟨(t.val + 1) % 14, by omega⟩ =
          extend14 b ⟨(t.val + 2) % 14, by omega⟩) →
      (∃ u : Fin 14, ∀ t : Fin 14, extend14 b t = word14_one u t) ∨
      (∃ u : Fin 14, ∀ t : Fin 14, extend14 b t = word14_three u t) := by
  set_option maxRecDepth 10000 in decide

private lemma pair14_one_gap :
    ∀ u v : Fin 14, ∀ r : Fin 7,
      word14_one u ⟨r.val, by omega⟩ = true →
      word14_one u ⟨r.val + 1, by omega⟩ = true →
      word14_one v ⟨r.val, by omega⟩ = false →
      word14_one v ⟨r.val + 1, by omega⟩ = false →
      u.val / 2 ≠ v.val / 2 := by
  decide

private lemma pair14_three_forbidden :
    ∀ u v : Fin 14, ∀ r : Fin 7,
      word14_bad u v →
      ¬(word14_three u ⟨r.val, by omega⟩ = true ∧
        word14_three u ⟨r.val + 1, by omega⟩ = true ∧
        word14_three v ⟨r.val, by omega⟩ = false ∧
        word14_three v ⟨r.val + 1, by omega⟩ = false) := by
  unfold word14_bad
  decide

private def word14_offset (t : Fin 4) : Fin 14 :=
  match t.val with
  | 0 => 0
  | 1 => 4
  | 2 => 5
  | _ => 9

private def word14_center (u : Fin 14) (t : Fin 4) : Fin 14 :=
  ⟨(u.val + 14 - (word14_offset t).val) % 14, Nat.mod_lt _ (by omega)⟩

private lemma word14_center_eq_bad :
    ∀ u v : Fin 14, ∀ t s : Fin 4,
      word14_center u t = word14_center v s →
      u = v ∨
        ((u.val + 14 - v.val) % 14 = 1 ∨ (u.val + 14 - v.val) % 14 = 4 ∨
         (u.val + 14 - v.val) % 14 = 5 ∨ (u.val + 14 - v.val) % 14 = 9 ∨
         (u.val + 14 - v.val) % 14 = 10 ∨ (u.val + 14 - v.val) % 14 = 13) := by
  decide

private lemma word14_center_same_u :
    ∀ u : Fin 14, ∀ t s : Fin 4,
      word14_center u t = word14_center u s → t = s := by
  decide

private lemma word14_three_set_bound :
    ∀ S : Finset (Fin 14),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ word14_bad u v) →
      S.card ≤ 3 := by
  intro S hAvoid
  let U := {u : Fin 14 // u ∈ S}
  let f : U × Fin 4 → Fin 14 := fun x => word14_center x.1.1 x.2
  have hinj : Function.Injective f := by
    intro x y hxy
    have hcase := word14_center_eq_bad x.1.1 y.1.1 x.2 y.2 hxy
    rcases hcase with huv | hbad
    · have hsub : x.1 = y.1 := Subtype.ext huv
      have hts : x.2 = y.2 := word14_center_same_u x.1.1 x.2 y.2 (by simpa [f, hsub] using hxy)
      exact Prod.ext hsub hts
    · have hne : x.1.1 ≠ y.1.1 := by
        intro heq
        have hv : x.1.1.val = y.1.1.val := congrArg Fin.val heq
        simp [hv] at hbad
      have hav := hAvoid x.1.1 x.1.2 y.1.1 y.1.2 hne
      exact (hav hbad).elim
  have hcard := Fintype.card_le_of_injective f hinj
  have hcard' : 4 * S.card ≤ 14 := by
    simpa [f, U, Fintype.card_prod, Nat.mul_comm] using hcard
  omega

private theorem tb_bound_n4 {N : ℕ} (a : Fin N → Fin N → Fin 7)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) :
    N ≤ 10 := by
  let hWAR' : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 7 - 1) := by
    simpa using hWAR
  let hWAL' : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 7 - 1) := by
    simpa using hWAL
  have hM0 : 0 < 7 := by norm_num
  have hM2 : 2 ≤ 7 := by norm_num
  have hcode : ∀ j : Fin N, ∃ c : Bool × Fin 14, ∀ t : Fin 14,
      bstar 7 N a j t.val =
        (if c.1 then word14_three c.2 t else word14_one c.2 t) := by
    intro j
    let b : Fin 7 → Bool := fun r => bstar 7 N a j r.val
    have hB : ∀ t : Fin 14, extend14 b t = bstar 7 N a j t.val := by
      intro t
      by_cases ht : t.val < 7
      · simp [extend14, ht, b]
      · have hanti := bstar_antipodal 7 N a hNZ hWAR' hWAL' hM0 j (t.val - 7)
        have harg : t.val - 7 + 7 = t.val := by omega
        simp only [extend14, dif_neg ht, b]
        rw [harg] at hanti
        exact hanti.symm
    have hnoIsland : ∀ t : Fin 14,
        extend14 b t ≠ extend14 b ⟨(t.val + 1) % 14, by omega⟩ →
          extend14 b ⟨(t.val + 1) % 14, by omega⟩ =
            extend14 b ⟨(t.val + 2) % 14, by omega⟩ := by
      intro t hflip
      have hflip' : bstar 7 N a j t.val ≠ bstar 7 N a j ((t.val + 1) % 14) := by
        simpa only [hB t, hB ⟨(t.val + 1) % 14, by omega⟩] using hflip
      have hmod1 : bstar 7 N a j ((t.val + 1) % 14) = bstar 7 N a j (t.val + 1) := by
        by_cases ht13 : t.val = 13
        · have hmod : (t.val + 1) % 14 = 0 := by omega
          rw [hmod, show t.val + 1 = 14 by omega]
          simpa using (bstar_period 7 N a j 0).symm
        · have hlt : t.val + 1 < 14 := by omega
          simp [Nat.mod_eq_of_lt hlt]
      have hmod2 : bstar 7 N a j ((t.val + 2) % 14) = bstar 7 N a j (t.val + 2) := by
        by_cases hlt : t.val + 2 < 14
        · simp [Nat.mod_eq_of_lt hlt]
        · have hsub : (t.val + 2) % 14 = t.val + 2 - 14 := by omega
          rw [hsub]
          have hper := bstar_period 7 N a j (t.val + 2 - 14)
          rw [show t.val + 2 - 14 + 14 = t.val + 2 by omega] at hper
          exact hper.symm
      rw [hB ⟨(t.val + 1) % 14, by omega⟩, hB ⟨(t.val + 2) % 14, by omega⟩]
      rw [hmod1] at hflip' ⊢
      rw [hmod2]
      exact bstar_no_island 7 N a hNZ hWAR' hWAL' hM2 j t.val hflip'
    rcases bool14_classify b hnoIsland with hOne | hThree
    · rcases hOne with ⟨u, hu⟩
      refine ⟨(false, u), ?_⟩
      intro t
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← hB t]
      exact hu t
    · rcases hThree with ⟨u, hu⟩
      refine ⟨(true, u), ?_⟩
      intro t
      simp only [↓reduceIte]
      rw [← hB t]
      exact hu t
  let code : Fin N → Bool × Fin 14 := fun j => Classical.choose (hcode j)
  have code_spec (j : Fin N) : ∀ t : Fin 14,
      bstar 7 N a j t.val =
        (if (code j).1 then word14_three (code j).2 t else word14_one (code j).2 t) :=
    Classical.choose_spec (hcode j)
  have hpair (i j : Fin N) (hij : i < j) :
      bstar 7 N a i (a i j).val = true ∧
      bstar 7 N a i ((a i j).val + 1) = true ∧
      bstar 7 N a j (a i j).val = false ∧
      bstar 7 N a j ((a i j).val + 1) = false := by
    have hL := bstar_left 7 N a hNZ hWAL' hM0 hij
    have hR := bstar_right 7 N a hNZ hWAR' hM0 hij
    exact ⟨hL.1, hL.2, hR.1, hR.2⟩
  let S₁ : Finset (Fin N) := Finset.univ.filter (fun j => (code j).1 = false)
  let S₃ : Finset (Fin N) := Finset.univ.filter (fun j => (code j).1 = true)
  have hcover : (Finset.univ : Finset (Fin N)) ⊆ S₁ ∪ S₃ := by
    intro j _
    simp only [S₁, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases (code j).1 <;> simp
  have hcount : N ≤ S₁.card + S₃.card := by
    have hu := Finset.card_le_card hcover
    rw [Finset.card_univ, Fintype.card_fin] at hu
    have hu' := Finset.card_union_le S₁ S₃
    omega
  have hS₁ : S₁.card ≤ 7 := by
    let f : Fin N → Fin 7 := fun j => ⟨(code j).2.val / 2, by omega⟩
    have hinj : Set.InjOn f S₁ := by
      intro i hi j hj hsame
      have hiTag : (code i).1 = false := by simpa [S₁] using hi
      have hjTag : (code j).1 = false := by simpa [S₁] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_one (code i).2 t := by
        intro t
        simpa [hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_one (code j).2 t := by
        intro t
        simpa [hjTag] using code_spec j t
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hpair i j hlt
        have hg := pair14_one_gap (code i).2 (code j).2 (a i j)
          (by rw [← hiWord]; exact hp.1)
          (by rw [← hiWord]; exact hp.2.1)
          (by rw [← hjWord]; exact hp.2.2.1)
          (by rw [← hjWord]; exact hp.2.2.2)
        exact hg (congrArg Fin.val hsame)
      · have hp := hpair j i hgt
        have hg := pair14_one_gap (code j).2 (code i).2 (a j i)
          (by rw [← hjWord]; exact hp.1)
          (by rw [← hjWord]; exact hp.2.1)
          (by rw [← hiWord]; exact hp.2.2.1)
          (by rw [← hiWord]; exact hp.2.2.2)
        exact hg (congrArg Fin.val hsame).symm
    have hle := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  have hS₃ : S₃.card ≤ 3 := by
    let idx : Fin N → Fin 14 := fun j => (code j).2
    have hinj : Set.InjOn idx S₃ := by
      intro i hi j hj hsame
      have hiTag : (code i).1 = true := by simpa [S₃] using hi
      have hjTag : (code j).1 = true := by simpa [S₃] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_three (idx i) t := by
        intro t
        simpa [idx, hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_three (idx j) t := by
        intro t
        simpa [idx, hjTag] using code_spec j t
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp := hpair i j hlt
        have h11 : word14_three (idx i) ⟨(a i j).val, by omega⟩ = true := by
          rw [← hiWord]
          exact hp.1
        have h00 : word14_three (idx j) ⟨(a i j).val, by omega⟩ = false := by
          rw [← hjWord]
          exact hp.2.2.1
        rw [hsame] at h11
        rw [h00] at h11
        cases h11
      · have hp := hpair j i hgt
        have h11 : word14_three (idx j) ⟨(a j i).val, by omega⟩ = true := by
          rw [← hjWord]
          exact hp.1
        have h00 : word14_three (idx i) ⟨(a j i).val, by omega⟩ = false := by
          rw [← hiWord]
          exact hp.2.2.1
        rw [hsame.symm] at h11
        rw [h00] at h11
        cases h11
    let R : Finset (Fin 14) := S₃.image idx
    have hRcard : R.card = S₃.card := Finset.card_image_iff.mpr hinj
    have hAvoid : ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ¬ word14_bad u v := by
      intro u hu v hv huv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := by
        intro heq
        apply huv
        simpa [heq]
      have hiTag : (code i).1 = true := by simpa [S₃] using hi
      have hjTag : (code j).1 = true := by simpa [S₃] using hj
      have hiWord : ∀ t : Fin 14, bstar 7 N a i t.val = word14_three (idx i) t := by
        intro t
        simpa [idx, hiTag] using code_spec i t
      have hjWord : ∀ t : Fin 14, bstar 7 N a j t.val = word14_three (idx j) t := by
        intro t
        simpa [idx, hjTag] using code_spec j t
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hp := hpair i j hlt
        have hnot : ¬ word14_bad (idx i) (idx j) := by
          intro hbad
          exact pair14_three_forbidden (idx i) (idx j) (a i j) hbad
            ⟨by rw [← hiWord]; exact hp.1,
             by rw [← hiWord]; exact hp.2.1,
             by rw [← hjWord]; exact hp.2.2.1,
             by rw [← hjWord]; exact hp.2.2.2⟩
        simpa [idx] using hnot
      · have hp := hpair j i hgt
        have hnot : ¬ word14_bad (idx j) (idx i) := by
          intro hbad
          exact pair14_three_forbidden (idx j) (idx i) (a j i) hbad
            ⟨by rw [← hjWord]; exact hp.1,
             by rw [← hjWord]; exact hp.2.1,
             by rw [← hiWord]; exact hp.2.2.1,
             by rw [← hiWord]; exact hp.2.2.2⟩
        intro hbad
        exact hnot (word14_bad_symm _ _ hbad)
    have hRbound := word14_three_set_bound R hAvoid
    rw [hRcard] at hRbound
    exact hRbound
  omega

private theorem tb_shared_edge_bounds {N M : ℕ} (a : Fin N → Fin N → Fin M)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    {u v w z : Fin N} (huw : u < w) (hvw : v < w) (hwz : w < z)
    (hu : a u w < a u z) (hv : a v w > a v z) :
    a u z ≤ a v z := by
  have hlu : a u z ≤ a w z := by
    rcases hTB u w z huw hwz with h | h
    · exact h.2
    · have hbad : a u z ≤ a u w := h.2
      omega
  have hhi : a w z ≤ a v z := by
    rcases hTB v w z hvw hwz with h | h
    · have hbad : a v w ≤ a v z := h.1
      omega
    · exact h.1
  exact le_trans hlu hhi

private def half9_u (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => false | _ => true

private def half9_v (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => true | 3 => true | 4 => true | 5 => true | 6 => true | _ => false

private def half9_w (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => true | 3 => true | 4 => false | 5 => false | _ => true

private def half9_z (r : Fin 9) : Bool :=
  match r.val with
  | 0 => false | 1 => false | 2 => false | 3 => false | 4 => true | 5 => true | 6 => false | 7 => false | _ => true

private def extend18 (b : Fin 9 → Bool) (t : Fin 18) : Bool :=
  if h : t.val < 9 then b ⟨t.val, h⟩ else !(b ⟨t.val - 9, by omega⟩)

private def edgeDomain9 (u v : Fin 9 → Bool) : Finset (Fin 9) :=
  Finset.univ.filter (fun r =>
    extend18 u ⟨r.val, by omega⟩ = true ∧
    extend18 u ⟨r.val + 1, by omega⟩ = true ∧
    extend18 v ⟨r.val, by omega⟩ = false ∧
    extend18 v ⟨r.val + 1, by omega⟩ = false)

private theorem four_word_edge_domains :
    edgeDomain9 half9_u half9_v = {⟨7, by omega⟩} ∧
    edgeDomain9 half9_u half9_w = {⟨4, by omega⟩} ∧
    edgeDomain9 half9_u half9_z = {⟨6, by omega⟩} ∧
    edgeDomain9 half9_v half9_w = {⟨4, by omega⟩} ∧
    edgeDomain9 half9_v half9_z = {⟨2, by omega⟩} ∧
    edgeDomain9 half9_w half9_z = {⟨2, by omega⟩, ⟨6, by omega⟩} := by
  decide

private theorem four_word_codes_conflict
    (a : Fin 4 → Fin 4 → Fin 9)
    (hTB : ∀ i j k : Fin 4, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (h02 : a 0 2 ∈ edgeDomain9 half9_u half9_w)
    (h03 : a 0 3 ∈ edgeDomain9 half9_u half9_z)
    (h12 : a 1 2 ∈ edgeDomain9 half9_v half9_w)
    (h13 : a 1 3 ∈ edgeDomain9 half9_v half9_z)
    (h23 : a 2 3 ∈ edgeDomain9 half9_w half9_z) : False := by
  rcases four_word_edge_domains with ⟨_, huwEq, huzEq, hvwEq, hvzEq, hwzEq⟩
  have huw : a 0 2 = 4 := by
    have hm : a 0 2 ∈ ({(⟨4, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [huwEq] using h02
    simpa using Finset.mem_singleton.mp hm
  have huz : a 0 3 = 6 := by
    have hm : a 0 3 ∈ ({(⟨6, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [huzEq] using h03
    simpa using Finset.mem_singleton.mp hm
  have hvw : a 1 2 = 4 := by
    have hm : a 1 2 ∈ ({(⟨4, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [hvwEq] using h12
    simpa using Finset.mem_singleton.mp hm
  have hvz : a 1 3 = 2 := by
    have hm : a 1 3 ∈ ({(⟨2, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [hvzEq] using h13
    simpa using Finset.mem_singleton.mp hm
  have hwz : a 2 3 = 2 ∨ a 2 3 = 6 := by
    have hm : a 2 3 ∈ ({(⟨2, by omega⟩ : Fin 9), (⟨6, by omega⟩ : Fin 9)} : Finset (Fin 9)) := by
      simpa only [hwzEq] using h23
    rcases Finset.mem_insert.mp hm with h | h
    · left
      simpa using h
    · right
      simpa using Finset.mem_singleton.mp h
  have huwlt : a 0 2 < a 0 3 := by rw [huw, huz]; decide
  have hvwgt : a 1 2 > a 1 3 := by rw [hvw, hvz]; decide
  have hshared := tb_shared_edge_bounds a hTB (by decide) (by decide) (by decide)
    huwlt hvwgt
  rw [huz, hvz] at hshared
  exact (not_le_of_gt (show (2 : Fin 9) < 6 by decide)) hshared

/-! ## n = 5 finite code tables -/

private def key9 (k : ℕ) : Fin 9 → Bool :=
  fun r => decide (k / 2 ^ (8 - r.val) % 2 = 1)

private def rotateHalf9 (b : Fin 9 → Bool) (s : Fin 18) : Fin 9 → Bool :=
  fun r => extend18 b ⟨(r.val + 18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩

private def rotateKey9 (k : ℕ) (s : Fin 18) : ℕ :=
  (Finset.univ : Finset (Fin 9)).sum fun r =>
    if rotateHalf9 (key9 k) s r then 2 ^ (8 - r.val) else 0

private def orbitKey9 (k : ℕ) : Finset ℕ :=
  Finset.univ.image (rotateKey9 k)

private def threeCodeKeys : Finset ℕ :=
  orbitKey9 12 ∪ orbitKey9 24 ∪ orbitKey9 28 ∪ orbitKey9 56

private def threeKeysList : List ℕ :=
  [12, 24, 25, 28, 48, 49, 51, 56, 57, 60, 96, 97, 99, 103, 112, 113, 115, 120, 121,
   124, 193, 195, 199, 207, 225, 227, 231, 241, 243, 249, 262, 268, 270, 280, 284,
   286, 304, 312, 316, 318, 387, 390, 391, 396, 398, 399, 408, 412, 414, 415, 451,
   454, 455, 460, 462, 463, 483, 486, 487, 499]

private theorem threeCodeKeys_eq_list : threeCodeKeys = threeKeysList.toFinset := by
  set_option maxRecDepth 10000 in decide

private def compatibleKey9 (p q : ℕ) : Bool :=
  decide (edgeDomain9 (key9 p) (key9 q) ≠ ∅) ||
    decide (edgeDomain9 (key9 q) (key9 p) ≠ ∅)

private def row9List (r : Fin 10) : List ℕ :=
  match r.val with
  | 0 => [396, 408, 412, 460]
  | 1 => [120, 121, 124, 249]
  | 2 => [96, 97, 112, 113, 225, 241]
  | 3 => [51, 99, 103, 115]
  | 4 => [262, 270, 390, 391, 398, 399]
  | 5 => [286, 318, 414, 415]
  | 6 => [227, 231, 243, 483, 487, 499]
  | 7 => [199, 207, 455, 463]
  | 8 => [193, 195, 387, 451]
  | _ => [454, 462, 486]

private def rowKey9 (r : Fin 10) : Finset ℕ := (row9List r).toFinset

private def rowsKey9 : Finset ℕ :=
  (Finset.univ : Finset (Fin 10)).biUnion rowKey9

private def rows9List : List (List ℕ) :=
  [[396, 408, 412, 460], [120, 121, 124, 249], [96, 97, 112, 113, 225, 241],
   [51, 99, 103, 115], [262, 270, 390, 391, 398, 399], [286, 318, 414, 415],
   [227, 231, 243, 483, 487, 499], [199, 207, 455, 463], [193, 195, 387, 451],
   [454, 462, 486]]

private def row9TableCheck : Bool :=
  threeKeysList.all (fun x =>
    if compatibleKey9 24 x then rows9List.any (fun row => row.contains x) else true) &&
  rows9List.all (fun row => row.all (fun x => row.all (fun y =>
    if x = y then true else !(compatibleKey9 x y))))

private theorem row9_table_bool : row9TableCheck = true := by
  set_option maxRecDepth 10000 in decide

private theorem row9_table :
    (∀ x ∈ threeKeysList, compatibleKey9 24 x = true → ∃ row ∈ rows9List, x ∈ row) ∧
    (∀ row ∈ rows9List, ∀ x ∈ row, ∀ y ∈ row, x ≠ y → compatibleKey9 x y ≠ true) := by
  have h := row9_table_bool
  simp only [row9TableCheck, Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hcover, hrows⟩
  constructor
  · intro x hx hcompat
    have hx' := hcover x hx
    rw [hcompat] at hx'
    have hany : rows9List.any (fun row => row.contains x) = true := by simpa using hx'
    have ⟨row, hrow, hcontains⟩ := List.any_eq_true.mp hany
    have hmem : x ∈ row := by simpa using hcontains
    exact ⟨row, hrow, hmem⟩
  · intro row hrow x hx y hy hxy
    have hr := hrows row hrow x hx y hy
    have hfalse : compatibleKey9 x y = false := by simpa [hxy] using hr
    intro htrue
    have : (false : Bool) = true := hfalse.symm.trans htrue
    cases this

private theorem rows9List_eq_ofFn : rows9List = List.ofFn row9List := by
  decide

private theorem row9_list_index {row : List ℕ} (hrow : row ∈ rows9List) :
    ∃ r : Fin 10, row = row9List r := by
  rw [rows9List_eq_ofFn] at hrow
  have hrange : row ∈ Set.range row9List := (List.mem_ofFn' row9List row).mp hrow
  rcases hrange with ⟨r, hr⟩
  exact ⟨r, hr.symm⟩

private theorem row9_table2 :
    (∀ x ∈ threeKeysList, compatibleKey9 24 x = true → x ∈ rowsKey9) ∧
    (∀ r : Fin 10, ∀ x ∈ rowKey9 r, ∀ y ∈ rowKey9 r, x ≠ y →
      compatibleKey9 x y ≠ true) := by
  have htable := row9_table
  constructor
  · intro x hx hcompat
    obtain ⟨row, hrow, hxrow⟩ := htable.1 x hx hcompat
    obtain ⟨r, rfl⟩ := row9_list_index hrow
    apply Finset.mem_biUnion.mpr
    exact ⟨r, Finset.mem_univ _, by simpa [rowKey9] using hxrow⟩
  · intro r x hx y hy hxy
    have hr : row9List r ∈ rows9List := by
      rw [rows9List_eq_ofFn]
      exact (List.mem_ofFn' row9List (row9List r)).2 (Set.mem_range.mpr ⟨r, rfl⟩)
    have hx' : x ∈ row9List r := by simpa [rowKey9] using hx
    have hy' : y ∈ row9List r := by simpa [rowKey9] using hy
    exact htable.2 (row9List r) hr x hx' y hy' hxy

/-- A pairwise-compatible subfamily of the three-change codes containing 24
has at most eleven members. The finite table partitions all neighbors of 24
into ten rows, and each row is an incompatibility class. -/
private theorem three_change_pivot_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hpivot : 24 ∈ S) : S.card ≤ 11 := by
  have hrows := row9_table2
  let T := S.erase 24
  have hrow : ∀ x : {x // x ∈ T}, x.val ∈ rowsKey9 := by
    intro x
    have hxErase : x.val ∈ S.erase 24 := x.property
    have hx : x.val ∈ S := (Finset.mem_erase.mp hxErase).2
    have hxne : x.val ≠ 24 := (Finset.mem_erase.mp hxErase).1
    have hxCode : x.val ∈ threeKeysList := by
      have hcode : x.val ∈ threeCodeKeys := hsub hx
      rw [threeCodeKeys_eq_list] at hcode
      exact hcode
    have hcompat : compatibleKey9 24 x.val = true := hpair 24 hpivot x.val hx hxne.symm
    exact hrows.1 x.val hxCode hcompat
  let f : {x // x ∈ T} → Fin 10 := fun x =>
    Classical.choose (Finset.mem_biUnion.mp (hrow x))
  have hfrow : ∀ x : {x // x ∈ T}, x.val ∈ rowKey9 (f x) := by
    intro x
    exact (Classical.choose_spec (Finset.mem_biUnion.mp (hrow x))).2
  have hinj : Function.Injective f := by
    intro x y hxy
    by_contra hne
    have hvalues : x.val ≠ y.val := by
      intro heq
      apply hne
      exact Subtype.ext heq
    have hxs : x.val ∈ S := (Finset.mem_erase.mp x.property).2
    have hys : y.val ∈ S := (Finset.mem_erase.mp y.property).2
    have hconf := hrows.2 (f x) x.val (hfrow x) y.val (by simpa [hxy] using hfrow y) hvalues
    have hcompatible := hpair x.val hxs y.val hys hvalues
    exact hconf hcompatible
  have hcard := Fintype.card_le_of_injective f hinj
  have hT : T.card ≤ 10 := by simpa [T] using hcard
  rw [Finset.card_erase_of_mem hpivot] at hT
  omega

private theorem n5_rotation_sizes :
    (orbitKey9 12).card = 18 ∧
    (orbitKey9 24).card = 18 ∧
    (orbitKey9 28).card = 18 ∧
    (orbitKey9 56).card = 6 := by
  decide

private theorem n5_code_orbits_disjoint :
    Disjoint (orbitKey9 12) (orbitKey9 24) ∧
    Disjoint (orbitKey9 12) (orbitKey9 28) ∧
    Disjoint (orbitKey9 12) (orbitKey9 56) ∧
    Disjoint (orbitKey9 24) (orbitKey9 28) ∧
    Disjoint (orbitKey9 24) (orbitKey9 56) ∧
    Disjoint (orbitKey9 28) (orbitKey9 56) := by
  decide

private abbrev ThreeKeyIndex := Fin threeKeysList.length

private def threeKeyAt (i : ThreeKeyIndex) : ℕ := threeKeysList.get i

private theorem threeCodeKeys_eq_image :
    threeCodeKeys = (Finset.univ : Finset ThreeKeyIndex).image threeKeyAt := by
  set_option maxRecDepth 10000 in decide

private theorem rotate_three_mem :
    ∀ i : ThreeKeyIndex, ∀ s : Fin 18,
      rotateKey9 (threeKeyAt i) s ∈ threeCodeKeys := by
  set_option maxRecDepth 10000 in decide

private theorem rotate_three_injective :
    ∀ i j : ThreeKeyIndex, ∀ s : Fin 18,
      rotateKey9 (threeKeyAt i) s = rotateKey9 (threeKeyAt j) s →
        threeKeyAt i = threeKeyAt j := by
  set_option maxRecDepth 10000 in decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem rotate_compatible_three :
    ∀ i j : ThreeKeyIndex, ∀ s : Fin 18,
      compatibleKey9 (rotateKey9 (threeKeyAt i) s) (rotateKey9 (threeKeyAt j) s) =
        compatibleKey9 (threeKeyAt i) (threeKeyAt j) := by
  decide

private theorem rotate24_inverse :
    ∀ s : Fin 18,
      rotateKey9 (rotateKey9 24 s) ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩ = 24 := by
  set_option maxRecDepth 10000 in decide

private theorem rotate28_inverse :
    ∀ s : Fin 18,
      rotateKey9 (rotateKey9 28 s) ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩ = 28 := by
  decide

private def reflectHalf9 (b : Fin 9 → Bool) (r : Fin 9) : Bool :=
  extend18 b ⟨(18 - r.val) % 18, Nat.mod_lt _ (by omega)⟩

private def reflectKey9 (k : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin 9)).sum fun r =>
    if reflectHalf9 (key9 k) r then 2 ^ (8 - r.val) else 0

private theorem reflect_three_mem :
    ∀ i : ThreeKeyIndex, reflectKey9 (threeKeyAt i) ∈ threeCodeKeys := by
  set_option maxRecDepth 10000 in decide

private theorem reflect_three_injective :
    ∀ i j : ThreeKeyIndex,
      reflectKey9 (threeKeyAt i) = reflectKey9 (threeKeyAt j) →
        threeKeyAt i = threeKeyAt j := by
  set_option maxRecDepth 10000 in decide

private theorem reflect_compatible_three :
    ∀ i j : ThreeKeyIndex,
      compatibleKey9 (reflectKey9 (threeKeyAt i)) (reflectKey9 (threeKeyAt j)) =
        compatibleKey9 (threeKeyAt i) (threeKeyAt j) := by
  set_option maxRecDepth 10000 in
  set_option maxHeartbeats 10000000 in decide

private theorem reflect28_value : reflectKey9 28 = 199 := by decide

private theorem rotate199_to24 : rotateKey9 199 3 = 24 := by decide

private theorem index_of_three_code {k : ℕ} (hk : k ∈ threeCodeKeys) :
    ∃ i : ThreeKeyIndex, threeKeyAt i = k := by
  rw [threeCodeKeys_eq_image] at hk
  rcases Finset.mem_image.mp hk with ⟨i, _, hki⟩
  exact ⟨i, hki⟩

private theorem rotate_mem_of_mem {k : ℕ} (hk : k ∈ threeCodeKeys) (s : Fin 18) :
    rotateKey9 k s ∈ threeCodeKeys := by
  obtain ⟨i, rfl⟩ := index_of_three_code hk
  exact rotate_three_mem i s

private theorem rotate_inj_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys) (s : Fin 18)
    (h : rotateKey9 p s = rotateKey9 q s) : p = q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact rotate_three_injective i j s h

private theorem rotate_compat_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys) (s : Fin 18) :
    compatibleKey9 (rotateKey9 p s) (rotateKey9 q s) = compatibleKey9 p q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact rotate_compatible_three i j s

private theorem reflect_mem_of_mem {k : ℕ} (hk : k ∈ threeCodeKeys) :
    reflectKey9 k ∈ threeCodeKeys := by
  obtain ⟨i, rfl⟩ := index_of_three_code hk
  exact reflect_three_mem i

private theorem reflect_inj_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys)
    (h : reflectKey9 p = reflectKey9 q) : p = q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact reflect_three_injective i j h

private theorem reflect_compat_of_mem {p q : ℕ} (hp : p ∈ threeCodeKeys)
    (hq : q ∈ threeCodeKeys) :
    compatibleKey9 (reflectKey9 p) (reflectKey9 q) = compatibleKey9 p q := by
  obtain ⟨i, rfl⟩ := index_of_three_code hp
  obtain ⟨j, rfl⟩ := index_of_three_code hq
  exact reflect_compatible_three i j

private theorem three_change_bound_of_map
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (f : ℕ → ℕ)
    (hmem : ∀ x ∈ threeCodeKeys, f x ∈ threeCodeKeys)
    (hinj : ∀ x ∈ threeCodeKeys, ∀ y ∈ threeCodeKeys, f x = f y → x = y)
    (hcompat : ∀ x ∈ threeCodeKeys, ∀ y ∈ threeCodeKeys,
      compatibleKey9 (f x) (f y) = compatibleKey9 x y)
    (hpivot : ∃ x ∈ S, f x = 24) : S.card ≤ 11 := by
  let T := S.image f
  have hcard : T.card = S.card := by
    dsimp [T]
    rw [Finset.card_image_iff]
    intro x hx y hy hxy
    exact hinj x (hsub hx) y (hsub hy) hxy
  have hTsub : T ⊆ threeCodeKeys := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact hmem x (hsub hx)
  have hTpair : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → compatibleKey9 x y = true := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
    have huv : u ≠ v := by
      intro huv
      apply hxy
      simpa [huv]
    rw [hcompat u (hsub hu) v (hsub hv)]
    exact hpair u hu v hv huv
  have hTpivot : 24 ∈ T := by
    rcases hpivot with ⟨x, hx, hfx⟩
    exact Finset.mem_image.mpr ⟨x, hx, hfx⟩
  have hT := three_change_pivot_bound T hTsub hTpair hTpivot
  omega

private theorem three_change_orbit24_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (s : Fin 18) (hs : rotateKey9 24 s ∈ S) : S.card ≤ 11 := by
  let inv : Fin 18 := ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩
  apply three_change_bound_of_map S hsub hpair (fun k => rotateKey9 k inv)
  · intro x hx
    exact rotate_mem_of_mem hx inv
  · intro x hx y hy heq
    exact rotate_inj_of_mem hx hy inv heq
  · intro x hx y hy
    exact rotate_compat_of_mem hx hy inv
  · refine ⟨rotateKey9 24 s, hs, ?_⟩
    simpa [inv] using rotate24_inverse s

private theorem three_change_orbit28_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (s : Fin 18) (hs : rotateKey9 28 s ∈ S) : S.card ≤ 11 := by
  let inv : Fin 18 := ⟨(18 - s.val) % 18, Nat.mod_lt _ (by omega)⟩
  let f : ℕ → ℕ := fun k => rotateKey9 (reflectKey9 (rotateKey9 k inv)) 3
  apply three_change_bound_of_map S hsub hpair f
  · intro x hx
    exact rotate_mem_of_mem (reflect_mem_of_mem (rotate_mem_of_mem hx inv)) 3
  · intro x hx y hy heq
    have h1 := rotate_inj_of_mem
      (reflect_mem_of_mem (rotate_mem_of_mem hx inv))
      (reflect_mem_of_mem (rotate_mem_of_mem hy inv)) 3 heq
    have h2 := reflect_inj_of_mem
      (rotate_mem_of_mem hx inv) (rotate_mem_of_mem hy inv) h1
    exact rotate_inj_of_mem hx hy inv h2
  · intro x hx y hy
    calc
      compatibleKey9 (f x) (f y) =
          compatibleKey9 (reflectKey9 (rotateKey9 x inv))
            (reflectKey9 (rotateKey9 y inv)) :=
        rotate_compat_of_mem
          (reflect_mem_of_mem (rotate_mem_of_mem hx inv))
          (reflect_mem_of_mem (rotate_mem_of_mem hy inv)) 3
      _ = compatibleKey9 (rotateKey9 x inv) (rotateKey9 y inv) :=
        reflect_compat_of_mem (rotate_mem_of_mem hx inv)
          (rotate_mem_of_mem hy inv)
      _ = compatibleKey9 x y := rotate_compat_of_mem hx hy inv
  · refine ⟨rotateKey9 28 s, hs, ?_⟩
    have hinv : rotateKey9 (rotateKey9 28 s) inv = 28 := by
      simpa [inv] using rotate28_inverse s
    dsimp [f]
    rw [hinv, reflect28_value, rotate199_to24]

private theorem three_change_BC_bound
    (S : Finset ℕ) (hsub : S ⊆ threeCodeKeys)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hpivot : ∃ x ∈ S, x ∈ orbitKey9 24 ∪ orbitKey9 28) : S.card ≤ 11 := by
  rcases hpivot with ⟨x, hx, hBC⟩
  rcases Finset.mem_union.mp hBC with h24 | h28
  · rcases Finset.mem_image.mp h24 with ⟨s, _, hsx⟩
    apply three_change_orbit24_bound S hsub hpair s
    rw [hsx]
    exact hx
  · rcases Finset.mem_image.mp h28 with ⟨s, _, hsx⟩
    apply three_change_orbit28_bound S hsub hpair s
    rw [hsx]
    exact hx

private lemma rotation_packing
    {α : Type*} [DecidableEq α]
    (O T : Finset α) (r : α → α)
    (hTO : T ⊆ O)
    (hrot : ∀ x ∈ O, r x ∈ O)
    (hinj : Set.InjOn r (↑O : Set α))
    (hsep : ∀ x ∈ T, r x ∉ T) :
    2 * T.card ≤ O.card ∧
      (2 * T.card = O.card →
        ∀ x ∈ O, (r x ∈ T ↔ x ∉ T)) := by
  classical
  have him : (T.image r).card = T.card := by
    apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    exact hinj (hTO hx) (hTO hy) hxy
  have hd : Disjoint T (T.image r) := by
    apply Finset.disjoint_left.mpr
    intro y hy hyim
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyim
    exact hsep x hx hy
  have hsub : T ∪ T.image r ⊆ O := by
    intro y hy
    rcases Finset.mem_union.mp hy with ht | hi
    · exact hTO ht
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
      exact hrot x (hTO hx)
  have hsize : (T ∪ T.image r).card = 2 * T.card := by
    rw [Finset.card_union_of_disjoint hd, him, two_mul]
  constructor
  · calc
      2 * T.card = (T ∪ T.image r).card := hsize.symm
      _ ≤ O.card := Finset.card_le_card hsub
  · intro heq
    have hcover : T ∪ T.image r = O :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    intro x hx
    constructor
    · intro hr ht
      exact hsep x ht hr
    · intro hnot
      have hm : r x ∈ T ∪ T.image r := by
        rw [hcover]
        exact hrot x hx
      rcases Finset.mem_union.mp hm with ht | hi
      · exact ht
      · obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hi
        have eyx : y = x := hinj (hTO hy) hx hyx
        exact (hnot (eyx ▸ hy)).elim

private def rotateOnceKey (k : ℕ) : ℕ := rotateKey9 k 1

private def rotateSucc18 (s : Fin 18) : Fin 18 :=
  ⟨(s.val + 1) % 18, Nat.mod_lt _ (by omega)⟩

private def rotateSucc6 (s : Fin 6) : Fin 6 :=
  ⟨(s.val + 1) % 6, Nat.mod_lt _ (by omega)⟩

private theorem rotate_once_A :
    ∀ s : Fin 18, rotateOnceKey (rotateKey9 12 s) = rotateKey9 12 (rotateSucc18 s) := by
  decide

private theorem rotate_once_E :
    ∀ s : Fin 6, rotateOnceKey (rotateKey9 56 ⟨s.val, by omega⟩) =
      rotateKey9 56 ⟨(rotateSucc6 s).val, by omega⟩ := by
  decide

private theorem rotate_once_E18 :
    ∀ s : Fin 18, rotateOnceKey (rotateKey9 56 s) =
      rotateKey9 56 (rotateSucc18 s) := by
  decide

private theorem rotate_once_inj_A :
    ∀ s t : Fin 18,
      rotateOnceKey (rotateKey9 12 s) = rotateOnceKey (rotateKey9 12 t) →
        rotateKey9 12 s = rotateKey9 12 t := by
  decide

private theorem rotate_once_inj_E :
    ∀ s t : Fin 18,
      rotateOnceKey (rotateKey9 56 s) = rotateOnceKey (rotateKey9 56 t) →
        rotateKey9 56 s = rotateKey9 56 t := by
  decide

private theorem compatible_A_next :
    ∀ s : Fin 18,
      compatibleKey9 (rotateKey9 12 s) (rotateKey9 12 (rotateSucc18 s)) = false := by
  decide

private theorem compatible_E_next :
    ∀ s : Fin 6,
      compatibleKey9 (rotateKey9 56 ⟨s.val, by omega⟩)
        (rotateKey9 56 ⟨(rotateSucc6 s).val, by omega⟩) = false := by
  decide

private theorem compatible_E_next18 :
    ∀ s : Fin 18,
      compatibleKey9 (rotateKey9 56 s) (rotateKey9 56 (rotateSucc18 s)) = false := by
  decide

private theorem rotate_A_ne_next :
    ∀ s : Fin 18, rotateKey9 12 s ≠ rotateKey9 12 (rotateSucc18 s) := by
  decide

private theorem rotate_E_ne_next :
    ∀ s : Fin 18, rotateKey9 56 s ≠ rotateKey9 56 (rotateSucc18 s) := by
  decide

private theorem rotate_once_mem_A {x : ℕ} (hx : x ∈ orbitKey9 12) :
    rotateOnceKey x ∈ orbitKey9 12 := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  apply Finset.mem_image.mpr
  exact ⟨rotateSucc18 s, Finset.mem_univ _, (rotate_once_A s).symm⟩

private theorem rotate_once_mem_E {x : ℕ} (hx : x ∈ orbitKey9 56) :
    rotateOnceKey x ∈ orbitKey9 56 := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  apply Finset.mem_image.mpr
  exact ⟨rotateSucc18 s, Finset.mem_univ _, (rotate_once_E18 s).symm⟩

private theorem rotate_once_inj_on_A {x y : ℕ} (hx : x ∈ orbitKey9 12)
    (hy : y ∈ orbitKey9 12)
    (h : rotateOnceKey x = rotateOnceKey y) : x = y := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
  exact rotate_once_inj_A s t h

private theorem rotate_once_inj_on_E {x y : ℕ} (hx : x ∈ orbitKey9 56)
    (hy : y ∈ orbitKey9 56)
    (h : rotateOnceKey x = rotateOnceKey y) : x = y := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨t, _, rfl⟩
  exact rotate_once_inj_E s t h

private theorem compat_rotate_A {x : ℕ} (hx : x ∈ orbitKey9 12) :
    compatibleKey9 x (rotateOnceKey x) = false := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_A] using compatible_A_next s

private theorem compat_rotate_E {x : ℕ} (hx : x ∈ orbitKey9 56) :
    compatibleKey9 x (rotateOnceKey x) = false := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_E18] using compatible_E_next18 s

private theorem rotate_once_ne_A {x : ℕ} (hx : x ∈ orbitKey9 12) :
    x ≠ rotateOnceKey x := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_A] using rotate_A_ne_next s

private theorem rotate_once_ne_E {x : ℕ} (hx : x ∈ orbitKey9 56) :
    x ≠ rotateOnceKey x := by
  rcases Finset.mem_image.mp hx with ⟨s, _, rfl⟩
  simpa only [rotate_once_E18] using rotate_E_ne_next s

private theorem three_change_A_bound
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true) :
    (S ∩ orbitKey9 12).card ≤ 9 := by
  let T := S ∩ orbitKey9 12
  have hTO : T ⊆ orbitKey9 12 := Finset.inter_subset_right
  have hrot : ∀ x ∈ orbitKey9 12, rotateOnceKey x ∈ orbitKey9 12 := by
    intro x hx
    exact rotate_once_mem_A hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 12) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_A hx hy hxy
  have hsep : ∀ x ∈ T, rotateOnceKey x ∉ T := by
    intro x hx hrotT
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxO : x ∈ orbitKey9 12 := (Finset.mem_inter.mp hx).2
    have hrotS : rotateOnceKey x ∈ S := (Finset.mem_inter.mp hrotT).1
    have hne : x ≠ rotateOnceKey x := rotate_once_ne_A hxO
    have hc := hpair x hxS (rotateOnceKey x) hrotS hne
    rw [compat_rotate_A hxO] at hc
    cases hc
  have hp := rotation_packing (orbitKey9 12) T rotateOnceKey hTO hrot hinj hsep
  have hsize : (orbitKey9 12).card = 18 := n5_rotation_sizes.1
  change T.card ≤ 9
  omega

private theorem three_change_E_bound
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true) :
    (S ∩ orbitKey9 56).card ≤ 3 := by
  let T := S ∩ orbitKey9 56
  have hTO : T ⊆ orbitKey9 56 := Finset.inter_subset_right
  have hrot : ∀ x ∈ orbitKey9 56, rotateOnceKey x ∈ orbitKey9 56 := by
    intro x hx
    exact rotate_once_mem_E hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 56) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_E hx hy hxy
  have hsep : ∀ x ∈ T, rotateOnceKey x ∉ T := by
    intro x hx hrotT
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxO : x ∈ orbitKey9 56 := (Finset.mem_inter.mp hx).2
    have hrotS : rotateOnceKey x ∈ S := (Finset.mem_inter.mp hrotT).1
    have hne : x ≠ rotateOnceKey x := rotate_once_ne_E hxO
    have hc := hpair x hxS (rotateOnceKey x) hrotS hne
    rw [compat_rotate_E hxO] at hc
    cases hc
  have hp := rotation_packing (orbitKey9 56) T rotateOnceKey hTO hrot hinj hsep
  rcases n5_rotation_sizes with ⟨_, _, _, hsize⟩
  change T.card ≤ 3
  omega

private theorem three_change_AE_bound
    (S : Finset ℕ) (hsub : S ⊆ orbitKey9 12 ∪ orbitKey9 56)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true) :
    S.card ≤ 12 := by
  let TA := S ∩ orbitKey9 12
  let TE := S ∩ orbitKey9 56
  have hcover : S ⊆ TA ∪ TE := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hA | hE
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, hA⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hE⟩))
  have hcount : S.card ≤ TA.card + TE.card := by
    calc
      S.card ≤ (TA ∪ TE).card := Finset.card_le_card hcover
      _ ≤ TA.card + TE.card := Finset.card_union_le TA TE
  have hA := three_change_A_bound S hpair
  have hE := three_change_E_bound S hpair
  dsimp [TA, TE] at *
  omega

private theorem occupied_orbit_toggle
    (O S : Finset ℕ) (r : ℕ → ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hrot : ∀ x ∈ O, r x ∈ O)
    (hinj : Set.InjOn r (↑O : Set ℕ))
    (hcompat : ∀ x ∈ O, compatibleKey9 x (r x) = false)
    (hne : ∀ x ∈ O, x ≠ r x)
    (hcard : 2 * (S ∩ O).card = O.card) :
    ∀ x ∈ O, (r x ∈ S ∩ O ↔ x ∉ S ∩ O) := by
  let T := S ∩ O
  have hTO : T ⊆ O := Finset.inter_subset_right
  have hsep : ∀ x ∈ T, r x ∉ T := by
    intro x hx hrx
    have hxS : x ∈ S := (Finset.mem_inter.mp hx).1
    have hxO : x ∈ O := (Finset.mem_inter.mp hx).2
    have hrxS : r x ∈ S := (Finset.mem_inter.mp hrx).1
    have hneq : x ≠ r x := hne x hxO
    have hbad := hpair x hxS (r x) hrxS hneq
    rw [hcompat x hxO] at hbad
    cases hbad
  have hp := rotation_packing O T r hTO hrot hinj hsep
  have hEq : 2 * T.card = O.card := by simpa [T] using hcard
  simpa [T] using hp.2 hEq

private theorem three_change_A_toggle
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : (S ∩ orbitKey9 12).card = 9) :
    ∀ x ∈ orbitKey9 12,
      (rotateOnceKey x ∈ S ∩ orbitKey9 12 ↔ x ∉ S ∩ orbitKey9 12) := by
  have hsize : (orbitKey9 12).card = 18 := n5_rotation_sizes.1
  have hEq : 2 * (S ∩ orbitKey9 12).card = (orbitKey9 12).card := by
    omega
  have hrot : ∀ x ∈ orbitKey9 12, rotateOnceKey x ∈ orbitKey9 12 := by
    intro x hx
    exact rotate_once_mem_A hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 12) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_A hx hy hxy
  have hcompat : ∀ x ∈ orbitKey9 12,
      compatibleKey9 x (rotateOnceKey x) = false := by
    intro x hx
    exact compat_rotate_A hx
  have hne : ∀ x ∈ orbitKey9 12, x ≠ rotateOnceKey x := by
    intro x hx
    exact rotate_once_ne_A hx
  exact occupied_orbit_toggle (orbitKey9 12) S rotateOnceKey hpair hrot hinj
    hcompat hne hEq

private theorem three_change_E_toggle
    (S : Finset ℕ)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : (S ∩ orbitKey9 56).card = 3) :
    ∀ x ∈ orbitKey9 56,
      (rotateOnceKey x ∈ S ∩ orbitKey9 56 ↔ x ∉ S ∩ orbitKey9 56) := by
  rcases n5_rotation_sizes with ⟨_, _, _, hsize⟩
  have hEq : 2 * (S ∩ orbitKey9 56).card = (orbitKey9 56).card := by
    omega
  have hrot : ∀ x ∈ orbitKey9 56, rotateOnceKey x ∈ orbitKey9 56 := by
    intro x hx
    exact rotate_once_mem_E hx
  have hinj : Set.InjOn rotateOnceKey (↑(orbitKey9 56) : Set ℕ) := by
    intro x hx y hy hxy
    exact rotate_once_inj_on_E hx hy hxy
  have hcompat : ∀ x ∈ orbitKey9 56,
      compatibleKey9 x (rotateOnceKey x) = false := by
    intro x hx
    exact compat_rotate_E hx
  have hne : ∀ x ∈ orbitKey9 56, x ≠ rotateOnceKey x := by
    intro x hx
    exact rotate_once_ne_E hx
  exact occupied_orbit_toggle (orbitKey9 56) S rotateOnceKey hpair hrot hinj
    hcompat hne hEq

private theorem three_change_AE_saturated
    (S : Finset ℕ) (hsub : S ⊆ orbitKey9 12 ∪ orbitKey9 56)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : S.card = 12) :
    (S ∩ orbitKey9 12).card = 9 ∧
    (S ∩ orbitKey9 56).card = 3 ∧
    (∀ x ∈ orbitKey9 12,
      (rotateOnceKey x ∈ S ∩ orbitKey9 12 ↔ x ∉ S ∩ orbitKey9 12)) ∧
    (∀ x ∈ orbitKey9 56,
      (rotateOnceKey x ∈ S ∩ orbitKey9 56 ↔ x ∉ S ∩ orbitKey9 56)) := by
  let TA := S ∩ orbitKey9 12
  let TE := S ∩ orbitKey9 56
  have hcover : S ⊆ TA ∪ TE := by
    intro x hx
    rcases Finset.mem_union.mp (hsub hx) with hA | hE
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hx, hA⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, hE⟩))
  have hcount : S.card ≤ TA.card + TE.card := by
    calc
      S.card ≤ (TA ∪ TE).card := Finset.card_le_card hcover
      _ ≤ TA.card + TE.card := Finset.card_union_le TA TE
  have hA := three_change_A_bound S hpair
  have hE := three_change_E_bound S hpair
  have hTA : TA.card = 9 := by dsimp [TA, TE] at *; omega
  have hTE : TE.card = 3 := by dsimp [TA, TE] at *; omega
  refine ⟨hTA, hTE, ?_, ?_⟩
  · exact three_change_A_toggle S hpair hTA
  · exact three_change_E_toggle S hpair hTE

private def Akey (s : Fin 18) : ℕ := rotateKey9 12 s

private def Ekey (s : Fin 18) : ℕ := rotateKey9 56 s

private theorem rotate_twice_A :
    ∀ s : Fin 18,
      rotateOnceKey (rotateOnceKey (Akey s)) =
        Akey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ := by
  decide

private theorem rotate_twice_E :
    ∀ s : Fin 18,
      rotateOnceKey (rotateOnceKey (Ekey s)) =
        Ekey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ := by
  decide

private theorem n5_witness_key_values :
    Akey 0 = 12 ∧ Akey 1 = 262 ∧ Akey 3 = 193 ∧ Akey 5 = 304 ∧
    Akey 6 = 408 ∧ Akey 7 = 460 ∧ Akey 8 = 486 ∧ Akey 10 = 249 ∧
    Akey 11 = 124 ∧ Akey 12 = 318 ∧ Akey 13 = 415 ∧ Akey 15 = 103 ∧
    Akey 17 = 25 ∧ Ekey 0 = 56 ∧ Ekey 1 = 284 ∧ Ekey 2 = 398 ∧
    Ekey 3 = 455 ∧ Ekey 4 = 227 ∧ Ekey 5 = 113 := by
  decide

private theorem cross_A0_E1_incompatible : compatibleKey9 12 284 = false := by decide

private theorem cross_A1_E2_incompatible : compatibleKey9 262 398 = false := by decide

private lemma rotation_toggle_twice
    {α : Type*} (O T : Finset α) (r : α → α)
    (hrot : ∀ x ∈ O, r x ∈ O)
    (htoggle : ∀ x ∈ O, (r x ∈ T ↔ x ∉ T))
    {x : α} (hx : x ∈ O) : r (r x) ∈ T ↔ x ∈ T := by
  have h1 := htoggle x hx
  have h2 := htoggle (r x) (hrot x hx)
  have hnot : r x ∉ T ↔ x ∈ T := by
    constructor
    · intro hnr
      by_contra hxT
      exact hnr (h1.mpr hxT)
    · intro hxT hr
      exact (h1.mp hr) hxT
  rw [h2]
  exact hnot

private theorem three_change_AE_saturation_patterns
    (S : Finset ℕ) (hsub : S ⊆ orbitKey9 12 ∪ orbitKey9 56)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true)
    (hcard : S.card = 12) :
    (249 ∈ S ∧ 227 ∈ S ∧ 486 ∈ S ∧ 398 ∈ S ∧ 408 ∈ S ∧ 56 ∈ S ∧ 318 ∈ S) ∨
    (415 ∈ S ∧ 455 ∈ S ∧ 103 ∈ S ∧ 113 ∈ S ∧ 25 ∈ S ∧ 284 ∈ S ∧ 124 ∈ S) := by
  classical
  let TA := S ∩ orbitKey9 12
  let TE := S ∩ orbitKey9 56
  rcases three_change_AE_saturated S hsub hpair hcard with
    ⟨hTAcard, hTEcard, hAtoggle, hEtoggle⟩
  rcases n5_witness_key_values with
    ⟨hA0v, hA1v, hA3v, hA5v, hA6v, hA7v, hA8v, hA10v, hA11v,
      hA12v, hA13v, hA15v, hA17v, hE0v, hE1v, hE2v, hE3v, hE4v, hE5v⟩
  have hrotA : ∀ x ∈ orbitKey9 12, rotateOnceKey x ∈ orbitKey9 12 := by
    intro x hx
    exact rotate_once_mem_A hx
  have hrotE : ∀ x ∈ orbitKey9 56, rotateOnceKey x ∈ orbitKey9 56 := by
    intro x hx
    exact rotate_once_mem_E hx
  have hAtoggle' : ∀ x ∈ orbitKey9 12,
      (rotateOnceKey x ∈ TA ↔ x ∉ TA) := by
    simpa [TA] using hAtoggle
  have hEtoggle' : ∀ x ∈ orbitKey9 56,
      (rotateOnceKey x ∈ TE ↔ x ∉ TE) := by
    simpa [TE] using hEtoggle
  have aMem (s : Fin 18) : Akey s ∈ orbitKey9 12 :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  have eMem (s : Fin 18) : Ekey s ∈ orbitKey9 56 :=
    Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩
  have aStep (s : Fin 18) (hs : Akey s ∈ orbitKey9 12) :
      Akey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TA ↔ Akey s ∈ TA := by
    have hd := rotation_toggle_twice (orbitKey9 12) TA rotateOnceKey hrotA hAtoggle'
      (x := Akey s) hs
    calc
      Akey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TA ↔
          rotateOnceKey (rotateOnceKey (Akey s)) ∈ TA := by rw [← rotate_twice_A s]
      _ ↔ Akey s ∈ TA := hd
  have eStep (s : Fin 18) (hs : Ekey s ∈ orbitKey9 56) :
      Ekey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TE ↔ Ekey s ∈ TE := by
    have hd := rotation_toggle_twice (orbitKey9 56) TE rotateOnceKey hrotE hEtoggle'
      (x := Ekey s) hs
    calc
      Ekey ⟨(s.val + 2) % 18, Nat.mod_lt _ (by omega)⟩ ∈ TE ↔
          rotateOnceKey (rotateOnceKey (Ekey s)) ∈ TE := by rw [← rotate_twice_E s]
      _ ↔ Ekey s ∈ TE := hd
  have hA0O : 12 ∈ orbitKey9 12 := by
    rw [← hA0v]
    exact aMem 0
  have hE1O : 284 ∈ orbitKey9 56 := by
    rw [← hE1v]
    exact eMem 1
  have hE2O : 398 ∈ orbitKey9 56 := by
    rw [← hE2v]
    exact eMem 2
  have hA0T : Akey 0 ∈ TA ↔ 12 ∈ S := by
    simp [TA, hA0v, hA0O]
  have hE1T : Ekey 1 ∈ TE ↔ 284 ∈ S := by
    simp [TE, hE1v, hE1O]
  have hE2T : Ekey 2 ∈ TE ↔ 398 ∈ S := by
    simp [TE, hE2v, hE2O]
  have hCross01 : ¬ (12 ∈ S ∧ 284 ∈ S) := by
    rintro ⟨h12, h284⟩
    have hc := hpair 12 h12 284 h284 (by decide)
    rw [cross_A0_E1_incompatible] at hc
    cases hc
  have hCross12 : ¬ (262 ∈ S ∧ 398 ∈ S) := by
    rintro ⟨h262, h398⟩
    have hc := hpair 262 h262 398 h398 (by decide)
    rw [cross_A1_E2_incompatible] at hc
    cases hc
  by_cases hA0 : 12 ∈ S
  · left
    have hA0t : Akey 0 ∈ TA := hA0T.mpr hA0
    have hA2t : Akey 2 ∈ TA := by
      have h := (aStep 0 (aMem 0)).mpr
      simpa using h hA0t
    have hA4t : Akey 4 ∈ TA := by
      have h := (aStep 2 (aMem 2)).mpr
      simpa using h hA2t
    have hA6t : Akey 6 ∈ TA := by
      have h := (aStep 4 (aMem 4)).mpr
      simpa using h hA4t
    have hA8t : Akey 8 ∈ TA := by
      have h := (aStep 6 (aMem 6)).mpr
      simpa using h hA6t
    have hA10t : Akey 10 ∈ TA := by
      have h := (aStep 8 (aMem 8)).mpr
      simpa using h hA8t
    have hA12t : Akey 12 ∈ TA := by
      have h := (aStep 10 (aMem 10)).mpr
      simpa using h hA10t
    have hE1not : Ekey 1 ∉ TE := by
      intro h
      exact hCross01 ⟨hA0, hE1T.mp h⟩
    have hE2t : Ekey 2 ∈ TE := by
      have h := (hEtoggle' (Ekey 1) (eMem 1)).mpr hE1not
      have hr : rotateOnceKey (Ekey 1) = Ekey 2 := by decide
      simpa [hr] using h
    have hE4t : Ekey 4 ∈ TE := by
      have h := (eStep 2 (eMem 2)).mpr hE2t
      simpa using h
    have hE6t : Ekey 6 ∈ TE := by
      have h := (eStep 4 (eMem 4)).mpr hE4t
      simpa using h
    have hE0t : Ekey 0 ∈ TE := by
      have hr : Ekey 6 = Ekey 0 := by decide
      simpa [hr] using hE6t
    have hA6S : 408 ∈ S := by simpa [hA6v] using (Finset.mem_inter.mp hA6t).1
    have hA8S : 486 ∈ S := by simpa [hA8v] using (Finset.mem_inter.mp hA8t).1
    have hA10S : 249 ∈ S := by simpa [hA10v] using (Finset.mem_inter.mp hA10t).1
    have hA12S : 318 ∈ S := by simpa [hA12v] using (Finset.mem_inter.mp hA12t).1
    have hE0S : 56 ∈ S := by simpa [hE0v] using (Finset.mem_inter.mp hE0t).1
    have hE2S : 398 ∈ S := by simpa [hE2v] using (Finset.mem_inter.mp hE2t).1
    have hE4S : 227 ∈ S := by simpa [hE4v] using (Finset.mem_inter.mp hE4t).1
    exact ⟨hA10S, hE4S, hA8S, hE2S, hA6S, hE0S, hA12S⟩
  · right
    have hA0not : Akey 0 ∉ TA := by
      intro h
      exact hA0 (hA0T.mp h)
    have hA1t : Akey 1 ∈ TA := by
      have h := (hAtoggle' (Akey 0) (aMem 0)).mpr hA0not
      have hr : rotateOnceKey (Akey 0) = Akey 1 := by decide
      simpa [hr] using h
    have hA3t : Akey 3 ∈ TA := by
      have h := (aStep 1 (aMem 1)).mpr hA1t
      simpa using h
    have hA5t : Akey 5 ∈ TA := by
      have h := (aStep 3 (aMem 3)).mpr hA3t
      simpa using h
    have hA7t : Akey 7 ∈ TA := by
      have h := (aStep 5 (aMem 5)).mpr hA5t
      simpa using h
    have hA9t : Akey 9 ∈ TA := by
      have h := (aStep 7 (aMem 7)).mpr hA7t
      simpa using h
    have hA11t : Akey 11 ∈ TA := by
      have h := (aStep 9 (aMem 9)).mpr hA9t
      simpa using h
    have hA13t : Akey 13 ∈ TA := by
      have h := (aStep 11 (aMem 11)).mpr hA11t
      simpa using h
    have hA15t : Akey 15 ∈ TA := by
      have h := (aStep 13 (aMem 13)).mpr hA13t
      simpa using h
    have hA17t : Akey 17 ∈ TA := by
      have h := (aStep 15 (aMem 15)).mpr hA15t
      simpa using h
    have hE2not : Ekey 2 ∉ TE := by
      intro h
      exact hCross12 ⟨(by simpa [hA1v] using (Finset.mem_inter.mp hA1t).1), hE2T.mp h⟩
    have hE3t : Ekey 3 ∈ TE := by
      have h := (hEtoggle' (Ekey 2) (eMem 2)).mpr hE2not
      have hr : rotateOnceKey (Ekey 2) = Ekey 3 := by decide
      simpa [hr] using h
    have hE5t : Ekey 5 ∈ TE := by
      have h := (eStep 3 (eMem 3)).mpr hE3t
      simpa using h
    have hE7t : Ekey 7 ∈ TE := by
      have h := (eStep 5 (eMem 5)).mpr hE5t
      simpa using h
    have hE1t : Ekey 1 ∈ TE := by
      have hr : Ekey 7 = Ekey 1 := by decide
      simpa [hr] using hE7t
    have hA11S : 124 ∈ S := by simpa [hA11v] using (Finset.mem_inter.mp hA11t).1
    have hA13S : 415 ∈ S := by simpa [hA13v] using (Finset.mem_inter.mp hA13t).1
    have hA15S : 103 ∈ S := by simpa [hA15v] using (Finset.mem_inter.mp hA15t).1
    have hA17S : 25 ∈ S := by simpa [hA17v] using (Finset.mem_inter.mp hA17t).1
    have hE1S : 284 ∈ S := by simpa [hE1v] using (Finset.mem_inter.mp hE1t).1
    have hE3S : 455 ∈ S := by simpa [hE3v] using (Finset.mem_inter.mp hE3t).1
    have hE5S : 113 ∈ S := by simpa [hE5v] using (Finset.mem_inter.mp hE5t).1
    exact ⟨hA13S, hE3S, hA15S, hE5S, hA17S, hE1S, hA11S⟩

private def encodeKey9 (b : Fin 9 → Bool) : ℕ :=
  (Finset.univ : Finset (Fin 9)).sum fun r =>
    if b r then 2 ^ (8 - r.val) else 0

private theorem key9_encodeKey9 :
    ∀ b : Fin 9 → Bool, ∀ r : Fin 9, key9 (encodeKey9 b) r = b r := by
  set_option maxRecDepth 10000 in decide

private def word18One (u t : Fin 18) : Bool :=
  decide ((t.val + 18 - u.val) % 18 < 9)

private def noIsland18Bool (b : Fin 9 → Bool) : Bool :=
  (List.ofFn (fun t : Fin 18 => t)).all fun t =>
    !(extend18 b t != extend18 b ⟨(t.val + 1) % 18, by omega⟩) ||
      (extend18 b ⟨(t.val + 1) % 18, by omega⟩ ==
        extend18 b ⟨(t.val + 2) % 18, by omega⟩)

private lemma noIsland18Bool_of_prop {b : Fin 9 → Bool}
    (hno : ∀ t : Fin 18,
      extend18 b t ≠ extend18 b ⟨(t.val + 1) % 18, by omega⟩ →
        extend18 b ⟨(t.val + 1) % 18, by omega⟩ =
          extend18 b ⟨(t.val + 2) % 18, by omega⟩) :
    noIsland18Bool b = true := by
  unfold noIsland18Bool
  rw [List.all_eq_true]
  intro t _
  by_cases h : extend18 b t = extend18 b ⟨(t.val + 1) % 18, by omega⟩
  · simp [h]
  · simp [h, hno t h]

private theorem bool18_classify :
    ∀ b : Fin 9 → Bool, noIsland18Bool b = true →
      (∃ u : Fin 18, ∀ t : Fin 18, extend18 b t = word18One u t) ∨
      encodeKey9 b ∈ threeCodeKeys := by
  set_option maxRecDepth 10000 in decide

private noncomputable def bstarKey9 {N : ℕ} (a : Fin N → Fin N → Fin 9) (j : Fin N) : ℕ :=
  encodeKey9 (fun r => bstar 9 N a j r.val)

private theorem bstar_extend18 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (j : Fin N) (t : Fin 18) :
    extend18 (fun r => bstar 9 N a j r.val) t = bstar 9 N a j t.val := by
  by_cases ht : t.val < 9
  · simp [extend18, ht]
  · have hanti := bstar_antipodal 9 N a hNZ hWAR hWAL (by omega) j (t.val - 9)
    have harg : t.val - 9 + 9 = t.val := by omega
    simp only [extend18, dif_neg ht]
    have hEq : bstar 9 N a j t.val = !bstar 9 N a j (t.val - 9) := by
      calc
        bstar 9 N a j t.val = bstar 9 N a j (t.val - 9 + 9) :=
          congrArg (bstar 9 N a j) harg.symm
        _ = !bstar 9 N a j (t.val - 9) := hanti
    exact hEq.symm

set_option maxHeartbeats 0 in
private theorem bstar_no_island18 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (j : Fin N) (t : Fin 18)
    (hflip : extend18 (fun r => bstar 9 N a j r.val) t ≠
      extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 1) % 18, by omega⟩) :
    extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 1) % 18, by omega⟩ =
      extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 2) % 18, by omega⟩ := by
  have hflip' : bstar 9 N a j t.val ≠ bstar 9 N a j ((t.val + 1) % 18) := by
    intro heq
    apply hflip
    calc
      extend18 (fun r => bstar 9 N a j r.val) t = bstar 9 N a j t.val :=
        bstar_extend18 a hNZ hWAR hWAL j t
      _ = bstar 9 N a j ((t.val + 1) % 18) := heq
      _ = extend18 (fun r => bstar 9 N a j r.val)
          ⟨(t.val + 1) % 18, by omega⟩ :=
        (bstar_extend18 a hNZ hWAR hWAL j
          ⟨(t.val + 1) % 18, by omega⟩).symm
  have hmod1 : bstar 9 N a j ((t.val + 1) % 18) = bstar 9 N a j (t.val + 1) := by
    by_cases htlast : t.val = 17
    · have hmod : (t.val + 1) % 18 = 0 := by omega
      have harg : t.val + 1 = 18 := by omega
      rw [hmod, harg]
      exact (bstar_period 9 N a j 0).symm
    · have hlt : t.val + 1 < 18 := by omega
      simp [Nat.mod_eq_of_lt hlt]
  have hmod2 : bstar 9 N a j ((t.val + 2) % 18) = bstar 9 N a j (t.val + 2) := by
    by_cases hlt : t.val + 2 < 18
    · simp [Nat.mod_eq_of_lt hlt]
    · have hsub : (t.val + 2) % 18 = t.val + 2 - 18 := by omega
      rw [hsub]
      have hper := bstar_period 9 N a j (t.val + 2 - 18)
      rw [show t.val + 2 - 18 + 18 = t.val + 2 by omega] at hper
      exact hper.symm
  rw [hmod1] at hflip'
  have hni := bstar_no_island 9 N a hNZ hWAR hWAL (by omega) j t.val hflip'
  calc
    extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 1) % 18, by omega⟩ =
        bstar 9 N a j ((t.val + 1) % 18) :=
          bstar_extend18 a hNZ hWAR hWAL j ⟨(t.val + 1) % 18, by omega⟩
    _ = bstar 9 N a j (t.val + 1) := hmod1
    _ = bstar 9 N a j (t.val + 2) := hni
    _ = bstar 9 N a j ((t.val + 2) % 18) := hmod2.symm
    _ = extend18 (fun r => bstar 9 N a j r.val) ⟨(t.val + 2) % 18, by omega⟩ :=
        (bstar_extend18 a hNZ hWAR hWAL j
          ⟨(t.val + 2) % 18, by omega⟩).symm

set_option maxHeartbeats 0 in
private theorem bstar_classify_n5 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    (j : Fin N) :
    (∃ u : Fin 18, ∀ t : Fin 18, bstar 9 N a j t.val = word18One u t) ∨
      bstarKey9 a j ∈ threeCodeKeys := by
  let b : Fin 9 → Bool := fun r => bstar 9 N a j r.val
  have hclass := bool18_classify b
    (noIsland18Bool_of_prop (bstar_no_island18 a hNZ hWAR hWAL j))
  rcases hclass with hOne | hThree
  · left
    rcases hOne with ⟨u, hu⟩
    refine ⟨u, ?_⟩
    intro t
    calc
      bstar 9 N a j t.val = extend18 b t := (bstar_extend18 a hNZ hWAR hWAL j t).symm
      _ = word18One u t := hu t
  · right
    simpa [bstarKey9, b, encodeKey9] using hThree

private theorem bstar_label_mem_domain {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8))
    {i j : Fin N} (hij : i < j) :
    a i j ∈ edgeDomain9 (key9 (bstarKey9 a i)) (key9 (bstarKey9 a j)) := by
  have hbitsI : key9 (bstarKey9 a i) = (fun r => bstar 9 N a i r.val) := by
    funext r
    exact key9_encodeKey9 _ r
  have hbitsJ : key9 (bstarKey9 a j) = (fun r => bstar 9 N a j r.val) := by
    funext r
    exact key9_encodeKey9 _ r
  have hwordI (t : Fin 18) :
      extend18 (key9 (bstarKey9 a i)) t = bstar 9 N a i t.val := by
    rw [hbitsI]
    exact bstar_extend18 a hNZ hWAR hWAL i t
  have hwordJ (t : Fin 18) :
      extend18 (key9 (bstarKey9 a j)) t = bstar 9 N a j t.val := by
    rw [hbitsJ]
    exact bstar_extend18 a hNZ hWAR hWAL j t
  have hL := bstar_left 9 N a hNZ hWAL (by omega) hij
  have hR := bstar_right 9 N a hNZ hWAR (by omega) hij
  rw [edgeDomain9, Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [hwordI] using hL.1
  · simpa only [hwordI] using hL.2
  · simpa only [hwordJ] using hR.1
  · simpa only [hwordJ] using hR.2

private theorem n5_reverse_domains :
    edgeDomain9 (key9 227) (key9 249) = ∅ ∧
    edgeDomain9 (key9 486) (key9 227) = ∅ ∧
    edgeDomain9 (key9 398) (key9 486) = ∅ ∧
    edgeDomain9 (key9 408) (key9 398) = ∅ ∧
    edgeDomain9 (key9 56) (key9 408) = ∅ ∧
    edgeDomain9 (key9 398) (key9 318) = ∅ ∧
    edgeDomain9 (key9 455) (key9 415) = ∅ ∧
    edgeDomain9 (key9 103) (key9 455) = ∅ ∧
    edgeDomain9 (key9 113) (key9 103) = ∅ ∧
    edgeDomain9 (key9 25) (key9 113) = ∅ ∧
    edgeDomain9 (key9 284) (key9 25) = ∅ ∧
    edgeDomain9 (key9 113) (key9 124) = ∅ := by
  set_option maxRecDepth 10000 in decide

private theorem n5_even_pivot_domains :
    edgeDomain9 (key9 318) (key9 398) = {3} ∧
    edgeDomain9 (key9 318) (key9 56) = {6} ∧
    edgeDomain9 (key9 249) (key9 398) = {2, 3, 8} ∧
    edgeDomain9 (key9 249) (key9 56) = {1} := by
  set_option maxRecDepth 10000 in decide

private theorem n5_odd_pivot_domains :
    edgeDomain9 (key9 415) (key9 113) = {0, 5, 6} ∧
    edgeDomain9 (key9 415) (key9 284) = {7} ∧
    edgeDomain9 (key9 124) (key9 113) = {5} ∧
    edgeDomain9 (key9 124) (key9 284) = {2} := by
  set_option maxRecDepth 10000 in decide

private theorem vertex_lt_of_empty_reverse {N : ℕ}
    (a : Fin N → Fin N → Fin 9) (code : Fin N → ℕ)
    (hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (code i)) (key9 (code j)))
    {i j : Fin N} {p q : ℕ} (hci : code i = p) (hcj : code j = q)
    (hpq : p ≠ q) (hrev : edgeDomain9 (key9 q) (key9 p) = ∅) : i < j := by
  rcases lt_trichotomy i j with hij | heq | hji
  · exact hij
  · subst j
    exact (hpq (hci.symm.trans hcj)).elim
  · have hm : a j i ∈ edgeDomain9 (key9 q) (key9 p) := by
      simpa [hcj, hci] using hsound hji
    rw [hrev] at hm
    simp at hm

private theorem no_even_ae_actual_pattern {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (code : Fin N → ℕ)
    (hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (code i)) (key9 (code j)))
    (hpat : ∃ i249 i227 i486 i398 i408 i56 i318 : Fin N,
      code i249 = 249 ∧ code i227 = 227 ∧ code i486 = 486 ∧
      code i398 = 398 ∧ code i408 = 408 ∧ code i56 = 56 ∧ code i318 = 318) : False := by
  rcases hpat with ⟨i249, i227, i486, i398, i408, i56, i318,
    h249, h227, h486, h398, h408, h56, h318⟩
  rcases n5_reverse_domains with
    ⟨hR249227, hR227486, hR486398, hR398408, hR40856, hR318398,
      hR415455, hR455103, hR103113, hR11325, hR25284, hR124113⟩
  have h249227 : i249 < i227 :=
    vertex_lt_of_empty_reverse a code hsound h249 h227 (by decide) hR249227
  have h227486 : i227 < i486 :=
    vertex_lt_of_empty_reverse a code hsound h227 h486 (by decide) hR227486
  have h486398 : i486 < i398 :=
    vertex_lt_of_empty_reverse a code hsound h486 h398 (by decide) hR486398
  have h398408 : i398 < i408 :=
    vertex_lt_of_empty_reverse a code hsound h398 h408 (by decide) hR398408
  have h40856 : i408 < i56 :=
    vertex_lt_of_empty_reverse a code hsound h408 h56 (by decide) hR40856
  have h318398 : i318 < i398 :=
    vertex_lt_of_empty_reverse a code hsound h318 h398 (by decide) hR318398
  have h31856 : i318 < i56 := lt_trans h318398 (lt_trans h398408 h40856)
  have h249398 : i249 < i398 := lt_trans h249227 (lt_trans h227486 h486398)
  have h39856 : i398 < i56 := lt_trans h398408 h40856
  rcases n5_even_pivot_domains with ⟨hDom318398, hDom31856, hDom249398, hDom24956⟩
  have huw : a i318 i398 = 3 := by
    have hm := hsound h318398
    rw [h318, h398, hDom318398] at hm
    exact Finset.mem_singleton.mp hm
  have huz : a i318 i56 = 6 := by
    have hm := hsound h31856
    rw [h318, h56, hDom31856] at hm
    exact Finset.mem_singleton.mp hm
  have hvz : a i249 i56 = 1 := by
    -- The fourth table entry is applied to the edge from i249 to i56.
    have h24956 : i249 < i56 := lt_trans h249398 h39856
    have hm56 := hsound h24956
    rw [h249, h56, hDom24956] at hm56
    exact Finset.mem_singleton.mp hm56
  have hvwgt : a i249 i398 > a i249 i56 := by
    have hm := hsound h249398
    rw [h249, h398, hDom249398] at hm
    rcases Finset.mem_insert.mp hm with h2 | hm
    · rw [h2, hvz]
      decide
    · rcases Finset.mem_insert.mp hm with h3 | h8
      · rw [h3, hvz]
        decide
      · rw [Finset.mem_singleton.mp h8, hvz]
        decide
  have hshared := tb_shared_edge_bounds a hTB h318398 h249398 h39856
    (by rw [huw, huz]; decide) hvwgt
  rw [huz, hvz] at hshared
  exact (not_le_of_gt (show (1 : Fin 9) < 6 by decide)) hshared

private theorem no_odd_ae_actual_pattern {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (code : Fin N → ℕ)
    (hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (code i)) (key9 (code j)))
    (hpat : ∃ i415 i455 i103 i113 i25 i284 i124 : Fin N,
      code i415 = 415 ∧ code i455 = 455 ∧ code i103 = 103 ∧
      code i113 = 113 ∧ code i25 = 25 ∧ code i284 = 284 ∧ code i124 = 124) : False := by
  rcases hpat with ⟨i415, i455, i103, i113, i25, i284, i124,
    h415, h455, h103, h113, h25, h284, h124⟩
  rcases n5_reverse_domains with
    ⟨_, _, _, _, _, _, hR415455, hR455103, hR103113,
      hR11325, hR25284, hR124113⟩
  have h415455 : i415 < i455 :=
    vertex_lt_of_empty_reverse a code hsound h415 h455 (by decide) hR415455
  have h455103 : i455 < i103 :=
    vertex_lt_of_empty_reverse a code hsound h455 h103 (by decide) hR455103
  have h103113 : i103 < i113 :=
    vertex_lt_of_empty_reverse a code hsound h103 h113 (by decide) hR103113
  have h11325 : i113 < i25 :=
    vertex_lt_of_empty_reverse a code hsound h113 h25 (by decide) hR11325
  have h25284 : i25 < i284 :=
    vertex_lt_of_empty_reverse a code hsound h25 h284 (by decide) hR25284
  have h124113 : i124 < i113 :=
    vertex_lt_of_empty_reverse a code hsound h124 h113 (by decide) hR124113
  have h415113 : i415 < i113 := lt_trans h415455 (lt_trans h455103 h103113)
  have h415284 : i415 < i284 := lt_trans h415113 (lt_trans h11325 h25284)
  have h113284 : i113 < i284 := lt_trans h11325 h25284
  have h124284 : i124 < i284 := lt_trans h124113 (lt_trans h11325 h25284)
  rcases n5_odd_pivot_domains with
    ⟨hDom415113, hDom415284, hDom124113, hDom124284⟩
  have huz : a i415 i284 = 7 := by
    have hm := hsound h415284
    rw [h415, h284, hDom415284] at hm
    exact Finset.mem_singleton.mp hm
  have hvw : a i124 i113 = 5 := by
    have hm := hsound h124113
    rw [h124, h113, hDom124113] at hm
    exact Finset.mem_singleton.mp hm
  have hvz : a i124 i284 = 2 := by
    have hm := hsound h124284
    rw [h124, h284, hDom124284] at hm
    exact Finset.mem_singleton.mp hm
  have huwlt : a i415 i113 < a i415 i284 := by
    have hm := hsound h415113
    rw [h415, h113, hDom415113] at hm
    rcases Finset.mem_insert.mp hm with h0 | hm
    · rw [h0, huz]
      decide
    · rcases Finset.mem_insert.mp hm with h5 | h6
      · rw [h5, huz]
        decide
      · rw [Finset.mem_singleton.mp h6, huz]
        decide
  have hshared := tb_shared_edge_bounds a hTB h415113 h124113 h113284 huwlt
    (by rw [hvw, hvz]; decide)
  rw [huz, hvz] at hshared
  exact (not_le_of_gt (show (2 : Fin 9) < 7 by decide)) hshared

private theorem pair18_one_gap :
    ∀ u v : Fin 18, ∀ r : Fin 9,
      word18One u ⟨r.val, by omega⟩ = true →
      word18One u ⟨r.val + 1, by omega⟩ = true →
      word18One v ⟨r.val, by omega⟩ = false →
      word18One v ⟨r.val + 1, by omega⟩ = false →
      u.val / 2 ≠ v.val / 2 := by
  set_option maxRecDepth 10000 in decide

private noncomputable def oneChangePattern {N : ℕ}
    (a : Fin N → Fin N → Fin 9) (j : Fin N) : Prop :=
  ∃ u : Fin 18, ∀ t : Fin 18, bstar 9 N a j t.val = word18One u t

private noncomputable def oneChangeVertices {N : ℕ}
    (a : Fin N → Fin N → Fin 9) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (oneChangePattern a)

private noncomputable def threeChangeVertices {N : ℕ}
    (a : Fin N → Fin N → Fin 9) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun j => bstarKey9 a j ∈ threeCodeKeys)

private noncomputable def oneChangeIndex {N : ℕ}
    (a : Fin N → Fin N → Fin 9)
    (j : {j : Fin N // j ∈ oneChangeVertices a}) : Fin 18 :=
  Classical.choose (by simpa [oneChangeVertices, oneChangePattern] using j.property)

private theorem oneChangeIndex_spec {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (j : {j : Fin N // j ∈ oneChangeVertices a}) :
    ∀ t : Fin 18, bstar 9 N a j.val t.val = word18One (oneChangeIndex a j) t :=
  Classical.choose_spec (by simpa [oneChangeVertices, oneChangePattern] using j.property)

private theorem one_change_vertices_bound {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) :
    (oneChangeVertices a).card ≤ 9 := by
  classical
  let f : {j : Fin N // j ∈ oneChangeVertices a} → Fin 9 := fun j =>
    ⟨(oneChangeIndex a j).val / 2, by omega⟩
  have hinj : Function.Injective f := by
    intro i j hfj
    have hfloor : (oneChangeIndex a i).val / 2 = (oneChangeIndex a j).val / 2 := by
      have h := congrArg Fin.val hfj
      simpa [f] using h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hL := bstar_left 9 N a hNZ hWAL (by omega) hij
      have hR := bstar_right 9 N a hNZ hWAR (by omega) hij
      have hiWord := oneChangeIndex_spec a i
      have hjWord := oneChangeIndex_spec a j
      have hgap := pair18_one_gap (oneChangeIndex a i) (oneChangeIndex a j) (a i j)
        (by rw [← hiWord ⟨(a i j).val, by omega⟩]; exact hL.1)
        (by rw [← hiWord ⟨(a i j).val + 1, by omega⟩]; exact hL.2)
        (by rw [← hjWord ⟨(a i j).val, by omega⟩]; exact hR.1)
        (by rw [← hjWord ⟨(a i j).val + 1, by omega⟩]; exact hR.2)
      exact hgap hfloor
    · have hL := bstar_left 9 N a hNZ hWAL (by omega) hji
      have hR := bstar_right 9 N a hNZ hWAR (by omega) hji
      have hiWord := oneChangeIndex_spec a i
      have hjWord := oneChangeIndex_spec a j
      have hgap := pair18_one_gap (oneChangeIndex a j) (oneChangeIndex a i) (a j i)
        (by rw [← hjWord ⟨(a j i).val, by omega⟩]; exact hL.1)
        (by rw [← hjWord ⟨(a j i).val + 1, by omega⟩]; exact hL.2)
        (by rw [← hiWord ⟨(a j i).val, by omega⟩]; exact hR.1)
        (by rw [← hiWord ⟨(a j i).val + 1, by omega⟩]; exact hR.2)
      exact hgap hfloor.symm
  have hcard := Fintype.card_le_of_injective f hinj
  simpa using hcard

private theorem edgeDomain9_self_empty (b : Fin 9 → Bool) :
    edgeDomain9 b b = ∅ := by
  ext r
  constructor
  · intro hr
    change r ∈ Finset.univ.filter (fun r =>
      extend18 b ⟨r.val, by omega⟩ = true ∧
      extend18 b ⟨r.val + 1, by omega⟩ = true ∧
      extend18 b ⟨r.val, by omega⟩ = false ∧
      extend18 b ⟨r.val + 1, by omega⟩ = false) at hr
    rcases Finset.mem_filter.mp hr with ⟨_, ⟨h, _, h', _⟩⟩
    rw [h] at h'
    contradiction
  · intro hr
    simp at hr

private theorem three_change_vertices_bound {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) :
    (threeChangeVertices a).card ≤ 11 := by
  classical
  let S := (threeChangeVertices a).image (fun j => bstarKey9 a j)
  have hsub : S ⊆ threeCodeKeys := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    have hj' : j ∈ Finset.univ.filter (fun j => bstarKey9 a j ∈ threeCodeKeys) := by
      simpa [threeChangeVertices] using hj
    exact (Finset.mem_filter.mp hj').2
  have hsound : ∀ {i j : Fin N}, i < j →
      a i j ∈ edgeDomain9 (key9 (bstarKey9 a i)) (key9 (bstarKey9 a j)) := by
    intro i j hij
    exact bstar_label_mem_domain a hNZ hWAR hWAL hij
  have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → compatibleKey9 x y = true := by
    intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hijne : i ≠ j := by
      intro hij
      subst j
      exact hxy rfl
    rcases lt_or_gt_of_ne hijne with hij | hji
    · have hm := hsound hij
      have hdom : edgeDomain9 (key9 (bstarKey9 a i))
          (key9 (bstarKey9 a j)) ≠ ∅ := by
        intro hempty
        rw [hempty] at hm
        simp at hm
      simpa [compatibleKey9, hdom]
    · have hm := hsound hji
      have hdom : edgeDomain9 (key9 (bstarKey9 a j))
          (key9 (bstarKey9 a i)) ≠ ∅ := by
        intro hempty
        rw [hempty] at hm
        simp at hm
      simpa [compatibleKey9, hdom]
  have hSbound : S.card ≤ 11 := by
    by_contra hnot
    have hlarge : 12 ≤ S.card := by omega
    by_cases hpivot : ∃ x ∈ S, x ∈ orbitKey9 24 ∪ orbitKey9 28
    · have hb := three_change_BC_bound S hsub hpair hpivot
      omega
    · have hsubAE : S ⊆ orbitKey9 12 ∪ orbitKey9 56 := by
        intro x hx
        have hxcode : x ∈ orbitKey9 12 ∪ orbitKey9 24 ∪ orbitKey9 28 ∪ orbitKey9 56 := by
          simpa [threeCodeKeys] using hsub hx
        rcases Finset.mem_union.mp hxcode with hABC | hE
        · rcases Finset.mem_union.mp hABC with hAB | hC
          · rcases Finset.mem_union.mp hAB with hA | hB
            · exact Finset.mem_union.mpr (Or.inl hA)
            · exact False.elim (hpivot ⟨x, hx,
                Finset.mem_union.mpr (Or.inl hB)⟩)
          · exact False.elim (hpivot ⟨x, hx,
              Finset.mem_union.mpr (Or.inr hC)⟩)
        · exact Finset.mem_union.mpr (Or.inr hE)
      have hAE := three_change_AE_bound S hsubAE hpair
      have h12 : S.card = 12 := by omega
      rcases three_change_AE_saturation_patterns S hsubAE hpair h12 with hEven | hOdd
      · rcases hEven with ⟨h249, h227, h486, h398, h408, h56, h318⟩
        have lift {k : ℕ} (hk : k ∈ S) : ∃ j : Fin N, bstarKey9 a j = k := by
          change k ∈ (threeChangeVertices a).image (fun j => bstarKey9 a j) at hk
          rcases Finset.mem_image.mp hk with ⟨j, _, hjk⟩
          exact ⟨j, hjk⟩
        obtain ⟨i249, hi249⟩ := lift h249
        obtain ⟨i227, hi227⟩ := lift h227
        obtain ⟨i486, hi486⟩ := lift h486
        obtain ⟨i398, hi398⟩ := lift h398
        obtain ⟨i408, hi408⟩ := lift h408
        obtain ⟨i56, hi56⟩ := lift h56
        obtain ⟨i318, hi318⟩ := lift h318
        have hbad := no_even_ae_actual_pattern a hTB (fun i => bstarKey9 a i) hsound
          ⟨i249, i227, i486, i398, i408, i56, i318,
            hi249, hi227, hi486, hi398, hi408, hi56, hi318⟩
        exact hbad.elim
      · rcases hOdd with ⟨h415, h455, h103, h113, h25, h284, h124⟩
        have lift {k : ℕ} (hk : k ∈ S) : ∃ j : Fin N, bstarKey9 a j = k := by
          change k ∈ (threeChangeVertices a).image (fun j => bstarKey9 a j) at hk
          rcases Finset.mem_image.mp hk with ⟨j, _, hjk⟩
          exact ⟨j, hjk⟩
        obtain ⟨i415, hi415⟩ := lift h415
        obtain ⟨i455, hi455⟩ := lift h455
        obtain ⟨i103, hi103⟩ := lift h103
        obtain ⟨i113, hi113⟩ := lift h113
        obtain ⟨i25, hi25⟩ := lift h25
        obtain ⟨i284, hi284⟩ := lift h284
        obtain ⟨i124, hi124⟩ := lift h124
        have hbad := no_odd_ae_actual_pattern a hTB (fun i => bstarKey9 a i) hsound
          ⟨i415, i455, i103, i113, i25, i284, i124,
            hi415, hi455, hi103, hi113, hi25, hi284, hi124⟩
        exact hbad.elim
  have hinj : Set.InjOn (fun j => bstarKey9 a j)
      (↑(threeChangeVertices a) : Set (Fin N)) := by
    intro i hi j hj hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hil | hjl
    · have hm := hsound hil
      have hm' : a i j ∈ edgeDomain9 (key9 (bstarKey9 a i))
          (key9 (bstarKey9 a i)) := by
        simpa [hij] using hm
      rw [edgeDomain9_self_empty] at hm'
      simp at hm'
    · have hm := hsound hjl
      have hm' : a j i ∈ edgeDomain9 (key9 (bstarKey9 a j))
          (key9 (bstarKey9 a j)) := by
        simpa [hij] using hm
      rw [edgeDomain9_self_empty] at hm'
      simp at hm'
  have hcardImage : S.card = (threeChangeVertices a).card := by
    dsimp [S]
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    exact hinj hi hj hij
  calc
    (threeChangeVertices a).card = S.card := hcardImage.symm
    _ ≤ 11 := hSbound

private theorem tb_bound_n5 {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) : N ≤ 20 := by
  classical
  have hcover : (Finset.univ : Finset (Fin N)) ⊆
      oneChangeVertices a ∪ threeChangeVertices a := by
    intro j _
    rcases bstar_classify_n5 a hNZ hWAR hWAL j with hone | hthree
    · apply Finset.mem_union.mpr (Or.inl ?_)
      change j ∈ Finset.univ.filter (oneChangePattern a)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hone⟩
    · apply Finset.mem_union.mpr (Or.inr ?_)
      change j ∈ Finset.univ.filter (fun j => bstarKey9 a j ∈ threeCodeKeys)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hthree⟩
  have hcount : N ≤ (oneChangeVertices a).card + (threeChangeVertices a).card := by
    calc
      N = (Finset.univ : Finset (Fin N)).card := by simp
      _ ≤ (oneChangeVertices a ∪ threeChangeVertices a).card := Finset.card_le_card hcover
      _ ≤ (oneChangeVertices a).card + (threeChangeVertices a).card := Finset.card_union_le _ _
  have hOne := one_change_vertices_bound a hNZ hWAR hWAL
  have hThree := three_change_vertices_bound a hTB hNZ hWAR hWAL
  omega

theorem tb_bound_n4_usable {N : ℕ} (a : Fin N → Fin N → Fin 7)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 6))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 6)) : N ≤ 10 := by
  exact tb_bound_n4 a hTB hNZ hWAR hWAL

theorem tb_bound_n5_usable {N : ℕ} (a : Fin N → Fin N → Fin 9)
    (hTB : ∀ i j k : Fin N, i < j → j < k →
      (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j))
    (hNZ : ∀ i j k : Fin N, i < j → j < k →
      (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j)
    (hWAR : ∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
      ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 8))
    (hWAL : ∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
      ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 8)) : N ≤ 20 := by
  exact tb_bound_n5 a hTB hNZ hWAR hWAL

end OMA.SendovH2R2Support

namespace OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2

def H1 : Prop :=
  ∀ {n N : ℕ}, 4 ≤ n → (n = 4 ∨ n = 5) →
    ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
      (∀ i j k : Fin N, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
      (∀ i j k : Fin N, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
      (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
      (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
      N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

def H2 : Prop :=
  ∀ {n N : ℕ}, (hn : 6 ≤ n) → (hN : 2 ≤ N) →
    ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
      (∀ i j k : Fin N, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
      (∀ i j k : Fin N, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
      (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
      (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
      ((a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 0 ∨
        (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) = 2 * n - 2) →
      N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

def H3 : Prop :=
  ∀ {n N : ℕ}, (hn : 6 ≤ n) → (hN : 2 ≤ N) →
    ∀ (a : Fin N → Fin N → Fin (2 * n - 1)),
      (∀ i j k : Fin N, i < j → j < k →
        (a i j ≤ a i k ∧ a i k ≤ a j k) ∨ (a j k ≤ a i k ∧ a i k ≤ a i j)) →
      (∀ i j k : Fin N, i < j → j < k →
        (a i j : ℕ) + 2 ≤ a j k ∨ (a j k : ℕ) + 2 ≤ a i j) →
      (∀ j k₁ k₂ : Fin N, j < k₁ → j < k₂ →
        ¬((a j k₁ : ℕ) = 0 ∧ (a j k₂ : ℕ) = 2 * n - 2)) →
      (∀ i₁ i₂ j : Fin N, i₁ < j → i₂ < j →
        ¬((a i₁ j : ℕ) = 0 ∧ (a i₂ j : ℕ) = 2 * n - 2)) →
      (1 ≤ (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) ∧
        (a (⟨0, by omega⟩ : Fin N) (⟨N - 1, by omega⟩ : Fin N) : ℕ) ≤ 2 * n - 3) →
      N ≤ 2 ^ (n - 1) + 2 ^ (n - 3)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1.H2 := by
  intro hFinite hBoundary hInterior n N hn a hTB hNZ hWAR hWAL
  by_cases hN : 2 ≤ N
  · by_cases hn4 : n = 4
    · have h := hFinite hn (Or.inl hn4) a hTB hNZ hWAR hWAL
      simpa [hn4] using h
    · by_cases hn5 : n = 5
      · have h := hFinite hn (Or.inr hn5) a hTB hNZ hWAR hWAL
        simpa [hn5] using h
      · have hn6 : 6 ≤ n := by omega
        let p : Fin N := ⟨0, by omega⟩
        let q : Fin N := ⟨N - 1, by omega⟩
        by_cases hedge : (a p q : ℕ) = 0 ∨ (a p q : ℕ) = 2 * n - 2
        · exact hBoundary hn6 hN a hTB hNZ hWAR hWAL (by simpa [p, q] using hedge)
        · have hlt : (a p q : ℕ) < 2 * n - 1 := (a p q).isLt
          have hInteriorRange : 1 ≤ (a p q : ℕ) ∧ (a p q : ℕ) ≤ 2 * n - 3 := by omega
          exact hInterior hn6 hN a hTB hNZ hWAR hWAL (by simpa [p, q] using hInteriorRange)
  · have hpow : 0 < 2 ^ (n - 1) + 2 ^ (n - 3) := by positivity
    omega

end OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R2
