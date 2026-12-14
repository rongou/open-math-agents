import OMAStatements.S_mo_224548
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224548

open OMA.S_mo_224548

theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold unpair pair
  by_cases h : a < b
  · rw [if_pos h]
    have hs : Nat.sqrt (b * b + a) = b := Nat.sqrt_add_eq b (by omega)
    simp only [hs, Nat.add_sub_cancel_left, if_pos h]
  · rw [if_neg h]
    have hs : Nat.sqrt (a * a + a + b) = a := by
      rw [Nat.add_assoc]; exact Nat.sqrt_add_eq a (by omega)
    simp only [hs]
    rw [if_neg (by omega)]
    congr 1
    omega

theorem ev_tag0 (base : Nat → Nat → Nat → Option Nat) (p x t : Nat) (h : p % 4 = 0) :
    evalM base p x (t + 1) = runBase base (p / 4) x t := by
  rw [evalM]; simp [h]

theorem ev_tag1 (base : Nat → Nat → Nat → Option Nat) (p x t : Nat) (h : p % 4 = 1) :
    evalM base p x (t + 1) =
      match evalM base (p / 4) x t with
        | none => none
        | some B =>
            if B + 1 ≤ t then
              match evalM base (unpair x).1 x B with
              | some v => some (if v % 2 = 1 then 0 else 1)
              | none => some 0
            else none := by
  rw [evalM]
  rcases hB : evalM base (p / 4) x t with _ | B
  · simp [h]
  · simp only [h]
    simp only [reduceIte, one_ne_zero]
    by_cases hb : B + 1 ≤ t
    · rw [dif_pos hb, if_pos hb]
      rcases evalM base (unpair x).1 x B with _ | v <;> rfl
    · rw [dif_neg hb, if_neg hb]

theorem ev_tag2 (base : Nat → Nat → Nat → Option Nat) (p x t : Nat) (h : p % 4 = 2) :
    evalM base p x (t + 1) =
      if (x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2 ≤ t ∧
          2 ^ (x ^ (unpair (unpair (p / 4)).2).1 + (unpair (unpair (p / 4)).2).1) *
            (x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2 + 1) ≤ t) then
        some (scanWitness (fun w => evalM base (unpair (p / 4)).1 (pair x w)
          (Nat.min (x ^ (unpair (unpair (p / 4)).2).2 + (unpair (unpair (p / 4)).2).2) t))
          (2 ^ (x ^ (unpair (unpair (p / 4)).2).1 + (unpair (unpair (p / 4)).2).1)))
      else none := by
  rw [evalM]; simp only [h]; simp

theorem ev_tag3 (base : Nat → Nat → Nat → Option Nat) (p x t : Nat) (h : p % 4 = 3) :
    evalM base p x (t + 1) =
      if (unpair x).2 < 2 ^ ((pair (unpair x).1 ((unpair x).1 * (unpair x).1)) ^
          (unpair (p / 4)).2 + (unpair (p / 4)).2) then
        evalM base (unpair (p / 4)).1
          (pair (pair (unpair x).1 ((unpair x).1 * (unpair x).1)) (unpair x).2) t
      else some 0 := by
  rw [evalM]; simp only [h]; simp


theorem runBase_mono (base : Nat → Nat → Nat → Option Nat) (p x : Nat) (v : Nat) :
    ∀ t₁ t₂, t₁ ≤ t₂ → runBase base p x t₁ = some v → runBase base p x t₂ = some v := by
  intro t₁ t₂ h
  induction h with
  | refl => exact id
  | step _ ih =>
    intro h1
    rw [runBase, ih h1]

theorem ev_mono (base : Nat → Nat → Nat → Option Nat) :
    ∀ t₁ p x t₂ v, t₁ ≤ t₂ → evalM base p x t₁ = some v → evalM base p x t₂ = some v := by
  intro t₁
  induction t₁ using Nat.strong_induction_on with
  | _ t₁ ih =>
  intro p x t₂ v hle hev
  match t₁, t₂, hle, hev with
  | 0, _, _, hev => simp [evalM] at hev
  | s + 1, 0, hle, _ => omega
  | s + 1, s' + 1, hle, hev =>
    have hs : s ≤ s' := by omega
    have h4 : p % 4 < 4 := Nat.mod_lt _ (by omega)
    have hcases : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hcases with h | h | h | h
    · rw [ev_tag0 _ _ _ _ h] at hev ⊢
      exact runBase_mono base _ _ _ s s' hs hev
    · rw [ev_tag1 _ _ _ _ h] at hev ⊢
      cases hB : evalM base (p / 4) x s with
      | none => rw [hB] at hev; simp at hev
      | some B =>
        rw [hB] at hev
        rw [ih s (by omega) _ _ s' B hs hB]
        simp only at hev ⊢
        by_cases hb : B + 1 ≤ s
        · rw [if_pos hb] at hev; rw [if_pos (by omega)]; exact hev
        · rw [if_neg hb] at hev; simp at hev
    · rw [ev_tag2 _ _ _ _ h] at hev ⊢
      split_ifs at hev with hc
      · rw [if_pos ⟨by omega, by omega⟩]
        have e1 : ∀ a b : Nat, a ≤ b → Nat.min a b = a := fun a b h => Nat.min_eq_left h
        rw [e1 _ _ hc.1] at hev
        rw [e1 _ _ (by omega)]
        exact hev
    · rw [ev_tag3 _ _ _ _ h] at hev ⊢
      split_ifs at hev ⊢ with hc
      · exact ih s (by omega) _ _ s' v hs hev
      · exact hev

theorem scan_odd (chk : Nat → Option Nat) (n : Nat) :
    scanWitness chk n % 2 = 1 ↔ ∃ w, w < n ∧ ∃ v, chk w = some v ∧ v % 2 = 1 := by
  induction n with
  | zero => simp [scanWitness]
  | succ n ih =>
    rw [scanWitness]
    cases hc : chk n with
    | none =>
      simp only
      rw [ih]
      constructor
      · rintro ⟨w, hw, v, h1, h2⟩; exact ⟨w, by omega, v, h1, h2⟩
      · rintro ⟨w, hw, v, h1, h2⟩
        have : w ≠ n := by rintro rfl; rw [hc] at h1; simp at h1
        exact ⟨w, by omega, v, h1, h2⟩
    | some u =>
      simp only
      by_cases hu : u % 2 = 1
      · rw [if_pos hu]; simp only [Nat.one_mod, true_iff]; exact ⟨n, by omega, u, hc, hu⟩
      · rw [if_neg hu, ih]
        constructor
        · rintro ⟨w, hw, v, h1, h2⟩; exact ⟨w, by omega, v, h1, h2⟩
        · rintro ⟨w, hw, v, h1, h2⟩
          have : w ≠ n := by rintro rfl; rw [hc] at h1; simp at h1; omega
          exact ⟨w, by omega, v, h1, h2⟩

/-- the diagonal language of a clock program -/
def diagL (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat) (x : Nat) : Prop :=
  ∃ v, evalM base (unpair x).1 x (T x) = some v ∧ v % 2 = 0

theorem diag_in (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat) (pT : Nat)
    (hT : ∀ x, evalM base pT x (T x) = some (T x)) :
    InDTIME base (fun n => T n + 2) (diagL base T) := by
  refine ⟨4 * pT + 1, fun x => ?_⟩
  have h : (4 * pT + 1) % 4 = 1 := by omega
  have hd : (4 * pT + 1) / 4 = pT := by omega
  have hc : evalM base pT x (T x + 1) = some (T x) := ev_mono base _ _ _ _ _ (by omega) (hT x)
  show ∃ v, evalM base (4 * pT + 1) x (T x + 1 + 1) = some v ∧ _
  rw [ev_tag1 _ _ _ _ h, hd, hc]
  simp only
  rw [if_pos (le_refl _)]
  cases he : evalM base (unpair x).1 x (T x) with
  | none =>
    refine ⟨0, rfl, ?_⟩
    simp [diagL, he]
  | some u =>
    refine ⟨if u % 2 = 1 then 0 else 1, rfl, ?_⟩
    simp only [diagL, he, Option.some.injEq, exists_eq_left']
    by_cases hu : u % 2 = 1
    · rw [if_pos hu]; constructor <;> intro <;> omega
    · rw [if_neg hu]; constructor <;> intro <;> omega

theorem diag_notin (base : Nat → Nat → Nat → Option Nat) (T f : Nat → Nat)
    (hf : ∀ q : Nat, ∃ y : Nat, f (pair q y) ≤ T (pair q y)) :
    ¬ InDTIME base f (diagL base T) := by
  rintro ⟨p, hp⟩
  obtain ⟨y, hy⟩ := hf p
  obtain ⟨v, hv, hL⟩ := hp (pair p y)
  have h2 := ev_mono base _ _ _ _ _ hy hv
  have hu : (unpair (pair p y)).1 = p := by rw [unpair_pair]
  have : diagL base T (pair p y) ↔ v % 2 = 0 := by
    simp only [diagL, hu, h2, Option.some.injEq, exists_eq_left']
  rw [this] at hL
  omega

theorem pair_ge (q N : Nat) : N ≤ pair q N := by
  unfold pair
  split_ifs with h
  · nlinarith
  · omega

theorem diag_notP (base : Nat → Nat → Nat → Option Nat) (T : Nat → Nat) (hS : SuperPoly T) :
    ¬ InP base (diagL base T) := by
  rintro ⟨k, c, hk⟩
  refine diag_notin base T _ ?_ hk
  intro q
  obtain ⟨N, hN⟩ := hS k c
  exact ⟨N, hN _ (pair_ge q N)⟩


theorem powsum (x a b : Nat) : x ^ a + x ^ b ≤ x ^ (a + b + 3) + 2 := by
  rcases x with _ | _ | x
  · have h1 : (0 : Nat) ^ a ≤ 1 := by cases a <;> simp
    have h2 : (0 : Nat) ^ b ≤ 1 := by cases b <;> simp
    calc (0 : Nat) ^ a + 0 ^ b ≤ 1 + 1 := Nat.add_le_add h1 h2
      _ ≤ _ := Nat.le_add_left _ _
  · simp
  · have h1 : (x + 2) ^ a ≤ (x + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (x + 2) ^ b ≤ (x + 2) ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : 2 ≤ (x + 2) ^ 3 := by
      calc 2 ≤ x + 2 := by omega
        _ = (x + 2) ^ 1 := by ring
        _ ≤ (x + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (x + 1 + 1) ^ (a + b + 3) = (x + 2) ^ (a + b) * (x + 2) ^ 3 := by
      rw [pow_add]
    rw [h4]
    show (x + 2) ^ a + (x + 2) ^ b ≤ (x + 2) ^ (a + b) * (x + 2) ^ 3 + 2
    have h5 : (x + 2) ^ (a + b) * 2 ≤ (x + 2) ^ (a + b) * (x + 2) ^ 3 := Nat.mul_le_mul_left _ h3
    omega

theorem exp_bound (x kw kt : Nat) :
    2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) + 1 ≤ 2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) := by
  have a : x ^ kt + kt + 1 ≤ 2 ^ (x ^ kt + kt) := Nat.lt_two_pow_self
  have b : 1 ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt)) := Nat.one_le_two_pow
  have c := powsum x kw kt
  calc 2 ^ (x ^ kw + kw) * (x ^ kt + kt + 1) + 1
      ≤ 2 ^ (x ^ kw + kw) * 2 ^ (x ^ kt + kt) + 1 := by gcongr
    _ = 2 ^ (x ^ kw + kw + (x ^ kt + kt)) + 1 := by rw [← pow_add]
    _ ≤ 2 ^ (x ^ kw + kw + (x ^ kt + kt)) * 2 := by omega
    _ = 2 ^ (x ^ kw + kw + (x ^ kt + kt) + 1) := by rw [pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

theorem np_exp (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop) (h : InNP base L) :
    InEXP base L := by
  obtain ⟨pv, kw, kt, _, hL⟩ := h
  refine ⟨kw + kt + 3, 4 * pair pv (pair kw kt) + 2, fun x => ?_⟩
  have hb := exp_bound x kw kt
  obtain ⟨t, ht⟩ : ∃ t, 2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) = t + 1 :=
    ⟨2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3)) - 1, by omega⟩
  have h2 : (4 * pair pv (pair kw kt) + 2) % 4 = 2 := by omega
  have hd : (4 * pair pv (pair kw kt) + 2) / 4 = pair pv (pair kw kt) := by omega
  show ∃ v, evalM base _ x (2 ^ (x ^ (kw + kt + 3) + (kw + kt + 3))) = some v ∧ _
  rw [ht, ev_tag2 _ _ _ _ h2, hd, unpair_pair, unpair_pair]
  simp only
  have hW : 1 ≤ 2 ^ (x ^ kw + kw) := Nat.one_le_two_pow
  have hV : x ^ kt + kt ≤ t := by nlinarith
  rw [if_pos ⟨hV, by omega⟩]
  refine ⟨_, rfl, ?_⟩
  have e1 : ∀ a b : Nat, a ≤ b → Nat.min a b = a := fun a b h => Nat.min_eq_left h
  rw [e1 _ _ hV, scan_odd, hL x]

theorem pair_small (x : Nat) (h : x ≤ 1) : pair x (x * x) ≤ 3 := by
  interval_cases x <;> simp [pair]

theorem pair_big (x : Nat) (h : 2 ≤ x) : pair x (x * x) ≤ x ^ 8 := by
  unfold pair
  have hxx : x ≤ x * x := Nat.le_mul_of_pos_right x (by omega)
  have hx4 : x * x ≤ x * x * (x * x) := Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
  rw [if_pos (lt_of_lt_of_le (by omega : x < x * 2) (Nat.mul_le_mul_left x h))]
  have h2 : x * x * (x * x) * 2 ≤ x ^ 8 := by
    have : x ^ 8 = x * x * (x * x) * (x * x * (x * x)) := by ring
    rw [this]
    exact Nat.mul_le_mul_left _ (le_trans (le_trans (by norm_num) (Nat.mul_le_mul h h)) hx4)
  omega

theorem pad_bound (k : Nat) : ∃ K, 1 ≤ K ∧ ∀ x, (pair x (x * x)) ^ k + k + 1 ≤ x ^ K + K := by
  have hs : ∀ x, x ≤ 1 → (pair x (x * x)) ^ k ≤ 3 ^ k := fun x hx =>
    Nat.pow_le_pow_left (pair_small x hx) k
  refine ⟨8 * k + 3 ^ k + k + 1, Nat.le_add_left 1 _, fun x => ?_⟩
  generalize 3 ^ k = M at hs ⊢
  by_cases hx : x ≤ 1
  · have := hs x hx
    omega
  · have h1 : (pair x (x * x)) ^ k ≤ (x ^ 8) ^ k := Nat.pow_le_pow_left (pair_big x (by omega)) k
    have h2 : (x ^ 8) ^ k ≤ x ^ (8 * k + M + k + 1) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem eval_pad (base : Nat → Nat → Nat → Option Nat) (pv kw x w t : Nat) :
    evalM base (4 * pair pv kw + 3) (pair x w) (t + 1) =
      if w < 2 ^ ((pair x (x * x)) ^ kw + kw) then
        evalM base pv (pair (pair x (x * x)) w) t else some 0 := by
  have h3 : (4 * pair pv kw + 3) % 4 = 3 := by omega
  have hd : (4 * pair pv kw + 3) / 4 = pair pv kw := by omega
  rw [ev_tag3 _ _ _ _ h3, hd, unpair_pair, unpair_pair]

theorem np_pad (base : Nat → Nat → Nat → Option Nat) (L : Nat → Prop) (h : InNP base L) :
    InNP base (fun x => L (pair x (x * x))) := by
  obtain ⟨pv, kw, kt, htot, hL⟩ := h
  obtain ⟨Kw, hKw1, hKw⟩ := pad_bound kw
  obtain ⟨Kt, hKt1, hKt⟩ := pad_bound kt
  have key : ∀ x w, ∃ t, x ^ Kt + Kt = t + 1 ∧ (pair x (x * x)) ^ kt + kt ≤ t ∧
      evalM base (4 * pair pv kw + 3) (pair x w) (x ^ Kt + Kt) =
      if w < 2 ^ ((pair x (x * x)) ^ kw + kw) then
        evalM base pv (pair (pair x (x * x)) w) t else some 0 := by
    intro x w
    have := hKt x
    obtain ⟨t, ht⟩ : ∃ t, x ^ Kt + Kt = t + 1 := ⟨x ^ Kt + Kt - 1, by omega⟩
    refine ⟨t, ht, by omega, ?_⟩
    rw [ht, eval_pad]
  have hWle : ∀ x, 2 ^ ((pair x (x * x)) ^ kw + kw) ≤ 2 ^ (x ^ Kw + Kw) := fun x =>
    Nat.pow_le_pow_right (by omega) (by have := hKw x; omega)
  refine ⟨4 * pair pv kw + 3, Kw, Kt, ?_, ?_⟩
  · intro x w _
    obtain ⟨t, _, hle, he⟩ := key x w
    rw [he]
    split_ifs with hw
    · obtain ⟨v, hv⟩ := htot _ w hw
      exact ⟨v, ev_mono base _ _ _ _ _ hle hv⟩
    · exact ⟨0, rfl⟩
  · intro x
    show L (pair x (x * x)) ↔ _
    rw [hL]
    constructor
    · rintro ⟨w, hw, v, hv, hodd⟩
      obtain ⟨t, _, hle, he⟩ := key x w
      refine ⟨w, lt_of_lt_of_le hw (hWle x), v, ?_, hodd⟩
      rw [he, if_pos hw]
      exact ev_mono base _ _ _ _ _ hle hv
    · rintro ⟨w, _, v, hv, hodd⟩
      obtain ⟨t, _, hle, he⟩ := key x w
      rw [he] at hv
      split_ifs at hv with hw
      · obtain ⟨v0, hv0⟩ := htot _ w hw
        have := ev_mono base _ _ _ _ _ hle hv0
        rw [this, Option.some.injEq] at hv
        subst hv
        exact ⟨w, hw, v0, hv0, hodd⟩
      · simp only [Option.some.injEq] at hv
        omega

end OMA.X224548

theorem OMA.solution : type_of% @OMA.S_mo_224548.main := by
  refine ⟨⟨OMA.X224548.unpair_pair, fun base p x t₁ t₂ v h1 h2 =>
    OMA.X224548.ev_mono base t₁ p x t₂ v h1 h2⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨OMA.X224548.np_exp, ?_⟩,
    ⟨?_, OMA.X224548.np_pad⟩⟩
  · rintro base T f ⟨pT, hT⟩ hf
    exact ⟨_, OMA.X224548.diag_in base T pT hT, OMA.X224548.diag_notin base T f hf⟩
  · rintro base T ⟨pT, hT⟩ hS
    exact ⟨_, OMA.X224548.diag_in base T pT hT, OMA.X224548.diag_notP base T hS⟩
  · rintro base T ⟨pT, hT⟩ hS hsub
    exact ⟨_, hsub _ (OMA.X224548.diag_in base T pT hT), OMA.X224548.diag_notP base T hS⟩
  · rintro base hNP T ⟨pT, hT⟩ hS hsub
    exact OMA.X224548.diag_notP base T hS (hNP _ (hsub _ (OMA.X224548.diag_in base T pT hT)))
  · rintro base T ⟨pT, hT⟩ hS hsub
    obtain ⟨k, hk⟩ := OMA.X224548.np_exp base _ (hsub _ (OMA.X224548.diag_in base T pT hT))
    refine OMA.X224548.diag_notin base T _ ?_ hk
    intro q
    obtain ⟨N, hN⟩ := hS k
    exact ⟨N, hN _ (OMA.X224548.pair_ge q N)⟩
  · rintro base T₀ T hNP ⟨pT, hT⟩ hf hsub
    exact OMA.X224548.diag_notin base T T₀ hf (hNP _ (hsub _ (OMA.X224548.diag_in base T pT hT)))
