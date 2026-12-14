import OMAReductions.R_mo_512496_R1
import Mathlib

namespace OMA.P_mo_512496_R1_H4

open OMA.S_mo_512496 Matrix

private lemma det_add_const_of_sum_zero {X : Type} [Fintype X] [DecidableEq X]
    (A : Matrix X X ℚ) (v₀ : X) (c : ℚ)
    (hrow : ∀ x : X, ∑ y : X, A x y = 0)
    (hcol : ∀ y : X, ∑ x : X, A x y = 0) :
    (Matrix.of (fun x y : X => A x y + c)).det =
      c * (Fintype.card X : ℚ) ^ 2 *
        (A.submatrix (Subtype.val : {u : X // u ≠ v₀} → X) Subtype.val).det := by
  let X' := {u : X // u ≠ v₀}
  let N : ℚ := (Fintype.card X : ℚ)
  have hcard_pos : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨v₀⟩
  have hN : N ≠ 0 := by
    dsimp only [N]
    exact_mod_cast hcard_pos.ne'
  let e : Unit ⊕ X' ≃ X :=
    { toFun := fun i => match i with
        | .inl () => v₀
        | .inr u => u.val
      invFun := fun x => if h : x = v₀ then .inl () else .inr ⟨x, h⟩
      left_inv := by
        rintro (⟨⟩ | ⟨u, hu⟩)
        · simp
        · simp [hu]
      right_inv := by
        intro x
        by_cases h : x = v₀ <;> simp [h] }
  let M₀ : Matrix (Unit ⊕ X') (Unit ⊕ X') ℚ :=
    (Matrix.of (fun x y : X => A x y + c)).submatrix e e
  have hdet₀ : (Matrix.of (fun x y : X => A x y + c)).det = M₀.det :=
    (Matrix.det_submatrix_equiv_self e _).symm
  have hrow' : ∀ i : Unit ⊕ X', ∑ j : Unit ⊕ X', A (e i) (e j) = 0 :=
    fun i => by rw [Equiv.sum_comp e (fun y => A (e i) y)]; exact hrow (e i)
  have hcol' : ∀ j : Unit ⊕ X', ∑ i : Unit ⊕ X', A (e i) (e j) = 0 :=
    fun j => by rw [Equiv.sum_comp e (fun x => A x (e j))]; exact hcol (e j)
  have hsum_const : (∑ _ : Unit ⊕ X', (1 : ℚ)) = N := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have hc : Fintype.card (Unit ⊕ X') = Fintype.card X := Fintype.card_congr e
    dsimp only [N]
    exact_mod_cast hc
  let onesCol : Matrix X' Unit ℚ := Matrix.of (fun _ _ => 1)
  let U₁ : Matrix (Unit ⊕ X') (Unit ⊕ X') ℚ := Matrix.fromBlocks 1 0 onesCol 1
  have hU₁_det : U₁.det = 1 := by simp [U₁]
  have hU₁_col0 : ∀ b : Unit ⊕ X', U₁ b (.inl ()) = 1 := by
    rintro (⟨⟩ | u)
    · simp [U₁]
    · simp [U₁, onesCol]
  have hU₁_col1 : ∀ (b : Unit ⊕ X') (w : X'),
      U₁ b (.inr w) = match b with | .inl () => 0 | .inr b' => if b' = w then 1 else 0 := by
    rintro (⟨⟩ | b') w <;> simp [U₁, Matrix.one_apply]
  let M₁ : Matrix (Unit ⊕ X') (Unit ⊕ X') ℚ :=
    Matrix.fromBlocks
      (Matrix.of (fun _ _ : Unit => c * N ^ 2))
      (Matrix.of (fun (_ : Unit) (_ : X') => c * N))
      (Matrix.of (fun (_ : X') (_ : Unit) => c * N))
      (Matrix.of (fun u w : X' => A u.val w.val + c))
  have hM₁ : U₁.transpose * M₀ * U₁ = M₁ := by
    have hR : ∀ a : Unit ⊕ X', (M₀ * U₁) a (.inl ()) = c * N := by
      intro a
      rw [Matrix.mul_apply]
      simp only [hU₁_col0, mul_one, M₀, Matrix.submatrix_apply, Matrix.of_apply]
      rw [Finset.sum_add_distrib, hrow' a, zero_add]
      have hc : (∑ _ : Unit ⊕ X', c) = (∑ _ : Unit ⊕ X', (1 : ℚ)) * c := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hc, hsum_const]
      ring
    have hRw : ∀ (a : Unit ⊕ X') (w : X'), (M₀ * U₁) a (.inr w) = A (e a) w.val + c := by
      intro a w
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp [hU₁_col1, M₀, e]
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    rcases i with ⟨⟩ | u <;> rcases j with ⟨⟩ | w
    · simp only [Matrix.transpose_apply, hU₁_col0, one_mul, hR, M₁, Matrix.fromBlocks_apply₁₁,
        Matrix.of_apply]
      have hc : (∑ _ : Unit ⊕ X', c * N) = (∑ _ : Unit ⊕ X', (1 : ℚ)) * (c * N) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [hc, hsum_const]
      ring
    · simp only [Matrix.transpose_apply, hU₁_col0, one_mul, hRw, M₁, Matrix.fromBlocks_apply₁₂,
        Matrix.of_apply]
      have hcw : ∑ a : Unit ⊕ X', A (e a) w.val = 0 := hcol' (.inr w)
      rw [Finset.sum_add_distrib, hcw, zero_add]
      have hc : (∑ _ : Unit ⊕ X', c) = (∑ _ : Unit ⊕ X', (1 : ℚ)) * c := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hc, hsum_const]
      ring
    · rw [Fintype.sum_sum_type]
      simp [Matrix.transpose_apply, hU₁_col1, hR, M₁]
    · rw [Fintype.sum_sum_type]
      simp [Matrix.transpose_apply, hU₁_col1, hRw, M₁, e]
  let U₂ : Matrix (Unit ⊕ X') (Unit ⊕ X') ℚ :=
    Matrix.fromBlocks 1 (Matrix.of (fun (_ : Unit) (_ : X') => -(1 / N))) 0 1
  have hU₂_det : U₂.det = 1 := by simp [U₂]
  have hM₂ : U₂.transpose * M₁ * U₂ =
      Matrix.fromBlocks
        (Matrix.of (fun _ _ : Unit => c * N ^ 2))
        0
        0
        (A.submatrix Subtype.val Subtype.val) := by
    dsimp only [U₂, M₁]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, Matrix.mul_one, add_zero]
    congr 1
    · ext ⟨⟩ w
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply,
        Matrix.zero_apply]
      field_simp [hN]
      ring
    · ext u ⟨⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.zero_apply]
      field_simp [hN]
      ring
    · ext u w
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.submatrix_apply]
      field_simp [hN]
      ring
  have hdet₁ : M₁.det = M₀.det := by
    rw [← hM₁, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU₁_det, one_mul, mul_one]
  have hdet₂ : (U₂.transpose * M₁ * U₂).det = M₁.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hU₂_det, one_mul, mul_one]
  rw [hdet₀, ← hdet₁, ← hdet₂, hM₂, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique]
  simp only [Matrix.of_apply, N]

private def ordSwap {k : ℕ} (r : Fin (k + 1)) : List (Letter k × Letter k) :=
  [((r.castSucc, false), (r.succ, false)), ((r.castSucc, true), (r.succ, true))]

private def extraSwap (k : ℕ) (fork : Bool) : List (Letter k × Letter k) :=
  if fork then [((0, false), (1, true)), ((0, true), (1, false))]
  else [((0, false), (0, true))]

private lemma signedSwaps_eq (k : ℕ) (fork : Bool) :
    signedSwaps k fork = (List.ofFn (fun r : Fin (k + 1) => ordSwap r)) ++ [extraSwap k fork] := by
  unfold signedSwaps adjacent ordSwap extraSwap
  rw [List.map_ofFn]
  rfl

private lemma applySwaps_ord {k : ℕ} (r : Fin (k + 1)) (a : Letter k) :
    applySwaps (ordSwap r) a = (Equiv.swap r.castSucc r.succ a.1, a.2) := by
  rcases a with ⟨x, b⟩
  have hne : r.castSucc ≠ r.succ := (Fin.castSucc_lt_succ).ne
  by_cases h1 : x = r.castSucc
  · subst h1
    cases b <;> simp [ordSwap, applySwaps, Equiv.swap_apply_def, hne, hne.symm]
  · by_cases h2 : x = r.succ
    · subst h2
      cases b <;> simp [ordSwap, applySwaps, Equiv.swap_apply_def, hne, hne.symm]
    · cases b <;> simp [ordSwap, applySwaps, Equiv.swap_apply_def, h1, h2]

private lemma applySwaps_extra_false {k : ℕ} (a : Letter k) :
    applySwaps (extraSwap k false) a = (a.1, if a.1 = 0 then !a.2 else a.2) := by
  rcases a with ⟨x, b⟩
  by_cases hx : x = 0
  · subst hx
    cases b <;> simp [extraSwap, applySwaps, Equiv.swap_apply_def]
  · cases b <;> simp [extraSwap, applySwaps, Equiv.swap_apply_def, hx]

private lemma zero_ne_one_fin (k : ℕ) : (0 : Fin (k + 2)) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  simp at hv

private lemma applySwaps_extra_true {k : ℕ} (a : Letter k) :
    applySwaps (extraSwap k true) a =
      (Equiv.swap 0 1 a.1, if a.1 = 0 ∨ a.1 = 1 then !a.2 else a.2) := by
  rcases a with ⟨x, b⟩
  have h01 : (0 : Fin (k + 2)) ≠ 1 := zero_ne_one_fin k
  have h10 : (1 : Fin (k + 2)) ≠ 0 := h01.symm
  by_cases hx0 : x = 0
  · subst hx0
    cases b <;> simp [extraSwap, applySwaps, Equiv.swap_apply_def, h01, h10]
  · by_cases hx1 : x = 1
    · subst hx1
      cases b <;> simp [extraSwap, applySwaps, Equiv.swap_apply_def, h01, h10]
    · cases b <;> simp [extraSwap, applySwaps, Equiv.swap_apply_def, hx0, hx1]

private def fstPerm {k : ℕ} (fork : Bool) (idx : Fin (k + 1) ⊕ Unit) : Equiv.Perm (Fin (k + 2)) :=
  match idx with
  | .inl r => Equiv.swap r.castSucc r.succ
  | .inr () => if fork then Equiv.swap 0 1 else Equiv.refl _

private def genSwaps {k : ℕ} (fork : Bool) (idx : Fin (k + 1) ⊕ Unit) :
    List (Letter k × Letter k) :=
  match idx with
  | .inl r => ordSwap r
  | .inr () => extraSwap k fork

private lemma sum_signedSwaps {k : ℕ} (fork : Bool) (f : List (Letter k × Letter k) → ℚ) :
    ((signedSwaps k fork).map f).sum = ∑ idx : Fin (k + 1) ⊕ Unit, f (genSwaps fork idx) := by
  rw [signedSwaps_eq, List.map_append, List.sum_append, List.map_ofFn, List.sum_ofFn,
    Fintype.sum_sum_type]
  simp [genSwaps]

private lemma applySwaps_fst {k : ℕ} (fork : Bool) (idx : Fin (k + 1) ⊕ Unit) (a : Letter k) :
    (applySwaps (genSwaps fork idx) a).1 = fstPerm fork idx a.1 := by
  rcases idx with r | ⟨⟩
  · simp [genSwaps, fstPerm, applySwaps_ord]
  · cases fork
    · simp [genSwaps, fstPerm, applySwaps_extra_false]
    · simp [genSwaps, fstPerm, applySwaps_extra_true]

private lemma applySwaps_invol {k : ℕ} (fork : Bool) (idx : Fin (k + 1) ⊕ Unit) (a : Letter k) :
    applySwaps (genSwaps fork idx) (applySwaps (genSwaps fork idx) a) = a := by
  rcases a with ⟨x, b⟩
  rcases idx with r | ⟨⟩
  · simp [genSwaps, applySwaps_ord]
  · cases fork
    · simp only [genSwaps, applySwaps_extra_false]
      by_cases hx : x = 0 <;> simp [hx]
    · have h01 : (0 : Fin (k + 2)) ≠ 1 := zero_ne_one_fin k
      simp only [genSwaps, applySwaps_extra_true]
      by_cases hx0 : x = 0
      · subst hx0; simp [h01.symm]
      · by_cases hx1 : x = 1
        · subst hx1; simp [h01]
        · have hne : Equiv.swap (0 : Fin (k + 2)) 1 x = x :=
            Equiv.swap_apply_of_ne_of_ne hx0 hx1
          simp [hne, hx0, hx1]

private def flipSign {k : ℕ} (a : Letter k) : Letter k := (a.1, !a.2)

private lemma flipSign_invol {k : ℕ} (a : Letter k) : flipSign (flipSign a) = a := by
  rcases a with ⟨x, b⟩
  simp [flipSign]

private lemma applySwaps_flipSign {k : ℕ} (fork : Bool) (idx : Fin (k + 1) ⊕ Unit) (a : Letter k) :
    applySwaps (genSwaps fork idx) (flipSign a) =
      flipSign (applySwaps (genSwaps fork idx) a) := by
  rcases a with ⟨x, b⟩
  rcases idx with r | ⟨⟩
  · simp [genSwaps, flipSign, applySwaps_ord]
  · cases fork
    · by_cases hx : x = 0 <;> cases b <;> simp [genSwaps, flipSign, applySwaps_extra_false, hx]
    · by_cases hx0 : x = 0 <;> by_cases hx1 : x = 1 <;> cases b <;>
        simp [genSwaps, flipSign, applySwaps_extra_true, hx0, hx1]

private lemma singleLap_symm (k : ℕ) (fork : Bool) (x y : Letter k) :
    singleLap k fork x y = singleLap k fork y x := by
  unfold singleLap
  rw [sum_signedSwaps, sum_signedSwaps]
  apply Finset.sum_congr rfl
  intro idx _
  have h1 : (x = y) ↔ (y = x) := eq_comm
  have h2 : applySwaps (genSwaps fork idx) x = y ↔ applySwaps (genSwaps fork idx) y = x := by
    constructor <;> intro h
    · rw [← h, applySwaps_invol]
    · rw [← h, applySwaps_invol]
  simp only [delta, h1, h2]

private lemma singleLap_row_sum (k : ℕ) (fork : Bool) (x : Letter k) :
    ∑ y : Letter k, singleLap k fork x y = 0 := by
  unfold singleLap
  simp_rw [sum_signedSwaps]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro idx _
  simp [Finset.sum_sub_distrib, delta]

private abbrev LCore (k : ℕ) := {u : Letter k // u ≠ (0, false)}

private def cofSingle (k : ℕ) (fork : Bool) : Matrix (LCore k) (LCore k) ℚ :=
  (singleLap k fork).submatrix Subtype.val Subtype.val

private lemma cofSingle_zero (fork : Bool) :
    (cofSingle 0 fork).det = if fork then 4 else 1 := by
  let v0 : LCore 0 := ⟨(0, true), by decide⟩
  let v1 : LCore 0 := ⟨(1, false), by decide⟩
  let v2 : LCore 0 := ⟨(1, true), by decide⟩
  let e : Fin 3 ≃ LCore 0 :=
    { toFun := fun i => if i = 0 then v0 else if i = 1 then v1 else v2
      invFun := fun u =>
        if u.val.1 = 0 then 0 else if u.val.2 = false then 1 else 2
      left_inv := by
        intro i
        fin_cases i <;> decide
      right_inv := by
        rintro ⟨⟨x, b⟩, hne⟩
        fin_cases x <;> cases b
        · exact False.elim (hne rfl)
        · rfl
        · rfl
        · rfl }
  rw [← Matrix.det_submatrix_equiv_self e (cofSingle 0 fork), Matrix.det_fin_three]
  cases fork
  · simp [cofSingle, singleLap, signedSwaps, adjacent, applySwaps, delta, e, v0, v1, v2,
      Equiv.swap_apply_def]
  · simp [cofSingle, singleLap, signedSwaps, adjacent, applySwaps, delta, e, v0, v1, v2,
      Equiv.swap_apply_def]
    norm_num

private lemma cofSingle_succ (k : ℕ) (fork : Bool) :
    (cofSingle (k + 1) fork).det = (cofSingle k fork).det := by
  let embed : LCore k → LCore (k + 1) := fun u =>
    ⟨(u.val.1.castSucc, u.val.2), by
      intro h
      apply u.property
      rcases u with ⟨⟨x, b⟩, _⟩
      have h1 : x = 0 := Fin.ext (by simpa using congrArg (fun p : Letter (k + 1) => p.1.val) h)
      have h2 : b = false := congrArg Prod.snd h
      subst h1 h2
      rfl⟩
  let leaf : Bool → LCore (k + 1) := fun s =>
    ⟨(Fin.last (k + 2), s), by
      intro h
      have hv := congrArg (fun p : Letter (k + 1) => p.1.val) h
      simp [Fin.val_last] at hv⟩
  let e : LCore k ⊕ Bool ≃ LCore (k + 1) :=
    { toFun := fun i => match i with
        | .inl u => embed u
        | .inr s => leaf s
      invFun := fun w =>
        if h : w.val.1 = Fin.last (k + 2) then .inr w.val.2
        else .inl ⟨(w.val.1.castPred h, w.val.2), by
          intro h0
          apply w.property
          rcases w with ⟨⟨x, b⟩, _⟩
          have h1 : x = 0 := Fin.ext (by
            simpa using congrArg (fun p : Letter k => p.1.val) h0)
          have h2 : b = false := congrArg Prod.snd h0
          subst h1 h2
          rfl⟩
      left_inv := by
        rintro (u | s)
        · have hne : u.val.1.castSucc ≠ Fin.last (k + 2) := Fin.castSucc_ne_last _
          simp only [embed, hne, ↓reduceDIte, Fin.castPred_castSucc]
        · simp [leaf]
      right_inv := by
        rintro ⟨⟨x, b⟩, hw⟩
        by_cases h : x = Fin.last (k + 2)
        · subst h
          simp [leaf]
        · simp only [h, ↓reduceDIte, embed, Fin.castSucc_castPred] }
  let parent : Bool → LCore k := fun s =>
    ⟨(Fin.last (k + 1), s), by
      intro h
      have hv := congrArg (fun p : Letter k => p.1.val) h
      simp [Fin.val_last] at hv⟩
  let B : Matrix (LCore k) Bool ℚ := Matrix.of (fun u s => if u = parent s then -1 else 0)
  have hS : (cofSingle (k + 1) fork).submatrix e e =
      Matrix.fromBlocks (cofSingle k fork + B * B.transpose) B B.transpose 1 := by
    let splitIdx : (Fin (k + 1) ⊕ Unit) ⊕ Unit ≃ Fin (k + 2) ⊕ Unit :=
      { toFun := fun q => match q with
          | .inl (.inl r) => .inl r.castSucc
          | .inl (.inr ()) => .inr ()
          | .inr () => .inl (Fin.last (k + 1))
        invFun := fun q => match q with
          | .inl r =>
            if h : r = Fin.last (k + 1) then .inr ()
            else .inl (.inl (r.castPred h))
          | .inr () => .inl (.inr ())
        left_inv := by
          rintro ((r | ⟨⟩) | ⟨⟩)
          · simp [Fin.castSucc_ne_last]
          · rfl
          · simp
        right_inv := by
          rintro (r | ⟨⟩)
          · by_cases h : r = Fin.last (k + 1)
            · subst h; simp
            · simp [h]
          · rfl }
    have hinner_act : ∀ (idx : Fin (k + 1) ⊕ Unit) (a : Letter k),
        applySwaps (genSwaps (k := k + 1) fork (splitIdx (.inl idx))) (a.1.castSucc, a.2) =
          ((applySwaps (genSwaps (k := k) fork idx) a).1.castSucc,
            (applySwaps (genSwaps (k := k) fork idx) a).2) := by
      intro idx a
      rcases a with ⟨x, b⟩
      rcases idx with r | ⟨⟩
      · simp only [splitIdx, Equiv.coe_fn_mk, genSwaps, applySwaps_ord]
        congr 1
        by_cases h1 : x = r.castSucc
        · subst h1
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Fin.castSucc_succ]
        · by_cases h2 : x = r.succ
          · subst h2
            rw [← Fin.castSucc_succ, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have h1' : x.castSucc ≠ r.castSucc.castSucc :=
              fun h => h1 (Fin.castSucc_injective _ h)
            have h2' : x.castSucc ≠ r.castSucc.succ := by
              rw [← Fin.castSucc_succ]
              exact fun h => h2 (Fin.castSucc_injective _ h)
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
      · have hcs0 : (0 : Fin (k + 2)).castSucc = (0 : Fin (k + 3)) := Fin.ext rfl
        have hcs1 : (1 : Fin (k + 2)).castSucc = (1 : Fin (k + 3)) := by
          apply Fin.ext
          change 1 % (k + 2) = 1 % (k + 3)
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have h0 : (x.castSucc = (0 : Fin (k + 3))) ↔ (x = (0 : Fin (k + 2))) := by
          rw [← hcs0]; exact Fin.castSucc_inj
        have h1 : (x.castSucc = (1 : Fin (k + 3))) ↔ (x = (1 : Fin (k + 2))) := by
          rw [← hcs1]; exact Fin.castSucc_inj
        cases fork
        · simp only [splitIdx, Equiv.coe_fn_mk, genSwaps, applySwaps_extra_false]
          by_cases hx : x = 0
          · simp [hx]
          · simp [mt h0.mp hx, hx]
        · simp only [splitIdx, Equiv.coe_fn_mk, genSwaps, applySwaps_extra_true]
          by_cases hx0 : x = 0
          · subst hx0
            rw [hcs0, Equiv.swap_apply_left, Equiv.swap_apply_left, hcs1]
            simp
          · by_cases hx1 : x = 1
            · subst hx1
              rw [hcs1, Equiv.swap_apply_right, Equiv.swap_apply_right, hcs0]
              simp
            · have hx0' : x.castSucc ≠ 0 := mt h0.mp hx0
              have hx1' : x.castSucc ≠ 1 := mt h1.mp hx1
              rw [Equiv.swap_apply_of_ne_of_ne hx0 hx1, Equiv.swap_apply_of_ne_of_ne hx0' hx1']
              simp [hx0, hx1, hx0', hx1']
    have hleaf_fix : ∀ (idx : Fin (k + 1) ⊕ Unit) (s : Bool),
        applySwaps (genSwaps (k := k + 1) fork (splitIdx (.inl idx))) (Fin.last (k + 2), s) =
          (Fin.last (k + 2), s) := by
      intro idx s
      rcases idx with r | ⟨⟩
      · simp only [splitIdx, Equiv.coe_fn_mk, genSwaps, applySwaps_ord]
        have h1 : Fin.last (k + 2) ≠ r.castSucc.castSucc := (Fin.castSucc_ne_last _).symm
        have h2 : Fin.last (k + 2) ≠ r.castSucc.succ := by
          rw [← Fin.castSucc_succ]
          exact (Fin.castSucc_ne_last _).symm
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      · have hl0 : Fin.last (k + 2) ≠ (0 : Fin (k + 3)) := by
          intro h
          have hv := congrArg Fin.val h
          simp [Fin.val_last] at hv
        have hl1 : Fin.last (k + 2) ≠ (1 : Fin (k + 3)) := by
          intro h
          have hv : k + 2 = 1 % (k + 3) := congrArg Fin.val h
          rw [Nat.mod_eq_of_lt (by omega)] at hv
          omega
        cases fork
        · simp [splitIdx, genSwaps, applySwaps_extra_false, hl0]
        · simp [splitIdx, genSwaps, applySwaps_extra_true, hl0, hl1,
            Equiv.swap_apply_of_ne_of_ne hl0 hl1]
    have hlast_inner : ∀ u : LCore k,
        applySwaps (genSwaps (k := k + 1) fork (splitIdx (.inr ()))) (embed u).val =
          if u = parent u.val.2 then (leaf u.val.2).val else (embed u).val := by
      intro u
      rcases u with ⟨⟨x, b⟩, hu⟩
      simp only [splitIdx, Equiv.coe_fn_mk, genSwaps, applySwaps_ord, embed, leaf]
      have hne_last : x.castSucc ≠ (Fin.last (k + 1)).succ := by
        rw [Fin.succ_last]
        exact Fin.castSucc_ne_last x
      by_cases hx : x = Fin.last (k + 1)
      · subst hx
        have hup : (⟨(Fin.last (k + 1), b), hu⟩ : LCore k) = parent b := rfl
        simp [hup]
      · have hx' : x.castSucc ≠ (Fin.last (k + 1)).castSucc :=
          fun h => hx (Fin.castSucc_injective _ h)
        have hup : (⟨(x, b), hu⟩ : LCore k) ≠ parent b := by
          intro h
          exact hx (congrArg (fun q : LCore k => q.val.1) h)
        rw [Equiv.swap_apply_of_ne_of_ne hx' hne_last, if_neg hup]
    have hlast_leaf : ∀ s : Bool,
        applySwaps (genSwaps (k := k + 1) fork (splitIdx (.inr ()))) (leaf s).val =
          (embed (parent s)).val := by
      intro s
      simp only [splitIdx, Equiv.coe_fn_mk, genSwaps, applySwaps_ord, leaf, embed, parent]
      have hsucc : (Fin.last (k + 1)).succ = Fin.last (k + 2) := Fin.succ_last (k + 1)
      rw [← hsucc, Equiv.swap_apply_right]
    have hdelta_embed : ∀ u w : LCore k, delta (embed u).val (embed w).val = delta u.val w.val := by
      intro u w
      have heq : (embed u).val = (embed w).val ↔ u.val = w.val := by
        rcases u with ⟨⟨x, b⟩, _⟩
        rcases w with ⟨⟨y, c⟩, _⟩
        simp [embed, Fin.castSucc_inj]
      simp [delta, heq]
    have hembed_ne_leaf : ∀ (u : LCore k) (s : Bool), (embed u).val ≠ (leaf s).val := by
      intro u s h
      exact Fin.castSucc_ne_last u.val.1 (congrArg Prod.fst h)
    have h12 : ∀ (u : LCore k) (r : Bool),
        singleLap (k + 1) fork (embed u).val (leaf r).val = B u r := by
      intro u r
      unfold singleLap
      rw [sum_signedSwaps, ← Equiv.sum_comp splitIdx, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, Unique.default_eq ()]
      have h0 : ∑ idx : Fin (k + 1) ⊕ Unit,
          (delta (embed u).val (leaf r).val -
            delta (applySwaps (genSwaps fork (splitIdx (.inl idx))) (embed u).val) (leaf r).val) = 0 := by
        apply Finset.sum_eq_zero
        intro idx _
        rw [hinner_act]
        have hne1 := hembed_ne_leaf u r
        have hne2 : ((applySwaps (genSwaps fork idx) u.val).1.castSucc,
            (applySwaps (genSwaps fork idx) u.val).2) ≠ (leaf r).val :=
          fun h => Fin.castSucc_ne_last _ (congrArg Prod.fst h)
        simp [delta, hne1, hne2]
      rw [h0, zero_add, hlast_inner]
      have hne1 := hembed_ne_leaf u r
      simp only [delta, if_neg hne1, zero_sub]
      by_cases hup : u = parent u.val.2
      · rw [if_pos hup]
        by_cases hsr : u.val.2 = r
        · subst hsr
          simp only [ ↓reduceIte, B, Matrix.of_apply, if_pos hup]
        · have hleaf_ne : (leaf u.val.2).val ≠ (leaf r).val :=
            fun h => hsr (congrArg Prod.snd h)
          have hup_r : u ≠ parent r :=
            fun h => hsr (congrArg (fun q : LCore k => q.val.2) h)
          simp [hleaf_ne, B, hup_r]
      · rw [if_neg hup]
        have hup_r : u ≠ parent r := by
          intro h
          have hsr : u.val.2 = r := congrArg (fun q : LCore k => q.val.2) h
          exact hup (hsr ▸ h)
        simp [hne1, B, hup_r]
    ext i j
    rcases i with u | s <;> rcases j with w | r
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, cofSingle,
        Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
      unfold singleLap
      rw [sum_signedSwaps, ← Equiv.sum_comp splitIdx, Fintype.sum_sum_type, sum_signedSwaps]
      simp only [Fintype.sum_unique, Unique.default_eq ()]
      congr 1
      · apply Finset.sum_congr rfl
        intro idx _
        rw [hdelta_embed, hinner_act]
        have heq : ((applySwaps (genSwaps fork idx) u.val).1.castSucc,
              (applySwaps (genSwaps fork idx) u.val).2) = (embed w).val ↔
            applySwaps (genSwaps fork idx) u.val = w.val := by
          rcases h : applySwaps (genSwaps fork idx) u.val with ⟨x', b'⟩
          rcases w with ⟨⟨y, c⟩, _⟩
          simp [embed, Fin.castSucc_inj]
        simp [delta, heq]
      · rw [hdelta_embed, hlast_inner]
        by_cases hup : u = parent u.val.2
        · rw [if_pos hup]
          have hdl : delta (leaf u.val.2).val (embed w).val = 0 := by
            unfold delta
            exact if_neg (hembed_ne_leaf w u.val.2).symm
          rw [hdl, sub_zero]
          by_cases huw : u = w
          · subst huw
            have hBs : B u u.val.2 = -1 := by simp only [B, Matrix.of_apply, if_pos hup]
            have hBo : B u (!u.val.2) = 0 := by
              have hne_o : u ≠ parent (!u.val.2) := by
                intro ho
                have := congrArg (fun q : LCore k => q.val.2) ho
                exact Bool.not_ne_self u.val.2 this.symm
              simp only [B, Matrix.of_apply, if_neg hne_o]
            rw [Fintype.sum_bool]
            cases hb : u.val.2
            · rw [hb] at hBs hBo
              simp [delta, hBs] at hBo ⊢
              rw [hBo]
            · rw [hb] at hBs hBo
              simp [delta, hBs] at hBo ⊢
              rw [hBo]
          · have hval_ne : u.val ≠ w.val := fun h => huw (Subtype.ext h)
            have hB0 : ∀ t : Bool, B u t * B w t = 0 := by
              intro t
              by_cases hut : u = parent t
              · have hwt : w ≠ parent t := fun hw => huw (hut.trans hw.symm)
                simp [B, hwt]
              · simp [B, hut]
            rw [Fintype.sum_bool, hB0, hB0, add_zero]
            simp [delta, hval_ne]
        · rw [if_neg hup, hdelta_embed, sub_self]
          have hB0 : ∀ t : Bool, B u t * B w t = 0 := by
            intro t
            have hut : u ≠ parent t := by
              intro h
              apply hup
              have ht : u.val.2 = t := by
                have := congrArg (fun q : LCore k => q.val.2) h
                simpa [parent] using this
              rwa [ht]
            simp [B, hut]
          rw [Fintype.sum_bool, hB0, hB0, add_zero]
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, cofSingle, Matrix.fromBlocks_apply₁₂]
      exact h12 u r
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, cofSingle, Matrix.fromBlocks_apply₂₁,
        Matrix.transpose_apply]
      rw [singleLap_symm]
      exact h12 w s
    · simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, cofSingle,
        Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      unfold singleLap
      rw [sum_signedSwaps, ← Equiv.sum_comp splitIdx, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, Unique.default_eq ()]
      have h0 : ∑ idx : Fin (k + 1) ⊕ Unit,
          (delta (leaf s).val (leaf r).val -
            delta (applySwaps (genSwaps fork (splitIdx (.inl idx))) (leaf s).val) (leaf r).val) = 0 := by
        apply Finset.sum_eq_zero
        intro idx _
        rw [hleaf_fix, sub_self]
      rw [h0, zero_add, hlast_leaf]
      have hne2 := hembed_ne_leaf (parent s) r
      have heq_sr : (leaf s).val = (leaf r).val ↔ s = r := by simp [leaf]
      simp [delta, hne2, heq_sr]
  let W : Matrix (LCore k ⊕ Bool) (LCore k ⊕ Bool) ℚ := Matrix.fromBlocks 1 0 (-B.transpose) 1
  have hW_det : W.det = 1 := by simp [W]
  have hschur : W.transpose * ((cofSingle (k + 1) fork).submatrix e e) * W =
      Matrix.fromBlocks (cofSingle k fork) 0 0 1 := by
    rw [hS]
    dsimp only [W]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [Matrix.transpose_neg]
  rw [← Matrix.det_submatrix_equiv_self e (cofSingle (k + 1) fork)]
  have hdetW : (W.transpose * ((cofSingle (k + 1) fork).submatrix e e) * W).det =
      ((cofSingle (k + 1) fork).submatrix e e).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hW_det, one_mul, mul_one]
  rw [← hdetW, hschur, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

private lemma cofSingle_det (k : ℕ) (fork : Bool) :
    (cofSingle k fork).det = if fork then 4 else 1 := by
  induction k with
  | zero => exact cofSingle_zero fork
  | succ k ih => rw [cofSingle_succ, ih]

private lemma ordSwap_unique {k : ℕ} {r₁ r₂ : Fin (k + 1)} {x : Fin (k + 2)}
    (hmove : Equiv.swap r₁.castSucc r₁.succ x ≠ x)
    (heq : Equiv.swap r₁.castSucc r₁.succ x = Equiv.swap r₂.castSucc r₂.succ x) :
    r₁ = r₂ := by
  have hmove2 : Equiv.swap r₂.castSucc r₂.succ x ≠ x := heq ▸ hmove
  have hr1 : x = r₁.castSucc ∨ x = r₁.succ := by
    by_contra h
    push Not at h
    exact hmove (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  have hr2 : x = r₂.castSucc ∨ x = r₂.succ := by
    by_contra h
    push Not at h
    exact hmove2 (Equiv.swap_apply_of_ne_of_ne h.1 h.2)
  rcases hr1 with hx1 | hx1 <;> rcases hr2 with hx2 | hx2
  · exact Fin.castSucc_injective _ (hx1.symm.trans hx2)
  · have hy : r₁.succ = r₂.castSucc := by
      have h := heq
      conv_lhs at h => arg 2; rw [hx1]
      conv_rhs at h => arg 2; rw [hx2]
      rwa [Equiv.swap_apply_left, Equiv.swap_apply_right] at h
    have hv1 := congrArg Fin.val (hx1.symm.trans hx2)
    have hv2 := congrArg Fin.val hy
    simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
    omega
  · have hy : r₁.castSucc = r₂.succ := by
      have h := heq
      conv_lhs at h => arg 2; rw [hx1]
      conv_rhs at h => arg 2; rw [hx2]
      rwa [Equiv.swap_apply_right, Equiv.swap_apply_left] at h
    have hv1 := congrArg Fin.val (hx1.symm.trans hx2)
    have hv2 := congrArg Fin.val hy
    simp only [Fin.val_castSucc, Fin.val_succ] at hv1 hv2
    omega
  · exact Fin.succ_injective _ (hx1.symm.trans hx2)

private lemma genSwaps_unique_on_V {k : ℕ} (fork : Bool)
    {u w : {p : Square k // p.1.1 ≠ p.2.1}} (huw : u ≠ w)
    {idx₁ idx₂ : Fin (k + 1) ⊕ Unit}
    (h₁ : (applySwaps (genSwaps fork idx₁) u.val.1,
           applySwaps (genSwaps fork idx₁) u.val.2) = w.val)
    (h₂ : (applySwaps (genSwaps fork idx₂) u.val.1,
           applySwaps (genSwaps fork idx₂) u.val.2) = w.val) :
    idx₁ = idx₂ := by
  have hval_ne : u.val ≠ w.val := fun h => huw (Subtype.ext h)
  have no_ord_extra : ∀ (r : Fin (k + 1)),
      (applySwaps (ordSwap r) u.val.1, applySwaps (ordSwap r) u.val.2) = w.val →
      (applySwaps (extraSwap k fork) u.val.1, applySwaps (extraSwap k fork) u.val.2) = w.val →
      False := by
    intro r ho he
    have hs1 : w.val.1.2 = u.val.1.2 := by
      have := congrArg (fun p : Square k => p.1.2) ho
      simpa [applySwaps_ord] using this.symm
    have hs2 : w.val.2.2 = u.val.2.2 := by
      have := congrArg (fun p : Square k => p.2.2) ho
      simpa [applySwaps_ord] using this.symm
    cases fork
    · have he1 : applySwaps (extraSwap k false) u.val.1 = w.val.1 := congrArg Prod.fst he
      have he2 : applySwaps (extraSwap k false) u.val.2 = w.val.2 := congrArg Prod.snd he
      rw [applySwaps_extra_false] at he1 he2
      have hx1 : u.val.1.1 ≠ 0 := by
        intro h0
        have := congrArg Prod.snd he1
        dsimp only at this
        rw [if_pos h0, hs1] at this
        exact Bool.not_ne_self _ this
      have hx2 : u.val.2.1 ≠ 0 := by
        intro h0
        have := congrArg Prod.snd he2
        dsimp only at this
        rw [if_pos h0, hs2] at this
        exact Bool.not_ne_self _ this
      apply hval_ne
      rw [← he]
      simp [applySwaps_extra_false, hx1, hx2]
    · have he1 : applySwaps (extraSwap k true) u.val.1 = w.val.1 := congrArg Prod.fst he
      have he2 : applySwaps (extraSwap k true) u.val.2 = w.val.2 := congrArg Prod.snd he
      rw [applySwaps_extra_true] at he1 he2
      have hx1 : ¬ (u.val.1.1 = 0 ∨ u.val.1.1 = 1) := by
        intro h01
        have := congrArg Prod.snd he1
        dsimp only at this
        rw [if_pos h01, hs1] at this
        exact Bool.not_ne_self _ this
      have hx2 : ¬ (u.val.2.1 = 0 ∨ u.val.2.1 = 1) := by
        intro h01
        have := congrArg Prod.snd he2
        dsimp only at this
        rw [if_pos h01, hs2] at this
        exact Bool.not_ne_self _ this
      push Not at hx1 hx2
      apply hval_ne
      rw [← he]
      simp [applySwaps_extra_true, hx1.1, hx1.2, hx2.1, hx2.2,
        Equiv.swap_apply_of_ne_of_ne hx1.1 hx1.2,
        Equiv.swap_apply_of_ne_of_ne hx2.1 hx2.2]
  rcases idx₁ with r₁ | ⟨⟩ <;> rcases idx₂ with r₂ | ⟨⟩
  · congr 1
    simp only [genSwaps] at h₁ h₂
    have hf1 : Equiv.swap r₁.castSucc r₁.succ u.val.1.1 =
        Equiv.swap r₂.castSucc r₂.succ u.val.1.1 := by
      have e1 := congrArg (fun p : Square k => p.1.1) h₁
      have e2 := congrArg (fun p : Square k => p.1.1) h₂
      simpa [applySwaps_ord] using e1.trans e2.symm
    have hf2 : Equiv.swap r₁.castSucc r₁.succ u.val.2.1 =
        Equiv.swap r₂.castSucc r₂.succ u.val.2.1 := by
      have e1 := congrArg (fun p : Square k => p.2.1) h₁
      have e2 := congrArg (fun p : Square k => p.2.1) h₂
      simpa [applySwaps_ord] using e1.trans e2.symm
    by_cases hm1 : Equiv.swap r₁.castSucc r₁.succ u.val.1.1 ≠ u.val.1.1
    · exact ordSwap_unique hm1 hf1
    · push Not at hm1
      have hm2 : Equiv.swap r₁.castSucc r₁.succ u.val.2.1 ≠ u.val.2.1 := by
        intro hfix2
        apply hval_ne
        rw [← h₁]
        rcases u with ⟨⟨⟨a1, s1⟩, ⟨a2, s2⟩⟩, _⟩
        simp [applySwaps_ord] at hm1 hfix2 ⊢
        exact ⟨hm1.symm, hfix2.symm⟩
      exact ordSwap_unique hm2 hf2
  · exact False.elim (no_ord_extra r₁ h₁ h₂)
  · exact False.elim (no_ord_extra r₂ h₂ h₁)
  · rfl

private def pairSwapLap (k : ℕ) (fork : Bool) : Matrix (Square k) (Square k) ℚ :=
  Matrix.of fun x y =>
    ((signedSwaps k fork).map fun es =>
      delta x.1 y.1 * delta x.2 y.2 -
        delta (applySwaps es x.1) y.1 * delta (applySwaps es x.2) y.2).sum

private lemma pairSwapLap_on_V (k : ℕ) (fork : Bool) :
    let V := {p : Square k // p.1.1 ≠ p.2.1}
    letI := Classical.decRel (signed k fork).Adj
    (pairSwapLap k fork).submatrix (Subtype.val : V → Square k) Subtype.val =
      (signed k fork).lapMatrix ℚ := by
  let V := {p : Square k // p.1.1 ≠ p.2.1}
  let _ := Classical.decRel (signed k fork).Adj
  have hadj_iff : ∀ u w : V, u ≠ w →
      ((signed k fork).Adj u w ↔
        ∃ idx : Fin (k + 1) ⊕ Unit,
          (applySwaps (genSwaps fork idx) u.val.1,
           applySwaps (genSwaps fork idx) u.val.2) = w.val) := by
    intro u w huw
    simp only [signed, pairGraph, SimpleGraph.fromRel_adj, ne_eq, huw, not_false_eq_true, true_and,
      List.mem_map]
    constructor
    · rintro (⟨g, ⟨es, hes, rfl⟩, hgw⟩ | ⟨g, ⟨es, hes, rfl⟩, hgu⟩)
      · rw [signedSwaps_eq, List.mem_append, List.mem_ofFn, List.mem_singleton] at hes
        rcases hes with ⟨r, rfl⟩ | rfl
        · exact ⟨.inl r, hgw⟩
        · exact ⟨.inr (), hgw⟩
      · rw [signedSwaps_eq, List.mem_append, List.mem_ofFn, List.mem_singleton] at hes
        rcases hes with ⟨r, rfl⟩ | rfl
        · refine ⟨.inl r, ?_⟩
          have h1 : applySwaps (genSwaps fork (.inl r)) w.val.1 = u.val.1 := congrArg Prod.fst hgu
          have h2 : applySwaps (genSwaps fork (.inl r)) w.val.2 = u.val.2 := congrArg Prod.snd hgu
          apply Prod.ext
          · dsimp only
            rw [← h1, applySwaps_invol fork (.inl r)]
          · dsimp only
            rw [← h2, applySwaps_invol fork (.inl r)]
        · refine ⟨.inr (), ?_⟩
          have h1 : applySwaps (genSwaps fork (.inr ())) w.val.1 = u.val.1 := congrArg Prod.fst hgu
          have h2 : applySwaps (genSwaps fork (.inr ())) w.val.2 = u.val.2 := congrArg Prod.snd hgu
          apply Prod.ext
          · dsimp only
            rw [← h1, applySwaps_invol fork (.inr ())]
          · dsimp only
            rw [← h2, applySwaps_invol fork (.inr ())]
    · rintro ⟨idx, hidx⟩
      left
      refine ⟨applySwaps (genSwaps fork idx), ⟨genSwaps fork idx, ?_, rfl⟩, hidx⟩
      rw [signedSwaps_eq, List.mem_append, List.mem_ofFn, List.mem_singleton]
      rcases idx with r | ⟨⟩
      · exact Or.inl ⟨r, rfl⟩
      · exact Or.inr rfl
  have hoff : ∀ u w : V, u ≠ w →
      pairSwapLap k fork u.val w.val = ((signed k fork).lapMatrix ℚ) u w := by
    intro u w huw
    have hval_ne : u.val ≠ w.val := fun h => huw (Subtype.ext h)
    have hdd0 : delta u.val.1 w.val.1 * delta u.val.2 w.val.2 = 0 := by
      by_cases h1 : u.val.1 = w.val.1
      · have h2 : u.val.2 ≠ w.val.2 := fun h2 => hval_ne (Prod.ext h1 h2)
        simp [delta, h2]
      · simp [delta, h1]
    have hlap_off : ((signed k fork).lapMatrix ℚ) u w =
        if (signed k fork).Adj u w then -1 else 0 := by
      by_cases h : (signed k fork).Adj u w <;>
        simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, huw, h]
    rw [hlap_off]
    simp only [pairSwapLap, Matrix.of_apply]
    rw [sum_signedSwaps]
    have hterm : ∀ idx : Fin (k + 1) ⊕ Unit,
        delta u.val.1 w.val.1 * delta u.val.2 w.val.2 -
          delta (applySwaps (genSwaps fork idx) u.val.1) w.val.1 *
            delta (applySwaps (genSwaps fork idx) u.val.2) w.val.2 =
        if (applySwaps (genSwaps fork idx) u.val.1,
            applySwaps (genSwaps fork idx) u.val.2) = w.val then -1 else 0 := by
      intro idx
      rw [hdd0, zero_sub]
      by_cases h : (applySwaps (genSwaps fork idx) u.val.1,
          applySwaps (genSwaps fork idx) u.val.2) = w.val
      · have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        dsimp only at h1 h2
        simp [delta, h1, h2]
      · by_cases h1 : applySwaps (genSwaps fork idx) u.val.1 = w.val.1
        · have h2 : applySwaps (genSwaps fork idx) u.val.2 ≠ w.val.2 :=
            fun h2 => h (Prod.ext h1 h2)
          simp [h, delta, h2]
        · simp [h, delta, h1]
    simp_rw [hterm]
    by_cases hadj : (signed k fork).Adj u w
    · rw [if_pos hadj]
      obtain ⟨idx₀, hidx₀⟩ := (hadj_iff u w huw).mp hadj
      rw [Finset.sum_eq_single idx₀]
      · simp [hidx₀]
      · intro idx _ hne
        rw [if_neg]
        intro hidx
        exact hne (genSwaps_unique_on_V fork huw hidx hidx₀)
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ idx₀))
    · rw [if_neg hadj]
      apply Finset.sum_eq_zero
      intro idx _
      rw [if_neg]
      intro hidx
      exact hadj ((hadj_iff u w huw).mpr ⟨idx, hidx⟩)
  have hrow_L : ∀ u : V, ∑ w : V, pairSwapLap k fork u.val w.val = 0 := by
    intro u
    simp only [pairSwapLap, Matrix.of_apply]
    simp_rw [sum_signedSwaps]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro idx _
    rw [Finset.sum_sub_distrib]
    let u' : V := ⟨(applySwaps (genSwaps fork idx) u.val.1,
        applySwaps (genSwaps fork idx) u.val.2), by
      rw [applySwaps_fst, applySwaps_fst]
      exact fun h => u.property ((fstPerm fork idx).injective h)⟩
    have h1 : ∑ w : V, delta u.val.1 w.val.1 * delta u.val.2 w.val.2 = 1 := by
      rw [Finset.sum_eq_single u]
      · simp [delta]
      · intro w _ hwu
        have hne : u.val ≠ w.val := fun h => hwu.symm (Subtype.ext h)
        by_cases hfst : u.val.1 = w.val.1
        · have hsnd : u.val.2 ≠ w.val.2 := fun hs => hne (Prod.ext hfst hs)
          simp [delta, hsnd]
        · simp [delta, hfst]
      · intro hm; exact False.elim (hm (Finset.mem_univ u))
    have h2 : ∑ w : V,
        delta (applySwaps (genSwaps fork idx) u.val.1) w.val.1 *
          delta (applySwaps (genSwaps fork idx) u.val.2) w.val.2 = 1 := by
      rw [Finset.sum_eq_single u']
      · simp [u', delta]
      · intro w _ hwu
        have hne : u'.val ≠ w.val := fun h => hwu.symm (Subtype.ext h)
        by_cases hfst : u'.val.1 = w.val.1
        · have hsnd : u'.val.2 ≠ w.val.2 := fun hs => hne (Prod.ext hfst hs)
          simp [u', delta, hsnd]
        · simp [u', delta, hfst]
      · intro hm; exact False.elim (hm (Finset.mem_univ u'))
    rw [h1, h2, sub_self]
  have hrow_G : ∀ u : V, ∑ w : V, ((signed k fork).lapMatrix ℚ) u w = 0 := by
    intro u
    have hmv := congrFun (SimpleGraph.lapMatrix_mulVec_const_eq_zero (R := ℚ) (G := signed k fork)) u
    simpa [Matrix.mulVec, dotProduct] using hmv
  ext u w
  rw [Matrix.submatrix_apply]
  by_cases huw : u = w
  · subst huw
    have s1 := Finset.add_sum_erase Finset.univ (fun z : V => pairSwapLap k fork u.val z.val)
      (Finset.mem_univ u)
    have s2 := Finset.add_sum_erase Finset.univ (fun z : V => ((signed k fork).lapMatrix ℚ) u z)
      (Finset.mem_univ u)
    rw [hrow_L u] at s1
    rw [hrow_G u] at s2
    have heq_erase : (∑ z ∈ Finset.univ.erase u, pairSwapLap k fork u.val z.val) =
        ∑ z ∈ Finset.univ.erase u, ((signed k fork).lapMatrix ℚ) u z := by
      apply Finset.sum_congr rfl
      intro z hz
      exact hoff u z (Finset.ne_of_mem_erase hz).symm
    linarith
  · exact hoff u w huw

private theorem h4_proof : OMA.R_mo_512496_R1.H4 := by
  intro k fork _
  let m : ℚ := 2 * (k + 2 : ℕ)
  let t : ℚ := if fork then 4 else 1
  let V := {p : Square k // p.1.1 ≠ p.2.1}
  let v : V := ⟨((0, false), (1, true)), by simp⟩
  let ι (x : {u : V // u ≠ v}) : V := x.val
  let _ := Classical.decRel (signed k fork).Adj
  let L : Matrix (Square k) (Square k) ℚ := Matrix.of fun x y =>
    pairSwapLap k fork x y +
      1 / m ^ 2 + delta x.1 x.2 * delta y.1 y.2 +
      delta x.1 (x.2.1, !x.2.2) * delta y.1 (y.2.1, !y.2.2)
  change L.det = (m * t) ^ 2 * (m * (m - 2)) ^ 2 * (((signed k fork).lapMatrix ℚ).submatrix ι ι).det
  let equiv3 : (Letter k ⊕ Letter k) ⊕ V ≃ Square k :=
    { toFun := fun i => match i with
        | .inl (.inl a) => (a, a)
        | .inl (.inr a) => (a, flipSign a)
        | .inr u => u.val
      invFun := fun p =>
        if h : p.1.1 ≠ p.2.1 then .inr ⟨p, h⟩
        else if p.1.2 = p.2.2 then .inl (.inl p.1)
        else .inl (.inr p.1)
      left_inv := by
        rintro ((a | a) | u)
        · simp
        · rcases a with ⟨x, b⟩
          cases b <;> simp [flipSign]
        · simp [u.property]
      right_inv := by
        rintro ⟨⟨x1, s1⟩, ⟨x2, s2⟩⟩
        by_cases hx : x1 ≠ x2
        · simp [hx]
        · push Not at hx
          subst hx
          cases s1 <;> cases s2 <;> simp [flipSign] }
  have hcard_L : (Fintype.card (Letter k) : ℚ) = m := by
    have hc : Fintype.card (Letter k) = (k + 2) * 2 := by
      simp [Letter, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [hc]
    dsimp [m]
    push_cast
    ring
  have hcard_S : (Fintype.card (Square k) : ℚ) = m ^ 2 := by
    have hc : Fintype.card (Square k) = Fintype.card (Letter k) * Fintype.card (Letter k) :=
      Fintype.card_prod _ _
    rw [hc, Nat.cast_mul, hcard_L]
    ring
  have hcard_V : (Fintype.card V : ℚ) = m * (m - 2) := by
    have hc := Fintype.card_congr equiv3
    simp only [Fintype.card_sum] at hc
    have hq : ((Fintype.card (Letter k) + Fintype.card (Letter k) + Fintype.card V : ℕ) : ℚ) =
        (Fintype.card (Square k) : ℚ) := by exact_mod_cast hc
    push_cast at hq
    rw [hcard_L, hcard_S] at hq
    linarith
  have hm_gt2 : 2 < m := by
    dsimp [m]
    have hk0 : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
    push_cast
    linarith
  have hm_ne : m ≠ 0 := by linarith
  let N : ℚ := m * (m - 2)
  have hN_ne : N ≠ 0 := by
    dsimp [N]
    exact mul_ne_zero hm_ne (by linarith)
  let B₁ : Matrix (Letter k) (Letter k) ℚ := singleLap k fork
  let B₃ : Matrix V V ℚ := (signed k fork).lapMatrix ℚ
  let B₁₂ : Matrix (Letter k ⊕ Letter k) (Letter k ⊕ Letter k) ℚ :=
    Matrix.fromBlocks B₁ 0 0 B₁
  let D₀ : Matrix ((Letter k ⊕ Letter k) ⊕ V) ((Letter k ⊕ Letter k) ⊕ V) ℚ :=
    Matrix.fromBlocks B₁₂ 0 0 B₃
  let K₁₂ : Matrix (Letter k ⊕ Letter k) (Letter k ⊕ Letter k) ℚ :=
    Matrix.fromBlocks (Matrix.of fun _ _ => 1) 0 0 (Matrix.of fun _ _ => 1)
  let R₁₂ : Matrix ((Letter k ⊕ Letter k) ⊕ V) ((Letter k ⊕ Letter k) ⊕ V) ℚ :=
    Matrix.fromBlocks K₁₂ 0 0 0
  let R₀ : Matrix ((Letter k ⊕ Letter k) ⊕ V) ((Letter k ⊕ Letter k) ⊕ V) ℚ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ => 1 / m ^ 2) (Matrix.of fun _ _ => 1 / m ^ 2)
      (Matrix.of fun _ _ => 1 / m ^ 2) (Matrix.of fun _ _ => 1 / m ^ 2)
  have hsub_eq : L.submatrix equiv3 equiv3 = D₀ + R₀ + R₁₂ := by
    have hV_eq := pairSwapLap_on_V k fork
    have hne_flip : ∀ a : Letter k, a ≠ flipSign a := by
      rintro ⟨x, b⟩ h
      have := congrArg Prod.snd h
      cases b <;> simp [flipSign] at this
    ext i j
    simp only [Matrix.submatrix_apply, L, Matrix.of_apply, Matrix.add_apply]
    rcases i with (a | a) | u <;> rcases j with (b | b) | w
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, B₁₂, B₁, R₀, R₁₂, K₁₂,
        Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      have hd1 : delta a a = 1 := by simp [delta]
      have hd2 : delta b b = 1 := by simp [delta]
      have hf1 : delta a (a.1, !a.2) = 0 := by unfold delta; exact if_neg (hne_flip a)
      have hp : pairSwapLap k fork (a, a) (b, b) = singleLap k fork a b := by
        simp only [pairSwapLap, Matrix.of_apply, singleLap]
        congr 1; apply List.map_congr_left; intro es _
        by_cases h1 : a = b <;>
          by_cases h2 : applySwaps es a = b <;> simp [delta, h1, h2]
      rw [hp, hd1, hd2, hf1]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, B₁₂, R₀, R₁₂, K₁₂,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.of_apply]
      have hf1 : delta a (a.1, !a.2) = 0 := by unfold delta; exact if_neg (hne_flip a)
      have hf2 : delta b (flipSign b) = 0 := by unfold delta; exact if_neg (hne_flip b)
      have hp : pairSwapLap k fork (a, a) (b, flipSign b) = 0 := by
        simp only [pairSwapLap, Matrix.of_apply]
        rw [sum_signedSwaps]
        apply Finset.sum_eq_zero
        intro idx _
        have hnb : a = b → a ≠ flipSign b := fun h => h ▸ hne_flip b
        have hns : applySwaps (genSwaps fork idx) a = b →
            applySwaps (genSwaps fork idx) a ≠ flipSign b :=
          fun h => h ▸ hne_flip b
        by_cases h1 : a = b
        · simp only [delta, if_pos h1, if_neg (hnb h1), mul_zero, zero_sub]
          by_cases h2 : applySwaps (genSwaps fork idx) a = b
          · simp [if_pos h2, if_neg (hns h2)]
          · simp [if_neg h2]
        · simp only [delta, if_neg h1, zero_mul, zero_sub]
          by_cases h2 : applySwaps (genSwaps fork idx) a = b
          · simp [if_pos h2, if_neg (hns h2)]
          · simp [if_neg h2]
      rw [hp, hf1, hf2]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, R₀, R₁₂,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.of_apply]
      have hw1 : delta w.val.1 w.val.2 = 0 := by
        unfold delta; exact if_neg (fun h => w.property (congrArg Prod.fst h))
      have hw2 : delta w.val.1 (w.val.2.1, !w.val.2.2) = 0 := by
        unfold delta
        exact if_neg (fun h => w.property (by simpa using congrArg Prod.fst h))
      have hp : pairSwapLap k fork (a, a) w.val = 0 := by
        simp only [pairSwapLap, Matrix.of_apply]
        rw [sum_signedSwaps]
        apply Finset.sum_eq_zero
        intro idx _
        have h1 : a = w.val.1 → a ≠ w.val.2 :=
          fun e1 e2 => w.property (congrArg Prod.fst (e1.symm.trans e2))
        have h2 : applySwaps (genSwaps fork idx) a = w.val.1 →
            applySwaps (genSwaps fork idx) a ≠ w.val.2 :=
          fun e1 e2 => w.property (congrArg Prod.fst (e1.symm.trans e2))
        by_cases c1 : a = w.val.1 <;>
          by_cases c2 : applySwaps (genSwaps fork idx) a = w.val.1
        · simp [delta, if_pos c1, if_neg (h1 c1), if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_pos c1, if_neg (h1 c1), if_neg c2]
        · simp [delta, if_neg c1, if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_neg c1, if_neg c2]
      rw [hp, hw1, hw2]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, B₁₂, R₀, R₁₂, K₁₂,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.of_apply]
      have hf1 : delta a (flipSign a) = 0 := by unfold delta; exact if_neg (hne_flip a)
      have hf2 : delta b (b.1, !b.2) = 0 := by unfold delta; exact if_neg (hne_flip b)
      have hp : pairSwapLap k fork (a, flipSign a) (b, b) = 0 := by
        simp only [pairSwapLap, Matrix.of_apply]
        rw [sum_signedSwaps]
        apply Finset.sum_eq_zero
        intro idx _
        rw [applySwaps_flipSign]
        have hnb : a = b → flipSign a ≠ b :=
          fun e1 e2 => hne_flip a (e1.trans e2.symm)
        have hns : applySwaps (genSwaps fork idx) a = b →
            flipSign (applySwaps (genSwaps fork idx) a) ≠ b :=
          fun e1 e2 => hne_flip _ (e1.trans e2.symm)
        by_cases c1 : a = b <;>
          by_cases c2 : applySwaps (genSwaps fork idx) a = b
        · simp [delta, if_pos c1, if_neg (hnb c1), if_pos c2, if_neg (hns c2)]
        · simp [delta, if_pos c1, if_neg (hnb c1), if_neg c2]
        · simp [delta, if_neg c1, if_pos c2, if_neg (hns c2)]
        · simp [delta, if_neg c1, if_neg c2]
      rw [hp, hf1, hf2]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, B₁₂, B₁, R₀, R₁₂, K₁₂,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      have hf1 : delta a (flipSign a) = 0 := by unfold delta; exact if_neg (hne_flip a)
      have hff : ∀ z : Letter k, delta z ((flipSign z).1, !(flipSign z).2) = 1 := by
        rintro ⟨x, s⟩; simp [flipSign, delta]
      have hp : pairSwapLap k fork (a, flipSign a) (b, flipSign b) = singleLap k fork a b := by
        simp only [pairSwapLap, Matrix.of_apply, singleLap]
        rw [sum_signedSwaps, sum_signedSwaps]
        apply Finset.sum_congr rfl
        intro idx _
        rw [applySwaps_flipSign]
        have heq1 : flipSign a = flipSign b ↔ a = b :=
          ⟨fun h => by simpa [flipSign_invol] using congrArg flipSign h, congrArg flipSign⟩
        have heq2 : flipSign (applySwaps (genSwaps fork idx) a) = flipSign b ↔
            applySwaps (genSwaps fork idx) a = b :=
          ⟨fun h => by simpa [flipSign_invol] using congrArg flipSign h, congrArg flipSign⟩
        simp only [delta, heq1, heq2]
        by_cases c1 : a = b <;>
          by_cases c2 : applySwaps (genSwaps fork idx) a = b <;>
          simp [c1, c2]
      rw [hp, hf1, hff a, hff b]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, R₀, R₁₂,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.of_apply]
      have hw1 : delta w.val.1 w.val.2 = 0 := by
        unfold delta; exact if_neg (fun h => w.property (congrArg Prod.fst h))
      have hw2 : delta w.val.1 (w.val.2.1, !w.val.2.2) = 0 := by
        unfold delta
        exact if_neg (fun h => w.property (by simpa using congrArg Prod.fst h))
      have hp : pairSwapLap k fork (a, flipSign a) w.val = 0 := by
        simp only [pairSwapLap, Matrix.of_apply]
        rw [sum_signedSwaps]
        apply Finset.sum_eq_zero
        intro idx _
        rw [applySwaps_flipSign]
        have h1 : a = w.val.1 → flipSign a ≠ w.val.2 :=
          fun e1 e2 => w.property (by rw [← e1, ← e2]; rfl)
        have h2 : applySwaps (genSwaps fork idx) a = w.val.1 →
            flipSign (applySwaps (genSwaps fork idx) a) ≠ w.val.2 :=
          fun e1 e2 => w.property (by rw [← e1, ← e2]; rfl)
        by_cases c1 : a = w.val.1 <;>
          by_cases c2 : applySwaps (genSwaps fork idx) a = w.val.1
        · simp [delta, if_pos c1, if_neg (h1 c1), if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_pos c1, if_neg (h1 c1), if_neg c2]
        · simp [delta, if_neg c1, if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_neg c1, if_neg c2]
      rw [hp, hw1, hw2]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, R₀, R₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.of_apply]
      have hu1 : delta u.val.1 u.val.2 = 0 := by
        unfold delta; exact if_neg (fun h => u.property (congrArg Prod.fst h))
      have hu2 : delta u.val.1 (u.val.2.1, !u.val.2.2) = 0 := by
        unfold delta
        exact if_neg (fun h => u.property (by simpa using congrArg Prod.fst h))
      have hp : pairSwapLap k fork u.val (b, b) = 0 := by
        simp only [pairSwapLap, Matrix.of_apply]
        rw [sum_signedSwaps]
        apply Finset.sum_eq_zero
        intro idx _
        have h1 : u.val.1 = b → u.val.2 ≠ b :=
          fun e1 e2 => u.property (congrArg Prod.fst (e1.trans e2.symm))
        have h2 : applySwaps (genSwaps fork idx) u.val.1 = b →
            applySwaps (genSwaps fork idx) u.val.2 ≠ b := by
          intro e1 e2
          have hf := congrArg Prod.fst (e1.trans e2.symm)
          rw [applySwaps_fst, applySwaps_fst] at hf
          exact u.property ((fstPerm fork idx).injective hf)
        by_cases c1 : u.val.1 = b <;>
          by_cases c2 : applySwaps (genSwaps fork idx) u.val.1 = b
        · simp [delta, if_pos c1, if_neg (h1 c1), if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_pos c1, if_neg (h1 c1), if_neg c2]
        · simp [delta, if_neg c1, if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_neg c1, if_neg c2]
      rw [hp, hu1, hu2]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, R₀, R₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.of_apply]
      have hu1 : delta u.val.1 u.val.2 = 0 := by
        unfold delta; exact if_neg (fun h => u.property (congrArg Prod.fst h))
      have hu2 : delta u.val.1 (u.val.2.1, !u.val.2.2) = 0 := by
        unfold delta
        exact if_neg (fun h => u.property (by simpa using congrArg Prod.fst h))
      have hp : pairSwapLap k fork u.val (b, flipSign b) = 0 := by
        simp only [pairSwapLap, Matrix.of_apply]
        rw [sum_signedSwaps]
        apply Finset.sum_eq_zero
        intro idx _
        have h1 : u.val.1 = b → u.val.2 ≠ flipSign b :=
          fun e1 e2 => u.property (by rw [e1, e2]; rfl)
        have h2 : applySwaps (genSwaps fork idx) u.val.1 = b →
            applySwaps (genSwaps fork idx) u.val.2 ≠ flipSign b := by
          intro e1 e2
          have hf1 := congrArg Prod.fst e1
          have hf2 := congrArg Prod.fst e2
          change (applySwaps (genSwaps fork idx) u.val.2).1 = b.1 at hf2
          have hf := hf1.trans hf2.symm
          rw [applySwaps_fst, applySwaps_fst] at hf
          exact u.property ((fstPerm fork idx).injective hf)
        by_cases c1 : u.val.1 = b <;>
          by_cases c2 : applySwaps (genSwaps fork idx) u.val.1 = b
        · simp [delta, if_pos c1, if_neg (h1 c1), if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_pos c1, if_neg (h1 c1), if_neg c2]
        · simp [delta, if_neg c1, if_pos c2, if_neg (h2 c2)]
        · simp [delta, if_neg c1, if_neg c2]
      rw [hp, hu1, hu2]
      ring
    · simp only [equiv3, Equiv.coe_fn_mk, D₀, B₃, R₀, R₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.of_apply]
      have hu1 : delta u.val.1 u.val.2 = 0 := by
        unfold delta; exact if_neg (fun h => u.property (congrArg Prod.fst h))
      have hu2 : delta u.val.1 (u.val.2.1, !u.val.2.2) = 0 := by
        unfold delta
        exact if_neg (fun h => u.property (by simpa using congrArg Prod.fst h))
      have hp : pairSwapLap k fork u.val w.val = ((signed k fork).lapMatrix ℚ) u w := by
        have := congrFun (congrFun hV_eq u) w
        simpa [Matrix.submatrix_apply] using this
      rw [hp, hu1, hu2]
      ring
  let C : Matrix V (Letter k ⊕ Letter k) ℚ := Matrix.of (fun _ _ => -(1 / N))
  let P : Matrix ((Letter k ⊕ Letter k) ⊕ V) ((Letter k ⊕ Letter k) ⊕ V) ℚ :=
    Matrix.fromBlocks 1 0 C 1
  have hP_det : P.det = 1 := by simp [P]
  have hB₃_row : ∀ u : V, ∑ w : V, B₃ u w = 0 := by
    intro u
    have hmv := congrFun (SimpleGraph.lapMatrix_mulVec_const_eq_zero (R := ℚ) (G := signed k fork)) u
    simpa [B₃, Matrix.mulVec, dotProduct] using hmv
  have hB₃_col : ∀ w : V, ∑ u : V, B₃ u w = 0 := by
    intro w
    have hsym := SimpleGraph.isSymm_lapMatrix (R := ℚ) (G := signed k fork)
    have : (∑ u : V, B₃ u w) = ∑ u : V, B₃ w u :=
      Finset.sum_congr rfl (fun u _ => congrFun (congrFun hsym w) u)
    rw [this, hB₃_row w]
  have hB₃C : B₃ * C = 0 := by
    ext u a
    rw [Matrix.mul_apply]
    simp only [C, Matrix.of_apply, ← Finset.sum_mul, hB₃_row u, zero_mul, Matrix.zero_apply]
  have hCtB₃ : C.transpose * B₃ = 0 := by
    ext a w
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, C, Matrix.of_apply, ← Finset.mul_sum, hB₃_col w, mul_zero,
      Matrix.zero_apply]
  have hPD₀P : P.transpose * D₀ * P = D₀ := by
    dsimp only [P, D₀]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [hB₃C, hCtB₃]
  have hPR₁₂P : P.transpose * R₁₂ * P = R₁₂ := by
    dsimp only [P, R₁₂]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp
  have hsum_V : (∑ _ : V, (1 : ℚ)) = N := by
    simp [Finset.sum_const, nsmul_eq_mul, hcard_V, N]
  have hPR₀P : P.transpose * R₀ * P =
      Matrix.fromBlocks 0 0 0 (Matrix.of fun _ _ : V => 1 / m ^ 2) := by
    have hR₀P : R₀ * P =
        Matrix.fromBlocks 0 (Matrix.of fun _ _ => 1 / m ^ 2) 0 (Matrix.of fun _ _ => 1 / m ^ 2) := by
      dsimp only [R₀, P]
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.mul_one, zero_add]
      congr 1
      · ext a b
        rw [Matrix.add_apply, Matrix.mul_apply]
        simp only [Matrix.of_apply, C, Matrix.zero_apply]
        have hs2 : (∑ _ : V, (1 / m ^ 2 : ℚ) * -(1 / N)) = -(1 / m ^ 2) := by
          have : (∑ _ : V, (1 / m ^ 2 : ℚ) * -(1 / N)) =
              (∑ _ : V, (1 : ℚ)) * ((1 / m ^ 2) * -(1 / N)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [this, hsum_V]
          field_simp [hN_ne]
        rw [hs2, add_neg_cancel]
      · ext u b
        rw [Matrix.add_apply, Matrix.mul_apply]
        simp only [Matrix.of_apply, C, Matrix.zero_apply]
        have hs2 : (∑ _ : V, (1 / m ^ 2 : ℚ) * -(1 / N)) = -(1 / m ^ 2) := by
          have : (∑ _ : V, (1 / m ^ 2 : ℚ) * -(1 / N)) =
              (∑ _ : V, (1 : ℚ)) * ((1 / m ^ 2) * -(1 / N)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          rw [this, hsum_V]
          field_simp [hN_ne]
        rw [hs2, add_neg_cancel]
    rw [Matrix.mul_assoc, hR₀P]
    dsimp only [P]
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul,
      Matrix.one_mul, add_zero, zero_add]
    congr 1
    ext a w
    rw [Matrix.add_apply, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply, C, Matrix.zero_apply]
    have hs2 : (∑ _ : V, -(1 / N) * (1 / m ^ 2 : ℚ)) = -(1 / m ^ 2) := by
      have : (∑ _ : V, -(1 / N) * (1 / m ^ 2 : ℚ)) =
          (∑ _ : V, (1 : ℚ)) * (-(1 / N) * (1 / m ^ 2)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [this, hsum_V]
      field_simp [hN_ne]
    rw [hs2, add_neg_cancel]
  have hcong : P.transpose * (L.submatrix equiv3 equiv3) * P =
      Matrix.fromBlocks
        (Matrix.fromBlocks
          (Matrix.of fun a b => B₁ a b + 1) 0
          0 (Matrix.of fun a b => B₁ a b + 1))
        0
        0
        (Matrix.of fun u w => B₃ u w + 1 / m ^ 2) := by
    rw [hsub_eq]
    have hlin : P.transpose * (D₀ + R₀ + R₁₂) * P =
        P.transpose * D₀ * P + P.transpose * R₀ * P + P.transpose * R₁₂ * P := by
      simp [Matrix.mul_add, Matrix.add_mul]
    rw [hlin, hPD₀P, hPR₀P, hPR₁₂P]
    dsimp only [D₀, B₁₂, R₁₂, K₁₂]
    simp only [Matrix.fromBlocks_add, add_zero]
    rfl
  have hdet_L : L.det = (P.transpose * (L.submatrix equiv3 equiv3) * P).det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP_det, one_mul, mul_one,
      Matrix.det_submatrix_equiv_self]
  rw [hdet_L, hcong, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₁₂]
  have hB₁_col : ∀ y : Letter k, ∑ x : Letter k, B₁ x y = 0 := by
    intro y
    have : (∑ x : Letter k, B₁ x y) = ∑ x : Letter k, B₁ y x :=
      Finset.sum_congr rfl (fun x _ => singleLap_symm k fork x y)
    rw [this]
    exact singleLap_row_sum k fork y
  have hdet_B₁ : (Matrix.of fun a b : Letter k => B₁ a b + 1).det = m ^ 2 * t := by
    rw [det_add_const_of_sum_zero B₁ (0, false) 1 (singleLap_row_sum k fork) hB₁_col, hcard_L]
    have hcof : (B₁.submatrix (Subtype.val : LCore k → Letter k) Subtype.val).det = t :=
      cofSingle_det k fork
    rw [hcof, one_mul]
  have hdet_B₃ : (Matrix.of fun u w : V => B₃ u w + 1 / m ^ 2).det =
      (1 / m ^ 2) * (m * (m - 2)) ^ 2 * (B₃.submatrix ι ι).det := by
    rw [det_add_const_of_sum_zero B₃ v (1 / m ^ 2) hB₃_row hB₃_col, hcard_V]
  rw [hdet_B₁, hdet_B₃]
  field_simp [hm_ne]
  ring

end OMA.P_mo_512496_R1_H4

theorem OMA.solution : OMA.R_mo_512496_R1.H4 :=
  OMA.P_mo_512496_R1_H4.h4_proof
