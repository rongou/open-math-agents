import OMAStatements.S_mo_333301

/-!
# Proof of Asymptotics of Regular Semisimple Elements in Finite Groups of Lie Type (MathOverflow 333301)

Constructive, zero-`Classical.choice` proof of all four pillars of `OMA.S_mo_333301.main`:
1. Steinberg–Carter maximal-torus / Weyl-group averaging and `lim_{q → ∞} = 1`.
2. Borovoi's Lang–Weil variety ratio theorem `lim_{q → ∞} X_q / G_q = 1`.
3. Concrete exact enumeration, algebraic-closure separability equivalence, and
   `lim_{q → ∞} = 1` for `GL_2(F)` and `SL_2(F)` in all characteristics.
4. General-rank `GL_n(F)` regular semisimple conjugacy classes via constructive
   Euclidean polynomial arithmetic, `f = g · h^2` unique factorization, and
   Fulman–Guralnick Theorem 2.2.
-/

namespace OMA.P_mo_333301

open OMA.S_mo_333301

/-! ## Section 1: Constructive Finite Counting & Double-Counting Toolkit -/

private theorem sumFinNat_congr {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i = g i) : sumFinNat f = sumFinNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat]
    rw [h ⟨0, Nat.zero_lt_succ n⟩]
    congr 1
    exact ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem countFin_congr {n : Nat} {f g : Fin n → Bool}
    (h : ∀ i, f i = g i) : countFin f = countFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin]
    rw [h ⟨0, Nat.zero_lt_succ n⟩]
    congr 1
    exact ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem countFin_eq_sumFinNat {n : Nat} (f : Fin n → Bool) :
    countFin f = sumFinNat (fun i => if f i then 1 else 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [countFin, sumFinNat]
    congr 1
    exact ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem sumFinNat_zero {n : Nat} : sumFinNat (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinNat, Nat.zero_add]; exact ih

private theorem sumFinNat_add {n : Nat} (f g : Fin n → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih]
    omega

private theorem sumFinNat_const {n : Nat} (c : Nat) :
    sumFinNat (fun _ : Fin n => c) = n * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih, Nat.succ_mul, Nat.add_comm]

private theorem sumFinNat_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFinNat (fun i => c * f i) = c * sumFinNat f := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih, Nat.mul_add]

private theorem sumFinNat_mul_right {n : Nat} (f : Fin n → Nat) (c : Nat) :
    sumFinNat (fun i => f i * c) = sumFinNat f * c := by
  induction n with
  | zero => simp [sumFinNat]
  | succ n ih =>
    simp only [sumFinNat]
    rw [ih, Nat.add_mul]

private theorem sumFinNat_le_sumFinNat {n : Nat} {f g : Fin n → Nat}
    (h : ∀ i, f i ≤ g i) : sumFinNat f ≤ sumFinNat g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (h ⟨0, Nat.zero_lt_succ n⟩)
      (ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

private theorem sumFinNat_lt_sumFinNat {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (i₀ : Fin n) (hlt : f i₀ < g i₀) :
    sumFinNat f < sumFinNat g := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [sumFinNat]
    match i₀ with
    | ⟨0, _⟩ =>
      exact Nat.add_lt_add_of_lt_of_le hlt
        (sumFinNat_le_sumFinNat (fun i => hle ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
    | ⟨k + 1, hk⟩ =>
      exact Nat.add_lt_add_of_le_of_lt (hle ⟨0, Nat.zero_lt_succ n⟩)
        (ih (fun i => hle ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hlt)

private theorem sumFinNat_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFinNat (fun i => sumFinNat (fun j => f i j)) =
      sumFinNat (fun j => sumFinNat (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinNat]
    exact sumFinNat_zero.symm
  | succ m ih =>
    simp only [sumFinNat]
    rw [ih (fun i j => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ j)]
    rw [← sumFinNat_add]

private theorem sumFinNat_ite_eq {n : Nat} (j : Fin n) (v : Fin n → Nat) :
    sumFinNat (fun i : Fin n => if i = j then v i else 0) = v j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [sumFinNat]
    match j with
    | ⟨0, _⟩ =>
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
      rw [if_pos h0]
      have hrest : sumFinNat (fun i : Fin n =>
          if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩
          then v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) = 0 := by
        refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
        intro i
        have hne : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) ≠ ⟨0, Nat.zero_lt_succ n⟩ := by
          intro heq
          have hval : i.val + 1 = 0 := congrArg Fin.val heq
          omega
        rw [if_neg hne]
      rw [hrest, Nat.add_zero]
    | ⟨k + 1, hk⟩ =>
      have hne0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ ⟨k + 1, hk⟩ := by
        intro heq
        have hval : (0 : Nat) = k + 1 := congrArg Fin.val heq
        omega
      rw [if_neg hne0, Nat.zero_add]
      have hcong : sumFinNat (fun i : Fin n =>
          if (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩
          then v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) =
          sumFinNat (fun i : Fin n =>
          if i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
          then v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ else 0) := by
        apply sumFinNat_congr
        intro i
        have hiff : ((⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1)) = ⟨k + 1, hk⟩) ↔
            (i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩) := by
          constructor
          · intro h; apply Fin.ext; have hval : i.val + 1 = k + 1 := congrArg Fin.val h; change i.val = k; omega
          · intro h; apply Fin.ext; have hval : i.val = k := congrArg Fin.val h; change i.val + 1 = k + 1; omega
        by_cases h : i = ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        · rw [if_pos (hiff.mpr h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
      rw [hcong, ih ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem sumFinNat_ite_eq_symm {n : Nat} (j : Fin n) (v : Fin n → Nat) :
    sumFinNat (fun i : Fin n => if j = i then v i else 0) = v j := by
  have hc : sumFinNat (fun i : Fin n => if j = i then v i else 0) =
      sumFinNat (fun i : Fin n => if i = j then v i else 0) := by
    apply sumFinNat_congr
    intro i
    by_cases h : i = j
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun h' => h h'.symm), if_neg h]
  rw [hc, sumFinNat_ite_eq]

private theorem sumFinNat_fiber {m k : Nat} (φ : Fin m → Fin k) (f : Fin m → Nat) :
    sumFinNat f =
      sumFinNat (fun j : Fin k => sumFinNat (fun i : Fin m => if φ i = j then f i else 0)) := by
  rw [sumFinNat_swap]
  apply sumFinNat_congr
  intro i
  exact (sumFinNat_ite_eq_symm (φ i) (fun _ => f i)).symm

private theorem countFin_le {n : Nat} (f : Fin n → Bool) : countFin f ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countFin]
    have h1 : (if f ⟨0, Nat.zero_lt_succ n⟩ = true then 1 else 0) ≤ 1 := by
      cases f ⟨0, Nat.zero_lt_succ n⟩ <;> simp
    have h2 := ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    omega

private theorem countFin_true {n : Nat} : countFin (fun _ : Fin n => true) = n := by
  rw [countFin_eq_sumFinNat]
  simpa using sumFinNat_const (n := n) 1

private theorem countFin_false {n : Nat} : countFin (fun _ : Fin n => false) = 0 := by
  rw [countFin_eq_sumFinNat]
  exact sumFinNat_zero

private theorem countFin_pos_iff {n : Nat} (f : Fin n → Bool) :
    0 < countFin f ↔ ∃ i : Fin n, f i = true := by
  induction n with
  | zero =>
    simp only [countFin]
    constructor
    · intro h; omega
    · rintro ⟨i, _⟩; exact Fin.elim0 i
  | succ n ih =>
    simp only [countFin]
    constructor
    · intro h
      cases h0 : f ⟨0, Nat.zero_lt_succ n⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
        obtain ⟨i, hi⟩ := (ih _).mp h
        exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
      · exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩
    · rintro ⟨i, hi⟩
      match i with
      | ⟨0, _⟩ =>
        rw [hi]
        simp only [↓reduceIte]
        omega
      | ⟨k + 1, hk⟩ =>
        have hpos : 0 < countFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) :=
          (ih _).mpr ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, hi⟩
        omega

private theorem countFin_eq_zero_iff {n : Nat} (f : Fin n → Bool) :
    countFin f = 0 ↔ ∀ i : Fin n, f i = false := by
  constructor
  · intro h0 i
    cases hi : f i
    · rfl
    · have hpos := (countFin_pos_iff f).mpr ⟨i, hi⟩
      omega
  · intro hf
    rw [← countFin_false (n := n)]
    exact countFin_congr hf

private theorem countFin_eq_one_of_unique {n : Nat} (f : Fin n → Bool)
    (i₀ : Fin n) (h0 : f i₀ = true) (huniq : ∀ i, f i = true → i = i₀) :
    countFin f = 1 := by
  rw [countFin_eq_sumFinNat]
  have hc : sumFinNat (fun i => if f i then 1 else 0) =
      sumFinNat (fun i => if i = i₀ then 1 else 0) := by
    apply sumFinNat_congr
    intro i
    by_cases h : i = i₀
    · subst h; rw [h0]; simp
    · cases hf : f i
      · simp [h]
      · exact absurd (huniq i hf) h
  rw [hc, sumFinNat_ite_eq]

private theorem countFin_le_one_of_uniq {n : Nat} (f : Fin n → Bool)
    (huniq : ∀ i j, f i = true → f j = true → i = j) :
    countFin f ≤ 1 := by
  cases h : countFin f with
  | zero => exact Nat.zero_le 1
  | succ k =>
    have hpos : 0 < countFin f := by omega
    obtain ⟨i₀, hi₀⟩ := (countFin_pos_iff f).mp hpos
    have h1 := countFin_eq_one_of_unique f i₀ hi₀ (fun i hi => huniq i i₀ hi hi₀)
    omega

private theorem countFin_and_not {n : Nat} (P Q : Fin n → Bool) :
    countFin (fun i => P i && Q i) + countFin (fun i => P i && !Q i) = countFin P := by
  rw [countFin_eq_sumFinNat, countFin_eq_sumFinNat, countFin_eq_sumFinNat, ← sumFinNat_add]
  apply sumFinNat_congr
  intro i
  cases P i <;> cases Q i <;> rfl

private theorem cardPred_le {α : Type} {n : Nat} (e : FinBij α n) (P : α → Bool) :
    cardPred e P ≤ n := countFin_le _

private theorem cardPred_congr {α : Type} {n : Nat} (e : FinBij α n) {P Q : α → Bool}
    (h : ∀ x, P x = Q x) : cardPred e P = cardPred e Q :=
  countFin_congr (fun i => h (e.invFun i))

private theorem cardPred_bij {α β : Type} {n m : Nat}
    (eA : FinBij α n) (eB : FinBij β m) (P : α → Bool) (Q : β → Bool)
    (toFun : α → β) (invFun : β → α)
    (hPQ : ∀ a, P a = true → Q (toFun a) = true)
    (hQP : ∀ b, Q b = true → P (invFun b) = true)
    (hleft : ∀ a, P a = true → invFun (toFun a) = a)
    (hright : ∀ b, Q b = true → toFun (invFun b) = b) :
    cardPred eA P = cardPred eB Q := by
  let M : Fin n → Fin m → Nat := fun i j =>
    if P (eA.invFun i) && Q (eB.invFun j) && decide (eB.toFun (toFun (eA.invFun i)) = j) then 1 else 0
  have hrow : sumFinNat (fun i => sumFinNat (fun j => M i j)) = cardPred eA P := by
    rw [cardPred, countFin_eq_sumFinNat]
    apply sumFinNat_congr
    intro i
    cases hP : P (eA.invFun i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
      intro j; simp [M, hP]
    · simp only [↓reduceIte]
      let j₀ := eB.toFun (toFun (eA.invFun i))
      have hQ0 : Q (eB.invFun j₀) = true := by
        dsimp only [j₀]; rw [eB.left_inv]; exact hPQ _ hP
      have hc : sumFinNat (fun j => M i j) = sumFinNat (fun j => if j = j₀ then 1 else 0) := by
        apply sumFinNat_congr
        intro j
        by_cases hj : j = j₀
        · subst hj; simp [M, hP, hQ0, j₀]
        · have hne : j₀ ≠ j := fun h => hj h.symm
          simp [M, hP, hj, j₀, hne]
      rw [hc, sumFinNat_ite_eq]
  have hcol : sumFinNat (fun j => sumFinNat (fun i => M i j)) = cardPred eB Q := by
    rw [cardPred, countFin_eq_sumFinNat]
    apply sumFinNat_congr
    intro j
    cases hQ : Q (eB.invFun j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
      intro i; simp [M, hQ]
    · simp only [↓reduceIte]
      let i₀ := eA.toFun (invFun (eB.invFun j))
      have hP0 : P (eA.invFun i₀) = true := by
        dsimp only [i₀]; rw [eA.left_inv]; exact hQP _ hQ
      have heq0 : eB.toFun (toFun (eA.invFun i₀)) = j := by
        dsimp only [i₀]; rw [eA.left_inv, hright _ hQ, eB.right_inv]
      have hc : sumFinNat (fun i => M i j) = sumFinNat (fun i => if i = i₀ then 1 else 0) := by
        apply sumFinNat_congr
        intro i
        by_cases hi : i = i₀
        · subst hi; simp [M, hP0, hQ, heq0]
        · simp only [M, hQ, Bool.and_true, if_neg hi]
          cases hP : P (eA.invFun i)
          · simp
          · simp only [Bool.true_and]
            have hne : eB.toFun (toFun (eA.invFun i)) ≠ j := by
              intro hEq
              apply hi
              have hEq' : toFun (eA.invFun i) = eB.invFun j := by
                have := congrArg eB.invFun hEq
                rw [eB.left_inv] at this
                exact this
              have hinv := congrArg invFun hEq'
              rw [hleft _ hP] at hinv
              have := congrArg eA.toFun hinv
              rw [eA.right_inv] at this
              exact this
            simp [hne]
      rw [hc, sumFinNat_ite_eq]
  rw [← hrow, sumFinNat_swap, hcol]

private theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n)
    (hinj : ∀ x y, f x = f y → x = y) : ∀ y : Fin n, ∃ x : Fin n, f x = y := by
  intro y
  have hsum : n = sumFinNat (fun z : Fin n => countFin (fun x : Fin n => decide (f x = z))) := by
    calc n = sumFinNat (fun _ : Fin n => 1) := by simpa using (sumFinNat_const (n := n) 1).symm
      _ = sumFinNat (fun z : Fin n => sumFinNat (fun x : Fin n => if f x = z then 1 else 0)) :=
          sumFinNat_fiber f (fun _ => 1)
      _ = _ := by
          apply sumFinNat_congr
          intro z
          rw [countFin_eq_sumFinNat]
          apply sumFinNat_congr
          intro x
          by_cases h : f x = z
          · simp [h]
          · simp [h]
  have hle : ∀ z : Fin n, countFin (fun x : Fin n => decide (f x = z)) ≤ 1 := by
    intro z
    apply countFin_le_one_of_uniq
    intro x₁ x₂ h1 h2
    exact hinj x₁ x₂ ((of_decide_eq_true h1).trans (of_decide_eq_true h2).symm)
  have hpos : 0 < countFin (fun x : Fin n => decide (f x = y)) := by
    cases h0 : countFin (fun x : Fin n => decide (f x = y)) with
    | zero =>
      have hlt : sumFinNat (fun z : Fin n => countFin (fun x : Fin n => decide (f x = z))) <
          sumFinNat (fun _ : Fin n => 1) :=
        sumFinNat_lt_sumFinNat hle y (by omega)
      rw [sumFinNat_const, Nat.mul_one] at hlt
      omega
    | succ k => exact Nat.zero_lt_succ k
  obtain ⟨x, hx⟩ := (countFin_pos_iff _).mp hpos
  exact ⟨x, of_decide_eq_true hx⟩

/-! ## Section 2: Part 1 — Steinberg–Carter Maximal-Torus / Weyl-Group Averaging -/

private theorem part1_main (G : Type) (cardG cardW numTori numOrbits numRoots q c : Nat)
    (D : LieTypeTorusData G cardG cardW numTori numOrbits numRoots q c) :
    cardPred D.eG D.isRSS = sumFinNat (fun i => cardPred D.eG (D.isRegInTorus i)) ∧
    cardPred D.eG D.isRSS ≤ cardG ∧
    (q - 1) * cardG ≤ (q - 1) * cardPred D.eG D.isRSS + c * numRoots * cardG := by
  have h1A : cardPred D.eG D.isRSS = sumFinNat (fun i => cardPred D.eG (D.isRegInTorus i)) := by
    have hsw : sumFinNat (fun i => cardPred D.eG (D.isRegInTorus i)) =
        sumFinNat (fun j : Fin cardG =>
          countFin (fun i : Fin numTori => D.isRegInTorus i (D.eG.invFun j))) := by
      have h1 : sumFinNat (fun i => cardPred D.eG (D.isRegInTorus i)) =
          sumFinNat (fun i => sumFinNat (fun j => if D.isRegInTorus i (D.eG.invFun j) then 1 else 0)) := by
        apply sumFinNat_congr; intro i; exact countFin_eq_sumFinNat _
      rw [h1, sumFinNat_swap]
      apply sumFinNat_congr; intro j; exact (countFin_eq_sumFinNat _).symm
    rw [hsw, cardPred, countFin_eq_sumFinNat]
    apply sumFinNat_congr
    intro j
    cases hrss : D.isRSS (D.eG.invFun j)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      symm
      rw [countFin_eq_zero_iff]
      intro i
      cases hreg : D.isRegInTorus i (D.eG.invFun j)
      · rfl
      · have ht := (D.rss_iff_exists_torus (D.eG.invFun j)).mpr ⟨i, hreg⟩
        rw [hrss] at ht
        exact absurd ht Bool.false_ne_true
    · simp only [↓reduceIte]
      obtain ⟨i₀, hi₀⟩ := (D.rss_iff_exists_torus (D.eG.invFun j)).mp hrss
      exact (countFin_eq_one_of_unique _ i₀ hi₀
        (fun i hi => D.reg_torus_unique _ i i₀ hi hi₀)).symm
  have h1B_le : cardPred D.eG D.isRSS ≤ cardG := cardPred_le D.eG D.isRSS
  have htorus_sum : sumFinNat (fun i => cardPred D.eG (D.inTorus i)) = cardG := by
    have hWpos := D.cardW_pos
    have hmul : sumFinNat (fun i => cardPred D.eG (D.inTorus i)) * cardW = cardG * cardW := by
      rw [sumFinNat_fiber D.torusOrbit (fun i => cardPred D.eG (D.inTorus i))]
      rw [← sumFinNat_mul_right]
      have hstep : sumFinNat (fun o : Fin numOrbits =>
          sumFinNat (fun i : Fin numTori =>
            if D.torusOrbit i = o then cardPred D.eG (D.inTorus i) else 0) * cardW) =
          sumFinNat (fun o : Fin numOrbits =>
            cardG * countFin (fun w : Fin cardW => decide (D.weylOrbit w = o))) := by
        apply sumFinNat_congr
        intro o
        have hfib : sumFinNat (fun i : Fin numTori =>
            if D.torusOrbit i = o then cardPred D.eG (D.inTorus i) else 0) =
            countFin (fun i : Fin numTori => decide (D.torusOrbit i = o)) * D.orbitTorusSize o := by
          rw [countFin_eq_sumFinNat, ← sumFinNat_mul_right]
          apply sumFinNat_congr
          intro i
          by_cases h : D.torusOrbit i = o
          · simp only [h, ↓reduceIte, decide_true, Nat.one_mul]
            rw [D.orbit_torus_card i, h]
          · simp [h]
        rw [hfib]
        exact D.orbit_weyl_balance o
      rw [hstep, sumFinNat_mul_left]
      congr 1
      have hWsum : sumFinNat (fun o : Fin numOrbits =>
          countFin (fun w : Fin cardW => decide (D.weylOrbit w = o))) = cardW := by
        symm
        calc cardW = sumFinNat (fun _ : Fin cardW => 1) := by
              simpa using (sumFinNat_const (n := cardW) 1).symm
          _ = sumFinNat (fun o : Fin numOrbits =>
              sumFinNat (fun w : Fin cardW => if D.weylOrbit w = o then 1 else 0)) :=
              sumFinNat_fiber D.weylOrbit (fun _ => 1)
          _ = _ := by
              apply sumFinNat_congr
              intro o
              rw [countFin_eq_sumFinNat]
              apply sumFinNat_congr
              intro w
              by_cases h : D.weylOrbit w = o
              · simp [h]
              · simp [h]
      exact hWsum
    exact Nat.eq_of_mul_eq_mul_right hWpos hmul
  have hper_torus : ∀ i : Fin numTori,
      (q - 1) * cardPred D.eG (D.inTorus i) ≤
        (q - 1) * cardPred D.eG (D.isRegInTorus i) +
          c * numRoots * cardPred D.eG (D.inTorus i) := by
    intro i
    have hunion : cardPred D.eG (D.inTorus i) ≤
        cardPred D.eG (D.isRegInTorus i) +
          sumFinNat (fun α : Fin numRoots =>
            cardPred D.eG (fun g => D.inTorus i g && D.inRootKer i α g)) := by
      have hsw : sumFinNat (fun α : Fin numRoots =>
          cardPred D.eG (fun g => D.inTorus i g && D.inRootKer i α g)) =
          sumFinNat (fun j : Fin cardG =>
            countFin (fun α : Fin numRoots =>
              D.inTorus i (D.eG.invFun j) && D.inRootKer i α (D.eG.invFun j))) := by
        have h1 : sumFinNat (fun α : Fin numRoots =>
            cardPred D.eG (fun g => D.inTorus i g && D.inRootKer i α g)) =
            sumFinNat (fun α => sumFinNat (fun j =>
              if D.inTorus i (D.eG.invFun j) && D.inRootKer i α (D.eG.invFun j) then 1 else 0)) := by
          apply sumFinNat_congr; intro α; exact countFin_eq_sumFinNat _
        rw [h1, sumFinNat_swap]
        apply sumFinNat_congr; intro j; exact (countFin_eq_sumFinNat _).symm
      rw [hsw, cardPred, cardPred, countFin_eq_sumFinNat, countFin_eq_sumFinNat, ← sumFinNat_add]
      apply sumFinNat_le_sumFinNat
      intro j
      cases hT : D.inTorus i (D.eG.invFun j)
      · simp
      · cases hR : D.isRegInTorus i (D.eG.invFun j)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have hpos : 0 < countFin (fun α : Fin numRoots =>
              true && D.inRootKer i α (D.eG.invFun j)) := by
            cases hc : countFin (fun α : Fin numRoots =>
                true && D.inRootKer i α (D.eG.invFun j)) with
            | zero =>
              have hall := (countFin_eq_zero_iff _).mp hc
              have hreg := (D.reg_iff_avoid_roots i (D.eG.invFun j)).mpr ⟨hT, fun α => by
                have hα := hall α
                rw [Bool.true_and] at hα
                exact hα⟩
              rw [hR] at hreg
              exact absurd hreg Bool.false_ne_true
            | succ k => exact Nat.zero_lt_succ k
          omega
        · simp
    calc (q - 1) * cardPred D.eG (D.inTorus i)
        ≤ (q - 1) * (cardPred D.eG (D.isRegInTorus i) +
            sumFinNat (fun α => cardPred D.eG (fun g => D.inTorus i g && D.inRootKer i α g))) :=
          Nat.mul_le_mul_left (q - 1) hunion
      _ = (q - 1) * cardPred D.eG (D.isRegInTorus i) +
            sumFinNat (fun α => (q - 1) * cardPred D.eG (fun g => D.inTorus i g && D.inRootKer i α g)) := by
          rw [Nat.mul_add, ← sumFinNat_mul_left]
      _ ≤ (q - 1) * cardPred D.eG (D.isRegInTorus i) +
            sumFinNat (fun _ : Fin numRoots => c * cardPred D.eG (D.inTorus i)) :=
          Nat.add_le_add_left (sumFinNat_le_sumFinNat (fun α => D.root_ker_bound i α)) _
      _ = (q - 1) * cardPred D.eG (D.isRegInTorus i) +
            c * numRoots * cardPred D.eG (D.inTorus i) := by
          rw [sumFinNat_const]
          congr 1
          rw [← Nat.mul_assoc, Nat.mul_comm numRoots c]
  have h1B_bound : (q - 1) * cardG ≤ (q - 1) * cardPred D.eG D.isRSS + c * numRoots * cardG := by
    have hsum_le := sumFinNat_le_sumFinNat hper_torus
    rw [sumFinNat_mul_left, sumFinNat_add, sumFinNat_mul_left, sumFinNat_mul_left] at hsum_le
    rw [htorus_sum, ← h1A] at hsum_le
    exact hsum_le
  exact ⟨h1A, h1B_le, h1B_bound⟩

private theorem part1_asymptotic (numRoots c ε_den : Nat) (_hε : 0 < ε_den) :
    ∃ Q₀ : Nat, ∀ (G : Type) (cardG cardW numTori numOrbits q : Nat)
      (D : LieTypeTorusData G cardG cardW numTori numOrbits numRoots q c),
      0 < cardG → Q₀ ≤ q →
      ε_den * (cardG - cardPred D.eG D.isRSS) < cardG := by
  refine ⟨ε_den * c * numRoots + 2, ?_⟩
  intro G cardG cardW numTori numOrbits q D hG hq
  obtain ⟨_, hle, hbound⟩ := part1_main G cardG cardW numTori numOrbits numRoots q c D
  have hq1 : ε_den * c * numRoots < q - 1 := by omega
  have hq1_pos : 0 < q - 1 := by omega
  have hdiff : (q - 1) * (cardG - cardPred D.eG D.isRSS) ≤ c * numRoots * cardG := by
    have hsub : (q - 1) * (cardG - cardPred D.eG D.isRSS) + (q - 1) * cardPred D.eG D.isRSS =
        (q - 1) * cardG := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hle]
    omega
  have hmul : (q - 1) * (ε_den * (cardG - cardPred D.eG D.isRSS)) < (q - 1) * cardG := by
    calc (q - 1) * (ε_den * (cardG - cardPred D.eG D.isRSS))
        = ε_den * ((q - 1) * (cardG - cardPred D.eG D.isRSS)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) ε_den, Nat.mul_assoc]
      _ ≤ ε_den * (c * numRoots * cardG) := Nat.mul_le_mul_left ε_den hdiff
      _ = (ε_den * c * numRoots) * cardG := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ < (q - 1) * cardG := Nat.mul_lt_mul_of_pos_right hq1 hG
  exact Nat.lt_of_mul_lt_mul_left hmul

/-! ## Section 3: Part 2 — Borovoi's Lang–Weil Variety Ratio Theorem -/

private theorem part2_borovoi (r C mY mZ ε_den : Nat) (hr : 1 ≤ r) (_hε : 0 < ε_den) :
    ∃ Q₀ : Nat, ∀ (q W_q Y_q Z_q : Nat), Q₀ ≤ q →
      Y_q ≤ Z_q → Z_q ≤ W_q →
      ((W_q - q ^ r) + (q ^ r - W_q)) * ((W_q - q ^ r) + (q ^ r - W_q)) ≤
        C * C * q ^ (2 * r - 1) →
      Y_q ≤ mY * q ^ (r - 1) →
      Z_q ≤ mZ * q ^ (r - 1) →
      0 < W_q - Y_q ∧
      W_q - Z_q ≤ W_q - Y_q ∧
      ε_den * ((W_q - Y_q) - (W_q - Z_q)) < W_q - Y_q := by
  let B := 4 * C + 4 * mY + 2 * ε_den * mZ + 4
  refine ⟨B * B, ?_⟩
  intro q W_q Y_q Z_q hq hYZ hZW hLW hY hZ
  have hB : 4 ≤ B := by omega
  have hq_ge_B : B ≤ q := by
    calc B = B * 1 := (Nat.mul_one B).symm
      _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
      _ ≤ q := hq
  have hq_pos : 0 < q := by omega
  have hpow_pos : 0 < q ^ (r - 1) := Nat.pow_pos hq_pos
  have hpow_r : q ^ r = q * q ^ (r - 1) := by
    have : r = (r - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have hpow_2r1 : q ^ (2 * r - 1) = q * (q ^ (r - 1) * q ^ (r - 1)) := by
    have h1 : 2 * r - 1 = (r - 1) + (r - 1) + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.pow_add, Nat.mul_comm]
  have h4C_sq : (4 * C) * (4 * C) ≤ q := by
    have h1 : 4 * C ≤ B := by omega
    calc (4 * C) * (4 * C) ≤ B * B := Nat.mul_le_mul h1 h1
      _ ≤ q := hq
  have hdiff_bound : 4 * ((W_q - q ^ r) + (q ^ r - W_q)) ≤ q ^ r := by
    let d := (W_q - q ^ r) + (q ^ r - W_q)
    have hsq : (4 * d) * (4 * d) ≤ q ^ r * q ^ r := by
      calc (4 * d) * (4 * d) = 16 * (d * d) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc d 4 d, Nat.mul_comm d 4,
              Nat.mul_assoc 4 d d, ← Nat.mul_assoc 4 4 (d * d)]
        _ ≤ 16 * (C * C * q ^ (2 * r - 1)) := Nat.mul_le_mul_left 16 hLW
        _ = (4 * C) * (4 * C) * (q * (q ^ (r - 1) * q ^ (r - 1))) := by
            rw [hpow_2r1]
            have h16 : (4 * C) * (4 * C) = 16 * (C * C) := by
              rw [Nat.mul_assoc, ← Nat.mul_assoc C 4 C, Nat.mul_comm C 4,
                Nat.mul_assoc 4 C C, ← Nat.mul_assoc 4 4 (C * C)]
            rw [h16, ← Nat.mul_assoc 16 (C * C) _]
        _ ≤ q * (q * (q ^ (r - 1) * q ^ (r - 1))) :=
            Nat.mul_le_mul_right _ h4C_sq
        _ = (q * q ^ (r - 1)) * (q * q ^ (r - 1)) := by
            rw [← Nat.mul_assoc q q _, Nat.mul_assoc q (q ^ (r - 1)) _,
              ← Nat.mul_assoc (q ^ (r - 1)) q _, Nat.mul_comm (q ^ (r - 1)) q,
              Nat.mul_assoc q (q ^ (r - 1)) _, ← Nat.mul_assoc q q _]
        _ = q ^ r * q ^ r := by rw [← hpow_r]
    by_cases h : 4 * d ≤ q ^ r
    · exact h
    · have hgt : q ^ r < 4 * d := by omega
      have hsq_gt : q ^ r * q ^ r < (4 * d) * (4 * d) := Nat.mul_lt_mul_of_lt_of_lt hgt hgt
      omega
  have hY_bound : 4 * Y_q ≤ q ^ r := by
    calc 4 * Y_q ≤ 4 * (mY * q ^ (r - 1)) := Nat.mul_le_mul_left 4 hY
      _ = (4 * mY) * q ^ (r - 1) := (Nat.mul_assoc 4 mY _).symm
      _ ≤ q * q ^ (r - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = q ^ r := hpow_r.symm
  have hWY_lower : q ^ r ≤ 2 * (W_q - Y_q) := by
    have hW_lower : 3 * q ^ r ≤ 4 * W_q := by
      have : 4 * (q ^ r - W_q) ≤ q ^ r := by omega
      omega
    omega
  have hWY_pos : 0 < W_q - Y_q := by
    have : 0 < q ^ r := Nat.pow_pos hq_pos
    omega
  have hWZ_le : W_q - Z_q ≤ W_q - Y_q := Nat.sub_le_sub_left hYZ W_q
  have hdiff_eq : (W_q - Y_q) - (W_q - Z_q) = Z_q - Y_q := by omega
  have hZ_lt : 2 * (ε_den * Z_q) < q ^ r := by
    calc 2 * (ε_den * Z_q) = (2 * ε_den) * Z_q := (Nat.mul_assoc 2 ε_den Z_q).symm
      _ ≤ (2 * ε_den) * (mZ * q ^ (r - 1)) := Nat.mul_le_mul_left _ hZ
      _ = (2 * ε_den * mZ) * q ^ (r - 1) := (Nat.mul_assoc (2 * ε_den) mZ _).symm
      _ < q * q ^ (r - 1) := Nat.mul_lt_mul_of_pos_right (by omega) hpow_pos
      _ = q ^ r := hpow_r.symm
  have hratio : ε_den * ((W_q - Y_q) - (W_q - Z_q)) < W_q - Y_q := by
    rw [hdiff_eq]
    have h1 : ε_den * (Z_q - Y_q) ≤ ε_den * Z_q := Nat.mul_le_mul_left ε_den (Nat.sub_le Z_q Y_q)
    omega
  exact ⟨hWY_pos, hWZ_le, hratio⟩

/-! ## Section 4: Part 3 — Concrete `GL_2(F)` and `SL_2(F)` Enumeration & Asymptotics -/

private theorem field_card_ge_two {F : Type} [Field F] {q : Nat} (e : FinBij F q) : 2 ≤ q := by
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have hne : e.toFun 0 ≠ e.toFun 1 := by
    intro h
    apply h01
    have := congrArg e.invFun h
    rw [e.left_inv, e.left_inv] at this
    exact this
  have h0 := (e.toFun 0).isLt
  have h1 := (e.toFun 1).isLt
  have hval : (e.toFun 0).val ≠ (e.toFun 1).val := fun hv => hne (Fin.ext hv)
  omega

private theorem sq_eq_imp_eq_of_two_eq_zero {F : Type} [Field F]
    (h2 : (1 + 1 : F) = 0) {x y : F} (hsq : x * x = y * y) : x = y := by
  have hself : ∀ a : F, a + a = 0 := fun a => by
    rw [← one_mul a, ← add_mul, h2, zero_mul]
  have hneg : ∀ a : F, -a = a := fun a => (eq_neg_of_add_eq_zero_left (hself a)).symm
  have hsub : (x - y) * (x - y) = 0 := by
    rw [sub_eq_add_neg, hneg y, add_mul, mul_add, mul_add, mul_comm y x]
    rw [add_assoc (x * x), ← add_assoc (x * y), hself (x * y), zero_add, hsq, hself (y * y)]
  rcases mul_eq_zero.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact sub_eq_zero.mp h

private theorem frob_surj_of_two_eq_zero {F : Type} [Field F] {q : Nat}
    (e : FinBij F q) (h2 : (1 + 1 : F) = 0) (a : F) : ∃ x : F, x * x = a := by
  let f : Fin q → Fin q := fun i => e.toFun (e.invFun i * e.invFun i)
  have hinj : ∀ i j, f i = f j → i = j := by
    intro i j hij
    have h1 := congrArg e.invFun hij
    dsimp only [f] at h1
    rw [e.left_inv, e.left_inv] at h1
    have h2' := sq_eq_imp_eq_of_two_eq_zero h2 h1
    have h3 := congrArg e.toFun h2'
    rw [e.right_inv, e.right_inv] at h3
    exact h3
  obtain ⟨i, hi⟩ := fin_surj_of_inj f hinj (e.toFun a)
  refine ⟨e.invFun i, ?_⟩
  have h1 := congrArg e.invFun hi
  dsimp only [f] at h1
  rw [e.left_inv, e.left_inv] at h1
  exact h1

private theorem fieldHom_map_neg {F E : Type} [Field F] [Field E]
    (ι : FieldHom F E) (x : F) : ι.toFun (-x) = -ι.toFun x := by
  have h : ι.toFun x + ι.toFun (-x) = 0 := by
    rw [← ι.map_add, add_neg_cancel, ι.map_zero]
  exact eq_neg_of_add_eq_zero_right h

private theorem fieldHom_map_sub {F E : Type} [Field F] [Field E]
    (ι : FieldHom F E) (x y : F) : ι.toFun (x - y) = ι.toFun x - ι.toFun y := by
  rw [sub_eq_add_neg, ι.map_add, fieldHom_map_neg, ← sub_eq_add_neg]

private theorem fieldHom_inj {F E : Type} [Field F] [Field E]
    (ι : FieldHom F E) {x y : F} (h : ι.toFun x = ι.toFun y) : x = y := by
  have h0 : ι.toFun (x - y) = 0 := by rw [fieldHom_map_sub, h, sub_self]
  by_cases hxy : x - y = 0
  · exact sub_eq_zero.mp hxy
  · exfalso
    have h1 : (1 : E) = 0 := by
      calc (1 : E) = ι.toFun 1 := ι.map_one.symm
        _ = ι.toFun ((x - y) * (x - y)⁻¹) := by rw [mul_inv_cancel₀ hxy]
        _ = ι.toFun (x - y) * ι.toFun (x - y)⁻¹ := ι.map_mul _ _
        _ = 0 * ι.toFun (x - y)⁻¹ := by rw [h0]
        _ = 0 := zero_mul _
    exact one_ne_zero h1

private theorem hasRepeatedRoot2_iff {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (M : Mat2 F) :
    hasRepeatedRoot2 e M = true ↔
      ∃ x : F, M.tr = (1 + 1) * x ∧ M.det = x * x := by
  unfold hasRepeatedRoot2
  rw [decide_eq_true_iff, countFin_pos_iff]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨e.invFun i, of_decide_eq_true hi⟩
  · rintro ⟨x, hx⟩
    refine ⟨e.toFun x, ?_⟩
    rw [e.left_inv]
    exact decide_eq_true hx

private theorem part3A_sep {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (M : Mat2 F) :
    isRSS_GL2 e M = true ↔
      M.det ≠ 0 ∧ ∀ (E : Type) [Field E] (ι : FieldHom F E) (μ : E),
        ¬(μ * μ - ι.toFun M.tr * μ + ι.toFun M.det = 0 ∧ (1 + 1) * μ = ι.toFun M.tr) := by
  unfold isRSS_GL2 isGL2
  rw [Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true']
  constructor
  · rintro ⟨hdet, hnot⟩
    refine ⟨hdet, ?_⟩
    intro E _ ι μ ⟨hroot, hder⟩
    have hrep : hasRepeatedRoot2 e M = true := by
      rw [hasRepeatedRoot2_iff]
      by_cases h2 : (1 + 1 : F) = 0
      · have h2E : (1 + 1 : E) = 0 := by
          calc (1 + 1 : E) = ι.toFun 1 + ι.toFun 1 := by rw [ι.map_one]
            _ = ι.toFun (1 + 1) := (ι.map_add 1 1).symm
            _ = ι.toFun 0 := by rw [h2]
            _ = 0 := ι.map_zero
        have htrE : ι.toFun M.tr = 0 := by rw [← hder, h2E, zero_mul]
        have htr0 : M.tr = 0 := fieldHom_inj ι (htrE.trans ι.map_zero.symm)
        obtain ⟨x, hx⟩ := frob_surj_of_two_eq_zero e h2 M.det
        exact ⟨x, by rw [h2, zero_mul, htr0], hx.symm⟩
      · let x : F := M.tr * (1 + 1)⁻¹
        have htr : M.tr = (1 + 1) * x := by
          dsimp only [x]
          rw [mul_comm (1 + 1 : F), mul_assoc, inv_mul_cancel₀ h2, mul_one]
        have h2E : (1 + 1 : E) ≠ 0 := by
          intro h2E0
          apply h2
          apply fieldHom_inj ι
          rw [ι.map_add, ι.map_one, ι.map_zero]
          exact h2E0
        have hμ : μ = ι.toFun x := by
          have hmul : (1 + 1 : E) * μ = (1 + 1 : E) * ι.toFun x := by
            rw [hder, htr, ι.map_mul, ι.map_add, ι.map_one]
          exact mul_left_cancel₀ h2E hmul
        have hdet_eq : M.det = x * x := by
          have hE : ι.toFun (M.det - x * x) = 0 := by
            rw [fieldHom_map_sub, ι.map_mul]
            rw [hμ] at hroot
            have htrE : ι.toFun M.tr = (1 + 1 : E) * ι.toFun x := by
              rw [htr, ι.map_mul, ι.map_add, ι.map_one]
            rw [htrE] at hroot
            have hcalc : ι.toFun x * ι.toFun x - (1 + 1 : E) * ι.toFun x * ι.toFun x + ι.toFun M.det =
                ι.toFun M.det - ι.toFun x * ι.toFun x := by
              rw [add_mul, one_mul, add_mul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_eq_sub]
            rw [← hcalc]
            exact hroot
          exact sub_eq_zero.mp (fieldHom_inj ι (hE.trans ι.map_zero.symm))
        exact ⟨x, htr, hdet_eq⟩
    rw [hnot] at hrep
    exact absurd hrep Bool.false_ne_true
  · rintro ⟨hdet, hall⟩
    refine ⟨hdet, ?_⟩
    cases hrep : hasRepeatedRoot2 e M
    · rfl
    · exfalso
      obtain ⟨x, htr, hdetx⟩ := (hasRepeatedRoot2_iff e M).mp hrep
      let idHom : FieldHom F F :=
        { toFun := fun y => y, map_zero := rfl, map_one := rfl,
          map_add := fun _ _ => rfl, map_mul := fun _ _ => rfl }
      apply hall F idHom x
      refine ⟨?_, htr.symm⟩
      dsimp only [idHom]
      rw [htr, hdetx, add_mul, one_mul, add_mul, sub_add_eq_sub_sub, sub_self, zero_sub, neg_add_cancel]

private theorem sumFinNat_cast {N M : Nat} (hNM : N = M) (u : Fin N → Nat) :
    sumFinNat u = sumFinNat (fun x : Fin M => u ⟨x.val, by omega⟩) := by
  subst hNM; rfl

private theorem sumFinNat_add_split (a b : Nat) (h : Fin (a + b) → Nat) :
    sumFinNat h =
      sumFinNat (fun j : Fin a => h ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right a b)⟩) +
      sumFinNat (fun k : Fin b => h ⟨a + k.val, Nat.add_lt_add_left k.isLt a⟩) := by
  induction a with
  | zero =>
    rw [sumFinNat_cast (Nat.zero_add b) h]
    simp only [sumFinNat, Nat.zero_add]
  | succ a iha =>
    rw [sumFinNat_cast (show (a + 1) + b = (a + b) + 1 by omega) h]
    simp only [sumFinNat]
    rw [iha (fun x : Fin (a + b) => h ⟨x.val + 1, by omega⟩)]
    refine (Nat.add_assoc _ _ _).symm.trans ?_
    congr 1
    apply sumFinNat_congr; intro k; congr 1; apply Fin.ext; dsimp only; omega

private theorem sumFinNat_prod_idx {m n : Nat} (f : Fin (m * n) → Nat) :
    sumFinNat f = sumFinNat (fun i : Fin m => sumFinNat (fun j : Fin n =>
      f ⟨i.val * n + j.val, by
        calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
          _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
          _ ≤ m * n := Nat.mul_le_mul_right n i.isLt⟩)) := by
  induction m with
  | zero =>
    rw [sumFinNat_cast (Nat.zero_mul n) f]; rfl
  | succ m ih =>
    have hlt_nk : ∀ k : Fin (m * n), n + k.val < (m + 1) * n := fun k => by
      have h1 : n + k.val < n + m * n := Nat.add_lt_add_left k.isLt n
      have h2 : n + m * n = (m + 1) * n := by rw [Nat.succ_mul, Nat.add_comm]
      omega
    have hstep : sumFinNat (fun i : Fin (m + 1) => sumFinNat (fun j : Fin n =>
        f ⟨i.val * n + j.val, by
          calc i.val * n + j.val < i.val * n + n := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * n := (Nat.succ_mul i.val n).symm
            _ ≤ (m + 1) * n := Nat.mul_le_mul_right n i.isLt⟩)) =
        sumFinNat (fun j : Fin n => f ⟨j.val, by
          have : n ≤ (m + 1) * n := by
            calc n = 1 * n := (Nat.one_mul n).symm
              _ ≤ (m + 1) * n := Nat.mul_le_mul_right n (Nat.succ_pos m)
          omega⟩) +
        sumFinNat (fun k : Fin (m * n) => f ⟨n + k.val, hlt_nk k⟩) := by
      simp only [sumFinNat]
      congr 1
      · apply sumFinNat_congr; intro j; congr 1; apply Fin.ext; dsimp only
        rw [Nat.zero_mul, Nat.zero_add]
      · rw [ih (fun k : Fin (m * n) => f ⟨n + k.val, hlt_nk k⟩)]
        apply sumFinNat_congr; intro i
        apply sumFinNat_congr; intro j
        congr 1; apply Fin.ext; dsimp only; rw [Nat.succ_mul]; omega
    rw [hstep]
    rw [sumFinNat_cast (show (m + 1) * n = n + m * n by rw [Nat.succ_mul, Nat.add_comm]) f]
    rw [sumFinNat_add_split n (m * n)]

private theorem cardPred_mat2_eq_sum4 {F : Type} {q : Nat} (e : FinBij F q) (P : Mat2 F → Bool) :
    cardPred (mat2Bij e) P =
      sumFinNat (fun ia : Fin q => sumFinNat (fun ib : Fin q =>
        sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
          if P ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0)))) := by
  rw [cardPred, countFin_eq_sumFinNat]
  rw [sumFinNat_prod_idx]
  rw [sumFinNat_prod_idx]
  rw [sumFinNat_prod_idx]
  apply sumFinNat_congr; intro ia
  apply sumFinNat_congr; intro ib
  apply sumFinNat_congr; intro ic
  apply sumFinNat_congr; intro id_
  have hinv : (mat2Bij e).invFun ⟨((ia.val * q + ib.val) * q + ic.val) * q + id_.val, by
      have h01 : ia.val * q + ib.val < q * q := by
        calc ia.val * q + ib.val < ia.val * q + q := Nat.add_lt_add_left ib.isLt _
          _ = (ia.val + 1) * q := (Nat.succ_mul ia.val q).symm
          _ ≤ q * q := Nat.mul_le_mul_right q ia.isLt
      have h012 : (ia.val * q + ib.val) * q + ic.val < q * q * q := by
        calc (ia.val * q + ib.val) * q + ic.val < (ia.val * q + ib.val) * q + q := Nat.add_lt_add_left ic.isLt _
          _ = (ia.val * q + ib.val + 1) * q := (Nat.succ_mul _ q).symm
          _ ≤ q * q * q := Nat.mul_le_mul_right q h01
      calc ((ia.val * q + ib.val) * q + ic.val) * q + id_.val
          < ((ia.val * q + ib.val) * q + ic.val) * q + q := Nat.add_lt_add_left id_.isLt _
        _ = ((ia.val * q + ib.val) * q + ic.val + 1) * q := (Nat.succ_mul _ q).symm
        _ ≤ q * q * q * q := Nat.mul_le_mul_right q h012⟩ =
      ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ := by
    have hto : ∀ h, (mat2Bij e).toFun ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ =
        ⟨((ia.val * q + ib.val) * q + ic.val) * q + id_.val, h⟩ := fun _ => by
      apply Fin.ext
      dsimp only [mat2Bij]
      rw [e.right_inv, e.right_inv, e.right_inv, e.right_inv]
    rw [← hto, (mat2Bij e).left_inv]
  rw [hinv]

private theorem sumFinNat_eq_unique_val {F : Type} [DecidableEq F] {q : Nat}
    (e : FinBij F q) (x : F) (v : F → Nat) :
    sumFinNat (fun i : Fin q => if e.invFun i = x then v (e.invFun i) else 0) = v x := by
  have hc : sumFinNat (fun i : Fin q => if e.invFun i = x then v (e.invFun i) else 0) =
      sumFinNat (fun i : Fin q => if i = e.toFun x then v (e.invFun i) else 0) := by
    apply sumFinNat_congr
    intro i
    have hiff : e.invFun i = x ↔ i = e.toFun x := by
      constructor
      · intro h; rw [← h, e.right_inv]
      · intro h; rw [h, e.left_inv]
    by_cases h : i = e.toFun x
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [hc, sumFinNat_ite_eq, e.left_inv]

private theorem sumFinNat_ne_const {F : Type} [DecidableEq F] {q : Nat}
    (e : FinBij F q) (x : F) (c : Nat) :
    sumFinNat (fun i : Fin q => if e.invFun i ≠ x then c else 0) = (q - 1) * c := by
  have h1 : sumFinNat (fun i : Fin q => if e.invFun i = x then c else 0) +
      sumFinNat (fun i : Fin q => if e.invFun i ≠ x then c else 0) = q * c := by
    rw [← sumFinNat_add]
    have hc : sumFinNat (fun i : Fin q =>
        (if e.invFun i = x then c else 0) + (if e.invFun i ≠ x then c else 0)) =
        sumFinNat (fun _ : Fin q => c) := by
      apply sumFinNat_congr
      intro i
      by_cases h : e.invFun i = x
      · simp [h]
      · simp [h]
    rw [hc, sumFinNat_const]
  have h2 : sumFinNat (fun i : Fin q => if e.invFun i = x then c else 0) = c :=
    sumFinNat_eq_unique_val e x (fun _ => c)
  have hq : 1 ≤ q := by
    have := (e.toFun x).isLt
    omega
  rw [h2] at h1
  have hsub : (q - 1) * c + c = q * c := by
    calc (q - 1) * c + c = (q - 1 + 1) * c := by rw [Nat.add_mul, Nat.one_mul]
      _ = q * c := by rw [Nat.sub_add_cancel hq]
  omega

private theorem sumFinNat_split_eq {F : Type} [DecidableEq F] {q : Nat}
    (e : FinBij F q) (x : F) (f : F → Nat) :
    sumFinNat (fun i : Fin q => f (e.invFun i)) =
      f x + sumFinNat (fun i : Fin q => if e.invFun i ≠ x then f (e.invFun i) else 0) := by
  rw [← sumFinNat_eq_unique_val e x f, ← sumFinNat_add]
  apply sumFinNat_congr
  intro i
  by_cases h : e.invFun i = x
  · simp [h]
  · simp [h]

private theorem sumFinNat_mul_eq {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) {a : F} (ha : a ≠ 0) (b : F) :
    sumFinNat (fun i : Fin q => if a * e.invFun i = b then 1 else 0) = 1 := by
  have hc : sumFinNat (fun i : Fin q => if a * e.invFun i = b then 1 else 0) =
      sumFinNat (fun i : Fin q => if e.invFun i = a⁻¹ * b then 1 else 0) := by
    apply sumFinNat_congr
    intro i
    have hiff : a * e.invFun i = b ↔ e.invFun i = a⁻¹ * b := by
      constructor
      · intro h; rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    by_cases h : e.invFun i = a⁻¹ * b
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  rw [hc]
  exact sumFinNat_eq_unique_val e (a⁻¹ * b) (fun _ => 1)

private theorem sumFinNat_mul_ne {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) {a : F} (ha : a ≠ 0) (b : F) :
    sumFinNat (fun i : Fin q => if a * e.invFun i ≠ b then 1 else 0) = q - 1 := by
  have hc : sumFinNat (fun i : Fin q => if a * e.invFun i ≠ b then 1 else 0) =
      sumFinNat (fun i : Fin q => if e.invFun i ≠ a⁻¹ * b then 1 else 0) := by
    apply sumFinNat_congr
    intro i
    have hiff : a * e.invFun i = b ↔ e.invFun i = a⁻¹ * b := by
      constructor
      · intro h; rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
      · intro h; rw [h, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
    by_cases h : e.invFun i = a⁻¹ * b
    · rw [if_neg (not_not.mpr (hiff.mpr h)), if_neg (not_not.mpr h)]
    · rw [if_pos (fun h' => h (hiff.mp h')), if_pos h]
  rw [hc]
  simpa using sumFinNat_ne_const e (a⁻¹ * b) 1

private theorem card_GL2 {F : Type} [Field F] [DecidableEq F] {q : Nat} (e : FinBij F q) :
    cardPred (mat2Bij e) isGL2 = q * (q - 1) * (q - 1) * (q + 1) := by
  rw [cardPred_mat2_eq_sum4]
  rw [sumFinNat_split_eq e 0 (fun a =>
    sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
      if isGL2 ⟨a, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))))]
  have hzero : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
      if isGL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))) =
      (q - 1) * ((q - 1) * q) := by
    have hc1 : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
        if isGL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))) =
        sumFinNat (fun ib : Fin q => if e.invFun ib ≠ 0 then (q - 1) * q else 0) := by
      apply sumFinNat_congr
      intro ib
      by_cases hb : e.invFun ib = 0
      · rw [if_neg (not_not.mpr hb)]
        refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
        intro ic
        refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
        intro id_
        simp [isGL2, Mat2.det, hb]
      · rw [if_pos hb]
        have hc2 : sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
            if isGL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0)) =
            sumFinNat (fun ic : Fin q => if e.invFun ic ≠ 0 then q else 0) := by
          apply sumFinNat_congr
          intro ic
          by_cases hc : e.invFun ic = 0
          · rw [if_neg (not_not.mpr hc)]
            refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
            intro id_
            simp [isGL2, Mat2.det, hc]
          · rw [if_pos hc]
            have hbc : -(e.invFun ib * e.invFun ic) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hb hc)
            have hc3 : sumFinNat (fun id_ : Fin q =>
                if isGL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0) =
                sumFinNat (fun _ : Fin q => 1) := by
              apply sumFinNat_congr
              intro id_
              simp [isGL2, Mat2.det, hbc]
            rw [hc3, sumFinNat_const, Nat.mul_one]
        rw [hc2, sumFinNat_ne_const e 0 q]
    rw [hc1, sumFinNat_ne_const e 0 ((q - 1) * q)]
  have hnonzero : sumFinNat (fun ia : Fin q =>
      if e.invFun ia ≠ 0 then
        sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
          if isGL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0)))
      else 0) = (q - 1) * (q * (q * (q - 1))) := by
    have hc1 : sumFinNat (fun ia : Fin q =>
        if e.invFun ia ≠ 0 then
          sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
            if isGL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0)))
        else 0) =
        sumFinNat (fun ia : Fin q => if e.invFun ia ≠ 0 then q * (q * (q - 1)) else 0) := by
      apply sumFinNat_congr
      intro ia
      by_cases ha : e.invFun ia = 0
      · rw [if_neg (not_not.mpr ha), if_neg (not_not.mpr ha)]
      · rw [if_pos ha, if_pos ha]
        have hinner : ∀ ib ic : Fin q,
            sumFinNat (fun id_ : Fin q =>
              if isGL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0) = q - 1 := by
          intro ib ic
          have hc : sumFinNat (fun id_ : Fin q =>
              if isGL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0) =
              sumFinNat (fun id_ : Fin q =>
                if e.invFun ia * e.invFun id_ ≠ e.invFun ib * e.invFun ic then 1 else 0) := by
            apply sumFinNat_congr
            intro id_
            simp only [isGL2, Mat2.det, decide_eq_true_eq, sub_ne_zero]
          rw [hc]
          exact sumFinNat_mul_ne e ha (e.invFun ib * e.invFun ic)
        have hc2 : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
            if isGL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))) =
            sumFinNat (fun _ : Fin q => q * (q - 1)) := by
          apply sumFinNat_congr; intro ib
          rw [sumFinNat_congr (fun ic => hinner ib ic), sumFinNat_const]
        rw [hc2, sumFinNat_const]
    rw [hc1, sumFinNat_ne_const e 0 (q * (q * (q - 1)))]
  rw [hzero, hnonzero]
  -- Algebraic identity in Nat: (q-1)*((q-1)*q) + (q-1)*(q*(q*(q-1))) = q*(q-1)*(q-1)*(q+1)
  have h1 : (q - 1) * ((q - 1) * q) = q * (q - 1) * (q - 1) * 1 := by
    rw [Nat.mul_one, Nat.mul_comm (q - 1) q, ← Nat.mul_assoc, Nat.mul_comm (q - 1) q]
  have h2 : (q - 1) * (q * (q * (q - 1))) = q * (q - 1) * (q - 1) * q := by
    calc (q - 1) * (q * (q * (q - 1)))
        = (q - 1) * q * (q * (q - 1)) := by rw [Nat.mul_assoc]
      _ = q * (q - 1) * ((q - 1) * q) := by rw [Nat.mul_comm (q - 1) q]
      _ = q * (q - 1) * (q - 1) * q := by rw [← Nat.mul_assoc]
  rw [h1, h2, ← Nat.mul_add, Nat.add_comm 1 q]

private theorem card_SL2 {F : Type} [Field F] [DecidableEq F] {q : Nat} (e : FinBij F q) :
    cardPred (mat2Bij e) isSL2 = q * (q - 1) * (q + 1) := by
  rw [cardPred_mat2_eq_sum4]
  rw [sumFinNat_split_eq e 0 (fun a =>
    sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
      if isSL2 ⟨a, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))))]
  have hzero : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
      if isSL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))) =
      (q - 1) * q := by
    have hc1 : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
        if isSL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))) =
        sumFinNat (fun ib : Fin q => if e.invFun ib ≠ 0 then q else 0) := by
      apply sumFinNat_congr
      intro ib
      by_cases hb : e.invFun ib = 0
      · rw [if_neg (not_not.mpr hb)]
        refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
        intro ic
        refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
        intro id_
        simp [isSL2, Mat2.det, hb]
      · rw [if_pos hb]
        have hc2 : sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
            if isSL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0)) =
            sumFinNat (fun ic : Fin q => if e.invFun ib * e.invFun ic = -1 then q else 0) := by
          apply sumFinNat_congr
          intro ic
          by_cases hbc : e.invFun ib * e.invFun ic = -1
          · rw [if_pos hbc]
            have hc3 : sumFinNat (fun id_ : Fin q =>
                if isSL2 ⟨0, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0) =
                sumFinNat (fun _ : Fin q => 1) := by
              apply sumFinNat_congr
              intro id_
              simp [isSL2, Mat2.det, hbc]
            rw [hc3, sumFinNat_const, Nat.mul_one]
          · rw [if_neg hbc]
            refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
            intro id_
            have hne : -(e.invFun ib * e.invFun ic) ≠ 1 := by
              intro h; apply hbc; exact neg_eq_iff_eq_neg.mp h
            simp [isSL2, Mat2.det, hne]
        rw [hc2]
        have hmul : sumFinNat (fun ic : Fin q => if e.invFun ib * e.invFun ic = -1 then q else 0) =
            sumFinNat (fun ic : Fin q => (if e.invFun ib * e.invFun ic = -1 then 1 else 0) * q) := by
          apply sumFinNat_congr; intro ic
          by_cases h : e.invFun ib * e.invFun ic = -1 <;> simp [h]
        rw [hmul, sumFinNat_mul_right, sumFinNat_mul_eq e hb (-1), Nat.one_mul]
    rw [hc1, sumFinNat_ne_const e 0 q]
  have hnonzero : sumFinNat (fun ia : Fin q =>
      if e.invFun ia ≠ 0 then
        sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
          if isSL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0)))
      else 0) = (q - 1) * (q * q) := by
    have hc1 : sumFinNat (fun ia : Fin q =>
        if e.invFun ia ≠ 0 then
          sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
            if isSL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0)))
        else 0) =
        sumFinNat (fun ia : Fin q => if e.invFun ia ≠ 0 then q * q else 0) := by
      apply sumFinNat_congr
      intro ia
      by_cases ha : e.invFun ia = 0
      · rw [if_neg (not_not.mpr ha), if_neg (not_not.mpr ha)]
      · rw [if_pos ha, if_pos ha]
        have hinner : ∀ ib ic : Fin q,
            sumFinNat (fun id_ : Fin q =>
              if isSL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0) = 1 := by
          intro ib ic
          have hc : sumFinNat (fun id_ : Fin q =>
              if isSL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0) =
              sumFinNat (fun id_ : Fin q =>
                if e.invFun ia * e.invFun id_ = 1 + e.invFun ib * e.invFun ic then 1 else 0) := by
            apply sumFinNat_congr
            intro id_
            simp only [isSL2, Mat2.det, decide_eq_true_eq, sub_eq_iff_eq_add]
          rw [hc]
          exact sumFinNat_mul_eq e ha (1 + e.invFun ib * e.invFun ic)
        have hc2 : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
            if isSL2 ⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ then 1 else 0))) =
            sumFinNat (fun _ : Fin q => q) := by
          apply sumFinNat_congr; intro ib
          rw [sumFinNat_congr (fun ic => hinner ib ic), sumFinNat_const, Nat.mul_one]
        rw [hc2, sumFinNat_const]
    rw [hc1, sumFinNat_ne_const e 0 (q * q)]
  rw [hzero, hnonzero]
  calc (q - 1) * q + (q - 1) * (q * q)
      = q * (q - 1) * 1 + q * (q - 1) * q := by
        rw [Nat.mul_one, Nat.mul_comm (q - 1) q, ← Nat.mul_assoc, Nat.mul_comm (q - 1) q]
    _ = q * (q - 1) * (q + 1) := by rw [← Nat.mul_add, Nat.add_comm 1 q]

private theorem repeatedRoot_unique_eigenvalue {F : Type} [Field F] {M : Mat2 F} {x y : F}
    (hx : M.tr = (1 + 1) * x ∧ M.det = x * x)
    (hy : M.tr = (1 + 1) * y ∧ M.det = y * y) : x = y := by
  by_cases h2 : (1 + 1 : F) = 0
  · exact sq_eq_imp_eq_of_two_eq_zero h2 (hx.2.symm.trans hy.2)
  · exact mul_left_cancel₀ h2 (hx.1.symm.trans hy.1)

private theorem card_fixed_repeated_root {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (x : F) :
    cardPred (mat2Bij e) (fun M => decide (M.tr = (1 + 1) * x ∧ M.det = x * x)) = q * q := by
  rw [cardPred_mat2_eq_sum4]
  have hinner_d : ∀ (a b c : F),
      sumFinNat (fun id_ : Fin q =>
        if decide ((⟨a, b, c, e.invFun id_⟩ : Mat2 F).tr = (1 + 1) * x ∧
          (⟨a, b, c, e.invFun id_⟩ : Mat2 F).det = x * x) then 1 else 0) =
      if b * c = -((a - x) * (a - x)) then 1 else 0 := by
    intro a b c
    have htr_iff : ∀ d : F, a + d = (1 + 1) * x ↔ d = (1 + 1) * x - a := by
      intro d; constructor
      · intro h; exact eq_sub_of_add_eq' h
      · intro h; rw [h, add_sub_cancel]
    have hdet_eq : a * ((1 + 1) * x - a) - b * c = x * x ↔ b * c = -((a - x) * (a - x)) := by
      have hid : a * ((1 + 1) * x - a) - x * x = -((a - x) * (a - x)) := by
        apply eq_neg_of_add_eq_zero_left
        have hL : a * ((1 + 1) * x - a) = a * x + a * x - a * a := by
          rw [mul_sub, ← mul_assoc, mul_comm a (1 + 1), add_mul, one_mul, add_mul]
        have hR : (a - x) * (a - x) = a * a - a * x - a * x + x * x := by
          rw [sub_mul, mul_sub, mul_sub, mul_comm x a, sub_sub_eq_add_sub, add_sub_right_comm]
        rw [hL, hR, sub_add_eq_add_sub, ← add_assoc, add_sub_cancel_right]
        rw [← add_sub_assoc, ← add_sub_assoc, sub_add_cancel, add_sub_cancel_right, sub_self]
      constructor
      · intro h
        have h1 : b * c = a * ((1 + 1) * x - a) - x * x := by
          rw [sub_eq_iff_eq_add] at h
          rw [h, add_sub_cancel_left]
        rw [h1, hid]
      · intro h
        rw [h, ← hid, sub_sub_cancel]
    by_cases hbc : b * c = -((a - x) * (a - x))
    · rw [if_pos hbc]
      have hc : sumFinNat (fun id_ : Fin q =>
          if decide ((⟨a, b, c, e.invFun id_⟩ : Mat2 F).tr = (1 + 1) * x ∧
            (⟨a, b, c, e.invFun id_⟩ : Mat2 F).det = x * x) then 1 else 0) =
          sumFinNat (fun id_ : Fin q => if e.invFun id_ = (1 + 1) * x - a then 1 else 0) := by
        apply sumFinNat_congr
        intro id_
        by_cases hd : e.invFun id_ = (1 + 1) * x - a
        · have hcond : (⟨a, b, c, e.invFun id_⟩ : Mat2 F).tr = (1 + 1) * x ∧
              (⟨a, b, c, e.invFun id_⟩ : Mat2 F).det = x * x :=
            ⟨(htr_iff _).mpr hd, by dsimp [Mat2.det]; rw [hd]; exact hdet_eq.mpr hbc⟩
          rw [if_pos (decide_eq_true hcond), if_pos hd]
        · have hcond : ¬((⟨a, b, c, e.invFun id_⟩ : Mat2 F).tr = (1 + 1) * x ∧
              (⟨a, b, c, e.invFun id_⟩ : Mat2 F).det = x * x) :=
            fun h => hd ((htr_iff _).mp h.1)
          rw [if_neg (by rw [decide_eq_true_iff]; exact hcond), if_neg hd]
      rw [hc]
      exact sumFinNat_eq_unique_val e ((1 + 1) * x - a) (fun _ => 1)
    · rw [if_neg hbc]
      refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
      intro id_
      have hcond : ¬((⟨a, b, c, e.invFun id_⟩ : Mat2 F).tr = (1 + 1) * x ∧
          (⟨a, b, c, e.invFun id_⟩ : Mat2 F).det = x * x) := by
        rintro ⟨h1, h2⟩
        dsimp [Mat2.tr] at h1
        have hd := (htr_iff _).mp h1
        dsimp [Mat2.det] at h2
        rw [hd] at h2
        exact hbc (hdet_eq.mp h2)
      rw [if_neg (by rw [decide_eq_true_iff]; exact hcond)]
  have hstep1 : sumFinNat (fun ia : Fin q => sumFinNat (fun ib : Fin q =>
      sumFinNat (fun ic : Fin q => sumFinNat (fun id_ : Fin q =>
        if decide ((⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ : Mat2 F).tr = (1 + 1) * x ∧
          (⟨e.invFun ia, e.invFun ib, e.invFun ic, e.invFun id_⟩ : Mat2 F).det = x * x) then 1 else 0)))) =
      sumFinNat (fun ia : Fin q => sumFinNat (fun ib : Fin q =>
        sumFinNat (fun ic : Fin q =>
          if e.invFun ib * e.invFun ic = -((e.invFun ia - x) * (e.invFun ia - x)) then 1 else 0))) := by
    apply sumFinNat_congr; intro ia
    apply sumFinNat_congr; intro ib
    apply sumFinNat_congr; intro ic
    exact hinner_d (e.invFun ia) (e.invFun ib) (e.invFun ic)
  rw [hstep1]
  rw [sumFinNat_split_eq e x (fun a =>
    sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q =>
      if e.invFun ib * e.invFun ic = -((a - x) * (a - x)) then 1 else 0)))]
  have ha_eq : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q =>
      if e.invFun ib * e.invFun ic = -((x - x) * (x - x)) then 1 else 0)) =
      q + (q - 1) := by
    rw [sub_self, mul_zero, neg_zero]
    rw [sumFinNat_split_eq e 0 (fun b =>
      sumFinNat (fun ic : Fin q => if b * e.invFun ic = 0 then 1 else 0))]
    have hb0 : sumFinNat (fun ic : Fin q => if (0 : F) * e.invFun ic = 0 then 1 else 0) = q := by
      have hc : sumFinNat (fun ic : Fin q => if (0 : F) * e.invFun ic = 0 then 1 else 0) =
          sumFinNat (fun _ : Fin q => 1) := by
        apply sumFinNat_congr; intro ic; simp
      rw [hc, sumFinNat_const, Nat.mul_one]
    have hbne : sumFinNat (fun ib : Fin q =>
        if e.invFun ib ≠ 0 then
          sumFinNat (fun ic : Fin q => if e.invFun ib * e.invFun ic = 0 then 1 else 0)
        else 0) = q - 1 := by
      have hc : sumFinNat (fun ib : Fin q =>
          if e.invFun ib ≠ 0 then
            sumFinNat (fun ic : Fin q => if e.invFun ib * e.invFun ic = 0 then 1 else 0)
          else 0) =
          sumFinNat (fun ib : Fin q => if e.invFun ib ≠ 0 then 1 else 0) := by
        apply sumFinNat_congr; intro ib
        by_cases hb : e.invFun ib = 0
        · rw [if_neg (not_not.mpr hb), if_neg (not_not.mpr hb)]
        · rw [if_pos hb, if_pos hb]
          exact sumFinNat_mul_eq e hb 0
      rw [hc]
      simpa using sumFinNat_ne_const e 0 1
    rw [hb0, hbne]
  have ha_ne : sumFinNat (fun ia : Fin q =>
      if e.invFun ia ≠ x then
        sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q =>
          if e.invFun ib * e.invFun ic = -((e.invFun ia - x) * (e.invFun ia - x)) then 1 else 0))
      else 0) = (q - 1) * (q - 1) := by
    have hc : sumFinNat (fun ia : Fin q =>
        if e.invFun ia ≠ x then
          sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q =>
            if e.invFun ib * e.invFun ic = -((e.invFun ia - x) * (e.invFun ia - x)) then 1 else 0))
        else 0) =
        sumFinNat (fun ia : Fin q => if e.invFun ia ≠ x then q - 1 else 0) := by
      apply sumFinNat_congr; intro ia
      by_cases ha : e.invFun ia = x
      · rw [if_neg (not_not.mpr ha), if_neg (not_not.mpr ha)]
      · rw [if_pos ha, if_pos ha]
        have hnz : -((e.invFun ia - x) * (e.invFun ia - x)) ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr ha))
        have hbc : sumFinNat (fun ib : Fin q => sumFinNat (fun ic : Fin q =>
            if e.invFun ib * e.invFun ic = -((e.invFun ia - x) * (e.invFun ia - x)) then 1 else 0)) =
            sumFinNat (fun ib : Fin q => if e.invFun ib ≠ 0 then 1 else 0) := by
          apply sumFinNat_congr; intro ib
          by_cases hb : e.invFun ib = 0
          · rw [if_neg (not_not.mpr hb)]
            refine (sumFinNat_congr (g := fun _ => 0) ?_).trans sumFinNat_zero
            intro ic
            simp [hb, hnz.symm]
          · rw [if_pos hb]
            exact sumFinNat_mul_eq e hb (-((e.invFun ia - x) * (e.invFun ia - x)))
        rw [hbc]
        simpa using sumFinNat_ne_const e 0 1
    rw [hc, sumFinNat_ne_const e x (q - 1)]
  rw [ha_eq, ha_ne]
  have hq : 2 ≤ q := field_card_ge_two e
  have hmul : (q - 1) * (q - 1) + (q - 1) = (q - 1) * q := by
    calc (q - 1) * (q - 1) + (q - 1) = (q - 1) * (q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = (q - 1) * q := by rw [Nat.sub_add_cancel (by omega)]
  have hmul2 : (q - 1) * q + q = q * q := by
    calc (q - 1) * q + q = (q - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
      _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
  omega

private theorem card_repeated_subset {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (S : F → Bool) :
    cardPred (mat2Bij e)
      (fun M => decide (0 < countFin (fun i : Fin q =>
        S (e.invFun i) && decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i)))) =
      cardPred e S * (q * q) := by
  let P : Mat2 F → Bool := fun M => decide (0 < countFin (fun i : Fin q =>
    S (e.invFun i) && decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i)))
  have hsum : cardPred (mat2Bij e) P =
      sumFinNat (fun i : Fin q =>
        if S (e.invFun i) then
          cardPred (mat2Bij e) (fun M => decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i))
        else 0) := by
    have hrhs : sumFinNat (fun i : Fin q =>
        if S (e.invFun i) then
          cardPred (mat2Bij e) (fun M => decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i))
        else 0) =
        sumFinNat (fun j : Fin (q * q * q * q) =>
          countFin (fun i : Fin q =>
            S (e.invFun i) &&
              decide (((mat2Bij e).invFun j).tr = (1 + 1) * e.invFun i ∧
                ((mat2Bij e).invFun j).det = e.invFun i * e.invFun i))) := by
      have h1 : sumFinNat (fun i : Fin q =>
          if S (e.invFun i) then
            cardPred (mat2Bij e) (fun M => decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i))
          else 0) =
          sumFinNat (fun i : Fin q => sumFinNat (fun j : Fin (q * q * q * q) =>
            if S (e.invFun i) &&
              decide (((mat2Bij e).invFun j).tr = (1 + 1) * e.invFun i ∧
                ((mat2Bij e).invFun j).det = e.invFun i * e.invFun i) then 1 else 0)) := by
        apply sumFinNat_congr; intro i
        cases hS : S (e.invFun i)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and]
          exact sumFinNat_zero.symm
        · simp only [↓reduceIte, Bool.true_and]
          exact countFin_eq_sumFinNat _
      rw [h1, sumFinNat_swap]
      apply sumFinNat_congr; intro j
      exact (countFin_eq_sumFinNat _).symm
    rw [hrhs, cardPred, countFin_eq_sumFinNat]
    apply sumFinNat_congr; intro j
    let f : Fin q → Bool := fun i =>
      S (e.invFun i) &&
        decide (((mat2Bij e).invFun j).tr = (1 + 1) * e.invFun i ∧
          ((mat2Bij e).invFun j).det = e.invFun i * e.invFun i)
    have huniq : ∀ i₁ i₂, f i₁ = true → f i₂ = true → i₁ = i₂ := by
      intro i₁ i₂ h1 h2
      have h1' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h1).2
      have h2' := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp h2).2
      have heq := repeatedRoot_unique_eigenvalue h1' h2'
      have := congrArg e.toFun heq
      rw [e.right_inv, e.right_inv] at this
      exact this
    have hle := countFin_le_one_of_uniq f huniq
    change (if decide (0 < countFin f) = true then 1 else 0) = countFin f
    cases hc : countFin f with
    | zero => rfl
    | succ k =>
      have hk : k = 0 := by omega
      subst hk
      rfl
  rw [hsum]
  have hc : sumFinNat (fun i : Fin q =>
      if S (e.invFun i) then
        cardPred (mat2Bij e) (fun M => decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i))
      else 0) =
      sumFinNat (fun i : Fin q => (if S (e.invFun i) then 1 else 0) * (q * q)) := by
    apply sumFinNat_congr; intro i
    rw [card_fixed_repeated_root e (e.invFun i)]
    cases S (e.invFun i) <;> simp
  rw [hc, sumFinNat_mul_right, ← countFin_eq_sumFinNat]
  rfl

private theorem card_RSS_GL2 {F : Type} [Field F] [DecidableEq F] {q : Nat} (e : FinBij F q) :
    cardPred (mat2Bij e) (isRSS_GL2 e) = q * (q - 1) * (q * q - q - 1) := by
  have hpart : cardPred (mat2Bij e) (fun M => isGL2 M && hasRepeatedRoot2 e M) +
      cardPred (mat2Bij e) (isRSS_GL2 e) = cardPred (mat2Bij e) isGL2 :=
    countFin_and_not _ _
  have hrep_eq : cardPred (mat2Bij e) (fun M => isGL2 M && hasRepeatedRoot2 e M) =
      cardPred (mat2Bij e) (fun M => decide (0 < countFin (fun i : Fin q =>
        decide (e.invFun i ≠ 0) && decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i)))) := by
    apply cardPred_congr
    intro M
    apply Bool.eq_iff_iff.mpr
    unfold isGL2; rw [Bool.and_eq_true, decide_eq_true_iff, hasRepeatedRoot2_iff, decide_eq_true_iff, countFin_pos_iff]
    constructor
    · rintro ⟨hdet, x, htr, hdx⟩
      have hx0 : x ≠ 0 := by
        intro hx; rw [hx, mul_zero] at hdx; exact hdet hdx
      refine ⟨e.toFun x, ?_⟩
      rw [e.left_inv, Bool.and_eq_true]
      exact ⟨decide_eq_true hx0, decide_eq_true ⟨htr, hdx⟩⟩
    · rintro ⟨i, hi⟩
      rw [Bool.and_eq_true] at hi
      have hne := of_decide_eq_true hi.1
      have hpair := of_decide_eq_true hi.2
      exact ⟨by rw [hpair.2]; exact mul_ne_zero hne hne, e.invFun i, hpair.1, hpair.2⟩
  rw [hrep_eq, card_repeated_subset e (fun x => decide (x ≠ 0))] at hpart
  have hcardS : cardPred e (fun x => decide (x ≠ 0)) = q - 1 := by
    rw [cardPred, countFin_eq_sumFinNat]
    have hc : sumFinNat (fun i : Fin q => if decide (e.invFun i ≠ 0) then 1 else 0) =
        sumFinNat (fun i : Fin q => if e.invFun i ≠ 0 then 1 else 0) := by
      apply sumFinNat_congr; intro i
      by_cases h : e.invFun i = 0 <;> simp [h]
    rw [hc]
    simpa using sumFinNat_ne_const e 0 1
  rw [hcardS, card_GL2 e] at hpart
  have hq : 2 ≤ q := field_card_ge_two e
  have hident : (q - 1) * (q * q) + q * (q - 1) * (q * q - q - 1) =
      q * (q - 1) * (q - 1) * (q + 1) := by
    have hq2 : q + 1 ≤ q * q := by
      have : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
      omega
    have hsub : q + (q * q - q - 1) = q * q - 1 := by omega
    have hdiff : (q - 1) * (q + 1) = q * q - 1 := by
      have h1 : (q - 1) * (q + 1) + 1 = q * q := by
        have h2 : (q - 1) * (q + 1) = (q - 1) * q + (q - 1) := by rw [Nat.mul_add, Nat.mul_one]
        have h3 : (q - 1) * q + q = q * q := by
          calc (q - 1) * q + q = (q - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
            _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
        omega
      omega
    calc (q - 1) * (q * q) + q * (q - 1) * (q * q - q - 1)
        = q * (q - 1) * q + q * (q - 1) * (q * q - q - 1) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (q - 1) q]
      _ = q * (q - 1) * (q + (q * q - q - 1)) := by rw [← Nat.mul_add]
      _ = q * (q - 1) * ((q - 1) * (q + 1)) := by rw [hsub, hdiff]
      _ = q * (q - 1) * (q - 1) * (q + 1) := by rw [← Nat.mul_assoc]
  omega

private theorem card_RSS_SL2 {F : Type} [Field F] [DecidableEq F] {q : Nat} (e : FinBij F q) :
    (((1 + 1 : F) ≠ 0 →
      cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - 2 * q - 1) ∧
      (q * q - 1) * cardPred (mat2Bij e) (isRSS_SL2 e) =
        (q * q - 2 * q - 1) * cardPred (mat2Bij e) isSL2) ∧
     ((1 + 1 : F) = 0 →
      cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - q - 1) ∧
      (q * q - 1) * cardPred (mat2Bij e) (isRSS_SL2 e) =
        (q * q - q - 1) * cardPred (mat2Bij e) isSL2)) := by
  have hpart : cardPred (mat2Bij e) (fun M => isSL2 M && hasRepeatedRoot2 e M) +
      cardPred (mat2Bij e) (isRSS_SL2 e) = cardPred (mat2Bij e) isSL2 :=
    countFin_and_not _ _
  have hrep_eq : cardPred (mat2Bij e) (fun M => isSL2 M && hasRepeatedRoot2 e M) =
      cardPred (mat2Bij e) (fun M => decide (0 < countFin (fun i : Fin q =>
        decide (e.invFun i * e.invFun i = 1) &&
          decide (M.tr = (1 + 1) * e.invFun i ∧ M.det = e.invFun i * e.invFun i)))) := by
    apply cardPred_congr
    intro M
    apply Bool.eq_iff_iff.mpr
    unfold isSL2; rw [Bool.and_eq_true, decide_eq_true_iff, hasRepeatedRoot2_iff, decide_eq_true_iff, countFin_pos_iff]
    constructor
    · rintro ⟨hdet, x, htr, hdx⟩
      have hx1 : x * x = 1 := hdx.symm.trans hdet
      refine ⟨e.toFun x, ?_⟩
      rw [e.left_inv, Bool.and_eq_true]
      exact ⟨decide_eq_true hx1, decide_eq_true ⟨htr, hdx⟩⟩
    · rintro ⟨i, hi⟩
      rw [Bool.and_eq_true] at hi
      have hx1 := of_decide_eq_true hi.1
      have hpair := of_decide_eq_true hi.2
      exact ⟨hpair.2.trans hx1, e.invFun i, hpair.1, hpair.2⟩
  rw [hrep_eq, card_repeated_subset e (fun x => decide (x * x = 1)), card_SL2 e] at hpart
  have hq : 2 ≤ q := field_card_ge_two e
  have hdiff : (q - 1) * (q + 1) = q * q - 1 := by
    have h1 : (q - 1) * (q + 1) + 1 = q * q := by
      have h2 : (q - 1) * (q + 1) = (q - 1) * q + (q - 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h3 : (q - 1) * q + q = q * q := by
        calc (q - 1) * q + q = (q - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hSL_eq : q * (q - 1) * (q + 1) = q * (q * q - 1) := by
    rw [Nat.mul_assoc, hdiff]
  constructor
  · intro h2ne
    have h1ne : (1 : F) ≠ -1 := by
      intro h
      apply h2ne
      calc (1 + 1 : F) = 1 + -1 := by conv_rhs => rw [← h]
        _ = 0 := add_neg_cancel 1
    have hq3 : 3 ≤ q := by
      have h0ne1 : (0 : F) ≠ 1 := zero_ne_one
      have h0nem1 : (0 : F) ≠ -1 := by
        intro h; exact h0ne1 (by simpa using congrArg Neg.neg h)
      have hi0 : (e.toFun 0).val ≠ (e.toFun 1).val := fun hv => h0ne1 (by
        have := congrArg e.invFun (Fin.ext hv); rw [e.left_inv, e.left_inv] at this; exact this)
      have hi1 : (e.toFun 0).val ≠ (e.toFun (-1)).val := fun hv => h0nem1 (by
        have := congrArg e.invFun (Fin.ext hv); rw [e.left_inv, e.left_inv] at this; exact this)
      have hi2 : (e.toFun 1).val ≠ (e.toFun (-1)).val := fun hv => h1ne (by
        have := congrArg e.invFun (Fin.ext hv); rw [e.left_inv, e.left_inv] at this; exact this)
      have b0 := (e.toFun 0).isLt
      have b1 := (e.toFun 1).isLt
      have b2 := (e.toFun (-1)).isLt
      omega
    have hcardS : cardPred e (fun x => decide (x * x = 1)) = 2 := by
      rw [cardPred, countFin_eq_sumFinNat]
      have hc : sumFinNat (fun i : Fin q => if decide (e.invFun i * e.invFun i = 1) then 1 else 0) =
          sumFinNat (fun i : Fin q =>
            (if e.invFun i = 1 then 1 else 0) + (if e.invFun i = -1 then 1 else 0)) := by
        apply sumFinNat_congr; intro i
        have hiff : e.invFun i * e.invFun i = 1 ↔ e.invFun i = 1 ∨ e.invFun i = -1 := by
          constructor
          · intro h
            have h0 : (e.invFun i - 1) * (e.invFun i + 1) = 0 := by
              rw [sub_mul, mul_add, mul_one, one_mul, sub_add_eq_sub_sub,
                add_sub_cancel_right, h, sub_self]
            rcases mul_eq_zero.mp h0 with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
          · rintro (h | h) <;> simp [h]
        by_cases h1 : e.invFun i = 1
        · simp [h1, h1ne]
        · by_cases h2 : e.invFun i = -1
          · simp [h2, h1ne.symm]
          · simp [hiff, h1, h2]
      rw [hc, sumFinNat_add, sumFinNat_eq_unique_val e 1 (fun _ => 1),
        sumFinNat_eq_unique_val e (-1) (fun _ => 1)]
    rw [hcardS, hSL_eq] at hpart
    have hq2 : 2 * q + 1 ≤ q * q := by
      have : 3 * q ≤ q * q := Nat.mul_le_mul_right q hq3
      omega
    have hrss : cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - 2 * q - 1) := by
      have h1 : 2 * (q * q) + q * (q * q - 2 * q - 1) = q * (q * q - 1) := by
        calc 2 * (q * q) + q * (q * q - 2 * q - 1)
            = q * (2 * q) + q * (q * q - 2 * q - 1) := by
              congr 1; rw [← Nat.mul_assoc, Nat.mul_comm 2 q, Nat.mul_assoc, Nat.mul_comm q 2]
          _ = q * (2 * q + (q * q - 2 * q - 1)) := by rw [← Nat.mul_add]
          _ = q * (q * q - 1) := by congr 1; omega
      omega
    refine ⟨hrss, ?_⟩
    rw [hrss, card_SL2 e, hSL_eq]
    rw [← Nat.mul_assoc, Nat.mul_comm (q * q - 1) q, Nat.mul_assoc,
      Nat.mul_comm (q * q - 1) (q * q - 2 * q - 1), ← Nat.mul_assoc,
      Nat.mul_comm q (q * q - 2 * q - 1), Nat.mul_assoc]
  · intro h2eq
    have hcardS : cardPred e (fun x => decide (x * x = 1)) = 1 := by
      rw [cardPred, countFin_eq_sumFinNat]
      have hc : sumFinNat (fun i : Fin q => if decide (e.invFun i * e.invFun i = 1) then 1 else 0) =
          sumFinNat (fun i : Fin q => if e.invFun i = 1 then 1 else 0) := by
        apply sumFinNat_congr; intro i
        have hiff : e.invFun i * e.invFun i = 1 ↔ e.invFun i = 1 := by
          constructor
          · intro h
            exact sq_eq_imp_eq_of_two_eq_zero h2eq (by rw [h, one_mul])
          · intro h; rw [h, one_mul]
        by_cases h1 : e.invFun i = 1 <;> simp [hiff, h1]
      rw [hc]
      exact sumFinNat_eq_unique_val e 1 (fun _ => 1)
    rw [hcardS, Nat.one_mul, hSL_eq] at hpart
    have hq2 : q + 1 ≤ q * q := by
      have : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
      omega
    have hrss : cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - q - 1) := by
      have h1 : q * q + q * (q * q - q - 1) = q * (q * q - 1) := by
        calc q * q + q * (q * q - q - 1)
            = q * (q + (q * q - q - 1)) := by rw [← Nat.mul_add]
          _ = q * (q * q - 1) := by congr 1; omega
      omega
    refine ⟨hrss, ?_⟩
    rw [hrss, card_SL2 e, hSL_eq]
    rw [← Nat.mul_assoc, Nat.mul_comm (q * q - 1) q, Nat.mul_assoc,
      Nat.mul_comm (q * q - 1) (q * q - q - 1), ← Nat.mul_assoc,
      Nat.mul_comm q (q * q - q - 1), Nat.mul_assoc]

private theorem part3_gl2_sl2 (F : Type) [Field F] [DecidableEq F] (q : Nat) (e : FinBij F q) :
    (∀ M : Mat2 F, isRSS_GL2 e M = true ↔
      M.det ≠ 0 ∧ ∀ (E : Type) [Field E] (ι : FieldHom F E) (μ : E),
        ¬(μ * μ - ι.toFun M.tr * μ + ι.toFun M.det = 0 ∧ (1 + 1) * μ = ι.toFun M.tr)) ∧
    cardPred (mat2Bij e) isGL2 = q * (q - 1) * (q - 1) * (q + 1) ∧
    cardPred (mat2Bij e) (isRSS_GL2 e) = q * (q - 1) * (q * q - q - 1) ∧
    (q * q - 1) * cardPred (mat2Bij e) (isRSS_GL2 e) =
      (q * q - q - 1) * cardPred (mat2Bij e) isGL2 ∧
    cardPred (mat2Bij e) isSL2 = q * (q - 1) * (q + 1) ∧
    (((1 + 1 : F) ≠ 0 →
      cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - 2 * q - 1) ∧
      (q * q - 1) * cardPred (mat2Bij e) (isRSS_SL2 e) =
        (q * q - 2 * q - 1) * cardPred (mat2Bij e) isSL2) ∧
     ((1 + 1 : F) = 0 →
      cardPred (mat2Bij e) (isRSS_SL2 e) = q * (q * q - q - 1) ∧
      (q * q - 1) * cardPred (mat2Bij e) (isRSS_SL2 e) =
        (q * q - q - 1) * cardPred (mat2Bij e) isSL2)) := by
  have hGL := card_GL2 e
  have hRSS_GL := card_RSS_GL2 e
  have hq := field_card_ge_two e
  have hdiff : (q - 1) * (q + 1) = q * q - 1 := by
    have h1 : (q - 1) * (q + 1) + 1 = q * q := by
      have h2 : (q - 1) * (q + 1) = (q - 1) * q + (q - 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h3 : (q - 1) * q + q = q * q := by
        calc (q - 1) * q + q = (q - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hratio_GL : (q * q - 1) * cardPred (mat2Bij e) (isRSS_GL2 e) =
      (q * q - q - 1) * cardPred (mat2Bij e) isGL2 := by
    rw [hRSS_GL, hGL]
    have hGL' : q * (q - 1) * (q - 1) * (q + 1) = q * (q - 1) * (q * q - 1) := by
      rw [Nat.mul_assoc (q * (q - 1)) (q - 1) (q + 1), hdiff]
    rw [hGL']
    rw [← Nat.mul_assoc, Nat.mul_comm (q * q - 1) (q * (q - 1)), Nat.mul_assoc,
      Nat.mul_comm (q * q - 1) (q * q - q - 1), ← Nat.mul_assoc,
      Nat.mul_comm (q * (q - 1)) (q * q - q - 1), Nat.mul_assoc]
  exact ⟨part3A_sep e, hGL, hRSS_GL, hratio_GL, card_SL2 e, card_RSS_SL2 e⟩

private theorem part3D_asymptotic (ε_den : Nat) (_hε : 0 < ε_den) :
    ∃ Q₀ : Nat, ∀ (F : Type) [Field F] [DecidableEq F] (q : Nat) (e : FinBij F q),
      Q₀ ≤ q →
      ε_den * (cardPred (mat2Bij e) isGL2 - cardPred (mat2Bij e) (isRSS_GL2 e)) <
        cardPred (mat2Bij e) isGL2 ∧
      ε_den * (cardPred (mat2Bij e) isSL2 - cardPred (mat2Bij e) (isRSS_SL2 e)) <
        cardPred (mat2Bij e) isSL2 := by
  refine ⟨2 * ε_den + 3, ?_⟩
  intro F _ _ q e hq
  have hGL := card_GL2 e
  have hRSS_GL := card_RSS_GL2 e
  have hSL := card_SL2 e
  have hRSS_SL := card_RSS_SL2 e
  have hdiff : (q - 1) * (q + 1) = q * q - 1 := by
    have h1 : (q - 1) * (q + 1) + 1 = q * q := by
      have h2 : (q - 1) * (q + 1) = (q - 1) * q + (q - 1) := by rw [Nat.mul_add, Nat.mul_one]
      have h3 : (q - 1) * q + q = q * q := by
        calc (q - 1) * q + q = (q - 1 + 1) * q := by rw [Nat.add_mul, Nat.one_mul]
          _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
      omega
    omega
  have hGL' : cardPred (mat2Bij e) isGL2 = q * (q - 1) * (q * q - 1) := by
    rw [hGL, Nat.mul_assoc (q * (q - 1)) (q - 1) (q + 1), hdiff]
  have hSL' : cardPred (mat2Bij e) isSL2 = q * (q * q - 1) := by
    rw [hSL, Nat.mul_assoc, hdiff]
  have h2εq : 2 * ε_den * q < q * q - 1 := by
    have h1 : (2 * ε_den + 2) * q < q * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have h2 : (2 * ε_den + 2) * q = 2 * ε_den * q + 2 * q := by rw [Nat.add_mul]
    omega
  have hGL_sub : cardPred (mat2Bij e) isGL2 - cardPred (mat2Bij e) (isRSS_GL2 e) =
      q * (q - 1) * q := by
    rw [hGL', hRSS_GL, ← Nat.mul_sub_left_distrib]
    congr 1
    have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
    omega
  have hGL_lt : ε_den * (cardPred (mat2Bij e) isGL2 - cardPred (mat2Bij e) (isRSS_GL2 e)) <
      cardPred (mat2Bij e) isGL2 := by
    rw [hGL_sub, hGL']
    have hpos : 0 < q * (q - 1) := Nat.mul_pos (by omega) (by omega)
    have hεq : ε_den * q < q * q - 1 := by
      have : ε_den * q ≤ 2 * ε_den * q := Nat.mul_le_mul_right q (by omega)
      omega
    calc ε_den * (q * (q - 1) * q) = q * (q - 1) * (ε_den * q) := by
          rw [← Nat.mul_assoc, Nat.mul_comm ε_den (q * (q - 1)), Nat.mul_assoc]
      _ < q * (q - 1) * (q * q - 1) := Nat.mul_lt_mul_of_pos_left hεq hpos
  have hSL_sub : cardPred (mat2Bij e) isSL2 - cardPred (mat2Bij e) (isRSS_SL2 e) ≤ 2 * q * q := by
    by_cases h2 : (1 + 1 : F) = 0
    · rw [hSL', (hRSS_SL.2 h2).1, ← Nat.mul_sub_left_distrib]
      have h1 : q * q - 1 - (q * q - q - 1) = q := by
        have : 2 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
        omega
      rw [h1]
      calc q * q = 1 * q * q := by rw [Nat.one_mul]
        _ ≤ 2 * q * q := Nat.mul_le_mul_right q (Nat.mul_le_mul_right q (by omega))
    · rw [hSL', (hRSS_SL.1 h2).1, ← Nat.mul_sub_left_distrib]
      have h1 : q * q - 1 - (q * q - 2 * q - 1) = 2 * q := by
        have : 3 * q ≤ q * q := Nat.mul_le_mul_right q (by omega)
        omega
      rw [h1, ← Nat.mul_assoc, Nat.mul_comm q 2]
  have hSL_lt : ε_den * (cardPred (mat2Bij e) isSL2 - cardPred (mat2Bij e) (isRSS_SL2 e)) <
      cardPred (mat2Bij e) isSL2 := by
    calc ε_den * (cardPred (mat2Bij e) isSL2 - cardPred (mat2Bij e) (isRSS_SL2 e))
        ≤ ε_den * (2 * q * q) := Nat.mul_le_mul_left ε_den hSL_sub
      _ = q * (2 * ε_den * q) := by
          calc ε_den * (2 * q * q) = (2 * ε_den) * q * q := by
                rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm ε_den 2]
            _ = q * (2 * ε_den * q) := by rw [Nat.mul_comm]
      _ < q * (q * q - 1) := Nat.mul_lt_mul_of_pos_left h2εq (by omega)
      _ = cardPred (mat2Bij e) isSL2 := hSL'.symm
  exact ⟨hGL_lt, hSL_lt⟩

/-! ## Section 5A: Constructive Polynomial Ring & Degree Theory over `F` -/

private def sumFinF {F : Type} [Field F] : ∀ {n : Nat}, (Fin n → F) → F
  | 0, _ => 0
  | n + 1, f =>
      f ⟨0, Nat.zero_lt_succ n⟩ +
      sumFinF (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem sumFinF_congr {F : Type} [Field F] {n : Nat} {f g : Fin n → F}
    (h : ∀ i, f i = g i) : sumFinF f = sumFinF g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinF]
    rw [h ⟨0, Nat.zero_lt_succ n⟩]
    congr 1
    exact ih (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem sumFinF_zero {F : Type} [Field F] {n : Nat} :
    sumFinF (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFinF, zero_add]; exact ih

private theorem sumFinF_add {F : Type} [Field F] {n : Nat} (f g : Fin n → F) :
    sumFinF (fun i => f i + g i) = sumFinF f + sumFinF g := by
  induction n with
  | zero => simp [sumFinF]
  | succ n ih =>
    simp only [sumFinF]
    rw [ih]
    rw [add_assoc, ← add_assoc (g _), add_comm (g _), add_assoc (sumFinF _), ← add_assoc]

private theorem sumFinF_mul_left {F : Type} [Field F] {n : Nat} (c : F) (f : Fin n → F) :
    sumFinF (fun i => c * f i) = c * sumFinF f := by
  induction n with
  | zero => simp [sumFinF]
  | succ n ih => simp only [sumFinF, ih, mul_add]

private theorem sumFinF_succ {F : Type} [Field F] {n : Nat} (f : Fin (n + 1) → F) :
    sumFinF f = f ⟨0, Nat.zero_lt_succ n⟩ +
      sumFinF (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) := rfl

private theorem sumFinF_last {F : Type} [Field F] {n : Nat} (f : Fin (n + 1) → F) :
    sumFinF f =
      sumFinF (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) +
      f ⟨n, Nat.lt_succ_self n⟩ := by
  induction n with
  | zero => simp [sumFinF]
  | succ n ih =>
    rw [sumFinF_succ f, ih (fun i : Fin (n + 1) => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩),
      ← add_assoc]
    rfl

private theorem sumFinF_rev {F : Type} [Field F] {n : Nat} (f : Fin n → F) :
    sumFinF (fun i : Fin n => f ⟨n - 1 - i.val, by omega⟩) = sumFinF f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumFinF_last (fun i : Fin (n + 1) => f ⟨n + 1 - 1 - i.val, by omega⟩)]
    rw [sumFinF_succ f, add_comm]
    have h0 : (⟨n + 1 - 1 - n, by omega⟩ : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [h0]
    congr 1
    have hc : sumFinF (fun i : Fin n => f ⟨n + 1 - 1 - i.val, by omega⟩) =
        sumFinF (fun i : Fin n => f ⟨(n - 1 - i.val) + 1, by omega⟩) := by
      apply sumFinF_congr; intro i; congr 1; apply Fin.ext; dsimp only; omega
    rw [hc]
    exact ih (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem sumFinF_unique {F : Type} [Field F] {n : Nat} (f : Fin n → F)
    (i₀ : Fin n) (hz : ∀ i, i ≠ i₀ → f i = 0) : sumFinF f = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [sumFinF]
    match i₀ with
    | ⟨0, _⟩ =>
      have hrest : sumFinF (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = 0 := by
        refine (sumFinF_congr (g := fun _ => 0) ?_).trans sumFinF_zero
        intro i
        apply hz
        intro h
        have hval : i.val + 1 = 0 := congrArg Fin.val h
        omega
      rw [hrest, add_zero]
    | ⟨k + 1, hk⟩ =>
      have h0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
        apply hz
        intro h
        have hval : (0 : Nat) = k + 1 := congrArg Fin.val h
        omega
      rw [h0, zero_add]
      exact ih (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
        ⟨k, Nat.lt_of_succ_lt_succ hk⟩ (fun i hi => by
          apply hz
          intro h
          apply hi
          apply Fin.ext
          have hval : i.val + 1 = k + 1 := congrArg Fin.val h
          change i.val = k
          omega)

private def polyCoeff {F : Type} [Field F] : Poly F → Nat → F
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: t, k + 1 => polyCoeff t k

private def polyAdd {F : Type} [Field F] [DecidableEq F] (p q : Poly F) : Poly F :=
  polyTrim (polyAddRaw p q)

private def polyScale {F : Type} [Field F] [DecidableEq F] (c : F) (p : Poly F) : Poly F :=
  polyTrim (p.map (c * ·))

private def polyNeg {F : Type} [Field F] [DecidableEq F] (p : Poly F) : Poly F :=
  polyTrim (p.map (- ·))

private def polySub {F : Type} [Field F] [DecidableEq F] (p q : Poly F) : Poly F :=
  polyAdd p (polyNeg q)

private def polyShift {F : Type} [Field F] [DecidableEq F] : Nat → Poly F → Poly F
  | 0, p => polyTrim p
  | k + 1, p => polyTrim (0 :: polyShift k p)

private def polyLead {F : Type} [Field F] [DecidableEq F] (p : Poly F) : F :=
  polyCoeff (polyTrim p) (polyLen p - 1)

private def PolyIsMonic {F : Type} [Field F] [DecidableEq F] (p : Poly F) : Prop :=
  0 < polyLen p ∧ polyLead p = 1

private theorem polyCoeff_trim {F : Type} [Field F] [DecidableEq F] (p : Poly F) (k : Nat) :
    polyCoeff (polyTrim p) k = polyCoeff p k := by
  induction p generalizing k with
  | nil => rfl
  | cons a t ih =>
    simp only [polyTrim]
    cases htr : polyTrim t with
    | nil =>
      by_cases ha : a = 0
      · rw [if_pos ha]
        cases k with
        | zero => simp [polyCoeff, ha]
        | succ k' =>
          have := ih k'
          rw [htr] at this
          simpa [polyCoeff] using this
      · rw [if_neg ha]
        cases k with
        | zero => rfl
        | succ k' =>
          have := ih k'
          rw [htr] at this
          simpa [polyCoeff] using this
    | cons b t' =>
      cases k with
      | zero => rfl
      | succ k' =>
        have := ih k'
        rw [htr] at this
        simpa [polyCoeff] using this

private theorem polyTrim_idemp {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyTrim (polyTrim p) = polyTrim p := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    simp only [polyTrim]
    cases htr : polyTrim t with
    | nil =>
      by_cases ha : a = 0 <;> simp [ha, polyTrim]
    | cons b t' =>
      rw [htr] at ih
      change (match polyTrim (b :: t') with | [] => if a = 0 then [] else [a] | s => a :: s) = a :: b :: t'
      rw [ih]

private theorem polyTrim_eq_nil_iff {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyTrim p = [] ↔ ∀ k, polyCoeff p k = 0 := by
  constructor
  · intro h k
    rw [← polyCoeff_trim p k, h]
    rfl
  · intro h
    induction p with
    | nil => rfl
    | cons a t ih =>
      have ht : polyTrim t = [] := ih (fun k => h (k + 1))
      have ha : a = 0 := h 0
      simp [polyTrim, ht, ha]

private theorem polyTrim_eq_iff {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyTrim p = polyTrim q ↔ ∀ k, polyCoeff p k = polyCoeff q k := by
  constructor
  · intro h k
    rw [← polyCoeff_trim p k, ← polyCoeff_trim q k, h]
  · intro h
    have htr : ∀ k, polyCoeff (polyTrim p) k = polyCoeff (polyTrim q) k := fun k => by
      rw [polyCoeff_trim, polyCoeff_trim, h k]
    have haux : ∀ (u v : Poly F), polyTrim u = u → polyTrim v = v →
        (∀ k, polyCoeff u k = polyCoeff v k) → u = v := by
      intro u
      induction u with
      | nil =>
        intro v _ hv hcoeff
        symm
        rw [← hv, polyTrim_eq_nil_iff]
        intro k
        exact (hcoeff k).symm
      | cons a t ih =>
        intro v hu hv hcoeff
        cases v with
        | nil =>
          rw [← hu, polyTrim_eq_nil_iff]
          exact hcoeff
        | cons b s =>
          have hab : a = b := hcoeff 0
          have htu : polyTrim t = t := by
            simp only [polyTrim] at hu
            cases htr_t : polyTrim t with
            | nil =>
              rw [htr_t] at hu
              by_cases ha : a = 0
              · rw [if_pos ha] at hu; cases hu
              · rw [if_neg ha] at hu; injection hu
            | cons c t' =>
              rw [htr_t] at hu; injection hu
          have hvs : polyTrim s = s := by
            simp only [polyTrim] at hv
            cases htr_s : polyTrim s with
            | nil =>
              rw [htr_s] at hv
              by_cases hb : b = 0
              · rw [if_pos hb] at hv; cases hv
              · rw [if_neg hb] at hv; injection hv
            | cons c s' =>
              rw [htr_s] at hv; injection hv
          rw [hab, ih s htu hvs (fun k => hcoeff (k + 1))]
    exact haux (polyTrim p) (polyTrim q) (polyTrim_idemp p) (polyTrim_idemp q) htr

private theorem poly_eq_of_trimmed {F : Type} [Field F] [DecidableEq F] {p q : Poly F}
    (hp : polyTrim p = p) (hq : polyTrim q = q) (h : ∀ k, polyCoeff p k = polyCoeff q k) :
    p = q := by
  rw [← hp, ← hq, polyTrim_eq_iff]
  exact h

private theorem polyCoeff_addRaw {F : Type} [Field F] (p q : Poly F) (k : Nat) :
    polyCoeff (polyAddRaw p q) k = polyCoeff p k + polyCoeff q k := by
  induction p generalizing q k with
  | nil => simp [polyAddRaw, polyCoeff]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAddRaw, polyCoeff]
    | cons b q =>
      cases k with
      | zero => rfl
      | succ k' => exact ih q k'

private theorem polyCoeff_add {F : Type} [Field F] [DecidableEq F] (p q : Poly F) (k : Nat) :
    polyCoeff (polyAdd p q) k = polyCoeff p k + polyCoeff q k := by
  rw [polyAdd, polyCoeff_trim, polyCoeff_addRaw]

private theorem polyCoeff_map_mul {F : Type} [Field F] (c : F) (p : Poly F) (k : Nat) :
    polyCoeff (p.map (c * ·)) k = c * polyCoeff p k := by
  induction p generalizing k with
  | nil => simp [polyCoeff]
  | cons a t ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem polyCoeff_scale {F : Type} [Field F] [DecidableEq F] (c : F) (p : Poly F) (k : Nat) :
    polyCoeff (polyScale c p) k = c * polyCoeff p k := by
  rw [polyScale, polyCoeff_trim, polyCoeff_map_mul]

private theorem polyCoeff_neg {F : Type} [Field F] [DecidableEq F] (p : Poly F) (k : Nat) :
    polyCoeff (polyNeg p) k = -polyCoeff p k := by
  rw [polyNeg, polyCoeff_trim]
  induction p generalizing k with
  | nil => simp [polyCoeff]
  | cons a t ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

private theorem polyCoeff_sub {F : Type} [Field F] [DecidableEq F] (p q : Poly F) (k : Nat) :
    polyCoeff (polySub p q) k = polyCoeff p k - polyCoeff q k := by
  rw [polySub, polyCoeff_add, polyCoeff_neg, ← sub_eq_add_neg]

private theorem polyCoeff_shift {F : Type} [Field F] [DecidableEq F] (d : Nat) (p : Poly F) (k : Nat) :
    polyCoeff (polyShift d p) k = if d ≤ k then polyCoeff p (k - d) else 0 := by
  induction d generalizing k with
  | zero => simp [polyShift, polyCoeff_trim]
  | succ d ih =>
    simp only [polyShift, polyCoeff_trim]
    cases k with
    | zero => simp [polyCoeff]
    | succ k' =>
      simp only [polyCoeff, ih k']
      by_cases h : d ≤ k'
      · have h1 : d + 1 ≤ k' + 1 := by omega
        have h2 : k' + 1 - (d + 1) = k' - d := by omega
        rw [if_pos h, if_pos h1, h2]
      · have h1 : ¬(d + 1 ≤ k' + 1) := by omega
        rw [if_neg h, if_neg h1]

private theorem polyCoeff_mulRaw {F : Type} [Field F] [DecidableEq F] (p q : Poly F) (k : Nat) :
    polyCoeff (polyMulRaw p q) k =
      sumFinF (fun i : Fin (k + 1) => polyCoeff p i.val * polyCoeff q (k - i.val)) := by
  induction p generalizing k with
  | nil =>
    simp only [polyMulRaw, polyCoeff]
    symm
    refine (sumFinF_congr (g := fun _ => 0) ?_).trans sumFinF_zero
    intro i; simp
  | cons a t ih =>
    simp only [polyMulRaw, polyCoeff_addRaw, polyCoeff_map_mul]
    cases k with
    | zero => simp [polyCoeff, sumFinF]
    | succ k' =>
      rw [sumFinF_succ]
      simp only [polyCoeff, Nat.sub_zero]
      congr 1
      rw [ih k']
      apply sumFinF_congr
      intro i
      have hsub : k' + 1 - (i.val + 1) = k' - i.val := by omega
      rw [hsub]

private theorem polyCoeff_mul {F : Type} [Field F] [DecidableEq F] (p q : Poly F) (k : Nat) :
    polyCoeff (polyMul p q) k =
      sumFinF (fun i : Fin (k + 1) => polyCoeff p i.val * polyCoeff q (k - i.val)) := by
  rw [polyMul, polyCoeff_trim, polyCoeff_mulRaw]

private theorem polyTrim_polyAdd {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyTrim (polyAdd p q) = polyAdd p q := polyTrim_idemp _

private theorem polyTrim_polyMul {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyTrim (polyMul p q) = polyMul p q := polyTrim_idemp _

private theorem polyTrim_polyScale {F : Type} [Field F] [DecidableEq F] (c : F) (p : Poly F) :
    polyTrim (polyScale c p) = polyScale c p := polyTrim_idemp _

private theorem polyTrim_polyNeg {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyTrim (polyNeg p) = polyNeg p := polyTrim_idemp _

private theorem polyAdd_comm {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyAdd p q = polyAdd q p :=
  poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_polyAdd _ _) (fun k => by
    rw [polyCoeff_add, polyCoeff_add, add_comm])

private theorem polyAdd_assoc {F : Type} [Field F] [DecidableEq F] (p q r : Poly F) :
    polyAdd (polyAdd p q) r = polyAdd p (polyAdd q r) :=
  poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_polyAdd _ _) (fun k => by
    simp only [polyCoeff_add, add_assoc])

private theorem polyAdd_zero {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyAdd p [] = polyTrim p :=
  poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_idemp _) (fun k => by
    simp [polyCoeff_add, polyCoeff, polyCoeff_trim])

private theorem polyZero_add {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyAdd [] p = polyTrim p := by
  rw [polyAdd_comm, polyAdd_zero]

private theorem polySub_add_cancel {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyAdd (polySub p q) q = polyTrim p :=
  poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_idemp _) (fun k => by
    rw [polyCoeff_add, polyCoeff_sub, sub_add_cancel, polyCoeff_trim])

private theorem polySub_eq_zero_iff {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polySub p q = [] ↔ polyTrim p = polyTrim q := by
  rw [polySub, ← polyTrim_polyAdd, polyTrim_eq_nil_iff, polyTrim_eq_iff]
  constructor
  · intro h k
    have hk := h k
    rw [polyCoeff_add, polyCoeff_neg, ← sub_eq_add_neg] at hk
    exact sub_eq_zero.mp hk
  · intro h k
    rw [polyCoeff_add, polyCoeff_neg, h k, add_neg_cancel]

private theorem polyMul_trim_left {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyMul (polyTrim p) q = polyMul p q :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyMul _ _) (fun k => by
    rw [polyCoeff_mul, polyCoeff_mul]
    apply sumFinF_congr; intro i; rw [polyCoeff_trim])

private theorem polyMul_trim_right {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyMul p (polyTrim q) = polyMul p q :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyMul _ _) (fun k => by
    rw [polyCoeff_mul, polyCoeff_mul]
    apply sumFinF_congr; intro i; rw [polyCoeff_trim])

private theorem polyMul_comm {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyMul p q = polyMul q p :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyMul _ _) (fun k => by
    rw [polyCoeff_mul, polyCoeff_mul]
    rw [← sumFinF_rev (fun i : Fin (k + 1) => polyCoeff q i.val * polyCoeff p (k - i.val))]
    apply sumFinF_congr
    intro i
    dsimp only
    have h1 : k + 1 - 1 - i.val = k - i.val := by omega
    have h2 : k - (k - i.val) = i.val := by omega
    rw [h1, h2, mul_comm])

private theorem polyMul_zero_left {F : Type} [Field F] [DecidableEq F] (q : Poly F) :
    polyMul [] q = [] := rfl

private theorem polyMul_zero_right {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyMul p [] = [] := by
  rw [polyMul_comm]; rfl

private theorem polyMul_one_left {F : Type} [Field F] [DecidableEq F] (q : Poly F) :
    polyMul [1] q = polyTrim q :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_idemp _) (fun k => by
    rw [polyCoeff_mul, sumFinF_succ, polyCoeff_trim]
    simp only [polyCoeff, one_mul, Nat.sub_zero]
    have hrest : sumFinF (fun i : Fin k => (0 : F) * polyCoeff q (k - (i.val + 1))) = 0 := by
      refine (sumFinF_congr (g := fun _ => 0) ?_).trans sumFinF_zero
      intro i; exact zero_mul _
    rw [hrest, add_zero])

private theorem polyMul_one_right {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyMul p [1] = polyTrim p := by
  rw [polyMul_comm, polyMul_one_left]

private theorem polyMul_add {F : Type} [Field F] [DecidableEq F] (p q r : Poly F) :
    polyMul p (polyAdd q r) = polyAdd (polyMul p q) (polyMul p r) :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyAdd _ _) (fun k => by
    rw [polyCoeff_mul, polyCoeff_add, polyCoeff_mul, polyCoeff_mul, ← sumFinF_add]
    apply sumFinF_congr
    intro i
    rw [polyCoeff_add, mul_add])

private theorem polyAdd_mul {F : Type} [Field F] [DecidableEq F] (p q r : Poly F) :
    polyMul (polyAdd p q) r = polyAdd (polyMul p r) (polyMul q r) := by
  rw [polyMul_comm, polyMul_add, polyMul_comm r p, polyMul_comm r q]

private theorem polyMul_scale_left {F : Type} [Field F] [DecidableEq F] (c : F) (p q : Poly F) :
    polyMul (polyScale c p) q = polyScale c (polyMul p q) :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyScale _ _) (fun k => by
    rw [polyCoeff_mul, polyCoeff_scale, polyCoeff_mul, ← sumFinF_mul_left]
    apply sumFinF_congr
    intro i
    rw [polyCoeff_scale, mul_assoc])

private theorem polyMul_scale_right {F : Type} [Field F] [DecidableEq F] (c : F) (p q : Poly F) :
    polyMul p (polyScale c q) = polyScale c (polyMul p q) := by
  rw [polyMul_comm, polyMul_scale_left, polyMul_comm]

private theorem polyMul_neg_left {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyMul (polyNeg p) q = polyNeg (polyMul p q) := by
  have h1 : polyNeg p = polyScale (-1) p :=
    poly_eq_of_trimmed (polyTrim_polyNeg _) (polyTrim_polyScale _ _) (fun k => by
      rw [polyCoeff_neg, polyCoeff_scale, neg_one_mul])
  have h2 : polyNeg (polyMul p q) = polyScale (-1) (polyMul p q) :=
    poly_eq_of_trimmed (polyTrim_polyNeg _) (polyTrim_polyScale _ _) (fun k => by
      rw [polyCoeff_neg, polyCoeff_scale, neg_one_mul])
  rw [h1, h2, polyMul_scale_left]

private theorem polyMul_sub {F : Type} [Field F] [DecidableEq F] (p q r : Poly F) :
    polyMul p (polySub q r) = polySub (polyMul p q) (polyMul p r) := by
  rw [polySub, polySub, polyMul_add, polyMul_comm p (polyNeg r), polyMul_neg_left, polyMul_comm r p]

private theorem polyMul_cons_zero_left {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyMul (0 :: p) q = polyTrim (0 :: polyMul p q) :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_idemp _) (fun k => by
    rw [polyCoeff_mul, polyCoeff_trim]
    cases k with
    | zero => simp [sumFinF, polyCoeff]
    | succ k' =>
      rw [sumFinF_succ]
      simp only [polyCoeff, zero_mul, zero_add]
      rw [polyCoeff_mul]
      apply sumFinF_congr
      intro i
      have hsub : k' + 1 - (i.val + 1) = k' - i.val := by omega
      rw [hsub])

private theorem polyMul_shift_left {F : Type} [Field F] [DecidableEq F] (d : Nat) (p q : Poly F) :
    polyMul (polyShift d p) q = polyShift d (polyMul p q) := by
  induction d with
  | zero => simp [polyShift, polyMul_trim_left, polyTrim_polyMul]
  | succ d ih =>
    simp only [polyShift]
    rw [polyMul_trim_left, polyMul_cons_zero_left, ih]

private theorem polyMul_cons_left {F : Type} [Field F] [DecidableEq F] (a : F) (p q : Poly F) :
    polyMul (a :: p) q = polyAdd (polyScale a q) (0 :: polyMul p q) :=
  poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyAdd _ _) (fun k => by
    rw [polyCoeff_mul, polyCoeff_add, polyCoeff_scale]
    cases k with
    | zero => simp [sumFinF, polyCoeff]
    | succ k' =>
      rw [sumFinF_succ]
      simp only [polyCoeff, Nat.sub_zero]
      congr 1
      rw [polyCoeff_mul]
      apply sumFinF_congr
      intro i
      have hsub : k' + 1 - (i.val + 1) = k' - i.val := by omega
      rw [hsub])

private theorem polyMul_assoc {F : Type} [Field F] [DecidableEq F] (p q r : Poly F) :
    polyMul (polyMul p q) r = polyMul p (polyMul q r) := by
  induction p with
  | nil => rfl
  | cons a t ih =>
    rw [polyMul_cons_left a t q, polyAdd_mul, polyMul_scale_left,
      polyMul_cons_zero_left, ih, polyMul_cons_left a t (polyMul q r)]
    exact poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_polyAdd _ _) (fun k => by
      simp only [polyCoeff_add, polyCoeff_trim])

private theorem polyCoeff_eq_zero_of_ge_len {F : Type} [Field F] [DecidableEq F]
    (p : Poly F) {k : Nat} (hk : polyLen p ≤ k) : polyCoeff p k = 0 := by
  rw [← polyCoeff_trim p k]
  have haux : ∀ (u : Poly F) (m : Nat), u.length ≤ m → polyCoeff u m = 0 := by
    intro u
    induction u with
    | nil => intro _ _; rfl
    | cons a t ih =>
      intro m hm
      cases m with
      | zero => simp at hm
      | succ m' => exact ih m' (by simp at hm; omega)
  exact haux (polyTrim p) k hk

private theorem polyLead_ne_zero {F : Type} [Field F] [DecidableEq F]
    {p : Poly F} (hp : polyTrim p ≠ []) : polyLead p ≠ 0 := by
  unfold polyLead polyLen
  have haux : ∀ (u : Poly F), polyTrim u = u → u ≠ [] → polyCoeff u (u.length - 1) ≠ 0 := by
    intro u
    induction u with
    | nil => intro _ hne; exact absurd rfl hne
    | cons a t ih =>
      intro hu _
      simp only [polyTrim] at hu
      cases htr : polyTrim t with
      | nil =>
        rw [htr] at hu
        by_cases ha : a = 0
        · rw [if_pos ha] at hu; cases hu
        · rw [if_neg ha] at hu
          injection hu with _ htnil
          subst htnil
          simpa [polyCoeff] using ha
      | cons b t' =>
        rw [htr] at hu
        injection hu with _ ht'
        have htlen : 0 < t.length := by rw [← ht']; simp
        have hsub : (a :: t).length - 1 = (t.length - 1) + 1 := by simp; omega
        rw [hsub]
        exact ih (htr.trans ht') (by rw [← ht']; intro h; cases h)
  exact haux (polyTrim p) (polyTrim_idemp p) hp

private theorem polyLen_pos_iff {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    0 < polyLen p ↔ polyTrim p ≠ [] := by
  unfold polyLen
  cases polyTrim p with
  | nil => simp
  | cons a t => simp

private theorem polyLen_le_iff {F : Type} [Field F] [DecidableEq F] (p : Poly F) (n : Nat) :
    polyLen p ≤ n ↔ ∀ k, n ≤ k → polyCoeff p k = 0 := by
  constructor
  · intro hle k hk
    exact polyCoeff_eq_zero_of_ge_len p (Nat.le_trans hle hk)
  · intro hzero
    by_cases h : polyLen p ≤ n
    · exact h
    · exfalso
      have hpos : 0 < polyLen p := by omega
      have hne : polyTrim p ≠ [] := (polyLen_pos_iff p).mp hpos
      have hlead := polyLead_ne_zero hne
      unfold polyLead at hlead
      rw [polyCoeff_trim] at hlead
      exact hlead (hzero (polyLen p - 1) (by omega))

private theorem polyCoeff_mul_top {F : Type} [Field F] [DecidableEq F]
    {p q : Poly F} (hp : 0 < polyLen p) (hq : 0 < polyLen q) :
    polyCoeff (polyMul p q) (polyLen p - 1 + (polyLen q - 1)) = polyLead p * polyLead q := by
  rw [polyCoeff_mul]
  let dp := polyLen p - 1
  let dq := polyLen q - 1
  have hi₀ : dp < dp + dq + 1 := by omega
  rw [sumFinF_unique _ ⟨dp, hi₀⟩]
  · have hsub : dp + dq - dp = dq := by omega
    dsimp only
    rw [hsub]
    unfold polyLead
    rw [polyCoeff_trim, polyCoeff_trim]
  · intro i hi
    have hval : i.val ≠ dp := fun hv => hi (Fin.ext hv)
    by_cases hgt : dp < i.val
    · have hp0 : polyCoeff p i.val = 0 := polyCoeff_eq_zero_of_ge_len p (by omega)
      rw [hp0, zero_mul]
    · have hq0 : polyCoeff q (dp + dq - i.val) = 0 := polyCoeff_eq_zero_of_ge_len q (by omega)
      rw [hq0, mul_zero]

private theorem polyCoeff_mul_gt {F : Type} [Field F] [DecidableEq F]
    {p q : Poly F} (hp : 0 < polyLen p) (hq : 0 < polyLen q)
    {k : Nat} (hk : polyLen p + polyLen q - 1 ≤ k) :
    polyCoeff (polyMul p q) k = 0 := by
  rw [polyCoeff_mul]
  refine (sumFinF_congr (g := fun _ => 0) ?_).trans sumFinF_zero
  intro i
  by_cases h1 : polyLen p ≤ i.val
  · rw [polyCoeff_eq_zero_of_ge_len p h1, zero_mul]
  · rw [polyCoeff_eq_zero_of_ge_len q (by omega), mul_zero]

private theorem polyLen_mul {F : Type} [Field F] [DecidableEq F]
    {p q : Poly F} (hp : 0 < polyLen p) (hq : 0 < polyLen q) :
    polyLen (polyMul p q) = polyLen p + polyLen q - 1 := by
  have hle : polyLen (polyMul p q) ≤ polyLen p + polyLen q - 1 :=
    (polyLen_le_iff _ _).mpr (fun k hk => polyCoeff_mul_gt hp hq hk)
  have htop : polyCoeff (polyMul p q) (polyLen p - 1 + (polyLen q - 1)) ≠ 0 := by
    rw [polyCoeff_mul_top hp hq]
    exact mul_ne_zero (polyLead_ne_zero ((polyLen_pos_iff p).mp hp))
      (polyLead_ne_zero ((polyLen_pos_iff q).mp hq))
  have hge : polyLen p - 1 + (polyLen q - 1) < polyLen (polyMul p q) := by
    by_cases h : polyLen (polyMul p q) ≤ polyLen p - 1 + (polyLen q - 1)
    · exact absurd (polyCoeff_eq_zero_of_ge_len (polyMul p q) h) htop
    · omega
  omega

private theorem polyLead_mul {F : Type} [Field F] [DecidableEq F]
    {p q : Poly F} (hp : 0 < polyLen p) (hq : 0 < polyLen q) :
    polyLead (polyMul p q) = polyLead p * polyLead q := by
  unfold polyLead
  rw [polyCoeff_trim, polyLen_mul hp hq]
  have hidx : polyLen p + polyLen q - 1 - 1 = polyLen p - 1 + (polyLen q - 1) := by omega
  rw [hidx]
  exact polyCoeff_mul_top hp hq

private theorem polyMul_eq_nil_iff {F : Type} [Field F] [DecidableEq F] (p q : Poly F) :
    polyMul p q = [] ↔ polyTrim p = [] ∨ polyTrim q = [] := by
  constructor
  · intro h
    by_cases hp : polyTrim p = []
    · exact Or.inl hp
    · by_cases hq : polyTrim q = []
      · exact Or.inr hq
      · exfalso
        have hp' := (polyLen_pos_iff p).mpr hp
        have hq' := (polyLen_pos_iff q).mpr hq
        have hlen := polyLen_mul hp' hq'
        have h0 : polyLen (polyMul p q) = 0 := by
          unfold polyLen; rw [h]; rfl
        omega
  · rintro (hp | hq)
    · rw [← polyMul_trim_left, hp, polyMul_zero_left]
    · rw [← polyMul_trim_right, hq, polyMul_zero_right]

private theorem polyMul_left_cancel {F : Type} [Field F] [DecidableEq F]
    {p q r : Poly F} (hp : polyTrim p ≠ []) (heq : polyMul p q = polyMul p r) :
    polyTrim q = polyTrim r := by
  have h0 : polyMul p (polySub q r) = [] := by
    rw [polyMul_sub, heq, polySub_eq_zero_iff]
  rcases (polyMul_eq_nil_iff p (polySub q r)).mp h0 with hp0 | hqr
  · exact absurd hp0 hp
  · rw [polySub, polyTrim_polyAdd] at hqr
    exact (polySub_eq_zero_iff q r).mp hqr

private theorem polyIsMonic_one {F : Type} [Field F] [DecidableEq F] :
    PolyIsMonic ([1] : Poly F) := by
  have htr : polyTrim ([1] : Poly F) = [1] := by
    simp [polyTrim, one_ne_zero]
  refine ⟨?_, ?_⟩
  · unfold polyLen; rw [htr]; simp
  · unfold polyLead polyLen; rw [htr]; rfl

private theorem polyIsMonic_mul {F : Type} [Field F] [DecidableEq F]
    {p q : Poly F} (hp : PolyIsMonic p) (hq : PolyIsMonic q) :
    PolyIsMonic (polyMul p q) := by
  refine ⟨?_, ?_⟩
  · have hp1 := hp.1; have hq1 := hq.1; rw [polyLen_mul hp1 hq1]; omega
  · rw [polyLead_mul hp.1 hq.1, hp.2, hq.2, mul_one]

private theorem polyTrim_monicPoly {F : Type} [Field F] [DecidableEq F]
    {n : Nat} (c : Fin n → F) : polyTrim (monicPoly c) = monicPoly c := by
  induction n with
  | zero => simp [monicPoly, polyTrim, one_ne_zero]
  | succ n ih =>
    simp only [monicPoly, polyTrim]
    rw [ih (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]
    cases h : monicPoly (fun i : Fin n => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
    | nil =>
      -- impossible since monicPoly is always nonempty
      cases n with
      | zero => simp [monicPoly] at h
      | succ m => simp [monicPoly] at h
    | cons b t => rfl

private theorem polyLen_monicPoly {F : Type} [Field F] [DecidableEq F]
    {n : Nat} (c : Fin n → F) : polyLen (monicPoly c) = n + 1 := by
  unfold polyLen
  rw [polyTrim_monicPoly]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monicPoly, List.length_cons]
    rw [ih (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem polyCoeff_monicPoly {F : Type} [Field F]
    {n : Nat} (c : Fin n → F) (k : Nat) :
    polyCoeff (monicPoly c) k =
      if hk : k < n then c ⟨k, hk⟩ else if k = n then 1 else 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [monicPoly, polyCoeff]
    | succ k' => simp [monicPoly, polyCoeff]
  | succ n ih =>
    cases k with
    | zero => simp [monicPoly, polyCoeff]
    | succ k' =>
      simp only [monicPoly, polyCoeff]
      rw [ih (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) k']
      by_cases hk : k' < n
      · have hk1 : k' + 1 < n + 1 := Nat.succ_lt_succ hk
        rw [dif_pos hk, dif_pos hk1]
      · have hk1 : ¬(k' + 1 < n + 1) := fun h => hk (Nat.lt_of_succ_lt_succ h)
        rw [dif_neg hk, dif_neg hk1]
        by_cases heq : k' = n
        · rw [if_pos heq, if_pos (by omega)]
        · rw [if_neg heq, if_neg (by omega)]

private theorem polyIsMonic_monicPoly {F : Type} [Field F] [DecidableEq F]
    {n : Nat} (c : Fin n → F) : PolyIsMonic (monicPoly c) := by
  refine ⟨by rw [polyLen_monicPoly]; omega, ?_⟩
  unfold polyLead
  rw [polyCoeff_trim, polyLen_monicPoly, Nat.add_sub_cancel, polyCoeff_monicPoly]
  simp

private theorem polyIsMonic_eq_monicPoly {F : Type} [Field F] [DecidableEq F]
    {p : Poly F} (hp : PolyIsMonic p) :
    polyTrim p = monicPoly (fun i : Fin (polyLen p - 1) => polyCoeff p i.val) := by
  rw [← polyTrim_monicPoly, polyTrim_eq_iff]
  intro k
  rw [polyCoeff_monicPoly]
  by_cases hk : k < polyLen p - 1
  · rw [dif_pos hk]
  · rw [dif_neg hk]
    by_cases heq : k = polyLen p - 1
    · rw [if_pos heq, heq, ← polyCoeff_trim]
      exact hp.2
    · rw [if_neg heq]
      exact polyCoeff_eq_zero_of_ge_len p (by omega)

/-! ## Section 5B: Euclidean Division, Bezout `polyGcd`, Euclid's Lemma & Unique `g · h^2` Split -/

private def polyDivModFuel {F : Type} [Field F] [DecidableEq F] :
    Nat → Poly F → Poly F → Poly F × Poly F
  | 0, a, _ => ([], polyTrim a)
  | fuel + 1, a, b =>
      if polyTrim b = [] then ([], polyTrim a)
      else if polyLen a < polyLen b then ([], polyTrim a)
      else
        let d := polyLen a - polyLen b
        let c := polyLead a * (polyLead b)⁻¹
        let term := polyShift d [c]
        let a' := polySub a (polyMul term b)
        let (q', r) := polyDivModFuel fuel a' b
        (polyAdd term q', r)

private def polyDivMod {F : Type} [Field F] [DecidableEq F] (a b : Poly F) : Poly F × Poly F :=
  polyDivModFuel (polyLen a + 1) a b

private def polyDiv {F : Type} [Field F] [DecidableEq F] (a b : Poly F) : Poly F :=
  (polyDivMod a b).1

private def polyMod {F : Type} [Field F] [DecidableEq F] (a b : Poly F) : Poly F :=
  (polyDivMod a b).2

private def polyDivides {F : Type} [Field F] [DecidableEq F] (b a : Poly F) : Prop :=
  ∃ q : Poly F, polyMul b q = polyTrim a

private theorem polyDivModFuel_spec {F : Type} [Field F] [DecidableEq F] :
    ∀ (fuel : Nat) (a b : Poly F), polyLen a < fuel →
      polyAdd (polyMul (polyDivModFuel fuel a b).1 b) (polyDivModFuel fuel a b).2 = polyTrim a ∧
      (polyTrim b ≠ [] → polyLen (polyDivModFuel fuel a b).2 < polyLen b)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, a, b, hfuel => by
    simp only [polyDivModFuel]
    by_cases hb : polyTrim b = []
    · rw [if_pos hb]
      refine ⟨?_, fun hne => absurd hb hne⟩
      rw [polyMul_zero_left, polyZero_add, polyTrim_idemp]
    · rw [if_neg hb]
      by_cases hlt : polyLen a < polyLen b
      · rw [if_pos hlt]
        refine ⟨?_, fun _ => by unfold polyLen; rw [polyTrim_idemp]; exact hlt⟩
        rw [polyMul_zero_left, polyZero_add, polyTrim_idemp]
      · rw [if_neg hlt]
        have hb_pos : 0 < polyLen b := (polyLen_pos_iff b).mpr hb
        have ha_pos : 0 < polyLen a := by omega
        have hlb : polyLead b ≠ 0 := polyLead_ne_zero hb
        let d := polyLen a - polyLen b
        let c := polyLead a * (polyLead b)⁻¹
        let term := polyShift d [c]
        let a' := polySub a (polyMul term b)
        have hterm_coeff : ∀ k, polyCoeff (polyMul term b) k =
            if d ≤ k then c * polyCoeff b (k - d) else 0 := by
          intro k
          have h1 : polyMul term b = polyShift d (polyScale c b) := by
            dsimp only [term]
            rw [polyMul_shift_left]
            congr 1
            exact poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyScale _ _) (fun m => by
              rw [polyCoeff_mul, polyCoeff_scale, sumFinF_succ]
              simp only [polyCoeff, Nat.sub_zero]
              have hz : sumFinF (fun i : Fin m => (0 : F) * polyCoeff b (m - (i.val + 1))) = 0 := by
                refine (sumFinF_congr (g := fun _ => 0) ?_).trans sumFinF_zero
                intro i; exact zero_mul _
              rw [hz, add_zero])
          rw [h1, polyCoeff_shift]
          by_cases hk : d ≤ k
          · rw [if_pos hk, if_pos hk, polyCoeff_scale]
          · rw [if_neg hk, if_neg hk]
        have ha'_len : polyLen a' < polyLen a := by
          have hle : polyLen a' ≤ polyLen a - 1 := by
            rw [polyLen_le_iff]
            intro k hk
            rw [polyCoeff_sub, hterm_coeff]
            by_cases heq : k = polyLen a - 1
            · have hdk : d ≤ k := by omega
              rw [if_pos hdk]
              have hkd : k - d = polyLen b - 1 := by omega
              rw [hkd, heq, ← polyCoeff_trim a, ← polyCoeff_trim b]
              change polyLead a - polyLead a * (polyLead b)⁻¹ * polyLead b = 0
              rw [mul_assoc, inv_mul_cancel₀ hlb, mul_one, sub_self]
            · have hka : polyLen a ≤ k := by omega
              rw [polyCoeff_eq_zero_of_ge_len a hka]
              by_cases hdk : d ≤ k
              · rw [if_pos hdk, polyCoeff_eq_zero_of_ge_len b (by omega), mul_zero, sub_self]
              · rw [if_neg hdk, sub_self]
          omega
        have ih := polyDivModFuel_spec fuel a' b (by omega)
        have hrec_eq : polyAdd (polyMul (polyAdd term (polyDivModFuel fuel a' b).1) b)
            (polyDivModFuel fuel a' b).2 = polyTrim a := by
          rw [polyAdd_mul, polyAdd_assoc, ih.1, polyAdd_comm]
          dsimp only [a']
          rw [polySub, polyTrim_polyAdd]
          exact polySub_add_cancel a (polyMul term b)
        exact ⟨hrec_eq, ih.2⟩

private theorem polyDivMod_spec {F : Type} [Field F] [DecidableEq F] (a b : Poly F) :
    polyAdd (polyMul (polyDiv a b) b) (polyMod a b) = polyTrim a ∧
    (polyTrim b ≠ [] → polyLen (polyMod a b) < polyLen b) :=
  polyDivModFuel_spec (polyLen a + 1) a b (Nat.lt_succ_self _)

private theorem polyTrim_mod {F : Type} [Field F] [DecidableEq F] (a b : Poly F) :
    polyTrim (polyMod a b) = polyMod a b := by
  have haux : ∀ (fuel : Nat) (x y : Poly F), polyTrim (polyDivModFuel fuel x y).2 = (polyDivModFuel fuel x y).2 := by
    intro fuel
    induction fuel with
    | zero => intro x y; exact polyTrim_idemp _
    | succ fuel ih =>
      intro x y
      simp only [polyDivModFuel]
      by_cases hb : polyTrim y = []
      · rw [if_pos hb]; exact polyTrim_idemp _
      · rw [if_neg hb]
        by_cases hlt : polyLen x < polyLen y
        · rw [if_pos hlt]; exact polyTrim_idemp _
        · rw [if_neg hlt]; exact ih _ _
  exact haux _ _ _

private theorem polyDivides_iff_mod_nil {F : Type} [Field F] [DecidableEq F]
    {a b : Poly F} (hb : polyTrim b ≠ []) :
    polyDivides b a ↔ polyMod a b = [] := by
  have hspec := polyDivMod_spec a b
  constructor
  · rintro ⟨q, hq⟩
    have hdiff : polyMul b (polySub q (polyDiv a b)) = polyTrim (polyMod a b) := by
      rw [polyMul_sub, hq, polyMul_comm b (polyDiv a b)]
      exact poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_idemp _) (fun k => by
        have hk := congrArg (fun p => polyCoeff p k) hspec.1
        rw [polyCoeff_add, polyCoeff_trim] at hk
        rw [polyCoeff_sub, polyCoeff_trim, polyCoeff_trim, ← hk, add_sub_cancel_left])
    by_cases hmod : polyMod a b = []
    · exact hmod
    · exfalso
      have hmod_tr : polyTrim (polyMod a b) ≠ [] := by rw [polyTrim_mod]; exact hmod
      have hsub_ne : polyTrim (polySub q (polyDiv a b)) ≠ [] := by
        intro h0
        rw [← polyMul_trim_right, h0, polyMul_zero_right] at hdiff
        exact hmod_tr hdiff.symm
      have hlen_mod : polyLen (polyMod a b) = polyLen (polyMul b (polySub q (polyDiv a b))) := by
        unfold polyLen; rw [hdiff, polyTrim_idemp]
      have hlen_mul := polyLen_mul ((polyLen_pos_iff b).mpr hb) ((polyLen_pos_iff _).mpr hsub_ne)
      have hlt := hspec.2 hb
      have hsub_pos := (polyLen_pos_iff _).mpr hsub_ne
      omega
  · intro hmod
    refine ⟨polyDiv a b, ?_⟩
    have h1 := hspec.1
    rw [hmod, polyAdd_zero, polyTrim_polyMul, polyMul_comm] at h1
    exact h1

private theorem polyDivides_refl {F : Type} [Field F] [DecidableEq F] (a : Poly F) :
    polyDivides a a := ⟨[1], polyMul_one_right a⟩

private theorem polyDivides_trans {F : Type} [Field F] [DecidableEq F] {a b c : Poly F}
    (hab : polyDivides a b) (hbc : polyDivides b c) : polyDivides a c := by
  rcases hab with ⟨q1, h1⟩
  rcases hbc with ⟨q2, h2⟩
  refine ⟨polyMul q1 q2, ?_⟩
  rw [← polyMul_assoc, h1, polyMul_trim_left, h2]

private theorem polyDivides_zero {F : Type} [Field F] [DecidableEq F] (a : Poly F) :
    polyDivides a [] := ⟨[], polyMul_zero_right a⟩

private theorem polyDivides_add {F : Type} [Field F] [DecidableEq F] {d a b : Poly F}
    (ha : polyDivides d a) (hb : polyDivides d b) : polyDivides d (polyAdd a b) := by
  rcases ha with ⟨q1, h1⟩
  rcases hb with ⟨q2, h2⟩
  refine ⟨polyAdd q1 q2, ?_⟩
  rw [polyMul_add, h1, h2, polyTrim_polyAdd]
  exact poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_polyAdd _ _) (fun k => by
    simp only [polyCoeff_add, polyCoeff_trim])

private theorem polyDivides_mul_right {F : Type} [Field F] [DecidableEq F] {d a : Poly F}
    (h : polyDivides d a) (b : Poly F) : polyDivides d (polyMul a b) := by
  rcases h with ⟨q, hq⟩
  refine ⟨polyMul q b, ?_⟩
  rw [← polyMul_assoc, hq, polyMul_trim_left, polyTrim_polyMul]

private theorem polyDivides_mul_left {F : Type} [Field F] [DecidableEq F] {d a : Poly F}
    (b : Poly F) (h : polyDivides d a) : polyDivides d (polyMul b a) := by
  rw [polyMul_comm]; exact polyDivides_mul_right h b

private theorem polyDivides_trim_left {F : Type} [Field F] [DecidableEq F] {b a : Poly F} :
    polyDivides (polyTrim b) a ↔ polyDivides b a := by
  constructor <;> rintro ⟨q, hq⟩ <;> refine ⟨q, ?_⟩
  · rwa [polyMul_trim_left] at hq
  · rwa [polyMul_trim_left]

private theorem polyDivides_trim_right {F : Type} [Field F] [DecidableEq F] {b a : Poly F} :
    polyDivides b (polyTrim a) ↔ polyDivides b a := by
  simp only [polyDivides, polyTrim_idemp]

private theorem polyLen_scale {F : Type} [Field F] [DecidableEq F] {c : F} (hc : c ≠ 0) (p : Poly F) :
    polyLen (polyScale c p) = polyLen p := by
  apply Nat.le_antisymm
  · rw [polyLen_le_iff]; intro k hk
    rw [polyCoeff_scale, polyCoeff_eq_zero_of_ge_len p hk, mul_zero]
  · rw [polyLen_le_iff]; intro k hk
    have h0 : polyCoeff (polyScale c p) k = 0 := polyCoeff_eq_zero_of_ge_len _ hk
    rw [polyCoeff_scale] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hc
    · exact h

private def polyNormalize {F : Type} [Field F] [DecidableEq F] (p : Poly F) : Poly F :=
  if polyTrim p = [] then [] else polyScale (polyLead p)⁻¹ p

private theorem polyIsMonic_normalize {F : Type} [Field F] [DecidableEq F]
    {p : Poly F} (hp : polyTrim p ≠ []) : PolyIsMonic (polyNormalize p) := by
  unfold polyNormalize
  rw [if_neg hp]
  have hlb : polyLead p ≠ 0 := polyLead_ne_zero hp
  have hinv : (polyLead p)⁻¹ ≠ 0 := inv_ne_zero hlb
  have hlen : polyLen (polyScale (polyLead p)⁻¹ p) = polyLen p := polyLen_scale hinv p
  refine ⟨by rw [hlen]; exact (polyLen_pos_iff p).mpr hp, ?_⟩
  change polyCoeff (polyTrim (polyScale (polyLead p)⁻¹ p)) (polyLen (polyScale (polyLead p)⁻¹ p) - 1) = 1
  rw [polyCoeff_trim, hlen, polyCoeff_scale, ← polyCoeff_trim p]
  exact inv_mul_cancel₀ hlb

private theorem polyLen_normalize {F : Type} [Field F] [DecidableEq F] (p : Poly F) :
    polyLen (polyNormalize p) = polyLen p := by
  unfold polyNormalize
  by_cases hp : polyTrim p = []
  · rw [if_pos hp]; unfold polyLen; rw [hp]; rfl
  · rw [if_neg hp]; exact polyLen_scale (inv_ne_zero (polyLead_ne_zero hp)) p

private theorem polyDivides_normalize_iff {F : Type} [Field F] [DecidableEq F]
    {p a : Poly F} (hp : polyTrim p ≠ []) :
    polyDivides (polyNormalize p) a ↔ polyDivides p a := by
  unfold polyNormalize
  rw [if_neg hp]
  have hlb : polyLead p ≠ 0 := polyLead_ne_zero hp
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨polyScale (polyLead p)⁻¹ q, ?_⟩
    rw [polyMul_scale_right, ← polyMul_scale_left, hq]
  · rintro ⟨q, hq⟩
    refine ⟨polyScale (polyLead p) q, ?_⟩
    rw [polyMul_scale_left, polyMul_scale_right]
    have hcancel : polyScale (polyLead p)⁻¹ (polyScale (polyLead p) (polyMul p q)) = polyMul p q :=
      poly_eq_of_trimmed (polyTrim_polyScale _ _) (polyTrim_polyMul _ _) (fun k => by
        rw [polyCoeff_scale, polyCoeff_scale, ← mul_assoc, inv_mul_cancel₀ hlb, one_mul])
    rw [hcancel, hq]

private theorem polyIsMonic_eq_one_of_len_le_one {F : Type} [Field F] [DecidableEq F]
    {p : Poly F} (hm : PolyIsMonic p) (hle : polyLen p ≤ 1) : polyTrim p = [1] := by
  have hlen : polyLen p = 1 := by have := hm.1; omega
  have h1 : polyTrim ([1] : Poly F) = [1] := by simp [polyTrim, one_ne_zero]
  rw [← h1, polyTrim_eq_iff]
  intro k
  cases k with
  | zero =>
    have hlead := hm.2
    unfold polyLead at hlead
    rw [hlen, polyCoeff_trim] at hlead
    exact hlead
  | succ k' =>
    rw [polyCoeff_eq_zero_of_ge_len p (by omega)]
    rfl

private theorem polyDivides_one_of_monic {F : Type} [Field F] [DecidableEq F]
    {p : Poly F} (hm : PolyIsMonic p) (hd : polyDivides p [1]) : polyTrim p = [1] := by
  rcases hd with ⟨q, hq⟩
  have h1 : polyTrim ([1] : Poly F) = [1] := by simp [polyTrim, one_ne_zero]
  have hq_ne : polyTrim q ≠ [] := by
    intro h0
    rw [← polyMul_trim_right, h0, polyMul_zero_right, h1] at hq
    cases hq
  have hq_pos := (polyLen_pos_iff q).mpr hq_ne
  have hlen := polyLen_mul hm.1 hq_pos
  have hlen1 : polyLen (polyMul p q) = 1 := by unfold polyLen; rw [hq, h1, h1]; rfl
  exact polyIsMonic_eq_one_of_len_le_one hm (by omega)

private def polyExtGcdFuel {F : Type} [Field F] [DecidableEq F] :
    Nat → Poly F → Poly F → Poly F × Poly F × Poly F
  | 0, a, _ =>
      if polyTrim a = [] then ([], [], [])
      else (polyScale (polyLead a)⁻¹ a, [(polyLead a)⁻¹], [])
  | fuel + 1, a, b =>
      if polyTrim b = [] then
        if polyTrim a = [] then ([], [], [])
        else (polyScale (polyLead a)⁻¹ a, [(polyLead a)⁻¹], [])
      else
        let (q, r) := polyDivMod a b
        let (g, u, v) := polyExtGcdFuel fuel b r
        (g, v, polySub u (polyMul v q))

private def polyExtGcd {F : Type} [Field F] [DecidableEq F] (a b : Poly F) :
    Poly F × Poly F × Poly F :=
  polyExtGcdFuel (polyLen b + 1) a b

private def polyGcd {F : Type} [Field F] [DecidableEq F] (a b : Poly F) : Poly F :=
  (polyExtGcd a b).1

private theorem polyExtGcdFuel_spec {F : Type} [Field F] [DecidableEq F] :
    ∀ (fuel : Nat) (a b : Poly F), polyLen b < fuel →
      let res := polyExtGcdFuel fuel a b
      let g := res.1; let u := res.2.1; let v := res.2.2
      polyAdd (polyMul u a) (polyMul v b) = polyTrim g ∧
      polyDivides g a ∧
      polyDivides g b ∧
      (polyTrim a ≠ [] ∨ polyTrim b ≠ [] → PolyIsMonic g)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, a, b, hfuel => by
    simp only [polyExtGcdFuel]
    by_cases hb : polyTrim b = []
    · rw [if_pos hb]
      by_cases ha : polyTrim a = []
      · rw [if_pos ha]
        refine ⟨by simp [polyMul_zero_left, polyAdd_zero, polyTrim],
          ⟨[], by rw [polyMul_zero_left, ha]⟩,
          ⟨[], by rw [polyMul_zero_left, hb]⟩,
          fun h => by rcases h with h | h <;> exact absurd (by assumption) h⟩
      · rw [if_neg ha]
        have hlb : polyLead a ≠ 0 := polyLead_ne_zero ha
        have hmon : PolyIsMonic (polyScale (polyLead a)⁻¹ a) := by
          have := polyIsMonic_normalize ha
          unfold polyNormalize at this
          rwa [if_neg ha] at this
        have hmul_c : polyMul [(polyLead a)⁻¹] a = polyScale (polyLead a)⁻¹ a :=
          poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyScale _ _) (fun k => by
            rw [polyCoeff_mul, polyCoeff_scale, sumFinF_succ]
            simp only [polyCoeff, Nat.sub_zero]
            have hz : sumFinF (fun i : Fin k => (0 : F) * polyCoeff a (k - (i.val + 1))) = 0 := by
              refine (sumFinF_congr (g := fun _ => 0) ?_).trans sumFinF_zero
              intro i; exact zero_mul _
            rw [hz, add_zero])
        refine ⟨?_, ?_, ?_, fun _ => hmon⟩
        · rw [polyMul_zero_left, polyAdd_zero, polyTrim_polyMul, hmul_c, polyTrim_polyScale]
        · refine ⟨[polyLead a], ?_⟩
          rw [polyMul_scale_left, polyMul_comm]
          have hmul_l : polyMul [polyLead a] a = polyScale (polyLead a) a :=
            poly_eq_of_trimmed (polyTrim_polyMul _ _) (polyTrim_polyScale _ _) (fun k => by
              rw [polyCoeff_mul, polyCoeff_scale, sumFinF_succ]
              simp only [polyCoeff, Nat.sub_zero]
              have hz : sumFinF (fun i : Fin k => (0 : F) * polyCoeff a (k - (i.val + 1))) = 0 := by
                refine (sumFinF_congr (g := fun _ => 0) ?_).trans sumFinF_zero
                intro i; exact zero_mul _
              rw [hz, add_zero])
          rw [hmul_l]
          exact poly_eq_of_trimmed (polyTrim_polyScale _ _) (polyTrim_idemp _) (fun k => by
            rw [polyCoeff_scale, polyCoeff_scale, ← mul_assoc, inv_mul_cancel₀ hlb, one_mul, polyCoeff_trim])
        · refine ⟨[], ?_⟩; rw [polyMul_zero_right, hb]
    · rw [if_neg hb]
      have hdm := polyDivMod_spec a b
      have hrlen : polyLen (polyMod a b) < polyLen b := hdm.2 hb
      have ih := polyExtGcdFuel_spec fuel b (polyMod a b) (by omega)
      dsimp only at ih
      let q := polyDiv a b
      let r := polyMod a b
      let g := (polyExtGcdFuel fuel b r).1
      let u := (polyExtGcdFuel fuel b r).2.1
      let v := (polyExtGcdFuel fuel b r).2.2
      have hbez : polyAdd (polyMul v a) (polyMul (polySub u (polyMul v q)) b) = polyTrim g := by
        have h1 : polyAdd (polyMul v a) (polyMul (polySub u (polyMul v q)) b) =
            polyAdd (polyMul u b) (polyMul v r) :=
          poly_eq_of_trimmed (polyTrim_polyAdd _ _) (polyTrim_polyAdd _ _) (fun k => by
            have ha_eq : polyMul v a = polyAdd (polyMul (polyMul v q) b) (polyMul v r) := by
              rw [← polyMul_trim_right v a, ← hdm.1, polyMul_add, polyMul_assoc]
            rw [polyCoeff_add, ha_eq, polyCoeff_add, polyMul_comm (polySub u (polyMul v q)) b,
              polyMul_sub, polyMul_comm b u, polyMul_comm b (polyMul v q), polyCoeff_sub]
            rw [polyCoeff_add]
            -- (vq*b + v*r) + (u*b - vq*b) = u*b + v*r
            rw [add_comm (polyCoeff (polyMul (polyMul v q) b) k), add_assoc,
              add_sub_assoc', add_comm (polyCoeff (polyMul (polyMul v q) b) k),
              add_sub_cancel_right, add_comm])
        rw [h1]
        exact ih.1
      have hdvd_a : polyDivides g a := by
        rw [← polyDivides_trim_right, ← hdm.1]
        exact polyDivides_add (polyDivides_mul_left q ih.2.1) ih.2.2.1
      have hmon : polyTrim a ≠ [] ∨ polyTrim b ≠ [] → PolyIsMonic g := fun _ =>
        ih.2.2.2 (Or.inl hb)
      exact ⟨hbez, hdvd_a, ih.2.1, hmon⟩

private theorem polyExtGcd_spec {F : Type} [Field F] [DecidableEq F] (a b : Poly F) :
    let res := polyExtGcd a b
    let g := res.1; let u := res.2.1; let v := res.2.2
    polyAdd (polyMul u a) (polyMul v b) = polyTrim g ∧
    polyDivides g a ∧
    polyDivides g b ∧
    (polyTrim a ≠ [] ∨ polyTrim b ≠ [] → PolyIsMonic g) :=
  polyExtGcdFuel_spec (polyLen b + 1) a b (Nat.lt_succ_self _)

private theorem polyGcd_dvd_left {F : Type} [Field F] [DecidableEq F] (a b : Poly F) :
    polyDivides (polyGcd a b) a := (polyExtGcd_spec a b).2.1

private theorem polyGcd_dvd_right {F : Type} [Field F] [DecidableEq F] (a b : Poly F) :
    polyDivides (polyGcd a b) b := (polyExtGcd_spec a b).2.2.1

private theorem poly_dvd_gcd {F : Type} [Field F] [DecidableEq F] {d a b : Poly F}
    (ha : polyDivides d a) (hb : polyDivides d b) : polyDivides d (polyGcd a b) := by
  have hbez := (polyExtGcd_spec a b).1
  unfold polyGcd
  rw [← polyDivides_trim_right, ← hbez]
  exact polyDivides_add (polyDivides_mul_left _ ha) (polyDivides_mul_left _ hb)

private theorem polyGcd_isMonic {F : Type} [Field F] [DecidableEq F] {a b : Poly F}
    (h : polyTrim a ≠ [] ∨ polyTrim b ≠ []) : PolyIsMonic (polyGcd a b) :=
  (polyExtGcd_spec a b).2.2.2 h

private theorem poly_dvd_mul_of_coprime {F : Type} [Field F] [DecidableEq F] {a b c : Poly F}
    (hcop : polyTrim (polyGcd a b) = [1]) (hdvd : polyDivides a (polyMul b c)) :
    polyDivides a c := by
  have hbez := (polyExtGcd_spec a b).1
  change polyAdd _ _ = polyTrim (polyGcd a b) at hbez
  rw [hcop] at hbez
  have hmul : polyAdd (polyMul (polyExtGcd a b).2.1 (polyMul a c))
      (polyMul (polyExtGcd a b).2.2 (polyMul b c)) = polyTrim c := by
    rw [← polyMul_assoc, ← polyMul_assoc, ← polyAdd_mul, hbez, polyMul_one_left]
  rw [← polyDivides_trim_right, ← hmul]
  exact polyDivides_add (polyDivides_mul_left _ (polyDivides_mul_right (polyDivides_refl a) c))
    (polyDivides_mul_left _ hdvd)

private theorem polyCoprime_mul_right {F : Type} [Field F] [DecidableEq F] {a b c : Poly F}
    (hb : polyTrim (polyGcd a b) = [1]) (hc : polyTrim (polyGcd a c) = [1]) :
    polyTrim (polyGcd a (polyMul b c)) = [1] := by
  have ha_ne : polyTrim a ≠ [] ∨ polyTrim (polyMul b c) ≠ [] := by
    by_cases ha : polyTrim a = []
    · apply Or.inr
      have hbez := (polyExtGcd_spec a b).1
      change polyAdd _ _ = polyTrim (polyGcd a b) at hbez
      rw [hb] at hbez
      have hd1 : polyDivides b [1] := by
        rw [← polyDivides_trim_right, show polyTrim ([1] : Poly F) = [1] by simp [polyTrim, one_ne_zero],
          ← hbez, ← polyMul_trim_right _ a, ha, polyMul_zero_right, polyZero_add, polyDivides_trim_right]
        exact polyDivides_mul_left _ (polyDivides_refl b)
      -- Even if a = 0, b is a unit, and similarly c is a unit, so b * c ≠ 0!
      have hne_bc : polyTrim (polyMul b c) ≠ [] := by
        have hb_ne : polyTrim b ≠ [] := by
          rcases hd1 with ⟨q, hq⟩; intro h0
          rw [← polyMul_trim_left, h0, polyMul_zero_left] at hq
          have h1 : polyTrim ([1] : Poly F) = [1] := by simp [polyTrim, one_ne_zero]
          rw [h1] at hq; cases hq
        have hc_ne : polyTrim c ≠ [] := by
          have hbezc := (polyExtGcd_spec a c).1
          change polyAdd _ _ = polyTrim (polyGcd a c) at hbezc
          rw [hc, ← polyMul_trim_right _ a, ha, polyMul_zero_right, polyZero_add] at hbezc
          intro h0
          rw [← polyMul_trim_right _ c, h0, polyMul_zero_right] at hbezc
          simp [polyTrim] at hbezc
        intro h0
        rw [polyTrim_polyMul] at h0
        rcases (polyMul_eq_nil_iff b c).mp h0 with h | h
        · exact hb_ne h
        · exact hc_ne h
      exact hne_bc
    · exact Or.inl ha
  have hmon : PolyIsMonic (polyGcd a (polyMul b c)) := polyGcd_isMonic ha_ne
  apply polyDivides_one_of_monic hmon
  have hbezb := (polyExtGcd_spec a b).1
  have hbezc := (polyExtGcd_spec a c).1
  change polyAdd _ _ = polyTrim (polyGcd a b) at hbezb
  change polyAdd _ _ = polyTrim (polyGcd a c) at hbezc
  rw [hb] at hbezb
  rw [hc] at hbezc
  have hprod : polyMul (polyAdd (polyMul (polyExtGcd a b).2.1 a) (polyMul (polyExtGcd a b).2.2 b))
      (polyAdd (polyMul (polyExtGcd a c).2.1 a) (polyMul (polyExtGcd a c).2.2 c)) = [1] := by
    rw [hbezb, hbezc, polyMul_one_left]
    simp [polyTrim, one_ne_zero]
  have h1tr : polyTrim ([1] : Poly F) = [1] := by simp [polyTrim, one_ne_zero]
  rw [← polyDivides_trim_right, h1tr, ← hprod]
  rw [polyAdd_mul, polyMul_add, polyMul_add]
  have hd_a := polyGcd_dvd_left a (polyMul b c)
  have hd_bc := polyGcd_dvd_right a (polyMul b c)
  apply polyDivides_add
  · apply polyDivides_add
    · exact polyDivides_mul_right (polyDivides_mul_left _ hd_a) _
    · exact polyDivides_mul_right (polyDivides_mul_left _ hd_a) _
  · apply polyDivides_add
    · exact polyDivides_mul_left _ (polyDivides_mul_left _ hd_a)
    · have hrearr : polyMul (polyMul (polyExtGcd a b).2.2 b) (polyMul (polyExtGcd a c).2.2 c) =
          polyMul (polyMul (polyExtGcd a b).2.2 (polyExtGcd a c).2.2) (polyMul b c) := by
        rw [polyMul_assoc, ← polyMul_assoc b, polyMul_comm b (polyExtGcd a c).2.2,
          polyMul_assoc (polyExtGcd a c).2.2 b c, ← polyMul_assoc]
      rw [hrearr]
      exact polyDivides_mul_left _ hd_bc

private theorem polyCoprime_comm {F : Type} [Field F] [DecidableEq F] {a b : Poly F}
    (h : polyTrim (polyGcd a b) = [1]) : polyTrim (polyGcd b a) = [1] := by
  have hne : polyTrim b ≠ [] ∨ polyTrim a ≠ [] := by
    by_cases ha : polyTrim a = []
    · by_cases hb : polyTrim b = []
      · exfalso
        have hbez := (polyExtGcd_spec a b).1
        change polyAdd _ _ = polyTrim (polyGcd a b) at hbez
        rw [h, ← polyMul_trim_right _ a, ha, ← polyMul_trim_right _ b, hb,
          polyMul_zero_right, polyMul_zero_right, polyAdd_zero] at hbez
        simp [polyTrim] at hbez
      · exact Or.inl hb
    · exact Or.inr ha
  apply polyDivides_one_of_monic (polyGcd_isMonic hne)
  have h1tr : polyTrim ([1] : Poly F) = [1] := by simp [polyTrim, one_ne_zero]
  rw [← polyDivides_trim_right, h1tr, ← h, polyDivides_trim_right]
  exact poly_dvd_gcd (polyGcd_dvd_right b a) (polyGcd_dvd_left b a)

private theorem polyCoprime_sq_sq {F : Type} [Field F] [DecidableEq F] {a b : Poly F}
    (h : polyTrim (polyGcd a b) = [1]) :
    polyTrim (polyGcd (polyMul a a) (polyMul b b)) = [1] := by
  have h1 : polyTrim (polyGcd a (polyMul b b)) = [1] := polyCoprime_mul_right h h
  exact polyCoprime_comm (polyCoprime_mul_right (polyCoprime_comm h1) (polyCoprime_comm h1))

private theorem sqfree_split_unique {F : Type} [Field F] [DecidableEq F]
    {g1 g2 h1 h2 : Poly F}
    (_hg1m : PolyIsMonic g1) (_hg2m : PolyIsMonic g2)
    (hg1s : PolyIsSquarefree g1) (hg2s : PolyIsSquarefree g2)
    (hh1m : PolyIsMonic h1) (hh2m : PolyIsMonic h2)
    (heq : polyMul g1 (polyMul h1 h1) = polyMul g2 (polyMul h2 h2)) :
    polyTrim g1 = polyTrim g2 ∧ polyTrim h1 = polyTrim h2 := by
  let d := polyGcd h1 h2
  have hh1_ne : polyTrim h1 ≠ [] := (polyLen_pos_iff h1).mp hh1m.1
  have hh2_ne : polyTrim h2 ≠ [] := (polyLen_pos_iff h2).mp hh2m.1
  have hdm : PolyIsMonic d := polyGcd_isMonic (Or.inl hh1_ne)
  have hd_ne : polyTrim d ≠ [] := (polyLen_pos_iff d).mp hdm.1
  obtain ⟨a1, ha1⟩ := polyGcd_dvd_left h1 h2
  obtain ⟨a2, ha2⟩ := polyGcd_dvd_right h1 h2
  have ha1m : PolyIsMonic a1 := by
    have ha1_ne : polyTrim a1 ≠ [] := by
      intro h0; rw [← polyMul_trim_right, h0, polyMul_zero_right] at ha1; exact hh1_ne ha1.symm
    refine ⟨(polyLen_pos_iff a1).mpr ha1_ne, ?_⟩
    have hlead := polyLead_mul hdm.1 ((polyLen_pos_iff a1).mpr ha1_ne)
    rw [ha1, hdm.2, one_mul] at hlead
    have hlt : polyLead (polyTrim h1) = polyLead h1 := by
      unfold polyLead polyLen; rw [polyTrim_idemp]
    rw [hlt, hh1m.2] at hlead
    exact hlead.symm
  have ha2m : PolyIsMonic a2 := by
    have ha2_ne : polyTrim a2 ≠ [] := by
      intro h0; rw [← polyMul_trim_right, h0, polyMul_zero_right] at ha2; exact hh2_ne ha2.symm
    refine ⟨(polyLen_pos_iff a2).mpr ha2_ne, ?_⟩
    have hlead := polyLead_mul hdm.1 ((polyLen_pos_iff a2).mpr ha2_ne)
    rw [ha2, hdm.2, one_mul] at hlead
    have hlt : polyLead (polyTrim h2) = polyLead h2 := by
      unfold polyLead polyLen; rw [polyTrim_idemp]
    rw [hlt, hh2m.2] at hlead
    exact hlead.symm
  have hcop : polyTrim (polyGcd a1 a2) = [1] := by
    have hgm : PolyIsMonic (polyGcd a1 a2) := polyGcd_isMonic (Or.inl ((polyLen_pos_iff a1).mp ha1m.1))
    apply polyDivides_one_of_monic hgm
    obtain ⟨u1, hu1⟩ := polyGcd_dvd_left a1 a2
    obtain ⟨u2, hu2⟩ := polyGcd_dvd_right a1 a2
    have hd_mul_g : polyDivides (polyMul d (polyGcd a1 a2)) d := by
      apply poly_dvd_gcd
      · refine ⟨u1, ?_⟩; rw [polyMul_assoc, hu1, polyMul_trim_right, ha1]
      · refine ⟨u2, ?_⟩; rw [polyMul_assoc, hu2, polyMul_trim_right, ha2]
    rcases hd_mul_g with ⟨w, hw⟩
    refine ⟨w, ?_⟩
    have hcancel : polyMul d (polyMul (polyGcd a1 a2) w) = polyMul d [1] := by
      rw [← polyMul_assoc, hw, polyMul_one_right]
    have htr := polyMul_left_cancel hd_ne hcancel
    rw [polyTrim_polyMul] at htr
    exact htr
  have hred : polyMul g1 (polyMul a1 a1) = polyMul g2 (polyMul a2 a2) := by
    have hdd_ne : polyTrim (polyMul d d) ≠ [] := by
      rw [polyTrim_polyMul]
      intro h0
      rcases (polyMul_eq_nil_iff d d).mp h0 with h | h <;> exact hd_ne h
    have hcancel : polyMul (polyMul d d) (polyMul g1 (polyMul a1 a1)) =
        polyMul (polyMul d d) (polyMul g2 (polyMul a2 a2)) := by
      have hL : polyMul (polyMul d d) (polyMul g1 (polyMul a1 a1)) = polyMul g1 (polyMul h1 h1) := by
        rw [← polyMul_trim_left h1 h1, ← polyMul_trim_right (polyTrim h1) h1, ← ha1]
        rw [← polyMul_assoc, polyMul_comm (polyMul d d) g1, polyMul_assoc g1 (polyMul d d)]
        congr 1
        rw [polyMul_assoc d d, ← polyMul_assoc d a1 a1, polyMul_comm d a1,
          polyMul_assoc a1 d a1, ← polyMul_assoc d a1 (polyMul d a1), polyMul_comm d a1]
      have hR : polyMul (polyMul d d) (polyMul g2 (polyMul a2 a2)) = polyMul g2 (polyMul h2 h2) := by
        rw [← polyMul_trim_left h2 h2, ← polyMul_trim_right (polyTrim h2) h2, ← ha2]
        rw [← polyMul_assoc, polyMul_comm (polyMul d d) g2, polyMul_assoc g2 (polyMul d d)]
        congr 1
        rw [polyMul_assoc d d, ← polyMul_assoc d a2 a2, polyMul_comm d a2,
          polyMul_assoc a2 d a2, ← polyMul_assoc d a2 (polyMul d a2), polyMul_comm d a2]
      rw [hL, hR, heq]
    have htr := polyMul_left_cancel hdd_ne hcancel
    rwa [polyTrim_polyMul, polyTrim_polyMul] at htr
  have hcop2 := polyCoprime_sq_sq hcop
  have ha1_dvd_g2 : polyDivides (polyMul a1 a1) g2 := by
    apply poly_dvd_mul_of_coprime hcop2
    rw [polyMul_comm (polyMul a2 a2) g2, ← hred, polyMul_comm g1 (polyMul a1 a1)]
    exact polyDivides_mul_right (polyDivides_refl _) g1
  have ha2_dvd_g1 : polyDivides (polyMul a2 a2) g1 := by
    apply poly_dvd_mul_of_coprime (polyCoprime_comm hcop2)
    rw [polyMul_comm (polyMul a1 a1) g1, hred, polyMul_comm g2 (polyMul a2 a2)]
    exact polyDivides_mul_right (polyDivides_refl _) g2
  have ha1_one : polyTrim a1 = [1] := by
    apply polyIsMonic_eq_one_of_len_le_one ha1m
    by_cases hlen : polyLen a1 ≤ 1
    · exact hlen
    · rcases ha1_dvd_g2 with ⟨r, hr⟩
      exact absurd hr (hg2s a1 r (by omega))
  have ha2_one : polyTrim a2 = [1] := by
    apply polyIsMonic_eq_one_of_len_le_one ha2m
    by_cases hlen : polyLen a2 ≤ 1
    · exact hlen
    · rcases ha2_dvd_g1 with ⟨r, hr⟩
      exact absurd hr (hg1s a2 r (by omega))
  have hh_eq : polyTrim h1 = polyTrim h2 := by
    rw [← ha1, ← ha2, ← polyMul_trim_right d a1, ha1_one, ← polyMul_trim_right d a2, ha2_one]
  have hg_eq : polyTrim g1 = polyTrim g2 := by
    rw [← polyMul_trim_left a1 a1, ← polyMul_trim_right (polyTrim a1) a1, ha1_one,
      ← polyMul_trim_left a2 a2, ← polyMul_trim_right (polyTrim a2) a2, ha2_one,
      polyMul_one_left, polyMul_trim_right, polyMul_trim_right, polyMul_one_right, polyMul_one_right] at hred
    exact hred
  exact ⟨hg_eq, hh_eq⟩

/-! ## Section 5C: Decidable Squarefree Test, Constructive `g · h^2` Split & Fulman–Guralnick -/

private def findFin : ∀ {n : Nat}, (Fin n → Bool) → Option (Fin n)
  | 0, _ => none
  | n + 1, f =>
      if f ⟨0, Nat.zero_lt_succ n⟩ then some ⟨0, Nat.zero_lt_succ n⟩
      else match findFin (fun i : Fin n => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) with
        | none => none
        | some i => some ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

private theorem findFin_some_spec {n : Nat} {f : Fin n → Bool} {i : Fin n}
    (h : findFin f = some i) : f i = true := by
  induction n with
  | zero => simp [findFin] at h
  | succ n ih =>
    simp only [findFin] at h
    cases h0 : f ⟨0, Nat.zero_lt_succ n⟩
    · rw [h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : findFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | none => rw [hrec] at h; cases h
      | some j =>
        rw [hrec] at h
        injection h with hj
        subst hj
        exact ih hrec
    · rw [h0] at h
      simp only [↓reduceIte] at h
      injection h with hi
      subst hi
      exact h0

private theorem findFin_none_spec {n : Nat} {f : Fin n → Bool}
    (h : findFin f = none) : ∀ i : Fin n, f i = false := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [findFin] at h
    cases h0 : f ⟨0, Nat.zero_lt_succ n⟩
    · rw [h0] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hrec : findFin (fun j : Fin n => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) with
      | none =>
        intro i
        match i with
        | ⟨0, _⟩ => exact h0
        | ⟨k + 1, hk⟩ => exact ih hrec ⟨k, Nat.lt_of_succ_lt_succ hk⟩
      | some j =>
        rw [hrec] at h; cases h
    · rw [h0] at h; simp only [↓reduceIte] at h; cases h

private def findSqFactorDeg {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (d : Nat) (f : Poly F) : Option (Poly F) :=
  match findFin (fun idx : Fin (q ^ d) =>
      let p := monicPoly ((vecBij e d).invFun idx)
      decide (polyMod f (polyMul p p) = [])) with
  | none => none
  | some idx => some (monicPoly ((vecBij e d).invFun idx))

private def findSqFactorAux {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (f : Poly F) : Nat → Option (Poly F)
  | 0 => none
  | k + 1 =>
      match findSqFactorDeg e (k + 1) f with
      | some p => some p
      | none => findSqFactorAux e f k

private def findSqFactor {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (n : Nat) (f : Poly F) : Option (Poly F) :=
  findSqFactorAux e f (n / 2)

private def isSqfreeVec {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (n : Nat) (c : Fin n → F) : Bool :=
  (findSqFactor e n (monicPoly c)).isNone

private theorem findSqFactorDeg_some_spec {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (d : Nat) (f : Poly F) {p : Poly F}
    (h : findSqFactorDeg e d f = some p) :
    PolyIsMonic p ∧ polyLen p = d + 1 ∧ polyDivides (polyMul p p) f := by
  unfold findSqFactorDeg at h
  cases hf : findFin (fun idx : Fin (q ^ d) =>
      let p := monicPoly ((vecBij e d).invFun idx)
      decide (polyMod f (polyMul p p) = [])) with
  | none => rw [hf] at h; cases h
  | some idx =>
    rw [hf] at h
    injection h with hp
    subst hp
    have hmod := of_decide_eq_true (findFin_some_spec hf)
    have hmon := polyIsMonic_monicPoly ((vecBij e d).invFun idx)
    have hmon2 := polyIsMonic_mul hmon hmon
    have hne2 : polyTrim (polyMul (monicPoly ((vecBij e d).invFun idx))
        (monicPoly ((vecBij e d).invFun idx))) ≠ [] := (polyLen_pos_iff _).mp hmon2.1
    exact ⟨hmon, polyLen_monicPoly _, (polyDivides_iff_mod_nil hne2).mpr hmod⟩

private theorem findSqFactorAux_some_spec {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (f : Poly F) (m : Nat) {p : Poly F}
    (h : findSqFactorAux e f m = some p) :
    PolyIsMonic p ∧ 2 ≤ polyLen p ∧ polyLen p ≤ m + 1 ∧ polyDivides (polyMul p p) f := by
  induction m with
  | zero => simp [findSqFactorAux] at h
  | succ m ih =>
    simp only [findSqFactorAux] at h
    cases hd : findSqFactorDeg e (m + 1) f with
    | some p' =>
      rw [hd] at h
      injection h with hp
      subst hp
      obtain ⟨hm, hlen, hdvd⟩ := findSqFactorDeg_some_spec e (m + 1) f hd
      exact ⟨hm, by omega, by omega, hdvd⟩
    | none =>
      rw [hd] at h
      obtain ⟨hm, hge, hle, hdvd⟩ := ih h
      exact ⟨hm, hge, by omega, hdvd⟩

private theorem findSqFactorAux_none_spec {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (f : Poly F) (m : Nat)
    (h : findSqFactorAux e f m = none) :
    ∀ (d : Nat), 1 ≤ d → d ≤ m → ∀ (v : Fin d → F),
      polyMod f (polyMul (monicPoly v) (monicPoly v)) ≠ [] := by
  induction m with
  | zero => intro d hd hle; omega
  | succ m ih =>
    simp only [findSqFactorAux] at h
    cases hd : findSqFactorDeg e (m + 1) f with
    | some p' => rw [hd] at h; cases h
    | none =>
      rw [hd] at h
      intro d hd1 hdm v
      by_cases heq : d = m + 1
      · subst heq
        unfold findSqFactorDeg at hd
        cases hf : findFin (fun idx : Fin (q ^ (m + 1)) =>
            let p := monicPoly ((vecBij e (m + 1)).invFun idx)
            decide (polyMod f (polyMul p p) = [])) with
        | some idx => rw [hf] at hd; cases hd
        | none =>
          have hall := findFin_none_spec hf ((vecBij e (m + 1)).toFun v)
          rw [(vecBij e (m + 1)).left_inv] at hall
          intro hmod
          rw [decide_eq_true hmod] at hall
          exact absurd hall.symm Bool.false_ne_true
      · exact ih h d hd1 (by omega) v

private theorem findSqFactor_none_iff_sqfree {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) {f : Poly F} (hf : PolyIsMonic f) :
    findSqFactor e (polyLen f - 1) f = none ↔ PolyIsSquarefree f := by
  unfold findSqFactor
  constructor
  · intro hnone p r hp2 hmul
    have hp_ne : polyTrim p ≠ [] := (polyLen_pos_iff p).mp (by omega)
    let p' := polyNormalize p
    have hp'm : PolyIsMonic p' := polyIsMonic_normalize hp_ne
    have hp'len : polyLen p' = polyLen p := polyLen_normalize p
    have hdvd : polyDivides (polyMul p' p') f := by
      have h1 : polyDivides (polyMul p p) f := ⟨r, hmul⟩
      have hscale : polyMul p' p' = polyScale ((polyLead p)⁻¹ * (polyLead p)⁻¹) (polyMul p p) := by
        dsimp only [p', polyNormalize]
        rw [if_neg hp_ne, polyMul_scale_left, polyMul_scale_right]
        exact poly_eq_of_trimmed (polyTrim_polyScale _ _) (polyTrim_polyScale _ _) (fun k => by
          rw [polyCoeff_scale, polyCoeff_scale, polyCoeff_scale, mul_assoc])
      rcases h1 with ⟨r', hr'⟩
      refine ⟨polyScale (polyLead p * polyLead p) r', ?_⟩
      rw [hscale, polyMul_scale_left, polyMul_scale_right]
      have hlb : polyLead p ≠ 0 := polyLead_ne_zero hp_ne
      have hinv : ((polyLead p)⁻¹ * (polyLead p)⁻¹) * (polyLead p * polyLead p) = 1 := by
        rw [mul_assoc, ← mul_assoc (polyLead p)⁻¹ (polyLead p), inv_mul_cancel₀ hlb, one_mul,
          inv_mul_cancel₀ hlb]
      have hcancel : polyScale ((polyLead p)⁻¹ * (polyLead p)⁻¹)
          (polyScale (polyLead p * polyLead p) (polyMul (polyMul p p) r')) = polyMul (polyMul p p) r' :=
        poly_eq_of_trimmed (polyTrim_polyScale _ _) (polyTrim_polyMul _ _) (fun k => by
          rw [polyCoeff_scale, polyCoeff_scale, ← mul_assoc, hinv, one_mul])
      rw [hcancel, hr']
    rcases hdvd with ⟨q', hq'⟩
    have hf_ne : polyTrim f ≠ [] := (polyLen_pos_iff f).mp hf.1
    have hq'_ne : polyTrim q' ≠ [] := by
      intro h0; rw [← polyMul_trim_right, h0, polyMul_zero_right] at hq'; exact hf_ne hq'.symm
    have hp'2m : PolyIsMonic (polyMul p' p') := polyIsMonic_mul hp'm hp'm
    have hlen_f : polyLen f = polyLen (polyMul (polyMul p' p') q') := by
      unfold polyLen; rw [hq', polyTrim_idemp]
    have hlen_mul := polyLen_mul hp'2m.1 ((polyLen_pos_iff q').mpr hq'_ne)
    have hlen_p'2 := polyLen_mul hp'm.1 hp'm.1
    have hq'_pos := (polyLen_pos_iff q').mpr hq'_ne
    let d := polyLen p' - 1
    have hd1 : 1 ≤ d := by omega
    have hdm : d ≤ (polyLen f - 1) / 2 := by omega
    let v : Fin d → F := fun i => polyCoeff p' i.val
    have hv : polyTrim p' = monicPoly v := polyIsMonic_eq_monicPoly hp'm
    have hdvd_v : polyDivides (polyMul (monicPoly v) (monicPoly v)) f := by
      refine ⟨q', ?_⟩
      rw [← hv, polyMul_trim_left, polyMul_trim_right, hq']
    have hv2_ne : polyTrim (polyMul (monicPoly v) (monicPoly v)) ≠ [] :=
      (polyLen_pos_iff _).mp (polyIsMonic_mul (polyIsMonic_monicPoly v) (polyIsMonic_monicPoly v)).1
    have hmod0 : polyMod f (polyMul (monicPoly v) (monicPoly v)) = [] :=
      (polyDivides_iff_mod_nil hv2_ne).mp hdvd_v
    exact findSqFactorAux_none_spec e f ((polyLen f - 1) / 2) hnone d hd1 hdm v hmod0
  · intro hsq
    cases hres : findSqFactorAux e f ((polyLen f - 1) / 2) with
    | none => rfl
    | some p =>
      obtain ⟨_, hp2, _, r, hr⟩ := findSqFactorAux_some_spec e f _ hres
      exact absurd hr (hsq p r hp2)

private theorem isSqfreeVec_iff {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (n : Nat) (c : Fin n → F) :
    isSqfreeVec e n c = true ↔ PolyIsSquarefree (monicPoly c) := by
  unfold isSqfreeVec
  rw [Option.isNone_iff_eq_none]
  have hfind := findSqFactor_none_iff_sqfree e (polyIsMonic_monicPoly c)
  rw [polyLen_monicPoly, Nat.add_sub_cancel] at hfind
  exact hfind

private def sqfreeSplitFuel {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) : Nat → Poly F → Poly F × Poly F
  | 0, f => (polyTrim f, [1])
  | fuel + 1, f =>
      match findSqFactor e (polyLen f - 1) f with
      | none => (polyTrim f, [1])
      | some p =>
          let (g, h') := sqfreeSplitFuel e fuel (polyDiv f (polyMul p p))
          (g, polyMul p h')

private def sqfreeSplit {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (f : Poly F) : Poly F × Poly F :=
  sqfreeSplitFuel e (polyLen f) f

private theorem sqfreeSplitFuel_spec {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) :
    ∀ (fuel : Nat) (f : Poly F), PolyIsMonic f → polyLen f ≤ fuel →
      let (g, h) := sqfreeSplitFuel e fuel f
      PolyIsMonic g ∧ PolyIsSquarefree g ∧ PolyIsMonic h ∧
      polyMul g (polyMul h h) = polyTrim f
  | 0, f, hf, hle => by have := hf.1; omega
  | fuel + 1, f, hf, hle => by
    simp only [sqfreeSplitFuel]
    cases hfind : findSqFactor e (polyLen f - 1) f with
    | none =>
      have hsq : PolyIsSquarefree f := (findSqFactor_none_iff_sqfree e hf).mp hfind
      have htrm : PolyIsMonic (polyTrim f) := by
        refine ⟨?_, ?_⟩
        · unfold polyLen; rw [polyTrim_idemp]; exact hf.1
        · unfold polyLead polyLen; rw [polyTrim_idemp]; exact hf.2
      have hsqtr : PolyIsSquarefree (polyTrim f) := fun p r hp2 h => by
        rw [polyTrim_idemp] at h; exact hsq p r hp2 h
      refine ⟨htrm, hsqtr, polyIsMonic_one, ?_⟩
      rw [polyMul_one_left, polyMul_trim_right, polyMul_one_right, polyTrim_idemp]
    | some p =>
      obtain ⟨hpm, hp2, _, hdvd⟩ := findSqFactorAux_some_spec e f _ hfind
      have hp2m : PolyIsMonic (polyMul p p) := polyIsMonic_mul hpm hpm
      have hp2_ne : polyTrim (polyMul p p) ≠ [] := (polyLen_pos_iff _).mp hp2m.1
      have hmod0 : polyMod f (polyMul p p) = [] := (polyDivides_iff_mod_nil hp2_ne).mp hdvd
      let f' := polyDiv f (polyMul p p)
      have hf'_mul : polyMul f' (polyMul p p) = polyTrim f := by
        have hdm := (polyDivMod_spec f (polyMul p p)).1
        rw [hmod0, polyAdd_zero, polyTrim_polyMul] at hdm
        exact hdm
      have hf'_ne : polyTrim f' ≠ [] := by
        intro h0
        rw [← polyMul_trim_left, h0, polyMul_zero_left] at hf'_mul
        exact (polyLen_pos_iff f).mp hf.1 hf'_mul.symm
      have hf'_pos : 0 < polyLen f' := (polyLen_pos_iff f').mpr hf'_ne
      have hf'm : PolyIsMonic f' := by
        refine ⟨hf'_pos, ?_⟩
        have hlead := polyLead_mul hf'_pos hp2m.1
        rw [hf'_mul, hp2m.2, mul_one] at hlead
        have hlt : polyLead (polyTrim f) = polyLead f := by
          unfold polyLead polyLen; rw [polyTrim_idemp]
        rw [hlt, hf.2] at hlead
        exact hlead.symm
      have hf'_len : polyLen f' < polyLen f := by
        have hlen_f : polyLen f = polyLen (polyMul f' (polyMul p p)) := by
          unfold polyLen; rw [hf'_mul, polyTrim_idemp]
        have h1 := polyLen_mul hf'_pos hp2m.1
        have h2 := polyLen_mul hpm.1 hpm.1
        omega
      have ih := sqfreeSplitFuel_spec e fuel f' hf'm (by omega)
      dsimp only at ih ⊢
      obtain ⟨hgm, hgs, hh'm, hrec⟩ := ih
      refine ⟨hgm, hgs, polyIsMonic_mul hpm hh'm, ?_⟩
      have hsq_eq : polyMul (polyMul p (sqfreeSplitFuel e fuel f').2)
          (polyMul p (sqfreeSplitFuel e fuel f').2) =
          polyMul (polyMul (sqfreeSplitFuel e fuel f').2 (sqfreeSplitFuel e fuel f').2)
            (polyMul p p) := by
        rw [polyMul_assoc p, ← polyMul_assoc (sqfreeSplitFuel e fuel f').2 p,
          polyMul_comm (sqfreeSplitFuel e fuel f').2 p,
          polyMul_assoc p (sqfreeSplitFuel e fuel f').2,
          ← polyMul_assoc p p, polyMul_comm (polyMul p p)]
      rw [hsq_eq, ← polyMul_assoc, hrec, polyMul_trim_left, hf'_mul]

private theorem sqfreeSplit_spec {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) {f : Poly F} (hf : PolyIsMonic f) :
    PolyIsMonic (sqfreeSplit e f).1 ∧
    PolyIsSquarefree (sqfreeSplit e f).1 ∧
    PolyIsMonic (sqfreeSplit e f).2 ∧
    polyMul (sqfreeSplit e f).1 (polyMul (sqfreeSplit e f).2 (sqfreeSplit e f).2) = polyTrim f ∧
    (polyLen (sqfreeSplit e f).1 - 1) + 2 * (polyLen (sqfreeSplit e f).2 - 1) = polyLen f - 1 := by
  have hfuel : PolyIsMonic (sqfreeSplit e f).1 ∧
      PolyIsSquarefree (sqfreeSplit e f).1 ∧
      PolyIsMonic (sqfreeSplit e f).2 ∧
      polyMul (sqfreeSplit e f).1 (polyMul (sqfreeSplit e f).2 (sqfreeSplit e f).2) = polyTrim f :=
    sqfreeSplitFuel_spec e (polyLen f) f hf (Nat.le_refl _)
  obtain ⟨hgm, hgs, hhm, hmul⟩ := hfuel
  refine ⟨hgm, hgs, hhm, hmul, ?_⟩
  have hlen_f : polyLen f = polyLen (polyMul (sqfreeSplit e f).1
      (polyMul (sqfreeSplit e f).2 (sqfreeSplit e f).2)) := by
    unfold polyLen; rw [hmul, polyTrim_idemp]
  have hh2m := polyIsMonic_mul hhm hhm
  have h1 := polyLen_mul hgm.1 hh2m.1
  have h2 := polyLen_mul hhm.1 hhm.1
  have hg1 := hgm.1
  have hh1 := hhm.1
  omega

private def prodBij {α β : Type} {n m : Nat} (eA : FinBij α n) (eB : FinBij β m) :
    FinBij (α × β) (n * m) where
  toFun p :=
    ⟨(eA.toFun p.1).val * m + (eB.toFun p.2).val, by
      calc (eA.toFun p.1).val * m + (eB.toFun p.2).val
          < (eA.toFun p.1).val * m + m := Nat.add_lt_add_left (eB.toFun p.2).isLt _
        _ = ((eA.toFun p.1).val + 1) * m := (Nat.succ_mul _ m).symm
        _ ≤ n * m := Nat.mul_le_mul_right m (eA.toFun p.1).isLt⟩
  invFun idx :=
    have hm0 : 0 < m := by
      cases m with
      | zero =>
        have hlt : idx.val < 0 := by simpa [Nat.mul_zero] using idx.isLt
        exact absurd hlt (Nat.not_lt_zero _)
      | succ k => exact Nat.zero_lt_succ k
    have hdiv : idx.val / m < n :=
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm n m))
    (eA.invFun ⟨idx.val / m, hdiv⟩, eB.invFun ⟨idx.val % m, Nat.mod_lt _ hm0⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    have hb := (eB.toFun b).isLt
    have hm0 : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
    have hcomm : (eA.toFun a).val * m + (eB.toFun b).val =
        (eB.toFun b).val + m * (eA.toFun a).val := by rw [Nat.add_comm, Nat.mul_comm]
    have hdiv : ((eA.toFun a).val * m + (eB.toFun b).val) / m = (eA.toFun a).val := by
      rw [hcomm, Nat.add_mul_div_left _ _ hm0, Nat.div_eq_of_lt hb, Nat.zero_add]
    have hmod : ((eA.toFun a).val * m + (eB.toFun b).val) % m = (eB.toFun b).val := by
      rw [hcomm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
    dsimp only
    congr 1
    · have hfin : ∀ h, (⟨((eA.toFun a).val * m + (eB.toFun b).val) / m, h⟩ : Fin n) = eA.toFun a :=
        fun _ => Fin.ext hdiv
      rw [hfin, eA.left_inv]
    · have hfin : ∀ h, (⟨((eA.toFun a).val * m + (eB.toFun b).val) % m, h⟩ : Fin m) = eB.toFun b :=
        fun _ => Fin.ext hmod
      rw [hfin, eB.left_inv]
  right_inv idx := by
    apply Fin.ext
    dsimp only
    rw [eA.right_inv, eB.right_inv]
    dsimp only
    rw [Nat.mul_comm]
    exact Nat.div_add_mod idx.val m

private theorem cardPred_prod_fst {α β : Type} {n m : Nat}
    (eA : FinBij α n) (eB : FinBij β m) (P : α → Bool) :
    cardPred (prodBij eA eB) (fun p => P p.1) = cardPred eA P * m := by
  rw [cardPred, countFin_eq_sumFinNat, sumFinNat_prod_idx]
  have hbound : ∀ (i : Fin n) (j : Fin m), i.val * m + j.val < n * m := fun i j => by
    calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
      _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
      _ ≤ n * m := Nat.mul_le_mul_right m i.isLt
  have hc : sumFinNat (fun i : Fin n => sumFinNat (fun j : Fin m =>
      if P ((prodBij eA eB).invFun ⟨i.val * m + j.val, hbound i j⟩).1 then 1 else 0)) =
      sumFinNat (fun i : Fin n => (if P (eA.invFun i) then 1 else 0) * m) := by
    apply sumFinNat_congr
    intro i
    have hinner : sumFinNat (fun j : Fin m =>
        if P ((prodBij eA eB).invFun ⟨i.val * m + j.val, hbound i j⟩).1 then 1 else 0) =
        sumFinNat (fun _ : Fin m => if P (eA.invFun i) then 1 else 0) := by
      apply sumFinNat_congr
      intro j
      have hinv : (prodBij eA eB).invFun ⟨i.val * m + j.val, by
          calc i.val * m + j.val < i.val * m + m := Nat.add_lt_add_left j.isLt _
            _ = (i.val + 1) * m := (Nat.succ_mul i.val m).symm
            _ ≤ n * m := Nat.mul_le_mul_right m i.isLt⟩ = (eA.invFun i, eB.invFun j) := by
        have hto : ∀ h, (prodBij eA eB).toFun (eA.invFun i, eB.invFun j) = ⟨i.val * m + j.val, h⟩ :=
          fun _ => Fin.ext (by dsimp [prodBij]; rw [eA.right_inv, eB.right_inv])
        rw [← hto, (prodBij eA eB).left_inv]
      rw [hinv]
    rw [hinner, sumFinNat_const, Nat.mul_comm]
  rw [hc, sumFinNat_mul_right, ← countFin_eq_sumFinNat]
  rfl

private theorem sqfree_master_eq {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (n : Nat) :
    q ^ n = sumFinNat (fun k : Fin (n / 2 + 1) =>
      cardPred (vecBij e (n - 2 * k.val)) (isSqfreeVec e (n - 2 * k.val)) * q ^ k.val) := by
  let degH : Fin (q ^ n) → Fin (n / 2 + 1) := fun idx =>
    let c := (vecBij e n).invFun idx
    let sp := sqfreeSplit e (monicPoly c)
    ⟨polyLen sp.2 - 1, by
      have hspec := (sqfreeSplit_spec e (polyIsMonic_monicPoly c)).2.2.2.2
      rw [polyLen_monicPoly] at hspec
      dsimp only [sp]
      omega⟩
  have hfib : q ^ n = sumFinNat (fun k : Fin (n / 2 + 1) =>
      cardPred (vecBij e n) (fun c => decide (polyLen (sqfreeSplit e (monicPoly c)).2 - 1 = k.val))) := by
    calc q ^ n = sumFinNat (fun _ : Fin (q ^ n) => 1) := by
          simpa using (sumFinNat_const (n := q ^ n) 1).symm
      _ = sumFinNat (fun k : Fin (n / 2 + 1) =>
          sumFinNat (fun idx : Fin (q ^ n) => if degH idx = k then 1 else 0)) :=
          sumFinNat_fiber degH (fun _ => 1)
      _ = _ := by
          apply sumFinNat_congr
          intro k
          rw [cardPred, countFin_eq_sumFinNat]
          apply sumFinNat_congr
          intro idx
          have hiff : degH idx = k ↔ polyLen (sqfreeSplit e (monicPoly ((vecBij e n).invFun idx))).2 - 1 = k.val := by
            constructor
            · intro h; exact congrArg Fin.val h
            · intro h; exact Fin.ext h
          by_cases h : degH idx = k
          · simp [h, hiff.mp h]
          · have hne : polyLen (sqfreeSplit e (monicPoly ((vecBij e n).invFun idx))).2 - 1 ≠ k.val :=
              fun h' => h (hiff.mpr h')
            simp [h, hne]
  rw [hfib]
  apply sumFinNat_congr
  intro k
  have hk2 : 2 * k.val ≤ n := by have := k.isLt; omega
  rw [← cardPred_prod_fst (vecBij e (n - 2 * k.val)) (vecBij e k.val) (isSqfreeVec e (n - 2 * k.val))]
  symm
  let toF : (Fin (n - 2 * k.val) → F) × (Fin k.val → F) → (Fin n → F) := fun p i =>
    polyCoeff (polyMul (monicPoly p.1) (polyMul (monicPoly p.2) (monicPoly p.2))) i.val
  let invF : (Fin n → F) → (Fin (n - 2 * k.val) → F) × (Fin k.val → F) := fun c =>
    let sp := sqfreeSplit e (monicPoly c)
    (fun i => polyCoeff sp.1 i.val, fun i => polyCoeff sp.2 i.val)
  have hto_poly : ∀ (p : (Fin (n - 2 * k.val) → F) × (Fin k.val → F)),
      monicPoly (toF p) = polyMul (monicPoly p.1) (polyMul (monicPoly p.2) (monicPoly p.2)) := by
    intro p
    have hm1 := polyIsMonic_monicPoly p.1
    have hm2 := polyIsMonic_monicPoly p.2
    have hm := polyIsMonic_mul hm1 (polyIsMonic_mul hm2 hm2)
    have hlen : polyLen (polyMul (monicPoly p.1) (polyMul (monicPoly p.2) (monicPoly p.2))) = n + 1 := by
      have h1 := polyLen_mul hm1.1 (polyIsMonic_mul hm2 hm2).1
      have h2 := polyLen_mul hm2.1 hm2.1
      rw [polyLen_monicPoly] at h1
      rw [polyLen_monicPoly] at h2
      omega
    exact poly_eq_of_trimmed (polyTrim_monicPoly _) (polyTrim_polyMul _ _) (fun m => by
      rw [polyCoeff_monicPoly]
      by_cases hmn : m < n
      · rw [dif_pos hmn]
      · rw [dif_neg hmn]
        by_cases heq : m = n
        · rw [if_pos heq, heq]
          have hlead := hm.2
          unfold polyLead at hlead
          rw [polyCoeff_trim, hlen, Nat.add_sub_cancel] at hlead
          exact hlead.symm
        · rw [if_neg heq]
          exact (polyCoeff_eq_zero_of_ge_len _ (by omega)).symm)
  apply cardPred_bij (prodBij (vecBij e (n - 2 * k.val)) (vecBij e k.val)) (vecBij e n)
    (fun p => isSqfreeVec e (n - 2 * k.val) p.1)
    (fun c => decide (polyLen (sqfreeSplit e (monicPoly c)).2 - 1 = k.val))
    toF invF
  · intro p hp
    have hsq1 : PolyIsSquarefree (monicPoly p.1) := (isSqfreeVec_iff e _ p.1).mp hp
    have hspec := sqfreeSplit_spec e (polyIsMonic_monicPoly (toF p))
    obtain ⟨hgm, hgs, hhm, hmul, _⟩ := hspec
    have hmul' : polyMul (sqfreeSplit e (monicPoly (toF p))).1
        (polyMul (sqfreeSplit e (monicPoly (toF p))).2 (sqfreeSplit e (monicPoly (toF p))).2) =
        polyMul (monicPoly p.1) (polyMul (monicPoly p.2) (monicPoly p.2)) :=
      hmul.trans (by rw [hto_poly p, polyTrim_polyMul])
    have huniq := sqfree_split_unique hgm (polyIsMonic_monicPoly p.1) hgs hsq1
      hhm (polyIsMonic_monicPoly p.2) hmul'
    have hlen_h : polyLen (sqfreeSplit e (monicPoly (toF p))).2 = k.val + 1 := by
      unfold polyLen
      rw [huniq.2, polyTrim_monicPoly]
      have := polyLen_monicPoly p.2
      unfold polyLen at this
      rwa [polyTrim_monicPoly] at this
    exact decide_eq_true (by omega)
  · intro c hc
    have hkh := of_decide_eq_true hc
    have hspec := sqfreeSplit_spec e (polyIsMonic_monicPoly c)
    obtain ⟨hgm, hgs, _, _, hdeg⟩ := hspec
    rw [polyLen_monicPoly] at hdeg
    have hlen_g : polyLen (sqfreeSplit e (monicPoly c)).1 - 1 = n - 2 * k.val := by omega
    rw [isSqfreeVec_iff]
    have hg_eq : monicPoly (invF c).1 = polyTrim (sqfreeSplit e (monicPoly c)).1 := by
      have h1 := polyIsMonic_eq_monicPoly hgm
      rw [← polyTrim_monicPoly, polyTrim_eq_iff]
      intro m
      rw [← polyCoeff_trim (sqfreeSplit e (monicPoly c)).1 m, h1,
        polyCoeff_monicPoly, polyCoeff_monicPoly]
      by_cases hm : m < n - 2 * k.val
      · rw [dif_pos hm, dif_pos (by omega)]
      · rw [dif_neg hm, dif_neg (by omega)]
        by_cases heq : m = n - 2 * k.val
        · rw [if_pos heq, if_pos (by omega)]
        · rw [if_neg heq, if_neg (by omega)]
    rw [hg_eq]
    intro p r hp2 hmul
    rw [polyTrim_idemp] at hmul
    exact hgs p r hp2 hmul
  · intro p hp
    have hsq1 : PolyIsSquarefree (monicPoly p.1) := (isSqfreeVec_iff e _ p.1).mp hp
    have hspec := sqfreeSplit_spec e (polyIsMonic_monicPoly (toF p))
    obtain ⟨hgm, hgs, hhm, hmul, _⟩ := hspec
    have hmul' : polyMul (sqfreeSplit e (monicPoly (toF p))).1
        (polyMul (sqfreeSplit e (monicPoly (toF p))).2 (sqfreeSplit e (monicPoly (toF p))).2) =
        polyMul (monicPoly p.1) (polyMul (monicPoly p.2) (monicPoly p.2)) :=
      hmul.trans (by rw [hto_poly p, polyTrim_polyMul])
    have huniq := sqfree_split_unique hgm (polyIsMonic_monicPoly p.1) hgs hsq1
      hhm (polyIsMonic_monicPoly p.2) hmul'
    rcases p with ⟨vg, vh⟩
    dsimp only [invF]
    congr 1
    · funext i
      have hc := congrArg (fun u => polyCoeff u i.val) huniq.1
      rw [polyCoeff_trim, polyCoeff_trim, polyCoeff_monicPoly, dif_pos i.isLt] at hc
      exact hc
    · funext i
      have hc := congrArg (fun u => polyCoeff u i.val) huniq.2
      rw [polyCoeff_trim, polyCoeff_trim, polyCoeff_monicPoly, dif_pos i.isLt] at hc
      exact hc
  · intro c hc
    have hkh := of_decide_eq_true hc
    have hspec := sqfreeSplit_spec e (polyIsMonic_monicPoly c)
    obtain ⟨hgm, _, hhm, hmul, hdeg⟩ := hspec
    rw [polyLen_monicPoly] at hdeg
    have hlen_g : polyLen (sqfreeSplit e (monicPoly c)).1 - 1 = n - 2 * k.val := by omega
    have hg_eq : monicPoly (invF c).1 = polyTrim (sqfreeSplit e (monicPoly c)).1 := by
      have h1 := polyIsMonic_eq_monicPoly hgm
      rw [← polyTrim_monicPoly, polyTrim_eq_iff]
      intro m
      rw [← polyCoeff_trim (sqfreeSplit e (monicPoly c)).1 m, h1,
        polyCoeff_monicPoly, polyCoeff_monicPoly]
      by_cases hm : m < n - 2 * k.val
      · rw [dif_pos hm, dif_pos (by omega)]
      · rw [dif_neg hm, dif_neg (by omega)]
        by_cases heq : m = n - 2 * k.val
        · rw [if_pos heq, if_pos (by omega)]
        · rw [if_neg heq, if_neg (by omega)]
    have hh_eq : monicPoly (invF c).2 = polyTrim (sqfreeSplit e (monicPoly c)).2 := by
      have h1 := polyIsMonic_eq_monicPoly hhm
      rw [← polyTrim_monicPoly, polyTrim_eq_iff]
      intro m
      rw [← polyCoeff_trim (sqfreeSplit e (monicPoly c)).2 m, h1,
        polyCoeff_monicPoly, polyCoeff_monicPoly]
      by_cases hm : m < k.val
      · rw [dif_pos hm, dif_pos (by omega)]
      · rw [dif_neg hm, dif_neg (by omega)]
        by_cases heq : m = k.val
        · rw [if_pos heq, if_pos (by omega)]
        · rw [if_neg heq, if_neg (by omega)]
    funext i
    dsimp only [toF]
    rw [hg_eq, hh_eq, polyMul_trim_left, polyMul_trim_left, polyMul_trim_right, hmul,
      polyCoeff_trim, polyCoeff_monicPoly, dif_pos i.isLt]

private theorem sqfree_count_exact {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (n : Nat) (hn : 2 ≤ n) :
    cardPred (vecBij e n) (isSqfreeVec e n) = q ^ n - q ^ (n - 1) := by
  have hm_n := sqfree_master_eq e n
  have hm_n2 := sqfree_master_eq e (n - 2)
  have hdiv : n / 2 = (n - 2) / 2 + 1 := by omega
  have hpeel : sumFinNat (fun k : Fin (n / 2 + 1) =>
      cardPred (vecBij e (n - 2 * k.val)) (isSqfreeVec e (n - 2 * k.val)) * q ^ k.val) =
      cardPred (vecBij e n) (isSqfreeVec e n) +
      sumFinNat (fun j : Fin ((n - 2) / 2 + 1) =>
        cardPred (vecBij e ((n - 2) - 2 * j.val)) (isSqfreeVec e ((n - 2) - 2 * j.val)) * q ^ j.val) * q := by
    rw [sumFinNat_cast (show n / 2 + 1 = ((n - 2) / 2 + 1) + 1 by omega)]
    change cardPred (vecBij e (n - 2 * 0)) (isSqfreeVec e (n - 2 * 0)) * q ^ 0 +
      sumFinNat (fun j : Fin ((n - 2) / 2 + 1) =>
        cardPred (vecBij e (n - 2 * (j.val + 1))) (isSqfreeVec e (n - 2 * (j.val + 1))) * q ^ (j.val + 1)) = _
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.pow_zero, Nat.mul_one]
    congr 1
    rw [← sumFinNat_mul_right]
    apply sumFinNat_congr
    intro j
    have heq_deg : n - 2 * (j.val + 1) = (n - 2) - 2 * j.val := by omega
    rw [heq_deg, Nat.pow_succ, Nat.mul_assoc]
  rw [hpeel, ← hm_n2] at hm_n
  have hpow : q ^ (n - 2) * q = q ^ (n - 1) := by
    have : n - 1 = (n - 2) + 1 := by omega
    rw [this, Nat.pow_succ]
  rw [hpow] at hm_n
  omega

private theorem polyGcd_X_eq_one_of_const_ne_zero {F : Type} [Field F] [DecidableEq F]
    {p : Poly F} (hp0 : polyCoeff p 0 ≠ 0) :
    polyTrim (polyGcd p [0, 1]) = [1] := by
  have hX_tr : polyTrim ([0, 1] : Poly F) = [0, 1] := by simp [polyTrim, one_ne_zero]
  have hX_ne : polyTrim ([0, 1] : Poly F) ≠ [] := by rw [hX_tr]; intro h; cases h
  have hX_len : polyLen ([0, 1] : Poly F) = 2 := by unfold polyLen; rw [hX_tr]; rfl
  have hgm : PolyIsMonic (polyGcd p [0, 1]) := polyGcd_isMonic (Or.inr hX_ne)
  obtain ⟨q', hq'⟩ := polyGcd_dvd_right p [0, 1]
  have hq'_ne : polyTrim q' ≠ [] := by
    intro h0; rw [← polyMul_trim_right, h0, polyMul_zero_right] at hq'; exact hX_ne hq'.symm
  have hlen_X : 2 = polyLen (polyMul (polyGcd p [0, 1]) q') := by
    rw [← hX_len]; unfold polyLen; rw [hq', polyTrim_idemp]
  have hlen_mul := polyLen_mul hgm.1 ((polyLen_pos_iff q').mpr hq'_ne)
  have hq'_pos := (polyLen_pos_iff q').mpr hq'_ne
  by_cases hle : polyLen (polyGcd p [0, 1]) ≤ 1
  · exact polyIsMonic_eq_one_of_len_le_one hgm hle
  · exfalso
    have hglen : polyLen (polyGcd p [0, 1]) = 2 := by omega
    have hq'len : polyLen q' = 1 := by omega
    have hq'_const : polyTrim q' = [polyLead q'] := by
      have h1 : polyTrim ([polyLead q'] : Poly F) = [polyLead q'] := by
        simp [polyTrim, polyLead_ne_zero hq'_ne]
      rw [← h1, polyTrim_eq_iff]
      intro k
      cases k with
      | zero =>
        unfold polyLead; rw [hq'len, polyCoeff_trim]; rfl
      | succ k' =>
        rw [polyCoeff_eq_zero_of_ge_len q' (by omega)]; rfl
    have hX_dvd_g : polyDivides [0, 1] (polyGcd p [0, 1]) := by
      have hq'l_ne : polyLead q' ≠ 0 := polyLead_ne_zero hq'_ne
      refine ⟨[(polyLead q')⁻¹], ?_⟩
      rw [← polyMul_trim_left, ← hq', polyMul_assoc, ← polyMul_trim_left q', hq'_const]
      have hmul1 : polyMul [polyLead q'] [(polyLead q')⁻¹] = [1] := by
        have h1 : polyTrim ([1] : Poly F) = [1] := by simp [polyTrim, one_ne_zero]
        exact poly_eq_of_trimmed (polyTrim_polyMul _ _) h1 (fun k => by
          rw [polyCoeff_mul]
          cases k with
          | zero => simp [sumFinF, polyCoeff, mul_inv_cancel₀ hq'l_ne]
          | succ k' =>
            rw [sumFinF_succ]
            simp only [polyCoeff, Nat.sub_zero, mul_zero, zero_add]
            refine (sumFinF_congr (g := fun _ => (0 : F)) ?_).trans sumFinF_zero
            intro i; simp)
      rw [hmul1, polyMul_one_right]
    have hX_dvd_p : polyDivides [0, 1] p := polyDivides_trans hX_dvd_g (polyGcd_dvd_left p [0, 1])
    rcases hX_dvd_p with ⟨r, hr⟩
    have h0 := congrArg (fun u => polyCoeff u 0) hr
    rw [polyMul_cons_zero_left, polyCoeff_trim, polyCoeff_trim] at h0
    exact hp0 h0.symm

private theorem polyIsSquarefree_cons_zero_iff {F : Type} [Field F] [DecidableEq F]
    {n : Nat} (c : Fin (n + 1) → F) (hc0 : c ⟨0, Nat.zero_lt_succ n⟩ = 0) :
    let ct : Fin n → F := fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    PolyIsSquarefree (monicPoly c) ↔ PolyIsSquarefree (monicPoly ct) ∧ monicConstTerm ct ≠ 0 := by
  intro ct
  have hmc : monicPoly c = 0 :: monicPoly ct := by change c ⟨0, Nat.zero_lt_succ n⟩ :: monicPoly ct = 0 :: monicPoly ct; rw [hc0]
  have hX_mul : polyMul [0, 1] (monicPoly ct) = monicPoly c := by
    rw [hmc, polyMul_cons_zero_left, polyMul_one_left, polyTrim_monicPoly,
      ← hmc, polyTrim_monicPoly]
  constructor
  · intro hsq
    refine ⟨?_, ?_⟩
    · intro p r hp2 hmul
      apply hsq p (polyMul [0, 1] r) hp2
      rw [← polyMul_assoc, polyMul_comm (polyMul p p) [0, 1], polyMul_assoc,
        hmul, polyMul_trim_right, hX_mul, polyTrim_monicPoly]
    · intro hct0
      cases n with
      | zero => exact one_ne_zero hct0
      | succ m =>
        let ctt : Fin m → F := fun i => ct ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have hct_eq : monicPoly ct = 0 :: monicPoly ctt := by
          simp [monicPoly, ctt]; exact hct0
        have hX_ct : polyMul [0, 1] (monicPoly ctt) = monicPoly ct := by
          rw [hct_eq, polyMul_cons_zero_left, polyMul_one_left, polyTrim_monicPoly,
            ← hct_eq, polyTrim_monicPoly]
        have hX2 : polyMul (polyMul [0, 1] [0, 1]) (monicPoly ctt) = polyTrim (monicPoly c) := by
          rw [polyMul_assoc, hX_ct, hX_mul, polyTrim_monicPoly]
        have hX_len : 2 ≤ polyLen ([0, 1] : Poly F) := by
          unfold polyLen; simp [polyTrim, one_ne_zero]
        exact hsq [0, 1] (monicPoly ctt) hX_len hX2
  · rintro ⟨hsq_ct, hct0⟩ p r hp2 hmul
    by_cases hp0 : polyCoeff p 0 = 0
    · -- X divides p, so X^2 divides monicPoly c, so X divides monicPoly ct, contradicting hct0
      have hX_dvd_p : polyDivides [0, 1] p := by
        cases hp : polyTrim p with
        | nil =>
          have : polyLen p = 0 := by unfold polyLen; rw [hp]; rfl
          omega
        | cons a t =>
          have ha0 : a = 0 := by
            have := polyCoeff_trim p 0
            rw [hp] at this
            exact this.trans hp0
          subst ha0
          refine ⟨t, ?_⟩
          rw [polyMul_cons_zero_left, polyMul_one_left]
          exact poly_eq_of_trimmed (polyTrim_idemp _) (polyTrim_idemp _) (fun k => by
            rw [polyCoeff_trim, hp]
            cases k with
            | zero => rfl
            | succ k' => simp [polyCoeff, polyCoeff_trim])
      rcases hX_dvd_p with ⟨p', hp'⟩
      have hX_ne : polyTrim ([0, 1] : Poly F) ≠ [] := by
        simp [polyTrim, one_ne_zero]
      have hmul' : polyMul [0, 1] (polyMul (polyMul [0, 1] (polyMul p' p')) r) =
          polyMul [0, 1] (monicPoly ct) := by
        rw [hX_mul, ← polyTrim_monicPoly, ← hmul]
        rw [← polyMul_trim_left p p, ← polyMul_trim_right (polyTrim p) p, ← hp']
        rw [← polyMul_assoc, ← polyMul_assoc]
        congr 1
        rw [polyMul_assoc [0, 1] p', ← polyMul_assoc p' [0, 1] p',
          polyMul_comm p' [0, 1], polyMul_assoc [0, 1] p' p', ← polyMul_assoc [0, 1] [0, 1]]
      have hcancel := polyMul_left_cancel hX_ne hmul'
      have h0 := congrArg (fun u => polyCoeff u 0) hcancel
      rw [polyCoeff_trim, polyCoeff_trim, polyMul_assoc, polyMul_cons_zero_left,
        polyCoeff_trim] at h0
      have hct_val : polyCoeff (monicPoly ct) 0 = monicConstTerm ct := by
        cases n with
        | zero => rfl
        | succ m => rfl
      rw [hct_val] at h0
      exact hct0 h0.symm
    · have hcop1 : polyTrim (polyGcd p [0, 1]) = [1] := polyGcd_X_eq_one_of_const_ne_zero hp0
      have hcop2 : polyTrim (polyGcd (polyMul p p) [0, 1]) = [1] :=
        polyCoprime_comm (polyCoprime_mul_right (polyCoprime_comm hcop1) (polyCoprime_comm hcop1))
      have hdvd_Xct : polyDivides (polyMul p p) (polyMul [0, 1] (monicPoly ct)) := by
        refine ⟨r, ?_⟩
        rw [hX_mul, polyTrim_monicPoly, hmul, polyTrim_monicPoly]
      obtain ⟨r', hr'⟩ := poly_dvd_mul_of_coprime hcop2 hdvd_Xct
      exact hsq_ct p r' hp2 hr'

private theorem rssClass_recurrence {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (n : Nat) (hn : 1 ≤ n) :
    cardPred (vecBij e (n + 1)) (fun c => isSqfreeVec e (n + 1) c && decide (monicConstTerm c ≠ 0)) +
    cardPred (vecBij e n) (fun c => isSqfreeVec e n c && decide (monicConstTerm c ≠ 0)) =
      q ^ (n + 1) - q ^ n := by
  have hpart : cardPred (vecBij e (n + 1)) (fun c => isSqfreeVec e (n + 1) c && decide (monicConstTerm c ≠ 0)) +
      cardPred (vecBij e (n + 1)) (fun c => isSqfreeVec e (n + 1) c && !decide (monicConstTerm c ≠ 0)) =
      cardPred (vecBij e (n + 1)) (isSqfreeVec e (n + 1)) :=
    countFin_and_not _ _
  have hsq_exact : cardPred (vecBij e (n + 1)) (isSqfreeVec e (n + 1)) = q ^ (n + 1) - q ^ n := by
    have := sqfree_count_exact e (n + 1) (by omega)
    simpa using this
  have hzero_bij : cardPred (vecBij e (n + 1))
      (fun c => isSqfreeVec e (n + 1) c && !decide (monicConstTerm c ≠ 0)) =
      cardPred (vecBij e n) (fun c => isSqfreeVec e n c && decide (monicConstTerm c ≠ 0)) := by
    let toF : (Fin (n + 1) → F) → (Fin n → F) := fun c i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let invF : (Fin n → F) → (Fin (n + 1) → F) := fun ct i =>
      match i with
      | ⟨0, _⟩ => 0
      | ⟨k + 1, hk⟩ => ct ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    apply cardPred_bij (vecBij e (n + 1)) (vecBij e n) _ _ toF invF
    · intro c hc
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
      have hsq := (isSqfreeVec_iff e (n + 1) c).mp hc.1
      have hiff := (polyIsSquarefree_cons_zero_iff c hc.2).mp hsq
      rw [Bool.and_eq_true, isSqfreeVec_iff, decide_eq_true_iff]
      exact hiff
    · intro ct hct
      rw [Bool.and_eq_true, isSqfreeVec_iff, decide_eq_true_iff] at hct
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not, isSqfreeVec_iff]
      have h0 : invF ct ⟨0, Nat.zero_lt_succ n⟩ = 0 := rfl
      refine ⟨(polyIsSquarefree_cons_zero_iff (invF ct) h0).mpr hct, h0⟩
    · intro c hc
      rw [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hc
      funext i
      match i with
      | ⟨0, _⟩ => exact hc.2.symm
      | ⟨k + 1, _⟩ => rfl
    · intro ct _
      funext i
      rfl
  rw [hzero_bij, hsq_exact] at hpart
  exact hpart

private theorem rssClass_exact {F : Type} [Field F] [DecidableEq F] {q : Nat}
    (e : FinBij F q) (n : Nat) (hn : 1 ≤ n) :
    let rssClass := cardPred (vecBij e n)
      (fun c => isSqfreeVec e n c && decide (monicConstTerm c ≠ 0))
    (n % 2 = 1 → (q + 1) * rssClass = q ^ (n + 1) - q ^ n + (q - 1)) ∧
    (n % 2 = 0 → (q + 1) * rssClass + (q - 1) = q ^ (n + 1) - q ^ n) := by
  have hq : 2 ≤ q := field_card_ge_two e
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- n = 1
      have hcard1 : cardPred (vecBij e 1)
          (fun c => isSqfreeVec e 1 c && decide (monicConstTerm c ≠ 0)) = q - 1 := by
        have hbij : cardPred (vecBij e 1)
            (fun c => isSqfreeVec e 1 c && decide (monicConstTerm c ≠ 0)) =
            cardPred e (fun x => decide (x ≠ 0)) := by
          apply cardPred_bij (vecBij e 1) e _ _
            (fun c => c ⟨0, Nat.zero_lt_one⟩) (fun x _ => x)
          · intro c hc
            rw [Bool.and_eq_true] at hc
            exact hc.2
          · intro x hx
            rw [Bool.and_eq_true, isSqfreeVec_iff]
            refine ⟨?_, hx⟩
            intro p r hp2 hmul
            have hr_ne : polyTrim r ≠ [] := by
              intro h0; rw [← polyMul_trim_right, h0, polyMul_zero_right, polyTrim_monicPoly] at hmul
              simp [monicPoly] at hmul
            have h1 := polyLen_mul (by omega : 0 < polyLen p) (by omega : 0 < polyLen p)
            have h2 := polyLen_mul (by rw [h1]; omega : 0 < polyLen (polyMul p p))
              ((polyLen_pos_iff r).mpr hr_ne)
            have hlen : polyLen (polyMul (polyMul p p) r) = 2 := by
              unfold polyLen; rw [hmul, polyTrim_idemp]; exact polyLen_monicPoly _
            have hr_pos := (polyLen_pos_iff r).mpr hr_ne
            omega
          · intro c _
            funext i
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; omega)
            rw [hi]
          · intro x _; rfl
        rw [hbij, cardPred, countFin_eq_sumFinNat]
        have hc : sumFinNat (fun i : Fin q => if decide (e.invFun i ≠ 0) then 1 else 0) =
            sumFinNat (fun i : Fin q => if e.invFun i ≠ 0 then 1 else 0) := by
          apply sumFinNat_congr; intro i
          by_cases h : e.invFun i = 0 <;> simp [h]
        rw [hc]
        simpa using sumFinNat_ne_const e 0 1
      dsimp only
      rw [hcard1]
      refine ⟨fun _ => ?_, fun h => by omega⟩
      have hpow2 : q ^ 2 = q * q := by rw [Nat.pow_succ, Nat.pow_one]
      have hpow1 : q ^ 1 = q := Nat.pow_one q
      rw [hpow2, hpow1]
      have hdiff : (q + 1) * (q - 1) = q * q - 1 := by
        have h1 : (q + 1) * (q - 1) + 1 = q * q := by
          have h2 : (q + 1) * (q - 1) = q * (q - 1) + (q - 1) := by rw [Nat.add_mul, Nat.one_mul]
          have h3 : q * (q - 1) + q = q * q := by
            calc q * (q - 1) + q = q * (q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
          omega
        omega
      rw [hdiff]
      have : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq
      omega
    | succ k =>
      have hm1 : 1 ≤ k + 1 := by omega
      have ihm := ih hm1
      have hrec := rssClass_recurrence e (k + 1) hm1
      have hmul_rec : (q + 1) * cardPred (vecBij e (k + 2))
            (fun c => isSqfreeVec e (k + 2) c && decide (monicConstTerm c ≠ 0)) +
          (q + 1) * cardPred (vecBij e (k + 1))
            (fun c => isSqfreeVec e (k + 1) c && decide (monicConstTerm c ≠ 0)) =
          q ^ (k + 3) - q ^ (k + 1) := by
        rw [← Nat.mul_add, hrec, Nat.mul_sub_left_distrib]
        have hq_le : q ^ (k + 1) ≤ q ^ (k + 2) := by
          rw [Nat.pow_succ]
          calc q ^ (k + 1) = q ^ (k + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ q ^ (k + 1) * q := Nat.mul_le_mul_left _ (by omega)
        have h1 : (q + 1) * q ^ (k + 2) = q ^ (k + 3) + q ^ (k + 2) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q, ← Nat.pow_succ]
        have h2 : (q + 1) * q ^ (k + 1) = q ^ (k + 2) + q ^ (k + 1) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q, ← Nat.pow_succ]
        rw [h1, h2]
        omega
      have hq_pow_ge : q ^ (k + 2) ≤ q ^ (k + 3) := by
        rw [Nat.pow_succ]
        calc q ^ (k + 2) = q ^ (k + 2) * 1 := (Nat.mul_one _).symm
          _ ≤ q ^ (k + 2) * q := Nat.mul_le_mul_left _ (by omega)
      have hq_pow_ge2 : q ^ (k + 1) ≤ q ^ (k + 2) := by
        rw [Nat.pow_succ]
        calc q ^ (k + 1) = q ^ (k + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ q ^ (k + 1) * q := Nat.mul_le_mul_left _ (by omega)
      have hq1_le : q - 1 ≤ q ^ (k + 2) - q ^ (k + 1) := by
        have h1 : q ^ (k + 2) - q ^ (k + 1) = q ^ (k + 1) * (q - 1) := by
          rw [Nat.pow_succ, Nat.mul_sub_left_distrib, Nat.mul_one]
        rw [h1]
        have hpos : 1 ≤ q ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
        calc q - 1 = 1 * (q - 1) := (Nat.one_mul _).symm
          _ ≤ q ^ (k + 1) * (q - 1) := Nat.mul_le_mul_right _ hpos
      have hmul_rec' : (q + 1) * cardPred (vecBij e (k + 1 + 1))
            (fun c => isSqfreeVec e (k + 1 + 1) c && decide (monicConstTerm c ≠ 0)) +
          (q + 1) * cardPred (vecBij e (k + 1))
            (fun c => isSqfreeVec e (k + 1) c && decide (monicConstTerm c ≠ 0)) =
          q ^ (k + 1 + 1 + 1) - q ^ (k + 1) := hmul_rec
      have hq_pow_ge' : q ^ (k + 1 + 1) ≤ q ^ (k + 1 + 1 + 1) := hq_pow_ge
      have hq_pow_ge2' : q ^ (k + 1) ≤ q ^ (k + 1 + 1) := hq_pow_ge2
      have hq1_le' : q - 1 ≤ q ^ (k + 1 + 1) - q ^ (k + 1) := hq1_le
      dsimp only
      constructor
      · intro hodd
        have heven : (k + 1) % 2 = 0 := by omega
        have hprev := ihm.2 heven
        omega
      · intro heven
        have hodd : (k + 1) % 2 = 1 := by omega
        have hprev := ihm.1 hodd
        omega

private theorem part4_fulman_guralnick (F : Type) [Field F] [DecidableEq F] (q : Nat) (e : FinBij F q) :
    ∃ (isSqfree : ∀ n : Nat, (Fin n → F) → Bool),
      (∀ n (c : Fin n → F), isSqfree n c = true ↔ PolyIsSquarefree (monicPoly c)) ∧
      (∀ n : Nat, 2 ≤ n →
        cardPred (vecBij e n) (isSqfree n) = q ^ n - q ^ (n - 1)) ∧
      (∀ n : Nat, 1 ≤ n →
        let rssClass := cardPred (vecBij e n)
          (fun c => isSqfree n c && decide (monicConstTerm c ≠ 0))
        (n % 2 = 1 → (q + 1) * rssClass = q ^ (n + 1) - q ^ n + (q - 1)) ∧
        (n % 2 = 0 → (q + 1) * rssClass + (q - 1) = q ^ (n + 1) - q ^ n)) ∧
      (∀ n ε_den : Nat, 1 ≤ n → 0 < ε_den →
        ∃ Q₀ : Nat, ∀ (F' : Type) [Field F'] [DecidableEq F'] (q' : Nat) (e' : FinBij F' q')
          (isSqfree' : (Fin n → F') → Bool),
          (∀ c, isSqfree' c = true ↔ PolyIsSquarefree (monicPoly c)) →
          Q₀ ≤ q' →
          let total := q' ^ (n - 1) * (q' - 1)
          let rssC := cardPred (vecBij e' n)
            (fun c => isSqfree' c && decide (monicConstTerm c ≠ 0))
          rssC ≤ total ∧ ε_den * (total - rssC) < total) := by
  refine ⟨isSqfreeVec e, isSqfreeVec_iff e, sqfree_count_exact e, rssClass_exact e, ?_⟩
  intro n ε_den hn _hε
  refine ⟨2 * ε_den + 2, ?_⟩
  intro F' _ _ q' e' isSqfree' hiff hq'
  have hcongr : cardPred (vecBij e' n) (fun c => isSqfree' c && decide (monicConstTerm c ≠ 0)) =
      cardPred (vecBij e' n) (fun c => isSqfreeVec e' n c && decide (monicConstTerm c ≠ 0)) := by
    apply cardPred_congr
    intro c
    have heq : isSqfree' c = isSqfreeVec e' n c :=
      Bool.eq_iff_iff.mpr ((hiff c).trans (isSqfreeVec_iff e' n c).symm)
    rw [heq]
  dsimp only
  rw [hcongr]
  let rssC := cardPred (vecBij e' n) (fun c => isSqfreeVec e' n c && decide (monicConstTerm c ≠ 0))
  let total := q' ^ (n - 1) * (q' - 1)
  have hexact := rssClass_exact e' n hn
  have hpow_n : q' ^ n = q' * q' ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.mul_comm]
  have htotal_eq : q' ^ (n + 1) - q' ^ n = q' * total := by
    dsimp only [total]
    calc q' ^ (n + 1) - q' ^ n
        = q' * q' ^ n - q' * q' ^ (n - 1) := by rw [Nat.pow_succ, Nat.mul_comm (q' ^ n) q', hpow_n]
      _ = q' * (q' ^ n - q' ^ (n - 1)) := (Nat.mul_sub_left_distrib _ _ _).symm
      _ = q' * (q' ^ (n - 1) * (q' - 1)) := by
          congr 1
          rw [hpow_n, Nat.mul_comm q', Nat.mul_sub_left_distrib, Nat.mul_one]
  have hq1_le_total : q' - 1 ≤ total := by
    dsimp only [total]
    have hpos : 1 ≤ q' ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    calc q' - 1 = 1 * (q' - 1) := (Nat.one_mul _).symm
      _ ≤ q' ^ (n - 1) * (q' - 1) := Nat.mul_le_mul_right _ hpos
  have htotal_pos : 0 < total := by
    dsimp only [total]
    exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hrss_le : rssC ≤ total := by
    have hmul_le : (q' + 1) * rssC ≤ (q' + 1) * total := by
      have h1 : (q' + 1) * total = q' * total + total := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1]
      by_cases hodd : n % 2 = 1
      · have h := hexact.1 hodd
        rw [h, htotal_eq]
        omega
      · have heven : n % 2 = 0 := by omega
        have h := hexact.2 heven
        change (q' + 1) * rssC + (q' - 1) = _ at h
        rw [htotal_eq] at h
        omega
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
  have hdiff_bound : (q' + 1) * (total - rssC) ≤ 2 * total := by
    have hsub : (q' + 1) * (total - rssC) + (q' + 1) * rssC = (q' + 1) * total := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hrss_le]
    have h1 : (q' + 1) * total = q' * total + total := by rw [Nat.add_mul, Nat.one_mul]
    by_cases hodd : n % 2 = 1
    · have h := hexact.1 hodd
      rw [h, htotal_eq] at hsub
      omega
    · have heven : n % 2 = 0 := by omega
      have h := hexact.2 heven
      change (q' + 1) * rssC + (q' - 1) = _ at h
      rw [htotal_eq] at h
      omega
  have hlt : ε_den * (total - rssC) < total := by
    have hmul : (q' + 1) * (ε_den * (total - rssC)) < (q' + 1) * total := by
      calc (q' + 1) * (ε_den * (total - rssC))
          = ε_den * ((q' + 1) * (total - rssC)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (q' + 1) ε_den, Nat.mul_assoc]
        _ ≤ ε_den * (2 * total) := Nat.mul_le_mul_left ε_den hdiff_bound
        _ = (2 * ε_den) * total := by rw [← Nat.mul_assoc, Nat.mul_comm ε_den 2]
        _ < (q' + 1) * total := Nat.mul_lt_mul_of_pos_right (by omega) htotal_pos
    exact Nat.lt_of_mul_lt_mul_left hmul
  exact ⟨hrss_le, hlt⟩

end OMA.P_mo_333301

theorem OMA.solution : type_of% @OMA.S_mo_333301.main :=
  ⟨⟨OMA.P_mo_333301.part1_main, OMA.P_mo_333301.part1_asymptotic⟩,
   OMA.P_mo_333301.part2_borovoi,
   ⟨OMA.P_mo_333301.part3_gl2_sl2, OMA.P_mo_333301.part3D_asymptotic⟩,
   OMA.P_mo_333301.part4_fulman_guralnick⟩
