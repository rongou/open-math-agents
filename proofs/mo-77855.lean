import OMAStatements.S_mo_77855

namespace OMA.P_mo_77855

open OMA.S_mo_77855

/-!
## Part 1: Concrete Ackermann `HF` and Von Neumann Rank Bounds
-/

private theorem memHF_lt (z y : Nat) (h : memHF z y = true) : z < y := by
  have h1 : y / 2 ^ z ≠ 0 := by
    intro h0
    have ht : memHF z y = false := by
      unfold memHF
      rw [Nat.testBit_eq_decide_div_mod_eq, h0]
      rfl
    rw [ht] at h
    exact Bool.false_ne_true h
  have h2 : 2 ^ z ≤ y := by
    cases Nat.lt_or_ge y (2 ^ z) with
    | inl hlt => exact False.elim (h1 (Nat.div_eq_of_lt hlt))
    | inr hge => exact hge
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self h2

private theorem rankHFAux_ge (x : Nat) :
    ∀ (k : Nat) (r : (j : Nat) → j < k → Nat) (j : Nat) (hj : j < k),
      memHF j x = true → r j hj + 1 ≤ rankHFAux x k r
  | 0, _, _, hj, _ => False.elim (Nat.not_lt_zero _ hj)
  | k + 1, r, j, hj, hmem => by
      simp only [rankHFAux]
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
      | inl hlt =>
          have ih := rankHFAux_ge x k (fun i hi => r i (Nat.lt_succ_of_lt hi)) j hlt hmem
          cases hk : memHF k x with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact ih
          | true =>
              simp only [↓reduceIte]
              exact Nat.le_trans ih (Nat.le_max_left _ _)
      | inr heq =>
          subst heq
          rw [hmem]
          simp only [↓reduceIte]
          exact Nat.le_max_right _ _

private theorem rankHF_lt_of_memHF (y x : Nat) (h : memHF y x = true) :
    rankHF y < rankHF x := by
  have hrx : rankHF x = rankHFAux x x (fun j _ => rankHF j) := by rw [rankHF]
  rw [hrx]
  exact rankHFAux_ge x x (fun j _ => rankHF j) y (memHF_lt y x h) h

private theorem testBit_div_two (x k : Nat) : Nat.testBit (x / 2) k = Nat.testBit x (k + 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm 2 (2 ^ k), ← Nat.pow_succ]

private theorem lt_two_pow_of_testBit_false :
    ∀ (B x : Nat), (∀ k : Nat, B ≤ k → Nat.testBit x k = false) → x < 2 ^ B
  | 0, x, h => by
      have hx0 : x = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [h k (Nat.zero_le k), Nat.zero_testBit]
      rw [hx0]
      decide
  | B + 1, x, h => by
      have hdiv : x / 2 < 2 ^ B := by
        apply lt_two_pow_of_testBit_false B (x / 2)
        intro k hk
        rw [testBit_div_two]
        exact h (k + 1) (Nat.succ_le_succ hk)
      have hpow : 2 ^ (B + 1) = 2 * 2 ^ B := by
        rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

private theorem rankHF_le_bound : ∀ (r x : Nat), rankHF x ≤ r → x < rankBound r
  | 0, x, hx => by
      simp only [rankBound]
      have hx0 : x = 0 := by
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.zero_testBit]
        cases hm : Nat.testBit x k with
        | false => rfl
        | true =>
            have hlt : rankHF k < rankHF x := rankHF_lt_of_memHF k x hm
            omega
      rw [hx0]
      decide
  | r + 1, x, hx => by
      simp only [rankBound]
      apply lt_two_pow_of_testBit_false
      intro k hk
      cases hm : Nat.testBit x k with
      | false => rfl
      | true =>
          have hlt : rankHF k < rankHF x := rankHF_lt_of_memHF k x hm
          have hkr : rankHF k ≤ r := by omega
          have hkb : k < rankBound r := rankHF_le_bound r k hkr
          omega

/-!
## Part 2: Set-Codomain Equivalence (Replacement)
-/

private theorem fin_exists_max :
    ∀ {m : Nat} {P : Fin m → Nat → Prop},
      (∀ j r₁ r₂, r₁ ≤ r₂ → P j r₁ → P j r₂) →
      (∀ j : Fin m, ∃ r, P j r) →
      ∃ R, ∀ j : Fin m, P j R
  | 0, _, _, _ => ⟨0, fun j => Fin.elim0 j⟩
  | m + 1, P, hmono, hex => by
      rcases fin_exists_max
        (P := fun j : Fin m => P ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hmono ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        (fun j => hex ⟨j.1, Nat.lt_succ_of_lt j.2⟩) with ⟨R₁, hR₁⟩
      rcases hex ⟨m, Nat.lt_succ_self m⟩ with ⟨R₂, hR₂⟩
      refine ⟨Nat.max R₁ R₂, fun j => ?_⟩
      by_cases hj : j.1 < m
      · exact hmono j R₁ _ (Nat.le_max_left R₁ R₂) (hR₁ ⟨j.1, hj⟩)
      · have hj2 := j.2
        have heq : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; omega)
        rw [heq]
        exact hmono _ R₂ _ (Nat.le_max_right R₁ R₂) hR₂

private theorem set_codomain_equiv (bSet : Nat) (C : Nat → Prop) (f : Nat → Nat)
    (hmap : ∀ a : Nat, C a → memHF (f a) bSet = true) :
    isSmall C ↔ ∀ b : Nat, memHF b bSet = true → isSmall (fun a => C a ∧ f a = b) := by
  constructor
  · rintro ⟨N, hN⟩ b _
    exact ⟨N, fun a ha => hN a ha.1⟩
  · intro hfib
    have hex : ∀ j : Fin bSet, ∃ N : Nat, ∀ a : Nat, C a → f a = j.1 → a < N := by
      intro j
      cases hm : memHF j.1 bSet with
      | false =>
          refine ⟨0, fun a ha hfa => ?_⟩
          have hmem := hmap a ha
          rw [hfa, hm] at hmem
          exact False.elim (Bool.false_ne_true hmem)
      | true =>
          rcases hfib j.1 hm with ⟨N, hN⟩
          exact ⟨N, fun a ha hfa => hN a ⟨ha, hfa⟩⟩
    have hmax := fin_exists_max
      (P := fun (j : Fin bSet) (N : Nat) => ∀ a : Nat, C a → f a = j.1 → a < N)
      (fun j r₁ r₂ hr h a ha hfa => Nat.lt_of_lt_of_le (h a ha hfa) hr)
      hex
    rcases hmax with ⟨N, hN⟩
    refine ⟨N, fun a ha => ?_⟩
    have hlt : f a < bSet := memHF_lt (f a) bSet (hmap a ha)
    exact hN ⟨f a, hlt⟩ a ha rfl

/-!
## Part 3: Exact Equivalence `LEM ↔ Scott's-Trick Class-Collection`
-/

private theorem rankHF_zero : rankHF 0 = 0 := by
  rw [rankHF]
  rfl

private theorem rankHF_one : rankHF 1 = 1 := by
  rw [rankHF]
  simp [rankHFAux, memHF, rankHF_zero]

private theorem nat_min_of_lem (hLEM : ∀ P : Prop, P ∨ ¬ P) (P : Nat → Prop) :
    (∃ n : Nat, P n) → ∃ n : Nat, P n ∧ ∀ m : Nat, m < n → ¬ P m := by
  rintro ⟨n, hn⟩
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases hLEM (∃ m : Nat, m < n ∧ P m) with
      | inl hex =>
          rcases hex with ⟨m, hmn, hm⟩
          exact ih m hmn hm
      | inr hno =>
          refine ⟨n, hn, fun m hmn hm => hno ⟨m, hmn, hm⟩⟩

private theorem scott_fiber_small (A : Nat → Prop) (f : Nat → Nat) (b : Nat)
    (hinh : ∃ a : Nat, scottSub A f a ∧ f a = b) :
    isSmall (fun a => scottSub A f a ∧ f a = b) := by
  rcases hinh with ⟨a₀, ha₀, hfa₀⟩
  refine ⟨rankBound (rankHF a₀), fun a ha => ?_⟩
  have hle : rankHF a ≤ rankHF a₀ := ha.1.2 a₀ ha₀.1 (hfa₀.trans ha.2.symm)
  exact rankHF_le_bound (rankHF a₀) a hle

private theorem lem_iff_scott_class_collection :
    (∀ P : Prop, P ∨ ¬ P) ↔
      ∀ (A B : Nat → Prop) (f : Nat → Nat),
        (∀ b : Nat, B b → ∃ a : Nat, A a ∧ f a = b) →
        (∀ b : Nat, B b → ∃ a : Nat, scottSub A f a ∧ f a = b) ∧
        (∀ b : Nat, B b → isSmall (fun a => scottSub A f a ∧ f a = b)) := by
  constructor
  · intro hLEM A B f hsurj
    have hscott_surj : ∀ b : Nat, B b → ∃ a : Nat, scottSub A f a ∧ f a = b := by
      intro b hb
      rcases hsurj b hb with ⟨a₀, ha₀, hfa₀⟩
      have hmin := nat_min_of_lem hLEM (fun r => ∃ a : Nat, A a ∧ f a = b ∧ rankHF a = r)
        ⟨rankHF a₀, a₀, ha₀, hfa₀, rfl⟩
      rcases hmin with ⟨r, ⟨a, ha, hfa, hra⟩, hleast⟩
      refine ⟨a, ⟨ha, fun a' ha' hfa' => ?_⟩, hfa⟩
      cases Nat.lt_or_ge (rankHF a') (rankHF a) with
      | inr hle => exact hle
      | inl hgt =>
          rw [hra] at hgt
          exact False.elim (hleast (rankHF a') hgt ⟨a', ha', hfa'.trans hfa, rfl⟩)
    exact ⟨hscott_surj, fun b hb => scott_fiber_small A f b (hscott_surj b hb)⟩
  · intro hCC P
    let A : Nat → Prop := fun a => (a = 0 ∧ P) ∨ a = 1
    let B : Nat → Prop := fun b => b = 0
    let f : Nat → Nat := fun _ => 0
    have hsurj : ∀ b : Nat, B b → ∃ a : Nat, A a ∧ f a = b := by
      intro b hb
      exact ⟨1, Or.inr rfl, hb.symm⟩
    rcases (hCC A B f hsurj).1 0 rfl with ⟨a, ha, _⟩
    rcases ha.1 with ⟨rfl, hP⟩ | rfl
    · exact Or.inl hP
    · right
      intro hP
      have hle : rankHF 1 ≤ rankHF 0 := ha.2 0 (Or.inl ⟨rfl, hP⟩) rfl
      rw [rankHF_one, rankHF_zero] at hle
      omega

/-!
## Part 4: Concrete 2-World Kripke Intuitionistic Countermodel
-/

private theorem kripke_scott_countermodel :
    ∃ (A_K B_K : Bool → Nat → Prop) (f : Nat → Nat),
      (∀ w w' a, kripkeLe w w' → A_K w a → A_K w' a) ∧
      (∀ w b, B_K w b → ∃ a, A_K w a ∧ f a = b) ∧
      B_K false 0 ∧
      ∀ a : Nat, ¬ scottKripke A_K f false a := by
  let A_K : Bool → Nat → Prop := fun w a => (w = true ∧ a = 0) ∨ a = 1
  let B_K : Bool → Nat → Prop := fun _ b => b = 0
  let f : Nat → Nat := fun _ => 0
  refine ⟨A_K, B_K, f, ?_, ?_, rfl, ?_⟩
  · intro w w' a hle ha
    rcases ha with ⟨hw, rfl⟩ | rfl
    · cases hle with
      | inl hwf =>
          rw [hwf] at hw
          exact False.elim (Bool.false_ne_true hw)
      | inr hwt => exact Or.inl ⟨hwt, rfl⟩
    · exact Or.inr rfl
  · intro w b hb
    exact ⟨1, Or.inr rfl, hb.symm⟩
  · intro a hsk
    rcases hsk.1 with ⟨hf, _⟩ | rfl
    · exact Bool.false_ne_true hf
    · have hle : rankHF 1 ≤ rankHF 0 :=
        hsk.2 true (Or.inr rfl) 0 (Or.inl ⟨rfl, rfl⟩) rfl
      rw [rankHF_one, rankHF_zero] at hle
      omega

/-!
## Part 5: Failure of Scott's Trick Without Foundation
-/

private theorem nonwellfounded_no_min (z : Int) : ¬ (∀ z' : Int, z ≤ z') := by
  intro h
  have h1 : z ≤ z - 1 := h (z - 1)
  omega

end OMA.P_mo_77855

theorem OMA.solution : type_of% @OMA.S_mo_77855.main :=
  ⟨⟨OMA.P_mo_77855.rankHF_lt_of_memHF,
    OMA.P_mo_77855.rankHF_le_bound⟩,
   OMA.P_mo_77855.set_codomain_equiv,
   OMA.P_mo_77855.lem_iff_scott_class_collection,
   OMA.P_mo_77855.kripke_scott_countermodel,
   OMA.P_mo_77855.nonwellfounded_no_min⟩
