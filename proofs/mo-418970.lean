import OMAStatements.S_mo_418970
import Mathlib

namespace OMA.MO418970

open OMA.S_mo_418970

open OMA.S_mo_418970

theorem main' : 
    ((∀ (w : WeylPoly) (i j : Nat), mulT (mulD w) i j - mulD (mulT w) i j = w i j) ∧
      (∀ w : WeylPoly, inLeftIdealT w → inLeftIdealT (mulD w) ∧ inLeftIdealT (mulT w)) ∧
      (∀ (w : WeylPoly) (j : Nat),
        modT (mulD w) j = actD (modT w) j ∧ modT (mulT w) j = actT (modT w) j)) ∧
    ((∀ (p : PolyD) (n : Nat), actDT p n = ((n + 1 : Nat) : ℚ) * p n) ∧
      (∀ p : PolyD, FinSupp p → FinSupp (actDT p)) ∧
      (∀ p : PolyD, actDT p = zeroPoly → p = zeroPoly) ∧
      (∀ q : PolyD, FinSupp q → ∃ p : PolyD, FinSupp p ∧ actDT p = q) ∧
      (∀ f : Laurent, FinSuppZ f → FinSuppZ (laurentMulT f)) ∧
      (∀ f g : Laurent, laurentMulT f = laurentMulT g → f = g) ∧
      (∀ g : Laurent, FinSuppZ g → ∃ f : Laurent, FinSuppZ f ∧ laurentMulT f = g)) ∧
    ((∀ (p : PolyD) (n : Nat), actTD p n = ((n : Nat) : ℚ) * p n) ∧
      (∀ p : PolyD, FinSupp p → FinSupp (actTD p)) ∧
      (∀ p : PolyD, (FinSupp p ∧ actTD p = zeroPoly) ↔ ∃ c : ℚ, p = constPoly c) ∧
      (∀ c1 c2 : ℚ, constPoly c1 = constPoly c2 → c1 = c2) ∧
      constPoly 1 ≠ zeroPoly ∧
      (∀ q : PolyD, FinSupp q → ((∃ p : PolyD, FinSupp p ∧ actTD p = q) ↔ q 0 = 0)) ∧
      (¬ ∃ p : PolyD, FinSupp p ∧ actTD p = constPoly 1) ∧
      (∀ q : PolyD, FinSupp q →
        ∃ p : PolyD, FinSupp p ∧ q = addPoly (constPoly (q 0)) (actTD p)))
    := by
  have hDT : ∀ (p : PolyD) (n : Nat), actDT p n = ((n + 1 : Nat) : ℚ) * p n := fun p n => rfl
  have hTD : ∀ (p : PolyD) (n : Nat), actTD p n = ((n : Nat) : ℚ) * p n := by
    intro p n
    cases n with
    | zero =>
      show (0 : ℚ) = ((0 : Nat) : ℚ) * p 0
      simp
    | succ m => rfl
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hDT, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨hTD, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro w i j
    cases j with
    | zero =>
      cases i with
      | zero =>
        show ((0 : ℚ) + ((0 + 1 : Nat) : ℚ) * w 0 0) - 0 = w 0 0
        simp
      | succ i' =>
        show ((0 : ℚ) + ((0 + 1 : Nat) : ℚ) * w (i' + 1) 0) - 0 = w (i' + 1) 0
        simp
    | succ j' =>
      cases i with
      | zero =>
        show ((0 : ℚ) + ((j' + 1 + 1 : Nat) : ℚ) * w 0 (j' + 1)) -
          ((0 : ℚ) + ((j' + 1 : Nat) : ℚ) * w 0 (j' + 1)) = w 0 (j' + 1)
        push_cast
        ring
      | succ i' =>
        show (w i' j' + ((j' + 1 + 1 : Nat) : ℚ) * w (i' + 1) (j' + 1)) -
          (w i' j' + ((j' + 1 : Nat) : ℚ) * w (i' + 1) (j' + 1)) = w (i' + 1) (j' + 1)
        push_cast
        ring
  · intro w hw
    refine ⟨fun j => ?_, fun j => ?_⟩
    · cases j with
      | zero => rfl
      | succ j' => exact hw j'
    · show (0 : ℚ) + ((j + 1 : Nat) : ℚ) * w 0 (j + 1) = 0
      rw [hw (j + 1)]
      simp
  · intro w j
    refine ⟨?_, ?_⟩
    · cases j with
      | zero => rfl
      | succ j' => rfl
    · show (0 : ℚ) + ((j + 1 : Nat) : ℚ) * w 0 (j + 1) = ((j + 1 : Nat) : ℚ) * w 0 (j + 1)
      rw [zero_add]
  · intro p hp
    obtain ⟨N, hN⟩ := hp
    exact ⟨N, fun j hj => by rw [hDT, hN j hj, mul_zero]⟩
  · intro p hp
    funext n
    have h := congrFun hp n
    rw [hDT] at h
    have h1 : ((n + 1 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact (mul_eq_zero.mp h).resolve_left h1
  · intro q hq
    obtain ⟨N, hN⟩ := hq
    refine ⟨fun n => q n / ((n + 1 : Nat) : ℚ), ⟨N, fun j hj => ?_⟩, ?_⟩
    · show q j / ((j + 1 : Nat) : ℚ) = 0
      rw [hN j hj, zero_div]
    · funext n
      rw [hDT]
      have h1 : ((n + 1 : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      show ((n + 1 : Nat) : ℚ) * (q n / ((n + 1 : Nat) : ℚ)) = q n
      rw [mul_comm, div_mul_cancel₀ _ h1]
  · intro f hf
    obtain ⟨N, hN⟩ := hf
    refine ⟨max N 0 + 1, fun k hk => ?_⟩
    show f (k - 1) = 0
    apply hN
    omega
  · intro f g h
    funext k
    have h1 := congrFun h (k + 1)
    have h2 : f (k + 1 - 1) = g (k + 1 - 1) := h1
    rwa [add_sub_cancel_right] at h2
  · intro g hg
    obtain ⟨N, hN⟩ := hg
    refine ⟨fun k => g (k + 1), ⟨max N 0 + 1, fun k hk => ?_⟩, ?_⟩
    · show g (k + 1) = 0
      apply hN
      omega
    · funext k
      show g (k - 1 + 1) = g k
      rw [sub_add_cancel]
  · intro p hp
    obtain ⟨N, hN⟩ := hp
    exact ⟨N, fun j hj => by rw [hTD, hN j hj, mul_zero]⟩
  · intro p
    constructor
    · rintro ⟨-, hz⟩
      refine ⟨p 0, ?_⟩
      funext n
      by_cases hn : n = 0
      · subst hn
        show p 0 = if (0 : Nat) = 0 then p 0 else 0
        rw [if_pos rfl]
      · have h := congrFun hz n
        rw [hTD] at h
        have h1 : ((n : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        show p n = if n = 0 then p 0 else 0
        rw [if_neg hn]
        exact (mul_eq_zero.mp h).resolve_left h1
    · rintro ⟨c, rfl⟩
      refine ⟨⟨1, fun j hj => ?_⟩, ?_⟩
      · show (if j = 0 then c else 0) = 0
        rw [if_neg (by omega : ¬ j = 0)]
      · funext n
        rw [hTD]
        show ((n : Nat) : ℚ) * (if n = 0 then c else 0) = 0
        by_cases hn : n = 0
        · subst hn
          simp
        · rw [if_neg hn, mul_zero]
  · intro c1 c2 h
    have h0 := congrFun h 0
    have h1 : (if (0 : Nat) = 0 then c1 else 0) = (if (0 : Nat) = 0 then c2 else 0) := h0
    simpa using h1
  · intro h
    have h0 := congrFun h 0
    have h1 : (if (0 : Nat) = 0 then (1 : ℚ) else 0) = 0 := h0
    simp at h1
  · intro q hq
    obtain ⟨N, hN⟩ := hq
    constructor
    · rintro ⟨p, -, hp⟩
      rw [← hp, hTD]
      simp
    · intro h0
      refine ⟨fun n => q n / (n : ℚ), ⟨N, fun j hj => ?_⟩, ?_⟩
      · show q j / (j : ℚ) = 0
        rw [hN j hj, zero_div]
      · funext n
        rw [hTD]
        show ((n : Nat) : ℚ) * (q n / (n : ℚ)) = q n
        by_cases hn : n = 0
        · subst hn
          simp [h0]
        · have h1 : ((n : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
          rw [mul_comm, div_mul_cancel₀ _ h1]
  · rintro ⟨p, -, hp⟩
    have h0 := congrFun hp 0
    rw [hTD] at h0
    have h1 : ((0 : Nat) : ℚ) * p 0 = 1 := h0
    simp at h1
  · intro q hq
    obtain ⟨N, hN⟩ := hq
    refine ⟨fun n => q n / (n : ℚ), ⟨N, fun j hj => ?_⟩, ?_⟩
    · show q j / (j : ℚ) = 0
      rw [hN j hj, zero_div]
    · funext n
      show q n = (if n = 0 then q 0 else 0) + actTD (fun n => q n / (n : ℚ)) n
      rw [hTD]
      show q n = (if n = 0 then q 0 else 0) + (n : ℚ) * (q n / (n : ℚ))
      by_cases hn : n = 0
      · subst hn
        simp
      · have h1 : ((n : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        rw [if_neg hn, zero_add, mul_comm, div_mul_cancel₀ _ h1]

end OMA.MO418970

theorem OMA.solution : type_of% @OMA.S_mo_418970.main := by
  exact OMA.MO418970.main'
