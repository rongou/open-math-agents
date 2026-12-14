import OMAStatements.S_mo_106381
import Mathlib

namespace OMA.S_mo_106381

lemma atom_mul_eq_zero_of_sq_eq_zero
    {M : Type*} [CommMonoidWithZero M] {f a : M}
    (hf : Atom f) (ha : a * a = 0) : f * a = 0 := by
  by_contra hfa
  have h1 : BLe (f * a) f := by
    intro z hz
    calc
      (f * a) * z = (f * z) * a := by ac_rfl
      _ = 0 := by rw [hz, zero_mul]
  have h2 : BLe f (f * a) := hf.2 (f * a) hfa h1
  have hzero : f * a = 0 := h2 a (by
    calc
      (f * a) * a = f * (a * a) := by rw [mul_assoc]
      _ = 0 := by rw [ha, mul_zero])
  exact hfa hzero

lemma ble_of_atom_mul_ne_zero
    {M : Type*} [CommMonoidWithZero M] {f x : M}
    (hf : Atom f) (h : f * x ≠ 0) : BLe f x := by
  have h1 : BLe (f * x) f := by
    intro z hz
    calc
      (f * x) * z = (f * z) * x := by ac_rfl
      _ = 0 := by rw [hz, zero_mul]
  have h2 : BLe f (f * x) := hf.2 (f * x) h h1
  intro z hxz
  apply h2 z
  calc
    (f * x) * z = f * (x * z) := by rw [mul_assoc]
    _ = 0 := by rw [hxz, mul_zero]

end OMA.S_mo_106381

open OMA.S_mo_106381

theorem OMA.solution : type_of% @OMA.S_mo_106381.main := by
  intro M _ _ wedge hwedge
  constructor
  · intro hL
    rcases hL with ⟨f, hfAtom, hfaith⟩
    have hfaith' : ∀ z : M, wedge f * z = 0 ↔ z = 0 := by
      intro z
      simpa using hfaith z
    have hExistsMul : ∀ {x : M}, x ≠ 0 → ∃ n : ℕ, f n * x ≠ 0 := by
      intro x hx
      by_contra h
      have hall : ∀ n : ℕ, f n * x = 0 := by
        intro n
        by_contra hn
        exact h ⟨n, hn⟩
      have hw : wedge f * x = 0 := (hwedge f x).2 hall
      have hx0 : x = 0 := (hfaith' x).1 hw
      exact hx hx0
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨f, hfAtom, ?_⟩
      intro a ha
      rcases hExistsMul ha.1 with ⟨n, hfn⟩
      have hB : BLe (f n) a := ble_of_atom_mul_ne_zero (hfAtom n) hfn
      have hB' : BLe a (f n) := ha.2 (f n) (hfAtom n).1 hB
      exact ⟨n, hB', hB⟩
    · intro x hx
      rcases hExistsMul hx with ⟨n, hfnx⟩
      exact ⟨f n, hfAtom n, ble_of_atom_mul_ne_zero (hfAtom n) hfnx⟩
    · intro a ha hsq
      have hall : ∀ n : ℕ, f n * a = 0 := fun n =>
        atom_mul_eq_zero_of_sq_eq_zero (hfAtom n) hsq
      have hw : wedge f * a = 0 := (hwedge f a).2 hall
      have ha0 : a = 0 := (hfaith' a).1 hw
      exact ha.1 ha0
  · intro hR
    rcases hR with ⟨hEnum, hBelow, hSquare⟩
    rcases hEnum with ⟨f, hfAtom, hfAll⟩
    refine ⟨f, hfAtom, ?_⟩
    have hfaith' : ∀ z : M, wedge f * z = 0 ↔ z = 0 := by
      intro z
      constructor
      · intro hw
        by_contra hz
        rcases hBelow z hz with ⟨a, ha, hBaz⟩
        rcases hfAll a ha with ⟨n, hBaf, _⟩
        have hfnz : f n * z ≠ 0 := by
          intro hfnz
          have haz : a * z = 0 := hBaf z hfnz
          have hza : z * a = 0 := by
            rw [mul_comm]
            exact haz
          have haa : a * a = 0 := hBaz a hza
          exact hSquare a ha haa
        have hall : ∀ n : ℕ, f n * z = 0 := (hwedge f z).1 hw
        exact hfnz (hall n)
      · intro hz
        rw [hz, mul_zero]
    intro z
    rw [one_mul]
    exact hfaith' z
