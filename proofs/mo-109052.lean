import OMAStatements.S_mo_109052
import Mathlib

open OMA.S_mo_109052

namespace OMA.P_mo_109052

lemma genusLaw (g h k : Nat) (hh : 1 ≤ h) :
    eulerChar g = (k : Int) * eulerChar h ↔ g = 1 + k * (h - 1) := by
  have castCount : ((1 + k * (h - 1) : Nat) : Int) =
      1 + (k : Int) * ((h : Int) - 1) := by
    push_cast [Nat.cast_sub hh]
    <;> rfl
  constructor
  · intro he
    unfold eulerChar at he
    have hc : (g : Int) = ((1 + k * (h - 1) : Nat) : Int) := by
      rw [castCount]
      nlinarith only [he]
    exact_mod_cast hc
  · intro hg
    unfold eulerChar
    rw [hg, castCount]
    ring

lemma squareV4 (x : Bool × Bool) : v4Mul x x = (false, false) := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

lemma leftIdV4 (x : Bool × Bool) : v4Mul (false, false) x = x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b <;> rfl

lemma noV4 (f : Int → Bool × Bool)
    (hf : ∀ m n : Int, f (m + n) = v4Mul (f m) (f n)) :
    ¬ ∀ y : Bool × Bool, ∃ n : Int, f n = y := by
  have hdouble (m : Int) : f (m + m) = (false, false) :=
    (hf m m).trans (squareV4 (f m))
  have image (n : Int) : f n = (false, false) ∨ f n = f 1 := by
    by_cases he : n % 2 = 0
    · left
      have hn : n = n / 2 + n / 2 := by omega
      exact (congrArg f hn).trans (hdouble (n / 2))
    · right
      have hn : n = n / 2 + n / 2 + 1 := by omega
      calc
        f n = f (n / 2 + n / 2 + 1) := congrArg f hn
        _ = f 1 := by rw [hf, hdouble, leftIdV4]
  intro hs
  obtain ⟨m, hm⟩ := hs (true, false)
  obtain ⟨n, hn⟩ := hs (false, true)
  have hm' : (true, false) = f 1 := by
    rcases image m with hz | ho
    · rw [hm] at hz
      contradiction
    · exact hm.symm.trans ho
  have hn' : (false, true) = f 1 := by
    rcases image n with hz | ho
    · rw [hn] at hz
      contradiction
    · exact hn.symm.trans ho
  exact (by decide : (true, false) ≠ (false, true)) (hm'.trans hn'.symm)

lemma noS3 (f : Int → S3)
    (hf : ∀ m n : Int, f (m + n) = s3Mul (f m) (f n)) :
    ¬ ∀ y : S3, ∃ n : Int, f n = y := by
  intro hs
  obtain ⟨m, hm⟩ := hs .s
  obtain ⟨n, hn⟩ := hs .r
  have hc : s3Mul (f m) (f n) = s3Mul (f n) (f m) :=
    (hf m n).symm.trans ((congrArg f (add_comm m n)).trans (hf n m))
  rw [hm, hn] at hc
  exact (by decide : s3Mul .s .r ≠ s3Mul .r .s) hc

end OMA.P_mo_109052

open OMA.P_mo_109052

theorem OMA.solution : type_of% @OMA.S_mo_109052.main := by
  refine ⟨fun g h k _ hh => genusLaw g h k hh, ?_, ?_⟩
  · refine ⟨rfl, rfl, ?_, noV4⟩
    rintro ⟨a, b⟩
    refine ⟨a, b, ?_⟩
    cases a <;> cases b <;> rfl
  · refine ⟨rfl, rfl, by decide, ?_, noS3⟩
    intro x
    cases x
    · exact ⟨false, 0, rfl⟩
    · exact ⟨false, 1, rfl⟩
    · exact ⟨false, 2, rfl⟩
    · exact ⟨true, 0, rfl⟩
    · exact ⟨true, 1, rfl⟩
    · exact ⟨true, 2, rfl⟩
