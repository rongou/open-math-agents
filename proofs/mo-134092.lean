import OMAStatements.S_mo_134092
import Mathlib

-- Proof against the statement in pull request 126532.

namespace OMA.S_mo_134092.W
open OMA.S_mo_134092

theorem core {r : ℕ} (bb y : Bool) (a : Fin r → Bool) (c : Fin r → ℝ) :
    (bit y = bit bb + ∑ j, c j * (bit (a j) - bit bb)) ↔
      (bit (flip bb y) = ∑ j, c j * bit (flip bb (a j))) := by
  cases bb
  · simp [bit, flip]
  · have hs : ∑ j, c j * (bit (a j) - bit true) = - ∑ j, c j * bit (flip true (a j)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      cases a j <;> simp [bit, flip]
    have hy : bit (flip true y) = 1 - bit y := by cases y <;> simp [bit, flip]
    rw [hs, hy]
    have : bit true = 1 := by simp [bit]
    rw [this]
    constructor <;> intro h <;> linarith

theorem bit_inj (u v : Bool) (h : bit u = bit v) : u = v := by
  cases u <;> cases v <;> simp_all [bit]

theorem sol : ∀ D r : ℕ, ∀ (b : Fin D → Bool) (a : Fin r → Fin D → Bool)
    (y : Fin D → Bool), affineMember b a y ↔ profileTest b a y := by
  intro D r b a y
  constructor
  · rintro ⟨c, hc⟩
    have key : ∀ i, bit (flip (b i) (y i)) = ∑ j, c j * bit (profile b a i j) := by
      intro i
      exact (core (b i) (y i) (fun j => a j i) c).mp (hc i)
    classical
    refine ⟨fun p => if (∑ j, c j * bit (p j)) = 1 then true else false, c, ?_, ?_⟩
    · intro i
      dsimp only
      rw [← key i]
      generalize flip (b i) (y i) = v
      cases v <;> simp [bit]
    · rintro p ⟨i, rfl⟩
      dsimp only
      rw [← key i]
      generalize flip (b i) (y i) = v
      cases v <;> simp [bit]
  · rintro ⟨t, c, ht, hp⟩
    refine ⟨c, fun i => ?_⟩
    apply (core (b i) (y i) (fun j => a j i) c).mpr
    rw [← ht i]
    exact hp _ ⟨i, rfl⟩

end OMA.S_mo_134092.W

theorem OMA.solution : type_of% @OMA.S_mo_134092.main := OMA.S_mo_134092.W.sol
