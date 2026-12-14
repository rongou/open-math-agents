import OMAStatements.S_mo_495264
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  constructor
  · intro h a b
    have h1 := h (fun y z => mem y z)
    unfold OMA.S_mo_495264.Schema at h1
    exact h1 (fun a' _ => ⟨fun _ => a', rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩) a b
      (fun y => Iff.rfl) (fun y => Iff.rfl)
  · intro _ h a b hca hcb
    obtain ⟨p, hp, hcp⟩ := hca
    obtain ⟨q, hq, hcq⟩ := hcb
    classical
    have hrep : ∀ (c : A) (m k : ℕ), 1 ≤ m → OMA.S_mo_495264.Cyc mem c m →
        OMA.S_mo_495264.Cyc mem c (m * k) := by
      intro c m k hm hc
      obtain ⟨x, hx0, hxm, hstep⟩ := hc
      refine ⟨fun i => x (i % m), ?_, ?_, ?_⟩
      · show x (0 % m) = c
        rw [Nat.zero_mod, hx0]
      · show x (m * k % m) = c
        rw [Nat.mul_mod_right, hx0]
      · intro i _
        have hlt : i % m < m := Nat.mod_lt _ (by omega)
        have e : (i + 1) % m = (i % m + 1) % m := (Nat.mod_add_mod i m 1).symm
        show mem (x (i % m)) (x ((i + 1) % m))
        by_cases hlast : i % m + 1 = m
        · rw [e, hlast, Nat.mod_self, hx0, ← hxm]
          have h2 := hstep (i % m) hlt
          rwa [hlast] at h2
        · rw [e, Nat.mod_eq_of_lt (show i % m + 1 < m by omega)]
          exact hstep (i % m) hlt
    have hn : 1 ≤ p * q := Nat.mul_pos hp hq
    have hS := h (p * q) hn (fun y z => if z = a ∨ z = b then mem y z else ¬ mem y z)
    unfold OMA.S_mo_495264.Schema at hS
    refine hS ?_ a b ?_ ?_
    · intro a' ha'
      by_cases hab : a' = a ∨ a' = b
      · rcases hab with rfl | rfl
        · exact hrep _ p q hp hcp
        · have h3 := hrep _ q p hq hcq
          rwa [mul_comm] at h3
      · exfalso
        have h2 := ha' a
        simp only [hab, if_false] at h2
        by_cases hm : mem a a'
        · exact (h2.mp hm) hm
        · exact hm (h2.mpr hm)
    · intro y
      simp
    · intro y
      simp
