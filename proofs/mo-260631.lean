-- Upstream: statements/mo-260631.lean (declaration OMA.S_mo_260631.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_260631
import Mathlib

open OMA.S_mo_260631

namespace SBmo260631

theorem tp_succ (s : ℕ → ℤ) (r k : ℕ) (h : r ≤ k) :
    tailProd s r (k + 1) = tailProd s r k * s k := by
  simp [tailProd, h]

theorem tp_self (s : ℕ → ℤ) (k : ℕ) : tailProd s k k = 1 := by
  cases k <;> simp [tailProd]

theorem sp_aux (s e : ℕ → ℤ) (k : ℕ) : ∀ j, j ≤ k →
    sumProd (fun r => tailProd s (r + 1) (k + 1)) e j =
      s k * sumProd (fun r => tailProd s (r + 1) k) e j
  | 0, _ => by simp [sumProd]
  | j + 1, hj => by
    simp only [sumProd]
    rw [sp_aux s e k j (by omega), tp_succ s (j + 1) k (by omega)]
    ring

theorem towerH_eq (s e : ℕ → ℤ) (h : ℤ) : ∀ k,
    towerH s e h k = tailProd s 0 k * h - sumProd (fun r => tailProd s (r + 1) k) e k
  | 0 => by simp [towerH, tailProd, sumProd]
  | k + 1 => by
    have ih := towerH_eq s e h k
    simp only [towerH, sumProd]
    rw [ih, sp_aux s e k k le_rfl, tp_succ s 0 k (Nat.zero_le _), tp_self]
    ring

theorem tbs_eq (s a e : ℕ → ℤ) (h : ℤ) : ∀ k,
    towerBasisSum s a e h (k + 1) = s 0 * a 0 * h - sumProd a e (k + 1)
  | 0 => by simp [towerBasisSum, towerH, sumProd]; ring
  | k + 1 => by
    have ih := tbs_eq s a e h k
    simp only [towerBasisSum]
    rw [ih]
    simp only [towerH, sumProd]
    ring

theorem tbs_pos (s a e : ℕ → ℤ) (h : ℤ) (k : ℕ)
    (hH : ∀ r, r < k → 0 ≤ towerH s e h r)
    (hs : ∀ r, r + 1 < k → s (r + 1) * a (r + 1) ≤ a r) : ∀ m, m + 1 ≤ k →
    0 ≤ towerBasisSum s a e h (m + 1) - a m * towerH s e h (m + 1)
  | 0, _ => by simp [towerBasisSum]
  | m + 1, hm => by
    have ih := tbs_pos s a e h k hH hs m (by omega)
    have e1 : towerBasisSum s a e h (m + 1 + 1) =
        towerBasisSum s a e h (m + 1) - a m * towerH s e h (m + 1) +
          (a m - s (m + 1) * a (m + 1)) * towerH s e h (m + 1) +
          a (m + 1) * towerH s e h (m + 1 + 1) := by
      simp only [towerBasisSum]
    have h1 := hH (m + 1) (by omega)
    have h2 := hs m (by omega)
    rw [e1]
    nlinarith [mul_nonneg (sub_nonneg.2 h2) h1]

end SBmo260631

open SBmo260631 in
theorem OMA.solution : type_of% @OMA.S_mo_260631.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n a b m
    simp only [pair3, curveF1, curveF2, curveLPrime]
    refine ⟨by ring, by ring, by ring, fun hm => ⟨fun ⟨h1, h2, h3⟩ => ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ => ⟨by nlinarith, by linarith, by linarith⟩⟩, fun hm => by linarith,
      fun hab => by linarith⟩
  · intro n a b n1 n2 m h e1 e2
    have key : pair3 n a b h e1 e2 =
        b * pair3 (n2 * n1) n2 1 h e1 e2 + (a - n2 * b) * pair3 n1 1 0 h e1 e2 +
          (n - n1 * a) * h := by
      simp only [pair3]; ring
    refine ⟨key, ?_, ?_⟩
    · simp only [pair3, curveLPrime]
      constructor <;> intro hx <;> linarith
    · intro H2 H1 hh hb hab hna
      rw [key]
      nlinarith [mul_pos hb H2, mul_nonneg (sub_nonneg.2 hab) H1,
        mul_nonneg (sub_nonneg.2 hna) hh]
  · intro k hk s a e n h
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hpair : towerPair n a e h (j + 1) = (n - s 0 * a 0) * h + towerBasisSum s a e h (j + 1) := by
      rw [tbs_eq]; simp only [towerPair]; ring
    refine ⟨towerH_eq s e h (j + 1), hpair, ?_⟩
    intro hHk hH ha hs hn
    simp only [Nat.add_sub_cancel] at ha
    have h0 : 0 ≤ h := by simpa [towerH] using hH 0 (by omega)
    have hb := tbs_pos s a e h (j + 1) hH hs j le_rfl
    rw [hpair]
    nlinarith [mul_pos ha hHk, mul_nonneg (sub_nonneg.2 hn) h0]
