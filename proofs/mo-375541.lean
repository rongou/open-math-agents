import OMAStatements.S_mo_375541

open OMA.S_mo_375541

namespace OMA.P_mo_375541

theorem le_iff_aux : ∀ n : ℕ, ∀ g h : Game, sizeOf g + sizeOf h < n →
    (conwayLE g h ↔ value g ≤ value h)
  | 0 => fun g h hs => by omega
  | n + 1 => fun g h hs => by
    have ih := le_iff_aux n
    cases g with
    | zero =>
      cases h with
      | zero => unfold conwayLE; simp [value]
      | left b => unfold conwayLE; simp only [value, true_iff]; omega
      | right b =>
        unfold conwayLE
        simp only [Game.right.sizeOf_spec, Game.zero.sizeOf_spec] at hs
        rw [ih b .zero (by simp; omega)]
        simp only [value]; omega
    | left a =>
      cases h with
      | zero =>
        unfold conwayLE
        simp only [Game.left.sizeOf_spec, Game.zero.sizeOf_spec] at hs
        rw [ih .zero a (by simp; omega)]
        simp only [value]; omega
      | left b =>
        unfold conwayLE
        simp only [Game.left.sizeOf_spec] at hs
        rw [ih (.left b) a (by simp; omega)]
        simp only [value]; omega
      | right b =>
        unfold conwayLE
        simp only [Game.left.sizeOf_spec, Game.right.sizeOf_spec] at hs
        rw [ih (.right b) a (by simp; omega), ih b (.left a) (by simp; omega)]
        simp only [value]; omega
    | right a =>
      cases h with
      | zero => unfold conwayLE; simp only [value, true_iff]; omega
      | left b => unfold conwayLE; simp only [value, true_iff]; omega
      | right b =>
        unfold conwayLE
        simp only [Game.right.sizeOf_spec] at hs
        rw [ih b (.right a) (by simp; omega)]
        simp only [value]; omega

theorem iterL (k : ℕ) : value ((fun g => Game.left g)^[k] .zero) = k := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [value, ih]; omega

theorem iterR (k : ℕ) : value ((fun g => Game.right g)^[k] .zero) = -(k : ℤ) := by
  induction k with
  | zero => simp [value]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    simp only [value, ih]; omega

theorem plays (accelerated : Bool) : ∀ k n, (step accelerated)^[k] n = 1 →
    PlaysToOne accelerated n (build accelerated k n)
  | 0, n, h => by
    simp only [Function.iterate_zero, id] at h
    subst h
    simp only [build]
    exact PlaysToOne.stop
  | k + 1, n, h => by
    by_cases h1 : n = 1
    · subst h1
      simp only [build, if_true]
      exact PlaysToOne.stop
    · rw [Function.iterate_succ_apply] at h
      have ih := plays accelerated k (step accelerated n) h
      simp only [build, h1, if_false]
      by_cases h2 : n % 2 = 0
      · simp only [h2, if_true]
        exact PlaysToOne.even h1 h2 ih
      · simp only [h2, if_false]
        exact PlaysToOne.odd h1 h2 ih

end OMA.P_mo_375541

theorem OMA.solution : type_of% @OMA.S_mo_375541.main := by
  refine ⟨fun g h => OMA.P_mo_375541.le_iff_aux _ g h (Nat.lt_succ_self _), ?_,
    OMA.P_mo_375541.plays⟩
  intro z
  cases z with
  | ofNat n =>
    cases n with
    | zero => simp [canonical, value]
    | succ n =>
      simp only [canonical]
      rw [OMA.P_mo_375541.iterL]; simp
  | negSucc n =>
    simp only [canonical]
    rw [OMA.P_mo_375541.iterR]; simp [Int.negSucc_eq]
