import OMAStatements.S_mo_349251
import Mathlib.Tactic.Ring

open OMA.S_mo_349251

section Helpers

variable {k L : Type} [CommRing k] [LieRing L] [LieAlgebra k L]

private lemma loopBracket_zero_left (v : ℤ →₀ L) : loopBracket 0 v = 0 := by
  simp [loopBracket]

private lemma loopBracket_zero_right (u : ℤ →₀ L) : loopBracket u 0 = 0 := by
  simp [loopBracket]

private lemma loopBracket_add_left (u₁ u₂ v : ℤ →₀ L) :
    loopBracket (u₁ + u₂) v = loopBracket u₁ v + loopBracket u₂ v := by
  unfold loopBracket
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m x₁ x₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun n _ => ?_
    rw [add_lie, Finsupp.single_add]

private lemma loopBracket_add_right (u v₁ v₂ : ℤ →₀ L) :
    loopBracket u (v₁ + v₂) = loopBracket u v₁ + loopBracket u v₂ := by
  unfold loopBracket
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.sum_add_index']
  · intro n; simp
  · intro n y₁ y₂
    rw [lie_add, Finsupp.single_add]

private lemma loopBracket_single (m n : ℤ) (x y : L) :
    loopBracket (Finsupp.single m x) (Finsupp.single n y) =
      Finsupp.single (m + n) ⁅x, y⁆ := by
  unfold loopBracket
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

private lemma loopCocycle_zero_left (κ : L →ₗ[k] L →ₗ[k] k) (v : ℤ →₀ L) :
    loopCocycle κ 0 v = 0 := by
  simp [loopCocycle]

private lemma loopCocycle_zero_right (κ : L →ₗ[k] L →ₗ[k] k) (u : ℤ →₀ L) :
    loopCocycle κ u 0 = 0 := by
  simp [loopCocycle]

private lemma loopCocycle_add_left (κ : L →ₗ[k] L →ₗ[k] k) (u₁ u₂ v : ℤ →₀ L) :
    loopCocycle κ (u₁ + u₂) v = loopCocycle κ u₁ v + loopCocycle κ u₂ v := by
  unfold loopCocycle
  rw [Finsupp.sum_add_index']
  · intro m; simp
  · intro m x₁ x₂
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun n _ => ?_
    split_ifs <;> simp [map_add, mul_add]

private lemma loopCocycle_add_right (κ : L →ₗ[k] L →ₗ[k] k) (u v₁ v₂ : ℤ →₀ L) :
    loopCocycle κ u (v₁ + v₂) = loopCocycle κ u v₁ + loopCocycle κ u v₂ := by
  unfold loopCocycle
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.sum_add_index']
  · intro n; simp
  · intro n y₁ y₂
    split_ifs <;> simp [map_add, mul_add]

private lemma loopCocycle_single (κ : L →ₗ[k] L →ₗ[k] k) (m n : ℤ) (x y : L) :
    loopCocycle κ (Finsupp.single m x) (Finsupp.single n y) =
      if m + n = 0 then (m : k) * κ x y else 0 := by
  unfold loopCocycle
  rw [Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

private lemma loopCocycle_skew (κ : L →ₗ[k] L →ₗ[k] k) (hsym : ∀ x y : L, κ x y = κ y x)
    (u v : ℤ →₀ L) : loopCocycle κ u v + loopCocycle κ v u = 0 := by
  induction u using Finsupp.induction with
  | zero => simp [loopCocycle_zero_left, loopCocycle_zero_right]
  | single_add m x u _ _ ihu =>
    rw [loopCocycle_add_left, loopCocycle_add_right]
    have h1 : loopCocycle κ (Finsupp.single m x) v + loopCocycle κ v (Finsupp.single m x) = 0 := by
      clear ihu
      induction v using Finsupp.induction with
      | zero => simp [loopCocycle_zero_left, loopCocycle_zero_right]
      | single_add n y v _ _ ihv =>
        rw [loopCocycle_add_right, loopCocycle_add_left]
        have hs : loopCocycle κ (Finsupp.single m x) (Finsupp.single n y) +
            loopCocycle κ (Finsupp.single n y) (Finsupp.single m x) = 0 := by
          rw [loopCocycle_single, loopCocycle_single, add_comm n m]
          split_ifs with h
          · have hn : n = -m := eq_neg_of_add_eq_zero_right h
            rw [hn, Int.cast_neg, hsym y x]
            ring
          · ring
        calc loopCocycle κ (Finsupp.single m x) (Finsupp.single n y) +
              loopCocycle κ (Finsupp.single m x) v +
              (loopCocycle κ (Finsupp.single n y) (Finsupp.single m x) +
               loopCocycle κ v (Finsupp.single m x))
            = (loopCocycle κ (Finsupp.single m x) (Finsupp.single n y) +
               loopCocycle κ (Finsupp.single n y) (Finsupp.single m x)) +
              (loopCocycle κ (Finsupp.single m x) v +
               loopCocycle κ v (Finsupp.single m x)) := by ring
          _ = 0 + 0 := by rw [hs, ihv]
          _ = 0 := add_zero 0
    calc loopCocycle κ (Finsupp.single m x) v + loopCocycle κ u v +
          (loopCocycle κ v (Finsupp.single m x) + loopCocycle κ v u)
        = (loopCocycle κ (Finsupp.single m x) v + loopCocycle κ v (Finsupp.single m x)) +
          (loopCocycle κ u v + loopCocycle κ v u) := by ring
      _ = 0 + 0 := by rw [h1, ihu]
      _ = 0 := add_zero 0

private lemma loopCocycle_jacobi_single (κ : L →ₗ[k] L →ₗ[k] k)
    (hsym : ∀ x y : L, κ x y = κ y x)
    (hinv : ∀ x y z : L, κ ⁅z, x⁆ y + κ x ⁅z, y⁆ = 0)
    (m n r : ℤ) (x y z : L) :
    loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) (Finsupp.single r z) +
    loopCocycle κ (loopBracket (Finsupp.single n y) (Finsupp.single r z)) (Finsupp.single m x) +
    loopCocycle κ (loopBracket (Finsupp.single r z) (Finsupp.single m x)) (Finsupp.single n y) = 0 := by
  rw [loopBracket_single, loopBracket_single, loopBracket_single,
    loopCocycle_single, loopCocycle_single, loopCocycle_single]
  have h1 : m + n + r = 0 ↔ n + r + m = 0 := by constructor <;> intro h <;> omega
  have h2 : m + n + r = 0 ↔ r + m + n = 0 := by constructor <;> intro h <;> omega
  by_cases hsum : m + n + r = 0
  · rw [if_pos hsum, if_pos (h1.mp hsum), if_pos (h2.mp hsum)]
    have hcyc1 : κ ⁅x, y⁆ z = κ ⁅y, z⁆ x := by
      have hc := hsym x ⁅y, z⁆
      have hd : ⁅x, y⁆ = -⁅y, x⁆ := (lie_skew x y).symm
      have he : κ ⁅y, x⁆ z + κ x ⁅y, z⁆ = 0 := hinv x z y
      have hf : κ (-⁅y, x⁆) z = -κ ⁅y, x⁆ z := by rw [map_neg, LinearMap.neg_apply]
      rw [hd, hf]
      have h0 : κ ⁅y, x⁆ z = -κ ⁅y, z⁆ x := eq_neg_of_add_eq_zero_left (by rwa [hc] at he)
      rw [h0, neg_neg]
    have hcyc2 : κ ⁅z, x⁆ y = κ ⁅y, z⁆ x := by
      have hb : ⁅z, y⁆ = -⁅y, z⁆ := (lie_skew z y).symm
      have hc : κ (-⁅y, z⁆) x = -κ ⁅y, z⁆ x := by rw [map_neg, LinearMap.neg_apply]
      have h0 : κ ⁅z, x⁆ y + κ x ⁅z, y⁆ = 0 := hinv x y z
      rw [hb, hsym x (-⁅y, z⁆), hc] at h0
      exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    rw [hcyc1, hcyc2]
    have hcast : ((m + n : ℤ) : k) + ((n + r : ℤ) : k) + ((r + m : ℤ) : k) = 0 := by
      have h2sum : (m + n) + (n + r) + (r + m) = 0 := by omega
      have := congrArg (Int.cast (R := k)) h2sum
      simpa using this
    calc ((m + n : ℤ) : k) * κ ⁅y, z⁆ x + ((n + r : ℤ) : k) * κ ⁅y, z⁆ x +
          ((r + m : ℤ) : k) * κ ⁅y, z⁆ x
        = (((m + n : ℤ) : k) + ((n + r : ℤ) : k) + ((r + m : ℤ) : k)) * κ ⁅y, z⁆ x := by ring
      _ = 0 := by rw [hcast, zero_mul]
  · rw [if_neg hsum, if_neg (mt h1.mpr hsum), if_neg (mt h2.mpr hsum)]
    ring

end Helpers

theorem OMA.solution : type_of% @OMA.S_mo_349251.main := by
  intro k L _ _ _ κ hsym hinv
  refine ⟨?_, ?_⟩
  · intro u
    induction u using Finsupp.induction with
    | zero => exact loopCocycle_zero_left κ 0
    | single_add m x u _ _ ih =>
      rw [loopCocycle_add_left, loopCocycle_add_right, loopCocycle_add_right]
      have hss : loopCocycle κ (Finsupp.single m x) (Finsupp.single m x) = 0 := by
        rw [loopCocycle_single]
        split_ifs with h
        · have hm : m = 0 := by omega
          simp [hm]
        · rfl
      have hsk := loopCocycle_skew κ hsym (Finsupp.single m x) u
      calc loopCocycle κ (Finsupp.single m x) (Finsupp.single m x) +
            loopCocycle κ (Finsupp.single m x) u +
            (loopCocycle κ u (Finsupp.single m x) + loopCocycle κ u u)
          = loopCocycle κ (Finsupp.single m x) (Finsupp.single m x) +
            (loopCocycle κ (Finsupp.single m x) u + loopCocycle κ u (Finsupp.single m x)) +
            loopCocycle κ u u := by ring
        _ = 0 + 0 + 0 := by rw [hss, hsk, ih]
        _ = 0 := by ring
  · intro u v w
    induction u using Finsupp.induction with
    | zero =>
      simp [loopBracket_zero_left, loopBracket_zero_right,
        loopCocycle_zero_left, loopCocycle_zero_right]
    | single_add m x u _ _ ihu =>
      simp only [loopBracket_add_left, loopBracket_add_right,
        loopCocycle_add_left, loopCocycle_add_right]
      have h1 :
          loopCocycle κ (loopBracket (Finsupp.single m x) v) w +
          loopCocycle κ (loopBracket v w) (Finsupp.single m x) +
          loopCocycle κ (loopBracket w (Finsupp.single m x)) v = 0 := by
        clear ihu
        induction v using Finsupp.induction with
        | zero =>
          simp [loopBracket_zero_left, loopBracket_zero_right,
            loopCocycle_zero_left, loopCocycle_zero_right]
        | single_add n y v _ _ ihv =>
          simp only [loopBracket_add_left, loopBracket_add_right,
            loopCocycle_add_left, loopCocycle_add_right]
          have h2 :
              loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) w +
              loopCocycle κ (loopBracket (Finsupp.single n y) w) (Finsupp.single m x) +
              loopCocycle κ (loopBracket w (Finsupp.single m x)) (Finsupp.single n y) = 0 := by
            clear ihv
            induction w using Finsupp.induction with
            | zero =>
              simp [loopBracket_zero_left, loopBracket_zero_right,
                loopCocycle_zero_left, loopCocycle_zero_right]
            | single_add r z w _ _ ihw =>
              simp only [loopBracket_add_left, loopBracket_add_right,
                loopCocycle_add_left, loopCocycle_add_right]
              have hs := loopCocycle_jacobi_single κ hsym hinv m n r x y z
              calc (loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) (Finsupp.single r z) +
                    loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) w) +
                   (loopCocycle κ (loopBracket (Finsupp.single n y) (Finsupp.single r z)) (Finsupp.single m x) +
                    loopCocycle κ (loopBracket (Finsupp.single n y) w) (Finsupp.single m x)) +
                   (loopCocycle κ (loopBracket (Finsupp.single r z) (Finsupp.single m x)) (Finsupp.single n y) +
                    loopCocycle κ (loopBracket w (Finsupp.single m x)) (Finsupp.single n y))
                  = (loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) (Finsupp.single r z) +
                     loopCocycle κ (loopBracket (Finsupp.single n y) (Finsupp.single r z)) (Finsupp.single m x) +
                     loopCocycle κ (loopBracket (Finsupp.single r z) (Finsupp.single m x)) (Finsupp.single n y)) +
                    (loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) w +
                     loopCocycle κ (loopBracket (Finsupp.single n y) w) (Finsupp.single m x) +
                     loopCocycle κ (loopBracket w (Finsupp.single m x)) (Finsupp.single n y)) := by ring
                _ = 0 + 0 := by rw [hs, ihw]
                _ = 0 := add_zero 0
          calc (loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) w +
                loopCocycle κ (loopBracket (Finsupp.single m x) v) w) +
               (loopCocycle κ (loopBracket (Finsupp.single n y) w) (Finsupp.single m x) +
                loopCocycle κ (loopBracket v w) (Finsupp.single m x)) +
               (loopCocycle κ (loopBracket w (Finsupp.single m x)) (Finsupp.single n y) +
                loopCocycle κ (loopBracket w (Finsupp.single m x)) v)
              = (loopCocycle κ (loopBracket (Finsupp.single m x) (Finsupp.single n y)) w +
                 loopCocycle κ (loopBracket (Finsupp.single n y) w) (Finsupp.single m x) +
                 loopCocycle κ (loopBracket w (Finsupp.single m x)) (Finsupp.single n y)) +
                (loopCocycle κ (loopBracket (Finsupp.single m x) v) w +
                 loopCocycle κ (loopBracket v w) (Finsupp.single m x) +
                 loopCocycle κ (loopBracket w (Finsupp.single m x)) v) := by ring
            _ = 0 + 0 := by rw [h2, ihv]
            _ = 0 := add_zero 0
      calc (loopCocycle κ (loopBracket (Finsupp.single m x) v) w +
            loopCocycle κ (loopBracket u v) w) +
           (loopCocycle κ (loopBracket v w) (Finsupp.single m x) +
            loopCocycle κ (loopBracket v w) u) +
           (loopCocycle κ (loopBracket w (Finsupp.single m x)) v +
            loopCocycle κ (loopBracket w u) v)
          = (loopCocycle κ (loopBracket (Finsupp.single m x) v) w +
             loopCocycle κ (loopBracket v w) (Finsupp.single m x) +
             loopCocycle κ (loopBracket w (Finsupp.single m x)) v) +
            (loopCocycle κ (loopBracket u v) w +
             loopCocycle κ (loopBracket v w) u +
             loopCocycle κ (loopBracket w u) v) := by ring
        _ = 0 + 0 := by rw [h1, ihu]
        _ = 0 := add_zero 0
