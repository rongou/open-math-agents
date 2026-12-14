import OMAStatements.S_mo_458327
import Mathlib

namespace OMA.MO458327

open OMA.S_mo_458327

open OMA.S_mo_458327

theorem step (p : IntPoly) (n a : ℕ) (t u : ℤ) (ha : 1 ≤ a)
    (h1 : ∀ k, n < k → p k = 0) (h2 : p n = t) (h3 : ∀ k, k + 1 = n → p k = u)
    (h4 : n = 0 → u = 0) :
    (∀ k, n + a < k → polyMulOneMinus p a k = 0) ∧ polyMulOneMinus p a (n + a) = -t ∧
    (∀ k, k + 1 = n + a → polyMulOneMinus p a k = (if a = 1 then t else 0) - u) ∧
    (n + a = 0 → (if a = 1 then t else 0) - u = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    show (if k < a then p k else p k - p (k - a)) = 0
    have e1 := h1 k (by omega)
    have e2 := h1 (k - a) (by omega)
    rw [if_neg (by omega : ¬ k < a), e1, e2]
    simp
  · show (if n + a < a then p (n + a) else p (n + a) - p (n + a - a)) = -t
    have e1 := h1 (n + a) (by omega)
    have e2 : n + a - a = n := by omega
    rw [if_neg (by omega : ¬ n + a < a), e1, e2, h2]
    simp
  · intro k hk
    show (if k < a then p k else p k - p (k - a)) = (if a = 1 then t else 0) - u
    by_cases hn : n = 0
    · have hu := h4 hn
      rw [if_pos (by omega : k < a), hu]
      by_cases ha1 : a = 1
      · have hk0 : k = n := by omega
        rw [if_pos ha1, hk0, h2]
        simp
      · rw [if_neg ha1, h1 k (by omega)]
        simp
    · rw [if_neg (by omega : ¬ k < a), h3 (k - a) (by omega)]
      by_cases ha1 : a = 1
      · have hk0 : k = n := by omega
        rw [if_pos ha1, hk0, h2]
      · rw [if_neg ha1, h1 k (by omega)]
  · intro h; omega

theorem denom (a : Fin 5 → ℕ) (ha : ∀ i : Fin 5, a i ≥ 1) :
    (∀ k, weightSum a < k → weightDenom a k = 0) ∧ weightDenom a (weightSum a) = -1 ∧
    (∀ k, k + 1 = weightSum a → weightDenom a k = (countWeightOne a : ℤ)) := by
  have a1 : ∀ k, 0 < k → polyOne k = 0 := by
    intro k hk
    show (if k = 0 then (1 : ℤ) else 0) = 0
    rw [if_neg (by omega : ¬ k = 0)]
  have a2 : polyOne 0 = 1 := rfl
  have a3 : ∀ k, k + 1 = 0 → polyOne k = 0 := fun k hk => absurd hk (by omega)
  have a4 : (0 : ℕ) = 0 → (0 : ℤ) = 0 := fun _ => rfl
  obtain ⟨b1, b2, b3, b4⟩ := step polyOne 0 (a 0) 1 0 (ha 0) a1 a2 a3 a4
  obtain ⟨c1, c2, c3, c4⟩ := step _ _ (a 1) _ _ (ha 1) b1 b2 b3 b4
  obtain ⟨d1, d2, d3, d4⟩ := step _ _ (a 2) _ _ (ha 2) c1 c2 c3 c4
  obtain ⟨e1, e2, e3, e4⟩ := step _ _ (a 3) _ _ (ha 3) d1 d2 d3 d4
  obtain ⟨f1, f2, f3, f4⟩ := step _ _ (a 4) _ _ (ha 4) e1 e2 e3 e4
  have hs : weightSum a = 0 + a 0 + a 1 + a 2 + a 3 + a 4 := by unfold weightSum; omega
  refine ⟨fun k hk => f1 k (by omega), ?_, fun k hk => ?_⟩
  · rw [hs]; exact f2.trans (by norm_num)
  · have h := f3 k (by omega)
    refine h.trans ?_
    unfold countWeightOne
    split_ifs <;> norm_num

theorem main' : 
    (forall h01 h02 : Nat, h01 = 0 -> surfaceChi h01 h02 >= 1 /\ surfaceChi h01 h02 ≠ 0) /\
    (p4HypersurfaceChi 5 = 0 /\ forall d : Nat, d >= 6 -> p4HypersurfaceChi d <= -4) /\
    (forall a : Fin 5 -> Nat, (forall i : Fin 5, a i >= 1) ->
      weightDenom a 0 = 1 /\
      (forall k : Nat, k >= weightSum a -> remainderNum a k = 0) /\
      remainderNum a 0 = 1 - (countWeightOne a : Int)) /\
    (IsWellFormedWeights fletcherWeights /\
     fletcherDeg = weightSum fletcherWeights + 1 /\
     (forall i : Fin 5, fletcherDeg % fletcherWeights i = 0) /\
     (forall x : Fin 5 -> Int,
       (12 * (x 0) ^ 11 = 0 /\ 6 * (x 1) ^ 5 = 0 /\ 6 * (x 2) ^ 5 = 0 /\
        4 * (x 3) ^ 3 = 0 /\ 4 * (x 4) ^ 3 = 0) -> forall i : Fin 5, x i = 0) /\
     IsTerminalCyclicQuotient 2 1 1 1 /\
     IsTerminalCyclicQuotient 3 1 2 2 /\
     countWeightOne fletcherWeights = 1 /\
     remainderNum fletcherWeights 0 = 0)
    := by
  have key : ∀ n : ℤ, 5 ≤ n → 5 ≤ (n * (n - 1) * (n - 2) * (n - 3)) / 24 := by
    intro n hn
    apply Int.le_ediv_of_mul_le (by norm_num)
    have ht : 0 ≤ n - 5 := by linarith
    nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht,
      mul_nonneg (mul_nonneg ht ht) (mul_nonneg ht ht)]
  have P3 : ∀ a : Fin 5 → ℕ, (∀ i : Fin 5, a i ≥ 1) →
      weightDenom a 0 = 1 ∧ (∀ k : ℕ, k ≥ weightSum a → remainderNum a k = 0) ∧
      remainderNum a 0 = 1 - (countWeightOne a : ℤ) := by
    intro a ha
    have p0 : ∀ (p : IntPoly) (b : ℕ), 1 ≤ b → polyMulOneMinus p b 0 = p 0 := by
      intro p b hb
      show (if 0 < b then p 0 else p 0 - p (0 - b)) = p 0
      rw [if_pos (by omega : 0 < b)]
    have hD0 : weightDenom a 0 = 1 := by
      unfold weightDenom
      rw [p0 _ _ (ha 4), p0 _ _ (ha 3), p0 _ _ (ha 2), p0 _ _ (ha 1), p0 _ _ (ha 0)]
      rfl
    have hs5 : 5 ≤ weightSum a := by
      have h0 := ha 0
      have h1 := ha 1
      have h2 := ha 2
      have h3 := ha 3
      have h4 := ha 4
      unfold weightSum; omega
    obtain ⟨D1, D2, D3⟩ := denom a ha
    refine ⟨hD0, ?_, ?_⟩
    · intro k hk
      show ((if k = 0 then (1 : ℤ) else 0) - (if k = weightSum a + 1 then 1 else 0)) -
        ((if k = 0 then 0 else weightDenom a (k - 1)) + (countWeightOne a : ℤ) * weightDenom a k) = 0
      have hk0 : ¬ k = 0 := by omega
      rw [if_neg hk0, if_neg hk0]
      rcases Nat.lt_trichotomy k (weightSum a + 1) with h | h | h
      · have e1 : weightDenom a (k - 1) = (countWeightOne a : ℤ) := D3 (k - 1) (by omega)
        have e2 : weightDenom a k = -1 := by rw [show k = weightSum a by omega]; exact D2
        rw [if_neg (by omega : ¬ k = weightSum a + 1), e1, e2]; ring
      · have e1 : weightDenom a (k - 1) = -1 := by rw [show k - 1 = weightSum a by omega]; exact D2
        have e2 : weightDenom a k = 0 := D1 k (by omega)
        rw [if_pos h, e1, e2]; ring
      · have e1 : weightDenom a (k - 1) = 0 := D1 (k - 1) (by omega)
        have e2 : weightDenom a k = 0 := D1 k (by omega)
        rw [if_neg (by omega : ¬ k = weightSum a + 1), e1, e2]; ring
    · show ((if (0 : ℕ) = 0 then (1 : ℤ) else 0) - (if 0 = weightSum a + 1 then 1 else 0)) -
        ((if (0 : ℕ) = 0 then 0 else weightDenom a (0 - 1)) + (countWeightOne a : ℤ) * weightDenom a 0) =
        1 - (countWeightOne a : ℤ)
      have hne : ¬ (0 = weightSum a + 1) := by omega
      rw [hD0, if_neg hne]; simp
  have hf : ∀ i : Fin 5, fletcherWeights i ≥ 1 := by decide
  have hc : countWeightOne fletcherWeights = 1 := by decide
  refine ⟨?_, ⟨?_, ?_⟩, P3, ⟨?_, ?_, ?_, ?_, ?_, ?_, hc, ?_⟩⟩
  · intro h01 h02 h
    subst h
    unfold surfaceChi
    constructor <;> omega
  · decide
  · intro d hd
    have h5 := key ((d - 1 : ℕ) : ℤ) (by omega)
    unfold p4HypersurfaceChi choose4
    omega
  · unfold IsWellFormedWeights; decide
  · decide
  · decide
  · intro x hx i
    obtain ⟨h0, h1, h2, h3, h4⟩ := hx
    have e0 : x 0 = 0 := by simpa using h0
    have e1 : x 1 = 0 := by simpa using h1
    have e2 : x 2 = 0 := by simpa using h2
    have e3 : x 3 = 0 := by simpa using h3
    have e4 : x 4 = 0 := by simpa using h4
    match i with
    | ⟨0, _⟩ => exact e0
    | ⟨1, _⟩ => exact e1
    | ⟨2, _⟩ => exact e2
    | ⟨3, _⟩ => exact e3
    | ⟨4, _⟩ => exact e4
  · exact ⟨le_refl _, fun k h1 h2 => by omega⟩
  · refine ⟨by norm_num, fun k h1 h2 => ?_⟩
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl <;> decide
  · rw [(P3 fletcherWeights hf).2.2, hc]; norm_num

end OMA.MO458327

theorem OMA.solution : type_of% @OMA.S_mo_458327.main := by
  exact OMA.MO458327.main'
