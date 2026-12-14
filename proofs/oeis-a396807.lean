import OMAStatements.S_oeis_a396807
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open PowerSeries

namespace OeisA396807Proof

open OMA.S_oeis_a396807

private noncomputable def psComp10 (F G : PowerSeries (ZMod 10)) : PowerSeries (ZMod 10) :=
  mk fun n =>
    ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (G ^ k)

private noncomputable def M (a : ZMod 10) : PowerSeries (ZMod 10) :=
  mk fun n => if n = 0 then 0 else a ^ (n - 1)

private lemma coeff_X_mul_ps {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    coeff n (X * f) = if n = 0 then 0 else coeff (n - 1) f := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (X : PowerSeries R) * coeff j f)]
  cases n with
  | zero => simp [coeff_X]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single 1]
    · simp [coeff_X]
    · intro i _ hne; simp [coeff_X, hne]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma one_sub_mul_M (a : ZMod 10) :
    (1 - C a * X) * M a = X := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, coeff_C_mul, coeff_X_mul_ps]
  cases n with
  | zero =>
    simp [M, coeff_X]
  | succ n =>
    rw [coeff_X]
    cases n with
    | zero => simp [M]
    | succ n =>
      simp only [M, coeff_mk, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        show n + 1 + 1 ≠ 1 by omega]
      rw [pow_succ']
      ring

private lemma hockey_stick (k m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), Nat.choose (k + j) k = Nat.choose (k + m + 1) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + (m + 1) = k + m + 1 := by omega
    rw [h1, add_comm, ← Nat.choose_succ_succ (k + m + 1) k]

private lemma coeff_M_pow (b : ZMod 10) :
    ∀ k n : ℕ, 1 ≤ k →
      coeff n (M b ^ k) =
        if k ≤ n then (Nat.choose (n - 1) (k - 1) : ZMod 10) * b ^ (n - k) else 0 := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro n _
    cases k with
    | zero =>
      rw [pow_one]
      simp only [M, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
        coeff_mk]
      by_cases hn : n = 0
      · subst hn; simp
      · have h1 : 1 ≤ n := by omega
        simp [hn, h1]
    | succ k =>
      rw [pow_succ, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => coeff i (M b ^ (k + 1)) * coeff j (M b))]
      have hterm : ∀ i ∈ Finset.range (n + 1),
          coeff i (M b ^ (k + 1)) * coeff (n - i) (M b) =
          if k + 1 ≤ i ∧ i < n then
            (Nat.choose (i - 1) k : ZMod 10) * b ^ (n - (k + 2))
          else 0 := by
        intro i hi
        rw [Finset.mem_range] at hi
        rw [ih i (by omega)]
        simp only [M, coeff_mk, Nat.add_sub_cancel]
        by_cases hcond : k + 1 ≤ i ∧ i < n
        · rcases hcond with ⟨h1, h2⟩
          have hne : n - i ≠ 0 := by omega
          simp only [h1, h2, and_self, ↓reduceIte, hne]
          rw [mul_assoc, ← pow_add]
          have hexp : i - (k + 1) + (n - i - 1) = n - (k + 2) := by omega
          rw [hexp]
        · rw [if_neg hcond]
          by_cases h1 : k + 1 ≤ i
          · have h2 : n - i = 0 := by omega
            simp [h1, h2]
          · simp [h1]
      rw [Finset.sum_congr rfl hterm]
      by_cases hle : k + 2 ≤ n
      · rw [if_pos hle]
        rw [← Finset.sum_filter]
        have hsum :
            ∑ i ∈ (Finset.range (n + 1)).filter (fun i => k + 1 ≤ i ∧ i < n),
              (Nat.choose (i - 1) k : ZMod 10) * b ^ (n - (k + 2)) =
            (∑ j ∈ Finset.range (n - (k + 2) + 1), (Nat.choose (k + j) k : ZMod 10)) *
              b ^ (n - (k + 2)) := by
          rw [Finset.sum_mul]
          symm
          apply Finset.sum_bij (fun j _ => k + 1 + j)
          · intro j hj
            rw [Finset.mem_filter, Finset.mem_range]
            rw [Finset.mem_range] at hj
            omega
          · intro j1 _ j2 _ heq; omega
          · intro i hi
            rw [Finset.mem_filter, Finset.mem_range] at hi
            exact ⟨i - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
          · intro j _
            have hsub : k + 1 + j - 1 = k + j := by omega
            rw [hsub]
        rw [hsum, ← Nat.cast_sum, hockey_stick k (n - (k + 2))]
        have h1 : k + (n - (k + 2)) + 1 = n - 1 := by omega
        have h2 : k + 2 - 1 = k + 1 := by omega
        rw [h1, h2]
      · rw [if_neg hle]
        apply Finset.sum_eq_zero
        intro i _
        have hnot : ¬ (k + 1 ≤ i ∧ i < n) := by omega
        rw [if_neg hnot]

private lemma psComp10_M (a b : ZMod 10) : psComp10 (M a) (M b) = M (a + b) := by
  ext n
  simp only [psComp10, coeff_mk]
  cases n with
  | zero => simp [M]
  | succ n =>
    have hM_rhs : coeff (n + 1) (M (a + b)) = (a + b) ^ n := by simp [M]
    have hM0 : coeff 0 (M a) = 0 := by simp [M]
    rw [hM_rhs, Finset.sum_range_succ', hM0, zero_mul, add_zero]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        coeff (k + 1) (M a) * coeff (n + 1) (M b ^ (k + 1)) =
        a ^ k * b ^ (n - k) * (Nat.choose n k : ZMod 10) := by
      intro k hk
      rw [Finset.mem_range] at hk
      have hMa : coeff (k + 1) (M a) = a ^ k := by simp [M]
      rw [hMa, coeff_M_pow b (k + 1) (n + 1) (by omega)]
      simp only [Nat.add_sub_cancel, show k + 1 ≤ n + 1 by omega, ↓reduceIte,
        show n + 1 - (k + 1) = n - k by omega]
      ring
    rw [Finset.sum_congr rfl hterm, ← add_pow]

private lemma X_add_M5_mul_M6 : X + M 5 * M 6 = M 1 := by
  have h11 : (1 - C (5 : ZMod 10) * X) *
      (1 - C (6 : ZMod 10) * X) = 1 - X := by
    have h11' : C (5 : ZMod 10) + C (6 : ZMod 10) = 1 := by
      rw [← map_add, show (5 : ZMod 10) + 6 = 1 by decide, map_one]
    have h30' : C (5 : ZMod 10) * C (6 : ZMod 10) = 0 := by
      rw [← map_mul, show (5 : ZMod 10) * 6 = 0 by decide, map_zero]
    calc (1 - C (5 : ZMod 10) * X) *
            (1 - C (6 : ZMod 10) * X)
        = 1 - (C (5 : ZMod 10) + C (6 : ZMod 10)) * X +
            (C (5 : ZMod 10) * C (6 : ZMod 10)) * X ^ 2 := by
            ring
      _ = 1 - X := by rw [h11', h30']; ring
  have hmul : (1 - X) * (X + M 5 * M 6) =
      (1 - X) * M 1 := by
    have hR : (1 - X) * M 1 = X := by
      simpa using one_sub_mul_M 1
    rw [hR, mul_add]
    have hM56 : (1 - X) * (M 5 * M 6) = X * X := by
      calc (1 - X) * (M 5 * M 6)
          = ((1 - C (5 : ZMod 10) * X) * M 5) *
              ((1 - C (6 : ZMod 10) * X) * M 6) := by
              rw [← h11]; ring
        _ = X * X := by rw [one_sub_mul_M 5, one_sub_mul_M 6]
    rw [hM56]
    ring
  have hinv : (mk fun _ => (1 : ZMod 10)) * (1 - X) = 1 := by
    ext n
    rw [mul_sub, mul_one, map_sub, mul_comm _ X, coeff_X_mul_ps]
    cases n with
    | zero => simp
    | succ n => simp
  calc X + M 5 * M 6
      = 1 * (X + M 5 * M 6) := (one_mul _).symm
    _ = ((mk fun _ => (1 : ZMod 10)) * (1 - X)) * (X + M 5 * M 6) := by
        rw [hinv]
    _ = (mk fun _ => (1 : ZMod 10)) * ((1 - X) * (X + M 5 * M 6)) := by
        rw [mul_assoc]
    _ = (mk fun _ => (1 : ZMod 10)) * ((1 - X) * M 1) := by rw [hmul]
    _ = ((mk fun _ => (1 : ZMod 10)) * (1 - X)) * M 1 := by rw [mul_assoc]
    _ = 1 * M 1 := by rw [hinv]
    _ = M 1 := one_mul _

private lemma coeff_zero_psIter {A : PowerSeries ℤ} (hA0 : coeff 0 A = 0) :
    ∀ k : ℕ, coeff 0 (psIter A k) = 0 := by
  intro k
  induction k with
  | zero => simp [psIter, coeff_X]
  | succ k _ =>
    simp [psIter, psComp, hA0]

private lemma map_psComp (F G : PowerSeries ℤ) :
    map (Int.castRingHom (ZMod 10)) (psComp F G) =
    psComp10 (map (Int.castRingHom (ZMod 10)) F)
             (map (Int.castRingHom (ZMod 10)) G) := by
  ext n
  simp only [coeff_map, psComp, psComp10, coeff_mk, map_sum, map_mul,
    ← map_pow]

private lemma coeff_pow_congr {F G : PowerSeries (ZMod 10)} {m : ℕ}
    (hagree : ∀ j ≤ m, coeff j F = coeff j G) :
    ∀ k : ℕ, ∀ j ≤ m, coeff j (F ^ k) = coeff j (G ^ k) := by
  intro k
  induction k with
  | zero => intro j _; rfl
  | succ k ih =>
    intro j hj
    rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x.1 + x.2 = j := by simpa using hx
    rw [ih x.1 (by omega), hagree x.2 (by omega)]

private lemma coeff_psComp10_congr {F1 F2 G1 G2 : PowerSeries (ZMod 10)} {m : ℕ}
    (hF : ∀ j ≤ m, coeff j F1 = coeff j F2)
    (hG : ∀ j ≤ m, coeff j G1 = coeff j G2) :
    ∀ j ≤ m, coeff j (psComp10 F1 G1) = coeff j (psComp10 F2 G2) := by
  intro j hj
  simp only [psComp10, coeff_mk]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [hF k (by omega), coeff_pow_congr hG k j hj]

private lemma map_A_eq_M1 {A : PowerSeries ℤ} (hA : IsA396807 A) :
    map (Int.castRingHom (ZMod 10)) A = M 1 := by
  let phi : PowerSeries ℤ →+* PowerSeries (ZMod 10) := map (Int.castRingHom (ZMod 10))
  have hIter_agree : ∀ m : ℕ,
      (∀ j < m, coeff j (phi A) = coeff j (M 1)) →
      ∀ k : ℕ, ∀ j < m, coeff j (phi (psIter A k)) = coeff j (M (k : ZMod 10)) := by
    intro m hlt k
    induction k with
    | zero =>
      intro j _
      simp only [psIter, phi, map_X, coeff_X, Nat.cast_zero, M,
        coeff_mk]
      cases j with
      | zero => simp
      | succ j =>
        cases j with
        | zero => simp
        | succ j => simp
    | succ k ih =>
      intro j hj
      simp only [psIter, phi]
      rw [map_psComp]
      have hM : M ((k + 1 : ℕ) : ZMod 10) = psComp10 (M 1) (M (k : ZMod 10)) := by
        rw [psComp10_M, Nat.cast_add, Nat.cast_one, add_comm]
      rw [hM]
      cases m with
      | zero => omega
      | succ m =>
        exact coeff_psComp10_congr (m := m)
          (fun i hi => hlt i (by omega))
          (fun i hi => ih i (by omega)) j (by omega)
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp [hA.1, M]
    | succ n =>
      have hphi_eq : phi A = X + phi (psIter A 5) * phi (psIter A 6) := by
        have h := congrArg phi hA.2
        simpa [phi] using h
      rw [hphi_eq, map_add, coeff_mul]
      rw [← X_add_M5_mul_M6, map_add, coeff_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : x.1 + x.2 = n + 1 := by simpa using hx
      by_cases hx1 : x.1 = 0
      · have h0L : coeff 0 (phi (psIter A 5)) = 0 := by
          simp [phi, coeff_zero_psIter hA.1 5]
        have h0R : coeff 0 (M 5) = 0 := by simp [M]
        rw [hx1, h0L, h0R, zero_mul, zero_mul]
      · by_cases hx2 : x.2 = 0
        · have h0L : coeff 0 (phi (psIter A 6)) = 0 := by
            simp [phi, coeff_zero_psIter hA.1 6]
          have h0R : coeff 0 (M 6) = 0 := by simp [M]
          rw [hx2, h0L, h0R, mul_zero, mul_zero]
        · have h5 := hIter_agree (n + 1) ih 5 x.1 (by omega)
          have h6 := hIter_agree (n + 1) ih 6 x.2 (by omega)
          rw [h5, h6]
          rfl

private lemma map_psIter_eq_Mk {A : PowerSeries ℤ} (hA : IsA396807 A) (k : ℕ) :
    map (Int.castRingHom (ZMod 10)) (psIter A k) = M (k : ZMod 10) := by
  induction k with
  | zero =>
    ext n
    simp only [psIter, map_X, coeff_X, Nat.cast_zero, M,
      coeff_mk]
    cases n with
    | zero => simp
    | succ n =>
      cases n with
      | zero => simp
      | succ n => simp
  | succ k ih =>
    simp only [psIter]
    rw [map_psComp, map_A_eq_M1 hA, ih, psComp10_M, Nat.cast_add, Nat.cast_one, add_comm]

end OeisA396807Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a396807.main := by
  intro A hA
  constructor
  · intro n hn
    change coeff n A ≡ 1 [ZMOD ((10 : ℕ) : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff]
    have h := congrArg (coeff n) (OeisA396807Proof.map_A_eq_M1 hA)
    simp only [coeff_map, Int.coe_castRingHom, OeisA396807Proof.M,
      coeff_mk, show n ≠ 0 by omega, ↓reduceIte, one_pow] at h
    exact h
  · intro k n hn
    change coeff n (OMA.S_oeis_a396807.psIter A k) ≡ (k : ℤ) ^ (n - 1) [ZMOD ((10 : ℕ) : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff]
    have h := congrArg (coeff n) (OeisA396807Proof.map_psIter_eq_Mk hA k)
    simp only [coeff_map, Int.coe_castRingHom, OeisA396807Proof.M,
      coeff_mk, show n ≠ 0 by omega, ↓reduceIte] at h
    simpa using h
