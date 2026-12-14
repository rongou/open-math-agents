import OMAStatements.S_mo_124910

namespace OMA.P_mo_124910

open OMA.S_mo_124910

private lemma bilinear_sub_left {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ}
    (hP : isBilinearNondegen P) (u v w : Fin n → ℚ) :
    P (fun i => u i - v i) w = P u w - P v w := by
  have heq : (fun i => u i - v i) = (fun i => u i + (-1 : ℚ) * v i) := by
    funext i; ring
  rw [heq, hP.1, hP.2.2.1]
  ring

private lemma bilinear_zero_left {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ}
    (hP : isBilinearNondegen P) (v : Fin n → ℚ) :
    P (fun _ => 0) v = 0 := by
  have h0 : (fun _ : Fin n => (0 : ℚ)) = (fun _ => (0 : ℚ) * (0 : ℚ)) := by
    funext _; ring
  have hmul := hP.2.2.1 (0 : ℚ) (fun _ => 0) v
  rw [← h0] at hmul
  rw [hmul]; ring

private lemma bilinear_zero_right {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ}
    (hP : isBilinearNondegen P) (u : Fin n → ℚ) :
    P u (fun _ => 0) = 0 := by
  have h0 : (fun _ : Fin n => (0 : ℚ)) = (fun _ => (0 : ℚ) * (0 : ℚ)) := by
    funext _; ring
  have hmul := hP.2.2.2.1 (0 : ℚ) u (fun _ => 0)
  rw [← h0] at hmul
  rw [hmul]; ring

private lemma bilinear_eq_of_pairing {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ}
    (hP : isBilinearNondegen P) {u v : Fin n → ℚ}
    (h : ∀ w, P u w = P v w) : u = v := by
  have hdiff : ∀ w, P (fun i => u i - v i) w = 0 := by
    intro w
    rw [bilinear_sub_left hP, h w]
    ring
  have hzero : (fun i => u i - v i) = (fun _ => 0) := hP.2.2.2.2.1 _ hdiff
  funext i
  have hi : u i - v i = 0 := congrFun hzero i
  calc u i = (u i - v i) + v i := by ring
    _ = 0 + v i := by rw [hi]
    _ = v i := by ring

private lemma part1_proof :
    ∀ (a b : ℕ)
      (PX : (Fin a → ℚ) → (Fin a → ℚ) → ℚ)
      (PY : (Fin b → ℚ) → (Fin b → ℚ) → ℚ)
      (fPull gPull : (Fin b → ℚ) → (Fin a → ℚ))
      (fPush hPush : (Fin a → ℚ) → (Fin b → ℚ))
      (deg : ℚ),
      isBilinearNondegen PX →
      isBilinearNondegen PY →
      isPoincareDual PX PY gPull fPush →
      (isPoincareDual PX PY gPull hPush → ∀ x, fPush x = hPush x) ∧
      (isQLinear gPull → isQLinear fPush) ∧
      ((∀ u v, PX (fPull u) (gPull v) = deg * PY u v) →
        ∀ u, fPush (fPull u) = fun i => deg * u i) ∧
      ((∀ y, gPull y = fun _ => 0) → ∀ x, fPush x = fun _ => 0) := by
  intro a b PX PY fPull gPull fPush hPush deg hPX hPY hDual
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hDual2 x
    apply bilinear_eq_of_pairing hPY
    intro y
    rw [hDual x y, hDual2 x y]
  · intro _
    constructor
    · intro u v
      apply bilinear_eq_of_pairing hPY
      intro y
      rw [hDual, hPX.1, hPY.1, hDual u y, hDual v y]
    · intro c u
      apply bilinear_eq_of_pairing hPY
      intro y
      rw [hDual, hPX.2.2.1, hPY.2.2.1, hDual u y]
  · intro hProj u
    apply bilinear_eq_of_pairing hPY
    intro v
    rw [hDual (fPull u) v, hProj u v, hPY.2.2.1]
  · intro hgZero x
    apply bilinear_eq_of_pairing hPY
    intro y
    rw [hDual x y, hgZero y, bilinear_zero_right hPX, bilinear_zero_left hPY]

private lemma part2_proof :
    ∀ M : (ℚ × ℚ) × (ℚ × ℚ),
      (∀ u v, weilPairing (mat2Apply M u) (mat2Apply M v) =
        mat2Det M * weilPairing u v) ∧
      (∀ u v, weilPairing (mat2Apply (mat2Dual M) u) v =
        weilPairing u (mat2Apply M v)) ∧
      (∀ N : (ℚ × ℚ) × (ℚ × ℚ),
        (∀ u v, weilPairing (mat2Apply N u) v = weilPairing u (mat2Apply M v)) →
        N = mat2Dual M) ∧
      (∀ u, mat2Apply (mat2Dual M) (mat2Apply M u) =
        (mat2Det M * u.1, mat2Det M * u.2)) ∧
      (∀ u, mat2Apply M (mat2Apply (mat2Dual M) u) =
        (mat2Det M * u.1, mat2Det M * u.2)) := by
  intro M
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    unfold weilPairing mat2Apply mat2Det
    ring
  · intro u v
    unfold weilPairing mat2Apply mat2Dual
    ring
  · intro N hN
    have h11 := hN (1, 0) (0, 1)
    have h12 := hN (0, 1) (0, 1)
    have h21 := hN (1, 0) (1, 0)
    have h22 := hN (0, 1) (1, 0)
    unfold weilPairing mat2Apply at h11 h12 h21 h22
    unfold mat2Dual
    apply Prod.ext <;> apply Prod.ext
    · calc N.1.1 = (N.1.1 * 1 + N.1.2 * 0) * 1 - (N.2.1 * 1 + N.2.2 * 0) * 0 := by ring
        _ = 1 * (M.2.1 * 0 + M.2.2 * 1) - 0 * (M.1.1 * 0 + M.1.2 * 1) := h11
        _ = M.2.2 := by ring
    · calc N.1.2 = (N.1.1 * 0 + N.1.2 * 1) * 1 - (N.2.1 * 0 + N.2.2 * 1) * 0 := by ring
        _ = 0 * (M.2.1 * 0 + M.2.2 * 1) - 1 * (M.1.1 * 0 + M.1.2 * 1) := h12
        _ = -M.1.2 := by ring
    · calc N.2.1 = -((N.1.1 * 1 + N.1.2 * 0) * 0 - (N.2.1 * 1 + N.2.2 * 0) * 1) := by ring
        _ = -(1 * (M.2.1 * 1 + M.2.2 * 0) - 0 * (M.1.1 * 1 + M.1.2 * 0)) := by rw [h21]
        _ = -M.2.1 := by ring
    · calc N.2.2 = -((N.1.1 * 0 + N.1.2 * 1) * 0 - (N.2.1 * 0 + N.2.2 * 1) * 1) := by ring
        _ = -(0 * (M.2.1 * 1 + M.2.2 * 0) - 1 * (M.1.1 * 1 + M.1.2 * 0)) := by rw [h22]
        _ = M.1.1 := by ring
  · intro u
    unfold mat2Apply mat2Dual mat2Det
    apply Prod.ext <;> ring
  · intro u
    unfold mat2Apply mat2Dual mat2Det
    apply Prod.ext <;> ring

private lemma finProdQ_mul : ∀ (d : ℕ) (u v : Fin d → ℚ),
    finProdQ d (fun i => u i * v i) = finProdQ d u * finProdQ d v
  | 0, _, _ => by unfold finProdQ; ring
  | d + 1, u, v => by
      unfold finProdQ
      rw [finProdQ_mul d (fun i => u i.succ) (fun i => v i.succ)]
      ring

private lemma finProdQ_pow : ∀ (d : ℕ) (u : Fin d → ℚ) (m : ℕ),
    finProdQ d (fun i => (u i) ^ m) = (finProdQ d u) ^ m
  | 0, _, m => by unfold finProdQ; rw [one_pow]
  | d + 1, u, m => by
      unfold finProdQ
      rw [finProdQ_pow d (fun i => u i.succ) m, mul_pow]

private lemma finProdQ_const : ∀ (d : ℕ) (c : ℚ),
    finProdQ d (fun _ => c) = c ^ d
  | 0, c => by unfold finProdQ; rw [pow_zero]
  | d + 1, c => by
      unfold finProdQ
      rw [finProdQ_const d c, pow_succ']

private lemma finProdQ_base_pow : ∀ (d : ℕ) (q : ℚ) (v : Fin d → ℕ),
    finProdQ d (fun i => q ^ (v i)) = q ^ (finSumN d v)
  | 0, q, _ => by unfold finProdQ finSumN; rw [pow_zero]
  | d + 1, q, v => by
      unfold finProdQ finSumN
      rw [finProdQ_base_pow d q (fun i => v i.succ), ← pow_add]

private lemma finSumZ_const : ∀ (d : ℕ) (k : ℤ),
    finSumZ d (fun _ => k) = (d : ℤ) * k
  | 0, k => by unfold finSumZ; ring
  | d + 1, k => by
      unfold finSumZ
      rw [finSumZ_const d k]
      push_cast
      ring

private lemma finSumZ_sub : ∀ (d : ℕ) (u v : Fin d → ℤ),
    finSumZ d (fun i => u i - v i) = finSumZ d u - finSumZ d v
  | 0, _, _ => by unfold finSumZ; ring
  | d + 1, u, v => by
      unfold finSumZ
      rw [finSumZ_sub d (fun i => u i.succ) (fun i => v i.succ)]
      ring

private lemma finSumZ_dvd : ∀ (d : ℕ) (m : ℤ) (v : Fin d → ℤ),
    (∀ i, m ∣ v i) → m ∣ finSumZ d v
  | 0, _, _, _ => by unfold finSumZ; exact dvd_zero _
  | d + 1, m, v, h => by
      unfold finSumZ
      rcases h 0 with ⟨k1, hk1⟩
      rcases finSumZ_dvd d m (fun i => v i.succ) (fun i => h i.succ) with ⟨k2, hk2⟩
      exact ⟨k1 + k2, by rw [hk1, hk2]; ring⟩

private lemma part3_proof :
    ∀ d : ℕ,
      (∀ u v : Fin d → ℚ,
        finProdQ d (fun i => u i * v i) = finProdQ d u * finProdQ d v) ∧
      (∀ (u : Fin d → ℚ) (m : ℕ),
        finProdQ d (fun i => (u i) ^ m) = (finProdQ d u) ^ m) ∧
      (∀ (u : Fin d → ℚ) (m : ℕ),
        (∀ i, (u i) ^ m = 1) → (finProdQ d u) ^ m = 1) ∧
      (∀ c : ℚ, finProdQ d (fun _ => c) = c ^ d) ∧
      (∀ (q : ℚ) (v : Fin d → ℕ),
        finProdQ d (fun i => q ^ (v i)) = q ^ (finSumN d v)) ∧
      (∀ k : ℤ, finSumZ d (fun _ => k) = (d : ℤ) * k) := by
  intro d
  refine ⟨finProdQ_mul d, finProdQ_pow d, ?_, finProdQ_const d, finProdQ_base_pow d,
    finSumZ_const d⟩
  intro u m hu
  rw [← finProdQ_pow d u m]
  have h1 : (fun i => (u i) ^ m) = (fun _ => (1 : ℚ)) := funext hu
  rw [h1, finProdQ_const d 1, one_pow]

private lemma part4_proof :
    ∀ (l d : ℕ) (xs : Fin d → ℕ → ℤ),
      ((∀ i, isTateSystem l (xs i)) →
        isTateSystem l (fun n => finSumZ d (fun i => xs i n))) ∧
      (∀ y : ℕ → ℤ, isTateSystem l y →
        isTateSystem l (fun n => (d : ℤ) * y n) ∧
        ∀ n, finSumZ d (fun _ => y n) = (d : ℤ) * y n) := by
  intro l d xs
  constructor
  · intro hxs n
    rw [← finSumZ_sub d (fun i => xs i (n + 1)) (fun i => xs i n)]
    exact finSumZ_dvd d ((l : ℤ) ^ n) (fun i => xs i (n + 1) - xs i n) (fun i => hxs i n)
  · intro y hy
    constructor
    · intro n
      have hfac : (d : ℤ) * y (n + 1) - (d : ℤ) * y n = (d : ℤ) * (y (n + 1) - y n) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_right (hy n) (d : ℤ)
    · intro n
      exact finSumZ_const d (y n)

end OMA.P_mo_124910

theorem OMA.solution : type_of% @OMA.S_mo_124910.main :=
  ⟨OMA.P_mo_124910.part1_proof, OMA.P_mo_124910.part2_proof,
   OMA.P_mo_124910.part3_proof, OMA.P_mo_124910.part4_proof⟩
