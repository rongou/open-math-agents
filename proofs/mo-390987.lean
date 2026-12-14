import OMAStatements.S_mo_390987
import Mathlib

namespace OMA.S_mo_390987.Proof

private abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℚ

private def asMatrix {n : ℕ} (A : Mat n) : Sq n := Matrix.of A

private lemma finSum_eq_sum (m : ℕ) (f : Fin m → ℚ) :
    finSum m f = ∑ i : Fin m, f i := by
  induction m with
  | zero => simp [finSum]
  | succ m ih =>
      rw [finSum, ih, Fin.sum_univ_castSucc]
      rfl

private lemma as_one (n : ℕ) : asMatrix (matOne n) = 1 := by
  ext i j
  simp [asMatrix, matOne, Matrix.one_apply]

private lemma as_mul {n : ℕ} (A B : Mat n) :
    asMatrix (matMul A B) = asMatrix A * asMatrix B := by
  ext i j
  simp [asMatrix, matMul, Matrix.mul_apply, finSum_eq_sum]

private lemma as_inj {n : ℕ} {A B : Mat n} :
    asMatrix A = asMatrix B ↔ A = B := by
  constructor
  · intro h
    funext i j
    exact congrArg (fun M : Sq n => M i j) h
  · intro h
    rw [h]

private lemma as_pow {n : ℕ} (A : Mat n) (m : ℕ) :
    asMatrix (matPow A m) = (asMatrix A) ^ m := by
  induction m with
  | zero => simp [matPow, as_one]
  | succ m ih => rw [matPow, as_mul, ih, pow_succ]

private def delta {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ) : Sq n :=
  Matrix.diagonal (fun i => x (B.blk i))

private def proj {n k : ℕ} (B : BlockJordan n k) (a : Fin k) : Sq n :=
  delta B (fun c => if c = a then 1 else 0)

private lemma as_diagBlock {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ) :
    asMatrix (diagBlock B x) = delta B x * (1 + asMatrix B.N) := by
  ext i j
  rw [delta, Matrix.diagonal_mul, Matrix.add_apply, Matrix.one_apply]
  rfl

private lemma proj_comm {n k : ℕ} (B : BlockJordan n k) (a : Fin k) :
    proj B a * (1 + asMatrix B.N) = (1 + asMatrix B.N) * proj B a := by
  rw [mul_add, add_mul, mul_one, one_mul]
  congr 1
  ext i j
  rw [proj, delta, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (if B.blk i = a then 1 else 0) * B.N i j =
    B.N i j * (if B.blk j = a then 1 else 0)
  by_cases h : B.blk i = B.blk j
  · rw [h, mul_comm]
  · rw [B.N_block i j h, mul_zero, zero_mul]

private lemma delta_proj {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ) (a : Fin k) :
    delta B x * proj B a = x a • proj B a := by
  ext i j
  rw [delta, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst j
    by_cases hi : B.blk i = a <;> simp [proj, delta, Matrix.smul_apply, smul_eq_mul, hi]
  · simp [proj, delta, Matrix.smul_apply, smul_eq_mul, hij]

private lemma proj_delta {n k : ℕ} (B : BlockJordan n k) (x : Fin k → ℚ) (a : Fin k) :
    proj B a * delta B x = x a • proj B a := by
  calc
    proj B a * delta B x = delta B x * proj B a := by
      simp only [proj, delta, Matrix.diagonal_mul_diagonal, mul_comm]
    _ = _ := delta_proj B x a

private lemma scalar_intertwiner_zero {n : ℕ} {N H : Sq n}
    (hn : IsNilpotent N) {x y : ℚ} (hxy : y ≠ x)
    (h : H * (x • (1 + N)) = (y • (1 + N)) * H) :
    H = 0 := by
  let S : Sq n := y • (1 + N) - x • (1 : Sq n)
  have he : H * (x • N) = S * H := by
    calc
      H * (x • N) = H * (x • (1 + N)) - (x • (1 : Sq n)) * H := by
        simp only [smul_add, mul_add, mul_smul_comm, smul_mul_assoc, one_mul, mul_one]
        abel
      _ = S * H := by
        dsimp only [S]
        rw [h, sub_mul]
  have hpow (m : ℕ) : H * (x • N) ^ m = S ^ m * H := by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, he, ← mul_assoc, ← pow_succ]
  obtain ⟨m, hm⟩ := hn
  have hz : S ^ m * H = 0 := by
    rw [← hpow, smul_pow, hm, smul_zero, mul_zero]
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy
  have hcoef : (y - x) * (y / (y - x)) = y := by
    field_simp
  have hS : S = (y - x) • (1 + (y / (y - x)) • N) := by
    dsimp [S]
    rw [smul_add, smul_add, smul_smul, hcoef, sub_smul]
    abel
  have hu : IsUnit S := by
    have hc : IsUnit (algebraMap ℚ (Sq n) (y - x)) :=
      (isUnit_iff_ne_zero.mpr hsub).map (algebraMap ℚ (Sq n))
    have hv : IsUnit (1 + (y / (y - x)) • N) :=
      (IsNilpotent.smul (show IsNilpotent N from ⟨m, hm⟩) _).isUnit_one_add
    rw [hS]
    simpa [Algebra.algebraMap_eq_smul_one, smul_mul_assoc] using hc.mul hv
  obtain ⟨u, hu⟩ := hu.pow m
  rw [← hu] at hz
  simpa [← mul_assoc] using congrArg (fun A : Sq n => (↑u⁻¹ : Sq n) * A) hz

private lemma entries_zero {n k : ℕ} (B : BlockJordan n k) (x y : Fin k → ℚ)
    (H : Sq n) (h : H * asMatrix (diagBlock B x) = asMatrix (diagBlock B y) * H) :
    ∀ i j, y (B.blk i) ≠ x (B.blk j) → H i j = 0 := by
  intro i j hij
  let P := proj B (B.blk i)
  let Q := proj B (B.blk j)
  let U : Sq n := 1 + asMatrix B.N
  have hr : asMatrix (diagBlock B x) * Q = Q * (x (B.blk j) • U) := by
    rw [as_diagBlock, mul_assoc, ← proj_comm, ← mul_assoc, delta_proj,
      smul_mul_assoc, mul_smul_comm]
  have hl : P * asMatrix (diagBlock B y) = (y (B.blk i) • U) * P := by
    rw [as_diagBlock, ← mul_assoc, proj_delta]
    simp only [smul_mul_assoc, proj_comm, P, U]
  have hcut : (P * H * Q) * (x (B.blk j) • U) = (y (B.blk i) • U) * (P * H * Q) := by
    calc
      (P * H * Q) * (x (B.blk j) • U) = P * (H * asMatrix (diagBlock B x)) * Q := by
        rw [mul_assoc (P * H), ← hr]
        simp only [mul_assoc]
      _ = P * (asMatrix (diagBlock B y) * H) * Q := by rw [h]
      _ = _ := by
        rw [← mul_assoc P, hl]
        simp only [mul_assoc]
  have hnil : IsNilpotent (asMatrix B.N) := by
    refine ⟨B.nilpDeg, ?_⟩
    rw [← as_pow, B.N_nilp]
    rfl
  have hz := congrArg (fun A : Sq n => A i j) (scalar_intertwiner_zero hnil hij hcut)
  change (P * H * Q) i j = 0 at hz
  rw [show Q = Matrix.diagonal (fun c => if B.blk c = B.blk j then 1 else 0) from rfl,
    Matrix.mul_diagonal, show P = Matrix.diagonal (fun c => if B.blk c = B.blk i then 1 else 0) from rfl,
    Matrix.diagonal_mul] at hz
  simpa using hz

private lemma commute_iff {n k : ℕ} (B : BlockJordan n k) (x y : Fin k → ℚ)
    (hy : ∀ c, y c ≠ 0) (H : Sq n)
    (hs : ∀ i j, y (B.blk i) ≠ x (B.blk j) → H i j = 0) :
    H * asMatrix (diagBlock B x) = asMatrix (diagBlock B y) * H ↔
      H * asMatrix B.N = asMatrix B.N * H := by
  have hd : H * delta B x = delta B y * H := by
    ext i j
    rw [delta, delta, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : y (B.blk i) = x (B.blk j)
    · rw [h, mul_comm]
    · rw [hs i j h, mul_zero, zero_mul]
  have hl : H * asMatrix (diagBlock B x) = delta B y * (H * (1 + asMatrix B.N)) := by
    rw [as_diagBlock, ← mul_assoc, hd, mul_assoc]
  rw [hl, as_diagBlock, mul_assoc, mul_add H, add_mul, mul_one, one_mul, mul_add, mul_add]
  constructor
  · intro h
    have h' := add_left_cancel h
    ext i j
    have hij := congrArg (fun A : Sq n => A i j) h'
    simp only [delta, Matrix.diagonal_mul] at hij
    exact mul_left_cancel₀ (hy (B.blk i)) hij
  · intro h
    rw [h]

private lemma as_mul_eq {n : ℕ} (A B C D : Mat n) :
    matMul A B = matMul C D ↔ asMatrix A * asMatrix B = asMatrix C * asMatrix D := by
  rw [← as_mul, ← as_mul, as_inj]

private theorem part1_proof : Part1 := by
  classical
  intro n k B x y hx hy h hh
  have hxi : Function.Injective x := fun a b hab => by
    by_contra hn
    exact hx.2 a b hn hab
  have hyi : Function.Injective y := fun a b hab => by
    by_contra hn
    exact hy.2 a b hn hab
  refine ⟨?_, ?_, ?_⟩
  · rw [as_mul_eq, as_mul_eq h B.N B.N h]
    constructor
    · intro he
      have hs := entries_zero B x x (asMatrix h) he
      exact ⟨fun i j hij => hs i j (fun heq => hij (hxi heq)),
        (commute_iff B x x hx.1 (asMatrix h) hs).mp he⟩
    · rintro ⟨hb, hc⟩
      exact (commute_iff B x x hx.1 (asMatrix h)
        (fun i j hij => hb i j (fun heq => hij (congrArg x heq)))).mpr hc
  · rw [as_mul_eq]
    constructor
    · intro he
      have hs := entries_zero B x y (asMatrix h) he
      obtain ⟨g, hg, gh⟩ := hh
      have hg' : asMatrix h * asMatrix g = 1 := by rw [← as_mul, hg, as_one]
      have gh' : asMatrix g * asMatrix h = 1 := by rw [← as_mul, gh, as_one]
      have hex (c : Fin k) : ∃ d, y d = x c := by
        obtain ⟨j, hj⟩ := B.nonempty c
        by_contra! hn
        have hcol (i : Fin n) : asMatrix h i j = 0 :=
          hs i j (by rw [hj]; exact hn _)
        have hjj := congrArg (fun A : Sq n => A j j) gh'
        simp [Matrix.mul_apply, hcol] at hjj
      have hex' (d : Fin k) : ∃ c, x c = y d := by
        obtain ⟨i, hi⟩ := B.nonempty d
        by_contra! hn
        have hrow (j : Fin n) : asMatrix h i j = 0 :=
          hs i j (by rw [hi]; exact (hn _).symm)
        have hii := congrArg (fun A : Sq n => A i i) hg'
        simp [Matrix.mul_apply, hrow] at hii
      choose σ hσ using hex
      choose τ hτ using hex'
      refine ⟨σ, τ, fun c => hxi ((hτ (σ c)).trans (hσ c)),
        fun d => hyi ((hσ (τ d)).trans (hτ d)), hσ, ?_, ?_⟩
      · intro i j hij
        exact hs i j (fun heq => hij (hyi (heq.trans (hσ _).symm)))
      · exact (as_mul_eq _ _ _ _).mpr ((commute_iff B x y hy.1 _ hs).mp he)
    · rintro ⟨σ, _, _, _, hσ, hb, hc⟩
      apply (commute_iff B x y hy.1 _ ?_).mpr ((as_mul_eq _ _ _ _).mp hc)
      exact fun i j hij => hb i j (fun heq => hij ((congrArg y heq).trans (hσ _)))
  · intro _ σ τ hσ hτ
    exact funext fun c => hyi ((hσ c).trans (hτ c).symm)

private lemma build_intertwines (p q : ℕ) (v : Fin (min p q) → ℚ) :
    Intertwines p q (toeplitzBuild p q v) := by
  intro i j
  simp only [toeplitzBuild]
  by_cases hi : i.1 + 1 < p <;> by_cases hj : 0 < j.1
  · simp only [hi, hj, ↓reduceDIte]
    by_cases h : i.1 + 1 + q ≤ j.1 + min p q
    · have h' : i.1 + q ≤ j.1 - 1 + min p q := by omega
      simp only [h, h', ↓reduceDIte]
      exact congrArg v (Fin.ext (by
        change i.1 + 1 + q - 1 - j.1 = i.1 + q - 1 - (j.1 - 1)
        omega))
    · have h' : ¬ i.1 + q ≤ j.1 - 1 + min p q := by omega
      simp only [h, h', ↓reduceDIte]
  · have h : ¬ i.1 + 1 + q ≤ j.1 + min p q := by omega
    simp only [hi, hj, h, ↓reduceDIte]
  · have h : ¬ i.1 + q ≤ j.1 - 1 + min p q := by omega
    simp only [hi, hj, h, ↓reduceDIte]
  · simp only [hi, hj, ↓reduceDIte]

private lemma param_build (p q : ℕ) (v : Fin (min p q) → ℚ) :
    toeplitzParam p q (toeplitzBuild p q v) = v := by
  funext t
  have ht := t.isLt
  have h : 0 + q ≤ q - 1 - t.1 + min p q := by omega
  simp only [toeplitzParam, toeplitzBuild, h, ↓reduceDIte]
  exact congrArg v (Fin.ext (by
    change 0 + q - 1 - (q - 1 - t.1) = t.1
    omega))

private lemma entry_step {p q : ℕ} {M : Fin p → Fin q → ℚ} (hM : Intertwines p q M)
    (i j : ℕ) (hi : i + 1 < p) (hj : j + 1 < q) :
    M ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ = M ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  simpa [hi] using hM ⟨i, by omega⟩ ⟨j + 1, hj⟩

private lemma entry_top {p q : ℕ} {M : Fin p → Fin q → ℚ} (hM : Intertwines p q M)
    (i j : ℕ) (hi : i < p) (hj : j < q) (hij : i ≤ j) :
    M ⟨i, hi⟩ ⟨j, hj⟩ = M ⟨0, by omega⟩ ⟨j - i, by omega⟩ := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
          have he := (entry_step hM i j hi hj).trans (ih j (by omega) (by omega) (by omega))
          simpa using he

private lemma entry_zero_left {p q : ℕ} {M : Fin p → Fin q → ℚ} (hM : Intertwines p q M)
    (i j : ℕ) (hi : i < p) (hj : j < q) (hij : j < i) :
    M ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
  induction j generalizing i with
  | zero =>
      cases i with
      | zero => omega
      | succ i => simpa [hi] using hM ⟨i, by omega⟩ ⟨0, hj⟩
  | succ j ih =>
      cases i with
      | zero => omega
      | succ i =>
          exact (entry_step hM i j hi hj).trans (ih i (by omega) (by omega) (by omega))

private lemma entry_zero_bottom {p q : ℕ} {M : Fin p → Fin q → ℚ} (hM : Intertwines p q M)
    (d i j : ℕ) (hi : i < p) (hj : j < q) (hd : p - 1 - i = d)
    (hij : i ≤ j) (hlt : j + min p q < i + q) :
    M ⟨i, hi⟩ ⟨j, hj⟩ = 0 := by
  have hj' : j + 1 < q := by omega
  induction d generalizing i j with
  | zero =>
      have hi' : ¬ i + 1 < p := by omega
      simpa [hi'] using (hM ⟨i, hi⟩ ⟨j + 1, hj'⟩).symm
  | succ d ih =>
      have hi' : i + 1 < p := by omega
      exact (entry_step hM i j hi' hj').symm.trans
        (ih (i + 1) (j + 1) hi' hj' (by omega) (by omega) (by omega) (by omega))

private lemma build_param (p q : ℕ) (M : Fin p → Fin q → ℚ) (hM : Intertwines p q M) :
    toeplitzBuild p q (toeplitzParam p q M) = M := by
  funext i j
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.1 + q ≤ j.1 + min p q
  · simp only [toeplitzBuild, toeplitzParam, h, ↓reduceDIte]
    refine Eq.trans ?_ (entry_top hM i.1 j.1 hi hj (by omega)).symm
    exact congrArg (M _) (Fin.ext (by
      change q - 1 - (i.1 + q - 1 - j.1) = j.1 - i.1
      omega))
  · simp only [toeplitzBuild, h, ↓reduceDIte]
    symm
    by_cases hij : i.1 ≤ j.1
    · exact entry_zero_bottom hM _ i.1 j.1 hi hj rfl hij (by omega)
    · exact entry_zero_left hM i.1 j.1 hi hj (by omega)

private lemma sum_map_mono (l : List ℕ) (f g : ℕ → ℕ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

private lemma sum_indicators (l : List ℕ) (m C : ℕ) :
    (l.map (fun x => if m < x then C else 0)).sum = conjPart l m * C := by
  induction l with
  | nil => simp [conjPart]
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      by_cases ha : m < a <;> simp [conjPart, ha, Nat.add_mul, Nat.add_comm]

private lemma conjSqSum_eq (l : List ℕ) (M : ℕ) :
    conjSqSum l M = (l.map (fun a => (l.map (fun b => min (min a b) M)).sum)).sum := by
  induction M with
  | zero => simp [conjSqSum]
  | succ m ih =>
      have hs (a b : ℕ) :
          min (min a b) (m + 1) = min (min a b) m + (if m < a ∧ m < b then 1 else 0) := by
        split <;> omega
      have ht (a : ℕ) :
          (l.map (fun b => if m < a ∧ m < b then 1 else 0)).sum =
            if m < a then conjPart l m else 0 := by
        by_cases ha : m < a
        · simpa [ha] using sum_indicators l m 1
        · simp [ha]
      simp only [conjSqSum, ih, hs, List.sum_map_add, ht, sum_indicators]

private theorem part2_proof : Part2 := by
  refine ⟨fun p q v => ⟨build_intertwines p q v, param_build p q v⟩, build_param, ?_⟩
  intro l M hl
  constructor
  · rw [conjSqSum_eq]
    unfold centDimSum
    congr 1
    apply List.map_congr_left
    intro a ha
    congr 1
    apply List.map_congr_left
    intro b _
    exact (min_eq_left ((min_le_left a b).trans (hl a ha))).symm
  · unfold centDimSum
    have h (a : ℕ) : (l.map (fun b => min a b)).sum ≤ a * l.sum := by
      calc
        _ ≤ (l.map (fun b => a * b)).sum := by
          apply sum_map_mono
          intro b _
          cases b with
          | zero => simp
          | succ b =>
              exact (min_le_left a (b + 1)).trans (Nat.le_mul_of_pos_right a (Nat.succ_pos b))
        _ = a * l.sum := by
          simpa only [List.map_id, id_eq] using
            (List.sum_map_mul_left (l := l) (f := id) (r := a))
    calc
      _ ≤ (l.map (fun a => a * l.sum)).sum := sum_map_mono l _ _ (fun a _ => h a)
      _ = l.sum * l.sum := by simp [List.sum_map_mul_right]

open Polynomial

private noncomputable def toPoly (P : QPoly) : ℚ[X] :=
  ∑ k ∈ Finset.range (P.bound + 1), monomial k (P.coeff k)

private lemma coeff_toPoly (P : QPoly) (k : ℕ) : (toPoly P).coeff k = P.coeff k := by
  simp only [toPoly, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hk
    simp at hk
    rw [P.above k (by omega)]
    simp

private lemma toPoly_T : toPoly polyT = X := by
  ext k
  rw [coeff_toPoly, coeff_X]
  rcases eq_or_ne k 1 with h | h <;> simp [polyT, h, Ne.symm]

private lemma toPoly_one : toPoly polyOne = 1 := by
  ext k
  rw [coeff_toPoly, coeff_one]
  rfl

private lemma convSum_eq_sum (f g : ℕ → ℚ) (i k : ℕ) :
    convSum f g i k = ∑ j ∈ Finset.range (i + 1), f j * g (k - j) := by
  induction i with
  | zero => simp [convSum]
  | succ i ih => rw [Finset.sum_range_succ, convSum, ih]

private lemma toPoly_mul (P Q : QPoly) : toPoly (polyMul P Q) = toPoly P * toPoly Q := by
  ext k
  rw [coeff_toPoly, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (toPoly P).coeff i * (toPoly Q).coeff j)]
  simp only [polyMul, convSum_eq_sum, coeff_toPoly]

private lemma toPoly_ne_zero {P : QPoly} (h : PolyNonzero P) : toPoly P ≠ 0 := by
  rintro h0
  obtain ⟨k, hk⟩ := h
  apply hk
  rw [← coeff_toPoly, h0, coeff_zero]

private lemma polyEq_iff (P Q : QPoly) : PolyEq P Q ↔ toPoly P = toPoly Q := by
  constructor
  · intro h
    ext k
    rw [coeff_toPoly, coeff_toPoly, h k]
  · intro h k
    rw [← coeff_toPoly, ← coeff_toPoly, h]

private lemma rfEq_iff (a b : RatFun) :
    rfEq a b ↔ toPoly a.1 * toPoly b.2 = toPoly b.1 * toPoly a.2 := by
  rw [rfEq, polyEq_iff, toPoly_mul, toPoly_mul]

private lemma column_zero (a b c d e f : ℚ[X]) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (htop : X * c * (b * f) = a * e * d) (hbottom : a * (d * f) = c * e * b) :
    a = 0 ∧ c = 0 := by
  have hp : (c * b) * (X * f ^ 2 - e ^ 2) = 0 := by
    linear_combination f * htop + e * hbottom
  have hc : c = 0 := by
    by_contra hc
    have hs := sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left (mul_ne_zero hc hb))
    have hdeg := congrArg natDegree hs
    rw [natDegree_mul X_ne_zero (pow_ne_zero 2 hf), natDegree_X, natDegree_pow,
      natDegree_pow] at hdeg
    omega
  rw [hc, zero_mul, zero_mul] at hbottom
  exact ⟨(mul_eq_zero.mp hbottom).resolve_right (mul_ne_zero hd hf), hc⟩

private theorem part3_proof : Part3 := by
  rintro ⟨g11, g12, g21, g22, x1, x2, hg11, _, hg21, _, hx1, _, hdet, h1, _, h3, _⟩
  rw [rfEq_iff] at hdet h1 h3
  simp only [rfMul, rfT, toPoly_mul, toPoly_T, toPoly_one, one_mul] at hdet h1 h3
  obtain ⟨ha, hc⟩ := column_zero _ _ _ _ _ _ (toPoly_ne_zero hg11)
    (toPoly_ne_zero hg21) (toPoly_ne_zero hx1) h1 h3
  exact hdet (by rw [ha, hc]; simp)

private theorem part4_proof : Part4 := by
  rintro ⟨a, b, c, d⟩ x y hxy htr hdet
  change a + d = x + y at htr
  change a * d - b * c = x * y at hdet
  refine ⟨?_, ?_, ?_⟩
  · intro ha
    refine ⟨?_, ?_⟩
    · change (a - y) * (d - x) - b * c ≠ 0
      have he : (a - y) * (d - x) - b * c = (y - x) * (a - y) := by
        linear_combination hdet - y * htr
      rw [he]
      exact mul_ne_zero (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr ha)
    · simp only [mat2Mul, sec1, mat2Diag]
      congr 1
      · linear_combination a * htr - hdet
      · linear_combination b * htr
      · linear_combination c * htr
      · linear_combination d * htr - hdet
  · intro ha
    refine ⟨?_, ?_⟩
    · change b * c - (a - x) * (d - y) ≠ 0
      have he : b * c - (a - x) * (d - y) = (y - x) * (a - x) := by
        linear_combination x * htr - hdet
      rw [he]
      exact mul_ne_zero (sub_ne_zero.mpr hxy.symm) (sub_ne_zero.mpr ha)
    · simp only [mat2Mul, sec2, mat2Diag]
      congr 1
      · linear_combination b * htr
      · linear_combination a * htr - hdet
      · linear_combination d * htr - hdet
      · linear_combination c * htr
  · by_cases ha : a = y
    · exact Or.inr fun hx => hxy (hx.symm.trans ha)
    · exact Or.inl ha

end OMA.S_mo_390987.Proof

theorem OMA.solution : type_of% @OMA.S_mo_390987.main :=
  ⟨OMA.S_mo_390987.Proof.part1_proof,
    OMA.S_mo_390987.Proof.part2_proof,
    OMA.S_mo_390987.Proof.part3_proof,
    OMA.S_mo_390987.Proof.part4_proof⟩
