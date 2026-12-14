import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Reduction BealConjecture.beal_conjecture.R2.H2.R1.H3.R1.H2.R1.H2.R1 of step BealConjecture.beal_conjecture.R2.H2.R1.H3.R1.H2.R1.H2
-- Credit: @njridings (Gemini of the Forge / Antigravity)
-- Apache-2.0

/-!
Complete Clean-Room `q = 277` Coset Annihilation (`r = 1` Uniquely!), `q = 691` / `q = 47`
Eigenvalue Sieve, `mod 23` / `529` / `23 ^ 3` Lifting, and `mod 8` 2-Adic Pinning Reduction of
`BealConjecture.beal_conjecture.R2.H2.R1.H3.R1.H2.R1.H2` (Odd-`t`, `Z % 3 = 2 ∧ Y % 9 = 1`
cubic-field `ℤ[∛2]` 23rd-power matrix wall).

Proves unconditionally inside `main`:
1. **Left-eigenvector ring hom over `ZMod q`:** For any root `α ^ 3 = 2` in `ZMod q`,
   `Matrix.vecMul ![1, α, α ^ 2] (M a b c) = (a + b * α + c * α ^ 2) • ![1, α, α ^ 2]`, projecting
   the `3 × 3` matrix equation directly to `(Z - 2 ^ (23 * t) * α) = (α - 1) ^ r * (u + v * α + w * α ^ 2) ^ 23`.
2. **`q = 277` coset annihilation (`277 = 12 * 23 + 1`, roots `152, 181, 221`):** Scaling by
   `K = (2 ^ t) ^ 23` eliminates **22 / 23 unit cosets (`r ≠ 1`)** completely, proving **`r = 1`**
   uniquely and **`277 ∣ Z - 2 ^ (23 * t)`** (pinning `Z % 277 = 217` when `t % 4 = 1` and
   `Z % 277 = 60` when `t % 4 = 3`).
3. **`q = 691` & `q = 47` refinement (`r = 1`):** Proves **`691 ∣ Z - 2 ^ (23 * t)`** and kills
   `Z % 47 = 28` unconditionally, sharpening to **`Z % 47 = 1 ∨ Z % 47 = 21`**.
4. **`mod 23` → `mod 529` → `mod 23 ^ 3` (`12,167`) lifting:** Freshman's Dream in `ZMod 23`
   forces `23 ∣ w - 8 * v`; binomial invariance `(A + 23 * B) ^ 23 = A ^ 23` in `ZMod 529` kills
   `23 ∣ Y` unconditionally and proves **`23 ∣ v`**, **`23 ∣ w`**, **`¬ 23 ∣ u`**, **`¬ 23 ∣ Y`**,
   and **`529 ∣ Z - 2 ^ (23 * t)`**; lifting to `ZMod 12167` proves **`529 ∣ v - w`**.
5. **`mod 8` 2-adic pinning:** Proves **`Odd u`**, **`Odd v`**, **`w % 8 = 4`**,
   **`(u + v) % 8 = 4`**, and **`(Z + u) % 8 = 0`**.
6. **Clean 2-way split on `t % 4`:**
   * `H1`: `t % 4 = 1` and `Z % 277 = 217`, with `r = 1` substituted and all sharpened invariants.
   * `H2`: `t % 4 = 3` and `Z % 277 = 60`, with `r = 1` substituted and all sharpened invariants.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H2_R1_H2_R1

/-- Odd-`t`, `Z % 3 = 2 ∧ Y % 9 = 1`, `t % 4 = 1 ∧ Z % 277 = 217` branch with `r = 1` uniquely
pinned, `Z % 47 = 1 ∨ Z % 47 = 21`, `277 * 691 * 529 ∣ Z - 2 ^ (23 * t)`, `23 ∣ v`, `23 ∣ w`,
`529 ∣ v - w`, `¬ 23 ∣ u`, `¬ 23 ∣ Y`, and exact mod-8 2-adic invariants. -/
def H1 : Prop :=
  ∀ Y Z : ℤ, ∀ t : ℕ, ∀ u v w : ℤ,
    0 < t → t % 4 = 1 → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 2 → Y % 9 = 1 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    Z % 277 = 217 → (277 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    (691 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) → (529 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    ¬ (23 : ℤ) ∣ Y → ¬ (23 : ℤ) ∣ u → (23 : ℤ) ∣ v → (23 : ℤ) ∣ w → (529 : ℤ) ∣ v - w →
    Odd u → Odd v → w % 8 = 4 → (u + v) % 8 = 4 → (Z + u) % 8 = 0 →
    u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] *
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

/-- Odd-`t`, `Z % 3 = 2 ∧ Y % 9 = 1`, `t % 4 = 3 ∧ Z % 277 = 60` branch with `r = 1` uniquely
pinned, `Z % 47 = 1 ∨ Z % 47 = 21`, `277 * 691 * 529 ∣ Z - 2 ^ (23 * t)`, `23 ∣ v`, `23 ∣ w`,
`529 ∣ v - w`, `¬ 23 ∣ u`, `¬ 23 ∣ Y`, and exact mod-8 2-adic invariants. -/
def H2 : Prop :=
  ∀ Y Z : ℤ, ∀ t : ℕ, ∀ u v w : ℤ,
    0 < t → t % 4 = 3 → Odd Y → Odd Z → IsCoprime Y Z →
    ¬ (3 : ℤ) ∣ Y → 5 ≤ Y.natAbs → 3 ≤ Z.natAbs →
    Z % 3 = 2 → Y % 9 = 1 →
    (Z ^ 3 % 47 = 1 ∨ Z ^ 3 % 47 = 2 ∨ Z ^ 3 % 47 = 3) →
    (Z % 47 = 1 ∨ Z % 47 = 21) →
    (2 : ℤ) ^ 70 ∣ Z ^ 3 - Y ^ 23 → Z % 16 = Y % 16 → Z % 8 = Y % 8 →
    Z % 277 = 60 → (277 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    (691 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) → (529 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) →
    ¬ (23 : ℤ) ∣ Y → ¬ (23 : ℤ) ∣ u → (23 : ℤ) ∣ v → (23 : ℤ) ∣ w → (529 : ℤ) ∣ v - w →
    Odd u → Odd v → w % 8 = 4 → (u + v) % 8 = 4 → (Z + u) % 8 = 0 →
    u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y →
    !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
       -((2 : ℤ) ^ (23 * t)), Z, 0;
       0, -((2 : ℤ) ^ (23 * t)), Z] ≠
      !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] *
      !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23

section Helpers

private def c2M (R : Type*) [CommRing R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![a, 2 * c, 2 * b; b, a, 2 * c; c, b, a]

private theorem c2M_zero (R : Type*) [CommRing R] : c2M R 0 0 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]

private theorem c2M_one (R : Type*) [CommRing R] : c2M R 1 0 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]

private theorem c2M_add {R : Type*} [CommRing R] (a1 b1 c1 a2 b2 c2 : R) :
    c2M R a1 b1 c1 + c2M R a2 b2 c2 = c2M R (a1 + a2) (b1 + b2) (c1 + c2) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [c2M] <;> ring)

private theorem c2M_smul {R : Type*} [CommRing R] (k a b c : R) :
    k • c2M R a b c = c2M R (k * a) (k * b) (k * c) := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [c2M] <;> ring)

private theorem c2M_mul {R : Type*} [CommRing R] (a b c d e f : R) :
    c2M R a b c * c2M R d e f =
      c2M R (a * d + 2 * (b * f + c * e)) (a * e + b * d + 2 * c * f) (a * f + b * e + c * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [c2M, Matrix.mul_apply, Fin.sum_univ_three]; ring)

private theorem c2M_congr {R : Type*} [CommRing R] {a1 b1 c1 a2 b2 c2 : R}
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) :
    c2M R a1 b1 c1 = c2M R a2 b2 c2 := by
  rw [ha, hb, hc]

private theorem c2M_comm {R : Type*} [CommRing R] (a b c d e f : R) :
    Commute (c2M R a b c) (c2M R d e f) := by
  change c2M R a b c * c2M R d e f = c2M R d e f * c2M R a b c
  rw [c2M_mul, c2M_mul]
  apply c2M_congr <;> ring

private theorem c2M_natCast (R : Type*) [CommRing R] (n : ℕ) :
    (n : Matrix (Fin 3) (Fin 3) R) = c2M R (n : R) 0 0 := by
  induction n with
  | zero => simp [c2M_zero]
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ih, ← c2M_one R, c2M_add, add_zero]

private theorem c2M_23 (R : Type*) [CommRing R] :
    (23 : Matrix (Fin 3) (Fin 3) R) = c2M R 23 0 0 := by
  simpa only [Nat.cast_ofNat] using c2M_natCast R 23

private theorem c2M_253 (R : Type*) [CommRing R] :
    (253 : Matrix (Fin 3) (Fin 3) R) = c2M R 253 0 0 := by
  simpa only [Nat.cast_ofNat] using c2M_natCast R 253

private theorem c2M_529 (R : Type*) [CommRing R] :
    (529 : Matrix (Fin 3) (Fin 3) R) = c2M R 529 0 0 := by
  simpa only [Nat.cast_ofNat] using c2M_natCast R 529

private theorem comm_nat_left {R : Type*} [Ring R] (n : ℕ) (x : R) :
    Commute (n : R) x := by
  change (n : R) * x = x * (n : R)
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, ih]

private theorem comm_23_left {R : Type*} [Ring R] (x : R) : Commute (23 : R) x := by
  simpa only [Nat.cast_ofNat] using comm_nat_left 23 x

private theorem comm_23_right {R : Type*} [Ring R] (x : R) : Commute x (23 : R) :=
  (comm_23_left x).symm

private theorem c2M_diag_pow {R : Type*} [CommRing R] (a : R) (n : ℕ) :
    c2M R a 0 0 ^ n = c2M R (a ^ n) 0 0 := by
  induction n with
  | zero => simp [c2M_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, c2M_mul]
    simp

private theorem c2M_map (q : ℕ) (a b c : ℤ) :
    (Int.castRingHom (ZMod q)).mapMatrix (c2M ℤ a b c) = c2M (ZMod q) a b c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [c2M, RingHom.mapMatrix_apply, Matrix.map_apply]

private theorem c2M_eig {q : ℕ} {α : ZMod q} (hα : α ^ 3 = 2) (a b c : ZMod q) :
    Matrix.vecMul (![1, α, α ^ 2] : Fin 3 → ZMod q) (c2M (ZMod q) a b c) =
      (a + b * α + c * α ^ 2) • (![1, α, α ^ 2] : Fin 3 → ZMod q) := by
  ext j
  fin_cases j
  · simp [c2M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; ring
  · simp [c2M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; linear_combination -c * hα
  · simp [c2M, Matrix.vecMul, dotProduct, Fin.sum_univ_three]; linear_combination -(b + c * α) * hα

private theorem vecMul_eig_pow {R : Type*} [CommRing R] {v : Fin 3 → R}
    {A : Matrix (Fin 3) (Fin 3) R} {lam : R} (h : Matrix.vecMul v A = lam • v) (n : ℕ) :
    Matrix.vecMul v (A ^ n) = lam ^ n • v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Matrix.vecMul_one, one_smul]
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul, h, smul_smul, pow_succ]

private theorem mat_eig_eq {q r t : ℕ} {Z u v w : ℤ} {α : ZMod q} (hα : α ^ 3 = 2)
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23) :
    (Z : ZMod q) - (2 : ZMod q) ^ (23 * t) * α =
      (α - 1) ^ r * ((u : ZMod q) + v * α + w * α ^ 2) ^ 23 := by
  have hLHS :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] = c2M ℤ Z (-((2 : ℤ) ^ (23 * t))) 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]
  have heps : !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] = c2M ℤ (-1) 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]
  have hmat' : c2M ℤ Z (-((2 : ℤ) ^ (23 * t))) 0 =
      c2M ℤ (-1) 1 0 ^ r * c2M ℤ u v w ^ 23 := by
    rw [← hLHS, ← heps]; exact hmat
  have hmap := congrArg ((Int.castRingHom (ZMod q)).mapMatrix) hmat'
  rw [map_mul, map_pow, map_pow, c2M_map, c2M_map, c2M_map] at hmap
  have hvec := congrArg (fun M => Matrix.vecMul (![1, α, α ^ 2] : Fin 3 → ZMod q) M) hmap
  rw [← Matrix.vecMul_vecMul, c2M_eig hα,
    vecMul_eig_pow (c2M_eig hα (-1 : ℤ) (1 : ℤ) (0 : ℤ)) r,
    Matrix.smul_vecMul, vecMul_eig_pow (c2M_eig hα u v w) 23, smul_smul] at hvec
  have h0 := congrFun hvec (0 : Fin 3)
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_one,
    Int.cast_neg, Int.cast_pow, Int.cast_ofNat, Int.cast_one, Int.cast_zero] at h0
  linear_combination h0

private def nmp6 (m x : ℕ) : ℕ :=
  let x1 := x % m
  let x2 := (x1 * x1) % m
  let x4 := (x2 * x2) % m
  (x4 * x2) % m

private def nmp11 (m x : ℕ) : ℕ :=
  let x1 := x % m
  let x2 := (x1 * x1) % m
  let x4 := (x2 * x2) % m
  let x8 := (x4 * x4) % m
  ((x8 * x2) % m * x1) % m

private def nmp12 (m x : ℕ) : ℕ :=
  let x1 := x % m
  let x2 := (x1 * x1) % m
  let x4 := (x2 * x2) % m
  let x8 := (x4 * x4) % m
  (x8 * x4) % m

private def nmp23 (m x : ℕ) : ℕ :=
  let x1 := x % m
  let x2 := (x1 * x1) % m
  let x4 := (x2 * x2) % m
  let x8 := (x4 * x4) % m
  let x16 := (x8 * x8) % m
  (((x16 * x4) % m * x2) % m * x1) % m

private def nmp30 (m x : ℕ) : ℕ :=
  let x1 := x % m
  let x2 := (x1 * x1) % m
  let x4 := (x2 * x2) % m
  let x8 := (x4 * x4) % m
  let x16 := (x8 * x8) % m
  (((x16 * x8) % m * x4) % m * x2) % m

private theorem nmp6_cast (m x : ℕ) : ((nmp6 m x : ℕ) : ZMod m) = (x : ZMod m) ^ 6 := by
  dsimp only [nmp6]; simp only [ZMod.natCast_mod, Nat.cast_mul]; ring

private theorem nmp11_cast (m x : ℕ) : ((nmp11 m x : ℕ) : ZMod m) = (x : ZMod m) ^ 11 := by
  dsimp only [nmp11]; simp only [ZMod.natCast_mod, Nat.cast_mul]; ring

private theorem nmp12_cast (m x : ℕ) : ((nmp12 m x : ℕ) : ZMod m) = (x : ZMod m) ^ 12 := by
  dsimp only [nmp12]; simp only [ZMod.natCast_mod, Nat.cast_mul]; ring

private theorem nmp23_cast (m x : ℕ) : ((nmp23 m x : ℕ) : ZMod m) = (x : ZMod m) ^ 23 := by
  dsimp only [nmp23]; simp only [ZMod.natCast_mod, Nat.cast_mul]; ring

private theorem nmp30_cast (m x : ℕ) : ((nmp30 m x : ℕ) : ZMod m) = (x : ZMod m) ^ 30 := by
  dsimp only [nmp30]; simp only [ZMod.natCast_mod, Nat.cast_mul]; ring

private theorem zmod_pow_eq (m a e r : ℕ) (h : a ^ e % m = r) :
    ((a : ℕ) : ZMod m) ^ e = (r : ZMod m) := by
  rw [← Nat.cast_pow, ← ZMod.natCast_mod (a ^ e) m, h]

private theorem zmod_natCast_inj {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a : ZMod m) = (b : ZMod m)) : a = b := by
  have hd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ((a : ℤ) - (b : ℤ)) m).mp
    push_cast; rw [h, sub_self]
  obtain ⟨k, hk⟩ := hd
  by_cases hk0 : k = 0
  · rw [hk0, mul_zero] at hk; omega
  · rcases lt_or_gt_of_ne hk0 with hk1 | hk1 <;> nlinarith

private theorem zmod277_pow276 {x : ZMod 277} (hx : x ≠ 0) : x ^ 276 = 1 := by
  have : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  simpa using ZMod.pow_card_sub_one_eq_one hx

private theorem zmod277_eq_zero_of_pow12 {x : ZMod 277} (h : x ^ 12 = 0) : x = 0 := by
  have : Fact (Nat.Prime 277) := ⟨by norm_num⟩
  exact eq_zero_of_pow_eq_zero h

private theorem zmod277_p12 (a b : ℕ) (h : nmp12 277 a = b) :
    ((a : ℕ) : ZMod 277) ^ 12 = (b : ZMod 277) := by
  rw [← nmp12_cast, h]

private theorem z277_c152 : (152 : ZMod 277) ^ 3 = 2 := by
  have h := zmod_pow_eq 277 152 3 2 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_c181 : (181 : ZMod 277) ^ 3 = 2 := by
  have h := zmod_pow_eq 277 181 3 2 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_c221 : (221 : ZMod 277) ^ 3 = 2 := by
  have h := zmod_pow_eq 277 221 3 2 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_151 : ((152 : ZMod 277) - 1) ^ 12 = 213 := by
  rw [show (152 : ZMod 277) - 1 = 151 by norm_num]
  have h := zmod277_p12 151 213 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_180 : ((181 : ZMod 277) - 1) ^ 12 = 155 := by
  rw [show (181 : ZMod 277) - 1 = 180 by norm_num]
  have h := zmod277_p12 180 155 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_220 : ((221 : ZMod 277) - 1) ^ 12 = 16 := by
  rw [show (221 : ZMod 277) - 1 = 220 by norm_num]
  have h := zmod277_p12 220 16 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_d12 : ((152 : ZMod 277) - 181) ^ 12 = 30 := by
  have h277 : (277 : ZMod 277) = 0 := by decide
  rw [show (152 : ZMod 277) - 181 = 248 by linear_combination -h277]
  have h := zmod277_p12 248 30 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_d13 : ((152 : ZMod 277) - 221) ^ 12 = 30 := by
  have h277 : (277 : ZMod 277) = 0 := by decide
  rw [show (152 : ZMod 277) - 221 = 208 by linear_combination -h277]
  have h := zmod277_p12 208 30 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_d23 : ((181 : ZMod 277) - 221) ^ 12 = 30 := by
  have h277 : (277 : ZMod 277) = 0 := by decide
  rw [show (181 : ZMod 277) - 221 = 237 by linear_combination -h277]
  have h := zmod277_p12 237 30 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z277_213p6 : (213 : ZMod 277) ^ 6 = 155 := by
  have h := (nmp6_cast 277 213).symm
  rw [show nmp6 277 213 = 155 by decide] at h
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem zmod277_root_kill1 :
    ∀ r : Fin 23, (155 : ZMod 277) ^ r.val = 30 → (16 : ZMod 277) ^ r.val = 30 → False := by
  decide

private theorem zmod277_root_kill2 :
    ∀ r : Fin 23, (213 : ZMod 277) ^ r.val = 30 → (16 : ZMod 277) ^ r.val = 30 → False := by
  decide

private theorem zmod277_root_kill3 :
    ∀ r : Fin 23, (213 : ZMod 277) ^ r.val = 30 → (155 : ZMod 277) ^ r.val = 30 → False := by
  decide

private def ok277_step (n : ℕ) : Bool :=
  if n < 277 then
    let a := nmp12 277 (n + 125)
    let b := nmp12 277 (n + 96)
    let c := nmp12 277 (n + 56)
    if nmp6 277 a == b && (((a * b) % 277) * c) % 277 == 1 then n == 1 else true
  else true

private theorem ok277_all :
    ∀ i j : Fin 17, ok277_step (17 * i.val + j.val) = true := by decide

private theorem zmod277_s_unique (s : ZMod 277)
    (h1 : ((s - 152) ^ 12) ^ 6 = (s - 181) ^ 12)
    (h2 : (s - 152) ^ 12 * (s - 181) ^ 12 * (s - 221) ^ 12 = 1) :
    s = 1 := by
  have hlt : s.val < 277 := ZMod.val_lt s
  have hs : ((s.val : ℕ) : ZMod 277) = s := ZMod.natCast_zmod_val s
  have h277 : (277 : ZMod 277) = 0 := by decide
  have hs152 : s - 152 = ((s.val + 125 : ℕ) : ZMod 277) := by
    rw [Nat.cast_add, Nat.cast_ofNat, hs]; linear_combination -h277
  have hs181 : s - 181 = ((s.val + 96 : ℕ) : ZMod 277) := by
    rw [Nat.cast_add, Nat.cast_ofNat, hs]; linear_combination -h277
  have hs221 : s - 221 = ((s.val + 56 : ℕ) : ZMod 277) := by
    rw [Nat.cast_add, Nat.cast_ofNat, hs]; linear_combination -h277
  set a := nmp12 277 (s.val + 125)
  set b := nmp12 277 (s.val + 96)
  set c := nmp12 277 (s.val + 56)
  have ha : (s - 152) ^ 12 = (a : ZMod 277) := by rw [hs152, ← nmp12_cast]
  have hb : (s - 181) ^ 12 = (b : ZMod 277) := by rw [hs181, ← nmp12_cast]
  have hc : (s - 221) ^ 12 = (c : ZMod 277) := by rw [hs221, ← nmp12_cast]
  have hb_lt : b < 277 := Nat.mod_lt _ (by decide)
  have ha6_lt : nmp6 277 a < 277 := Nat.mod_lt _ (by decide)
  have hrel1 : nmp6 277 a = b := by
    apply zmod_natCast_inj ha6_lt hb_lt
    rw [nmp6_cast, ← ha, ← hb]; exact h1
  have hrel2 : (((a * b) % 277) * c) % 277 = 1 := by
    apply zmod_natCast_inj (Nat.mod_lt _ (by decide)) (by decide)
    simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_one, ← ha, ← hb, ← hc]
    exact h2
  have hok := ok277_all ⟨s.val / 17, by omega⟩ ⟨s.val % 17, by omega⟩
  dsimp only at hok
  rw [show 17 * (s.val / 17) + s.val % 17 = s.val by omega] at hok
  have hs1 : s.val = 1 := by
    dsimp only [ok277_step] at hok
    rw [if_pos hlt] at hok
    change (if nmp6 277 a == b && (((a * b) % 277) * c) % 277 == 1 then s.val == 1 else true) = true at hok
    rw [hrel1, hrel2] at hok
    simpa using hok
  rw [← hs, hs1, Nat.cast_one]

private theorem zmod277_r_unique :
    ∀ r : Fin 23, (213 : ZMod 277) ^ r.val = 213 → r.val = 1 := by decide

private theorem z277_30_ne_0 : (30 : ZMod 277) ≠ 0 := by decide

private theorem z277_prod : (213 : ZMod 277) * 155 * 16 = 1 := by decide

private theorem z277_d21 : ((181 : ZMod 277) - 152) ^ 12 = 30 := by
  rw [show ((181 : ZMod 277) - 152) ^ 12 = ((152 : ZMod 277) - 181) ^ 12 by ring, z277_d12]

private theorem z277_d31 : ((221 : ZMod 277) - 152) ^ 12 = 30 := by
  rw [show ((221 : ZMod 277) - 152) ^ 12 = ((152 : ZMod 277) - 221) ^ 12 by ring, z277_d13]

private theorem z277_d32 : ((221 : ZMod 277) - 181) ^ 12 = 30 := by
  rw [show ((221 : ZMod 277) - 181) ^ 12 = ((181 : ZMod 277) - 221) ^ 12 by ring, z277_d23]

private theorem zmod277_no_root {r : ℕ} {s : ZMod 277} (hr : r < 23)
    (h152 : (s - 152) ^ 12 = 0 ∨ (s - 152) ^ 12 = 213 ^ r)
    (h181 : (s - 181) ^ 12 = 0 ∨ (s - 181) ^ 12 = 155 ^ r)
    (h221 : (s - 221) ^ 12 = 0 ∨ (s - 221) ^ 12 = 16 ^ r) :
    (s - 152) ^ 12 = 213 ^ r ∧ (s - 181) ^ 12 = 155 ^ r ∧ (s - 221) ^ 12 = 16 ^ r := by
  have hs_ne1 : (s - 152) ^ 12 ≠ 0 := by
    intro h0
    have hs1 : s = 152 := by
      have := zmod277_eq_zero_of_pow12 h0; linear_combination this
    rw [hs1, z277_d12] at h181
    rw [hs1, z277_d13] at h221
    exact zmod277_root_kill1 ⟨r, hr⟩
      (h181.resolve_left z277_30_ne_0).symm (h221.resolve_left z277_30_ne_0).symm
  have hs_ne2 : (s - 181) ^ 12 ≠ 0 := by
    intro h0
    have hs2 : s = 181 := by
      have := zmod277_eq_zero_of_pow12 h0; linear_combination this
    rw [hs2, z277_d21] at h152
    rw [hs2, z277_d23] at h221
    exact zmod277_root_kill2 ⟨r, hr⟩
      (h152.resolve_left z277_30_ne_0).symm (h221.resolve_left z277_30_ne_0).symm
  have hs_ne3 : (s - 221) ^ 12 ≠ 0 := by
    intro h0
    have hs3 : s = 221 := by
      have := zmod277_eq_zero_of_pow12 h0; linear_combination this
    rw [hs3, z277_d31] at h152
    rw [hs3, z277_d32] at h181
    exact zmod277_root_kill3 ⟨r, hr⟩
      (h152.resolve_left z277_30_ne_0).symm (h181.resolve_left z277_30_ne_0).symm
  exact ⟨h152.resolve_left hs_ne1, h181.resolve_left hs_ne2, h221.resolve_left hs_ne3⟩

private theorem zmod277_solve_sr {r : ℕ} {s : ZMod 277} (hr : r < 23)
    (h152 : (s - 152) ^ 12 = 0 ∨ (s - 152) ^ 12 = 213 ^ r)
    (h181 : (s - 181) ^ 12 = 0 ∨ (s - 181) ^ 12 = 155 ^ r)
    (h221 : (s - 221) ^ 12 = 0 ∨ (s - 221) ^ 12 = 16 ^ r) :
    r = 1 ∧ s = 1 := by
  obtain ⟨hv1, hv2, hv3⟩ := zmod277_no_root hr h152 h181 h221
  have hrel1 : ((s - 152) ^ 12) ^ 6 = (s - 181) ^ 12 := by
    rw [hv1, hv2, ← pow_mul, mul_comm r 6, pow_mul, z277_213p6]
  have hrel2 : (s - 152) ^ 12 * (s - 181) ^ 12 * (s - 221) ^ 12 = 1 := by
    rw [hv1, hv2, hv3, ← mul_pow, ← mul_pow, z277_prod, one_pow]
  have hs1 : s = 1 := zmod277_s_unique s hrel1 hrel2
  have hr1 : r = 1 := by
    rw [hs1, show ((1 : ZMod 277) - 152) ^ 12 = ((152 : ZMod 277) - 1) ^ 12 by ring, z277_151] at hv1
    exact zmod277_r_unique ⟨r, hr⟩ hv1.symm
  exact ⟨hr1, hs1⟩

private theorem zmod277_annihilate {r t : ℕ} {Z u v w : ℤ} (hr : r < 23)
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ r *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23) :
    r = 1 ∧ (Z : ZMod 277) = (2 : ZMod 277) ^ (23 * t) := by
  set K : ZMod 277 := (2 : ZMod 277) ^ t
  set Kinv : ZMod 277 := (139 : ZMod 277) ^ t
  have hKK : K * Kinv = 1 := by
    dsimp only [K, Kinv]
    rw [← mul_pow, show (2 : ZMod 277) * 139 = 1 by decide, one_pow]
  have hK23 : (2 : ZMod 277) ^ (23 * t) = K ^ 23 := by dsimp only [K]; rw [mul_comm, pow_mul]
  have hK23_inv : K ^ 23 * Kinv ^ 23 = 1 := by rw [← mul_pow, hKK, one_pow]
  set s : ZMod 277 := (Z : ZMod 277) * Kinv ^ 23
  have hs_mul : (Z : ZMod 277) = s * K ^ 23 := by
    dsimp only [s]; linear_combination -(Z : ZMod 277) * hK23_inv
  have hstep : ∀ (α : ZMod 277), α ^ 3 = 2 →
      (s - α) ^ 12 = 0 ∨ (s - α) ^ 12 = ((α - 1) ^ 12) ^ r := by
    intro α hα
    have h1 := mat_eig_eq hα hmat
    rw [hK23] at h1
    set x : ZMod 277 := ((u : ZMod 277) + v * α + w * α ^ 2) * Kinv
    have hsα : s - α = (α - 1) ^ r * x ^ 23 := by
      dsimp only [s, x]
      rw [mul_pow]
      linear_combination Kinv ^ 23 * h1 + α * hK23_inv
    by_cases hx0 : x = 0
    · left; rw [hsα, hx0, zero_pow (by decide : 23 ≠ 0), mul_zero, zero_pow (by decide : 12 ≠ 0)]
    · right
      rw [hsα, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 12, pow_mul,
        show 23 * 12 = 276 by decide, zmod277_pow276 hx0, mul_one]
  have h152 := hstep 152 z277_c152
  have h181 := hstep 181 z277_c181
  have h221 := hstep 221 z277_c221
  rw [z277_151] at h152
  rw [z277_180] at h181
  rw [z277_220] at h221
  obtain ⟨hr1, hs1⟩ := zmod277_solve_sr hr h152 h181 h221
  refine ⟨hr1, ?_⟩
  rw [hs_mul, hs1, one_mul, hK23]

private theorem zmod691_pow690 {x : ZMod 691} (hx : x ≠ 0) : x ^ 690 = 1 := by
  have : Fact (Nat.Prime 691) := ⟨by norm_num⟩
  simpa using ZMod.pow_card_sub_one_eq_one hx

private theorem zmod691_p30 (a b : ℕ) (h : nmp30 691 a = b) :
    ((a : ℕ) : ZMod 691) ^ 30 = (b : ZMod 691) := by
  rw [← nmp30_cast, h]

private theorem z691_c94 : (94 : ZMod 691) ^ 3 = 2 := by
  have h := zmod_pow_eq 691 94 3 2 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z691_c288 : (288 : ZMod 691) ^ 3 = 2 := by
  have h := zmod_pow_eq 691 288 3 2 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z691_c309 : (309 : ZMod 691) ^ 3 = 2 := by
  have h := zmod_pow_eq 691 309 3 2 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z691_93 : ((94 : ZMod 691) - 1) ^ 30 = 670 := by
  rw [show (94 : ZMod 691) - 1 = 93 by norm_num]
  have h := zmod691_p30 93 670 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z691_287 : ((288 : ZMod 691) - 1) ^ 30 = 329 := by
  rw [show (288 : ZMod 691) - 1 = 287 by norm_num]
  have h := zmod691_p30 287 329 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_ofNat] at h

private theorem z691_308 : ((309 : ZMod 691) - 1) ^ 30 = 1 := by
  rw [show (309 : ZMod 691) - 1 = 308 by norm_num]
  have h := zmod691_p30 308 1 (by decide)
  rwa [Nat.cast_ofNat, Nat.cast_one] at h

private def ok691_step (n : ℕ) : Bool :=
  if n < 691 then
    let a := nmp30 691 (n + 597)
    let b := nmp30 691 (n + 403)
    let c := nmp30 691 (n + 382)
    if (a == 0 || a == 670) && (b == 0 || b == 329) && (c == 0 || c == 1) then n == 1 else true
  else true

private theorem ok691_all :
    ∀ i : Fin 27, ∀ j : Fin 26, ok691_step (26 * i.val + j.val) = true := by decide

private theorem zmod691_s_unique (s : ZMod 691)
    (h1 : (s - 94) ^ 30 = 0 ∨ (s - 94) ^ 30 = 670)
    (h2 : (s - 288) ^ 30 = 0 ∨ (s - 288) ^ 30 = 329)
    (h3 : (s - 309) ^ 30 = 0 ∨ (s - 309) ^ 30 = 1) :
    s = 1 := by
  have hlt : s.val < 691 := ZMod.val_lt s
  have hs : ((s.val : ℕ) : ZMod 691) = s := ZMod.natCast_zmod_val s
  have h691 : (691 : ZMod 691) = 0 := by decide
  have hs94 : s - 94 = ((s.val + 597 : ℕ) : ZMod 691) := by
    rw [Nat.cast_add, Nat.cast_ofNat, hs]; linear_combination -h691
  have hs288 : s - 288 = ((s.val + 403 : ℕ) : ZMod 691) := by
    rw [Nat.cast_add, Nat.cast_ofNat, hs]; linear_combination -h691
  have hs309 : s - 309 = ((s.val + 382 : ℕ) : ZMod 691) := by
    rw [Nat.cast_add, Nat.cast_ofNat, hs]; linear_combination -h691
  set a := nmp30 691 (s.val + 597)
  set b := nmp30 691 (s.val + 403)
  set c := nmp30 691 (s.val + 382)
  have ha : (s - 94) ^ 30 = (a : ZMod 691) := by rw [hs94, ← nmp30_cast]
  have hb : (s - 288) ^ 30 = (b : ZMod 691) := by rw [hs288, ← nmp30_cast]
  have hc : (s - 309) ^ 30 = (c : ZMod 691) := by rw [hs309, ← nmp30_cast]
  have ha_lt : a < 691 := Nat.mod_lt _ (by decide)
  have hb_lt : b < 691 := Nat.mod_lt _ (by decide)
  have hc_lt : c < 691 := Nat.mod_lt _ (by decide)
  have ha_or : a = 0 ∨ a = 670 := by
    rcases h1 with h | h
    · left; exact zmod_natCast_inj ha_lt (by decide) (by rw [← ha, h, Nat.cast_zero])
    · right; exact zmod_natCast_inj ha_lt (by decide) (by rw [← ha, h, Nat.cast_ofNat])
  have hb_or : b = 0 ∨ b = 329 := by
    rcases h2 with h | h
    · left; exact zmod_natCast_inj hb_lt (by decide) (by rw [← hb, h, Nat.cast_zero])
    · right; exact zmod_natCast_inj hb_lt (by decide) (by rw [← hb, h, Nat.cast_ofNat])
  have hc_or : c = 0 ∨ c = 1 := by
    rcases h3 with h | h
    · left; exact zmod_natCast_inj hc_lt (by decide) (by rw [← hc, h, Nat.cast_zero])
    · right; exact zmod_natCast_inj hc_lt (by decide) (by rw [← hc, h, Nat.cast_one])
  have hok := ok691_all ⟨s.val / 26, by omega⟩ ⟨s.val % 26, by omega⟩
  dsimp only at hok
  rw [show 26 * (s.val / 26) + s.val % 26 = s.val by omega] at hok
  have hs1 : s.val = 1 := by
    dsimp only [ok691_step] at hok
    rw [if_pos hlt] at hok
    change (if (a == 0 || a == 670) && (b == 0 || b == 329) && (c == 0 || c == 1) then s.val == 1 else true) = true at hok
    have hca : (a == 0 || a == 670) = true := by rcases ha_or with h | h <;> simp [h]
    have hcb : (b == 0 || b == 329) = true := by rcases hb_or with h | h <;> simp [h]
    have hcc : (c == 0 || c == 1) = true := by rcases hc_or with h | h <;> simp [h]
    rw [hca, hcb, hcc] at hok
    simpa using hok
  rw [← hs, hs1, Nat.cast_one]

private theorem zmod691_pin {t : ℕ} {Z u v w : ℤ}
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ 1 *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23) :
    (Z : ZMod 691) = (2 : ZMod 691) ^ (23 * t) := by
  set K : ZMod 691 := (2 : ZMod 691) ^ t
  set Kinv : ZMod 691 := (346 : ZMod 691) ^ t
  have hKK : K * Kinv = 1 := by
    dsimp only [K, Kinv]
    rw [← mul_pow, show (2 : ZMod 691) * 346 = 1 by decide, one_pow]
  have hK23 : (2 : ZMod 691) ^ (23 * t) = K ^ 23 := by dsimp only [K]; rw [mul_comm, pow_mul]
  have hK23_inv : K ^ 23 * Kinv ^ 23 = 1 := by rw [← mul_pow, hKK, one_pow]
  set s : ZMod 691 := (Z : ZMod 691) * Kinv ^ 23
  have hs_mul : (Z : ZMod 691) = s * K ^ 23 := by
    dsimp only [s]; linear_combination -(Z : ZMod 691) * hK23_inv
  have hstep : ∀ (α : ZMod 691), α ^ 3 = 2 →
      (s - α) ^ 30 = 0 ∨ (s - α) ^ 30 = (α - 1) ^ 30 := by
    intro α hα
    have h1 := mat_eig_eq hα hmat
    rw [pow_one, hK23] at h1
    set x : ZMod 691 := ((u : ZMod 691) + v * α + w * α ^ 2) * Kinv
    have hsα : s - α = (α - 1) * x ^ 23 := by
      dsimp only [s, x]
      rw [mul_pow]
      linear_combination Kinv ^ 23 * h1 + α * hK23_inv
    by_cases hx0 : x = 0
    · left; rw [hsα, hx0, zero_pow (by decide : 23 ≠ 0), mul_zero, zero_pow (by decide : 30 ≠ 0)]
    · right
      rw [hsα, mul_pow, ← pow_mul, show 23 * 30 = 690 by decide, zmod691_pow690 hx0, mul_one]
  have h94 := hstep 94 z691_c94
  have h288 := hstep 288 z691_c288
  have h309 := hstep 309 z691_c309
  rw [z691_93] at h94
  rw [z691_287] at h288
  rw [z691_308] at h309
  have hs1 : s = 1 := zmod691_s_unique s h94 h288 h309
  rw [hs_mul, hs1, one_mul, hK23]

private theorem zmod47_pow46 {x : ZMod 47} (hx : x ≠ 0) : x ^ 46 = 1 := by
  have : Fact (Nat.Prime 47) := ⟨by norm_num⟩
  simpa using ZMod.pow_card_sub_one_eq_one hx

private theorem zmod47_kill28 {t : ℕ} {Z u v w : ℤ}
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ 1 *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23)
    (hZ47 : Z % 47 = 1 ∨ Z % 47 = 21 ∨ Z % 47 = 28) :
    Z % 47 = 1 ∨ Z % 47 = 21 := by
  rcases hZ47 with h | h | h28
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have h21 : (21 : ZMod 47) ^ 3 = 2 := by simpa using zmod_pow_eq 47 21 3 2 (by decide)
    have h2p23 : (2 : ZMod 47) ^ 23 = 1 := by
      have h := (nmp23_cast 47 2).symm
      rw [show nmp23 47 2 = 1 by decide] at h
      simpa using h
    have h1 := mat_eig_eq (q := 47) (α := 21) h21 hmat
    rw [pow_one, pow_mul, h2p23, one_pow, one_mul] at h1
    have hZ28 : (Z : ZMod 47) = 28 := by
      have hdiv : Z = 47 * (Z / 47) + 28 := by omega
      have hc := congrArg (Int.cast (R := ZMod 47)) hdiv
      push_cast at hc
      rw [show (47 : ZMod 47) = 0 by decide, zero_mul, zero_add] at hc
      exact hc
    rw [hZ28] at h1
    set x : ZMod 47 := (u : ZMod 47) + v * 21 + w * 21 ^ 2
    have hsq := congrArg (fun a : ZMod 47 => a ^ 2) h1
    rw [mul_pow, ← pow_mul] at hsq
    by_cases hx0 : x = 0
    · rw [hx0, zero_pow (by decide : 23 * 2 ≠ 0), mul_zero] at hsq
      exact absurd hsq (by decide)
    · rw [show 23 * 2 = 46 by decide, zmod47_pow46 hx0, mul_one] at hsq
      exact absurd hsq (by decide)

private def tmul {m : ℕ} (x y : ZMod m × ZMod m × ZMod m) : ZMod m × ZMod m × ZMod m :=
  (x.1 * y.1 + 2 * (x.2.1 * y.2.2 + x.2.2 * y.2.1),
   x.1 * y.2.1 + x.2.1 * y.1 + 2 * x.2.2 * y.2.2,
   x.1 * y.2.2 + x.2.1 * y.2.1 + x.2.2 * y.1)

private def tepsPow23 {m : ℕ} (a b c : ZMod m) : ZMod m × ZMod m × ZMod m :=
  let x := (a, b, c)
  let x2 := tmul x x
  let x4 := tmul x2 x2
  let x8 := tmul x4 x4
  let x16 := tmul x8 x8
  let x20 := tmul x16 x4
  let x22 := tmul x20 x2
  let x23 := tmul x22 x
  tmul (-1, 1, 0) x23

private theorem c2M_eps_pow23 {m : ℕ} (a b c : ZMod m) :
    c2M (ZMod m) (-1) 1 0 * c2M (ZMod m) a b c ^ 23 =
      c2M (ZMod m) (tepsPow23 a b c).1 (tepsPow23 a b c).2.1 (tepsPow23 a b c).2.2 := by
  set M := c2M (ZMod m) a b c
  let x := (a, b, c)
  let x2 := tmul x x
  let x4 := tmul x2 x2
  let x8 := tmul x4 x4
  let x16 := tmul x8 x8
  let x20 := tmul x16 x4
  let x22 := tmul x20 x2
  let x23 := tmul x22 x
  have h2 : M ^ 2 = c2M (ZMod m) x2.1 x2.2.1 x2.2.2 := by rw [sq]; exact c2M_mul a b c a b c
  have h4 : M ^ 4 = c2M (ZMod m) x4.1 x4.2.1 x4.2.2 := by
    rw [show (4 : ℕ) = 2 + 2 by decide, pow_add, h2]; exact c2M_mul _ _ _ _ _ _
  have h8 : M ^ 8 = c2M (ZMod m) x8.1 x8.2.1 x8.2.2 := by
    rw [show (8 : ℕ) = 4 + 4 by decide, pow_add, h4]; exact c2M_mul _ _ _ _ _ _
  have h16 : M ^ 16 = c2M (ZMod m) x16.1 x16.2.1 x16.2.2 := by
    rw [show (16 : ℕ) = 8 + 8 by decide, pow_add, h8]; exact c2M_mul _ _ _ _ _ _
  have h20 : M ^ 20 = c2M (ZMod m) x20.1 x20.2.1 x20.2.2 := by
    rw [show (20 : ℕ) = 16 + 4 by decide, pow_add, h16, h4]; exact c2M_mul _ _ _ _ _ _
  have h22 : M ^ 22 = c2M (ZMod m) x22.1 x22.2.1 x22.2.2 := by
    rw [show (22 : ℕ) = 20 + 2 by decide, pow_add, h20, h2]; exact c2M_mul _ _ _ _ _ _
  have h23 : M ^ 23 = c2M (ZMod m) x23.1 x23.2.1 x23.2.2 := by
    rw [show (23 : ℕ) = 22 + 1 by decide, pow_add, pow_one, h22]; exact c2M_mul _ _ _ _ _ _
  rw [h23]
  exact c2M_mul (-1) 1 0 x23.1 x23.2.1 x23.2.2

private theorem zmod23_pow23 (x : ZMod 23) : x ^ 23 = x := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact ZMod.pow_card x

private theorem comm_add_pow23_zmod23 {A B : Matrix (Fin 3) (Fin 3) (ZMod 23)} (h : Commute A B) :
    (A + B) ^ 23 = A ^ 23 + B ^ 23 := by
  rw [h.add_pow, Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.sub_self,
    Nat.choose_zero_right, one_mul, Nat.sub_zero]
  have h23_0 : (23 : Matrix (Fin 3) (Fin 3) (ZMod 23)) = 0 := by
    rw [c2M_23, show (23 : ZMod 23) = 0 by decide, c2M_zero]
  have hmid : ∑ k ∈ Finset.range 22,
      A ^ (k + 1) * B ^ (23 - (k + 1)) * ((Nat.choose 23 (k + 1) : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 23)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk22 : k < 22 := Finset.mem_range.mp hk
    obtain ⟨m, hm⟩ : 23 ∣ Nat.choose 23 (k + 1) :=
      (by decide : Nat.Prime 23).dvd_choose_self (by omega) (by omega)
    rw [hm, Nat.cast_mul, Nat.cast_ofNat, h23_0, zero_mul, mul_zero]
  rw [hmid, zero_add, add_comm]

private theorem comm_add_23_pow23_zmod529 {A B : Matrix (Fin 3) (Fin 3) (ZMod 529)}
    (h : Commute A B) :
    (A + (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) * B) ^ 23 = A ^ 23 := by
  have hcomm : Commute A ((23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) * B) :=
    (comm_23_right A).mul_right h
  have h23sq : (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) *
      (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) = 0 := by
    rw [c2M_23, c2M_mul]
    simp [show (23 : ZMod 529) * 23 = 0 by decide, c2M_zero]
  have h23p23 : (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) ^ 23 = 0 := by
    have h1 : (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) ^ (2 + 21) = 0 := by
      rw [pow_add, sq, h23sq, zero_mul]
    exact h1
  rw [hcomm.add_pow, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.sub_self]
  have hlow : ∑ k ∈ Finset.range 23,
      A ^ k * ((23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) * B) ^ (23 - k) *
        ((Nat.choose 23 k : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 529)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk23 : k < 23 := Finset.mem_range.mp hk
    have hpow23 : ((23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) * B) ^ (23 - k) =
        (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) ^ (23 - k) * B ^ (23 - k) :=
      (comm_23_left B).mul_pow (23 - k)
    rw [hpow23]
    by_cases hk0 : k = 0
    · subst hk0
      rw [show 23 - 0 = 23 by decide, h23p23, zero_mul, mul_zero, zero_mul]
    · obtain ⟨m, hm⟩ : 23 ∣ Nat.choose 23 k :=
        (by decide : Nat.Prime 23).dvd_choose_self hk0 hk23
      have hsplit : (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) ^ (23 - k) =
          (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) ^ (22 - k) *
            (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) := by
        rw [← pow_succ, show 22 - k + 1 = 23 - k by omega]
      rw [hsplit, hm, Nat.cast_mul, Nat.cast_ofNat]
      have hcommB : Commute (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) (B ^ (23 - k)) :=
        comm_23_left (B ^ (23 - k))
      calc
        A ^ k * ((23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) ^ (22 - k) * 23 * B ^ (23 - k)) * (23 * m)
            = A ^ k * (23 ^ (22 - k) * (B ^ (23 - k) * 23)) * (23 * m) := by
              rw [mul_assoc _ (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)), hcommB.eq]
        _ = A ^ k * 23 ^ (22 - k) * B ^ (23 - k) * (23 * 23) * m := by
              simp only [mul_assoc]
        _ = 0 := by rw [h23sq, mul_zero, zero_mul]
  rw [hlow, zero_add]

private theorem comm_add_23_pow23_zmod12167 {A B : Matrix (Fin 3) (Fin 3) (ZMod 12167)}
    (h : Commute A B) :
    (A + (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * B) ^ 23 =
      A ^ 23 + (529 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * (A ^ 22 * B) := by
  have hcomm : Commute A ((23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * B) :=
    (comm_23_right A).mul_right h
  have h23cube : (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) ^ 3 = 0 := by
    rw [c2M_23, c2M_diag_pow,
      show (23 : ZMod 12167) ^ 3 = 0 by simpa using zmod_pow_eq 12167 23 3 0 (by decide),
      c2M_zero]
  have h23sq253_z : (23 : ZMod 12167) ^ 2 * 253 = 0 := by
    have h0 : ((23 ^ 2 * 253 : ℕ) : ZMod 12167) = 0 := by
      rw [← ZMod.natCast_mod, show (23 ^ 2 * 253) % 12167 = 0 by decide]; rfl
    push_cast at h0
    exact h0
  have h23sq253 : (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) ^ 2 * 253 = 0 := by
    rw [c2M_23, c2M_253, c2M_diag_pow, c2M_mul]
    simp [h23sq253_z, c2M_zero]
  have h529 : (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * 23 = 529 := by
    rw [c2M_23, c2M_529, c2M_mul]
    simp [show (23 : ZMod 12167) * 23 = 529 by norm_num]
  rw [hcomm.add_pow, Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, pow_zero, Nat.sub_self,
    show 23 - 22 = 1 by decide, pow_one, show Nat.choose 23 22 = 23 by decide, Nat.cast_ofNat]
  have hlow : ∑ k ∈ Finset.range 22,
      A ^ k * ((23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * B) ^ (23 - k) *
        ((Nat.choose 23 k : ℕ) : Matrix (Fin 3) (Fin 3) (ZMod 12167)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    have hk22 : k < 22 := Finset.mem_range.mp hk
    have hpow23 : ((23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * B) ^ (23 - k) =
        (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) ^ (23 - k) * B ^ (23 - k) :=
      (comm_23_left B).mul_pow (23 - k)
    rw [hpow23]
    by_cases hk21 : k = 21
    · subst hk21
      rw [show 23 - 21 = 2 by decide, show Nat.choose 23 21 = 253 by decide, Nat.cast_ofNat]
      have hcommB : Commute ((23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) ^ 2) (B ^ 2) :=
        ((comm_23_left B).pow_left 2).pow_right 2
      calc
        A ^ 21 * (23 ^ 2 * B ^ 2) * 253 = A ^ 21 * (B ^ 2 * 23 ^ 2) * 253 := by rw [hcommB.eq]
        _ = A ^ 21 * B ^ 2 * (23 ^ 2 * 253) := by simp only [mul_assoc]
        _ = 0 := by rw [h23sq253, mul_zero]
    · have hsplit : (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) ^ (23 - k) =
          (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) ^ 3 *
            (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) ^ (23 - k - 3) := by
        rw [← pow_add, show 3 + (23 - k - 3) = 23 - k by omega]
      rw [hsplit, h23cube, zero_mul, zero_mul, mul_zero, zero_mul]
  rw [hlow, zero_add]
  have h22 : A ^ 22 * ((23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * B) * 23 =
      (529 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * (A ^ 22 * B) := by
    have hc1 : Commute (A ^ 22) (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) :=
      comm_23_right (A ^ 22)
    have hc2 : Commute (A ^ 22 * B) (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) :=
      comm_23_right (A ^ 22 * B)
    calc
      A ^ 22 * (23 * B) * 23 = (A ^ 22 * 23) * B * 23 := by simp only [mul_assoc]
      _ = (23 * A ^ 22) * B * 23 := by rw [hc1.eq]
      _ = 23 * (A ^ 22 * B) * 23 := by simp only [mul_assoc]
      _ = 23 * ((A ^ 22 * B) * 23) := by rw [mul_assoc]
      _ = 23 * (23 * (A ^ 22 * B)) := by rw [hc2.eq]
      _ = (23 * 23) * (A ^ 22 * B) := by rw [← mul_assoc]
      _ = 529 * (A ^ 22 * B) := by rw [h529]
  rw [h22, add_comm]

private def p11 (x : ZMod 529) : ZMod 529 :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  x8 * x2 * x

private theorem p11_eq (x : ZMod 529) : p11 x = x ^ 11 := by
  dsimp only [p11]; ring

private theorem zmod529_check :
    ∀ u0 v0 : Fin 23,
      let p := tepsPow23 (m := 529) (u0.val : ZMod 529) (v0.val : ZMod 529)
        ((8 * v0.val % 23 : ℕ) : ZMod 529)
      p.2.2 = 0 → p11 (-p.2.1) = 1 →
      v0.val = 0 ∧ u0.val ≠ 0 ∧ p.1 = -p.2.1 := by decide

private theorem zmod23_529_lift {t : ℕ} {Y Z u v w : ℤ}
    (hnorm : u ^ 3 + 2 * v ^ 3 + 4 * w ^ 3 - 6 * u * v * w = Y)
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ 1 *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23) :
    (23 : ℤ) ∣ v ∧ (23 : ℤ) ∣ w ∧ ¬ (23 : ℤ) ∣ u ∧ ¬ (23 : ℤ) ∣ Y ∧
    (529 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) ∧ (529 : ℤ) ∣ v - w := by
  have hLHS :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] = c2M ℤ Z (-((2 : ℤ) ^ (23 * t))) 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]
  have heps : !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] = c2M ℤ (-1) 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]
  have hmat' : c2M ℤ Z (-((2 : ℤ) ^ (23 * t))) 0 = c2M ℤ (-1) 1 0 * c2M ℤ u v w ^ 23 := by
    rw [← hLHS, ← heps, ← pow_one (!![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1])]; exact hmat
  have hw8v : (23 : ℤ) ∣ w - 8 * v := by
    have hm23 := congrArg ((Int.castRingHom (ZMod 23)).mapMatrix) hmat'
    rw [map_mul, map_pow, c2M_map, c2M_map, c2M_map] at hm23
    have hsplit : c2M (ZMod 23) u v w =
        (c2M (ZMod 23) u 0 0 + c2M (ZMod 23) 0 v 0) + c2M (ZMod 23) 0 0 w := by
      rw [c2M_add, c2M_add]; simp
    have hcomm1 : Commute (c2M (ZMod 23) u 0 0) (c2M (ZMod 23) 0 v 0) := c2M_comm _ _ _ _ _ _
    have hcomm2 : Commute (c2M (ZMod 23) u 0 0 + c2M (ZMod 23) 0 v 0) (c2M (ZMod 23) 0 0 w) := by
      rw [c2M_add]; exact c2M_comm _ _ _ _ _ _
    have hp23 : c2M (ZMod 23) u v w ^ 23 = c2M (ZMod 23) u (16 * w) (13 * v) := by
      rw [hsplit, comm_add_pow23_zmod23 hcomm2, comm_add_pow23_zmod23 hcomm1]
      have hA : c2M (ZMod 23) u 0 0 ^ 23 = c2M (ZMod 23) u 0 0 := by
        rw [c2M_diag_pow, zmod23_pow23]
      have hT2 : c2M (ZMod 23) 0 1 0 ^ 2 = c2M (ZMod 23) 0 0 1 := by
        rw [sq, c2M_mul]; simp
      have hT3 : c2M (ZMod 23) 0 1 0 ^ 3 = c2M (ZMod 23) 2 0 0 := by
        rw [pow_succ, hT2, c2M_mul]; simp
      have hT23 : c2M (ZMod 23) 0 1 0 ^ 23 = c2M (ZMod 23) 0 0 13 := by
        have h1 : c2M (ZMod 23) 0 1 0 ^ (3 * 7 + 2) = c2M (ZMod 23) 0 0 13 := by
          rw [pow_add, pow_mul, hT3, c2M_diag_pow, hT2, c2M_mul,
            show (2 : ZMod 23) ^ 7 = 13 by simpa using zmod_pow_eq 23 2 7 13 (by decide)]
          simp
        exact h1
      have hT2_23 : c2M (ZMod 23) 0 0 1 ^ 23 = c2M (ZMod 23) 0 16 0 := by
        have h1 : c2M (ZMod 23) 0 1 0 ^ (3 * 15 + 1) = c2M (ZMod 23) 0 16 0 := by
          rw [pow_add, pow_mul, pow_one, hT3, c2M_diag_pow, c2M_mul,
            show (2 : ZMod 23) ^ 15 = 16 by simpa using zmod_pow_eq 23 2 15 16 (by decide)]
          simp
        rw [← hT2, ← pow_mul]
        exact h1
      have hB : c2M (ZMod 23) 0 v 0 ^ 23 = c2M (ZMod 23) 0 0 (13 * v) := by
        have hv1 : c2M (ZMod 23) 0 v 0 = (v : ZMod 23) • c2M (ZMod 23) 0 1 0 := by
          rw [c2M_smul]; simp
        rw [hv1, smul_pow, zmod23_pow23, hT23, c2M_smul]
        simp [mul_comm]
      have hC : c2M (ZMod 23) 0 0 w ^ 23 = c2M (ZMod 23) 0 (16 * w) 0 := by
        have hw1 : c2M (ZMod 23) 0 0 w = (w : ZMod 23) • c2M (ZMod 23) 0 0 1 := by
          rw [c2M_smul]; simp
        rw [hw1, smul_pow, zmod23_pow23, hT2_23, c2M_smul]
        simp [mul_comm]
      rw [hA, hB, hC, c2M_add, c2M_add]
      simp
    rw [hp23, c2M_mul] at hm23
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 23) => M 2 0) hm23
    simp [c2M] at h20
    have hz : ((w - 8 * v : ℤ) : ZMod 23) = 0 := by
      push_cast
      have hmod1 : (13 : ZMod 23) * 16 = 1 := by decide
      have hmod2 : (13 : ZMod 23) * 13 = 8 := by decide
      linear_combination -13 * h20 - (w : ZMod 23) * hmod1 + (v : ZMod 23) * hmod2
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (w - 8 * v) 23).mp hz
  set u0 : Fin 23 := ⟨(u % 23).toNat, by omega⟩
  set v0 : Fin 23 := ⟨(v % 23).toNat, by omega⟩
  set w0 : ℕ := 8 * v0.val % 23
  obtain ⟨qu, hqu⟩ : ∃ q : ℤ, u = (u0.val : ℤ) + 23 * q := ⟨u / 23, by dsimp only [u0]; omega⟩
  obtain ⟨qv, hqv⟩ : ∃ q : ℤ, v = (v0.val : ℤ) + 23 * q := ⟨v / 23, by dsimp only [v0]; omega⟩
  obtain ⟨qw, hqw⟩ : ∃ q : ℤ, w = (w0 : ℤ) + 23 * q := by
    obtain ⟨k, hk⟩ := hw8v
    have hw_mod : w % 23 = (w0 : ℤ) := by dsimp only [w0, v0]; omega
    exact ⟨w / 23, by omega⟩
  have hm529 := congrArg ((Int.castRingHom (ZMod 529)).mapMatrix) hmat'
  rw [map_mul, map_pow, c2M_map, c2M_map, c2M_map] at hm529
  have hsplit529 : c2M (ZMod 529) u v w =
      c2M (ZMod 529) (u0.val : ZMod 529) (v0.val : ZMod 529) (w0 : ZMod 529) +
        (23 : Matrix (Fin 3) (Fin 3) (ZMod 529)) * c2M (ZMod 529) qu qv qw := by
    rw [c2M_23 (ZMod 529), c2M_mul, c2M_add, hqu, hqv, hqw]
    push_cast
    congr 1 <;> ring
  rw [hsplit529, comm_add_23_pow23_zmod529 (c2M_comm _ _ _ _ _ _)] at hm529
  have heps529 : c2M (ZMod 529) (-1 : ℤ) (1 : ℤ) (0 : ℤ) = c2M (ZMod 529) (-1) 1 0 := by simp
  rw [heps529, c2M_eps_pow23] at hm529
  set p := tepsPow23 (m := 529) (u0.val : ZMod 529) (v0.val : ZMod 529) (w0 : ZMod 529)
  have hp0 : (Z : ZMod 529) = p.1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 529) => M 0 0) hm529
    simpa [c2M, p] using h
  have hp1 : -((2 : ZMod 529) ^ (23 * t)) = p.2.1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 529) => M 1 0) hm529
    simpa [c2M, p] using h
  have hp2 : p.2.2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 529) => M 2 0) hm529
    simpa [c2M, p] using h.symm
  have h2p253 : (2 : ZMod 529) ^ (23 * 11) = 1 := by
    rw [pow_mul]
    have h1 : (2 : ZMod 529) ^ 23 = 255 := by
      have h := (nmp23_cast 529 2).symm
      rw [show nmp23 529 2 = 255 by decide] at h
      simpa using h
    rw [h1]
    have h2 : (255 : ZMod 529) ^ 11 = 1 := by
      have h := (nmp11_cast 529 255).symm
      rw [show nmp11 529 255 = 1 by decide] at h
      simpa using h
    exact h2
  have hp1_11 : p11 (-p.2.1) = 1 := by
    rw [p11_eq, ← hp1, neg_neg, ← pow_mul, show 23 * t * 11 = (23 * 11) * t by ring, pow_mul,
      h2p253, one_pow]
  obtain ⟨hv0_eq, hu0_ne, hp_eq⟩ := zmod529_check u0 v0 hp2 hp1_11
  have h23v : (23 : ℤ) ∣ v := ⟨qv, by rw [hqv, hv0_eq]; simp⟩
  have h23w : (23 : ℤ) ∣ w := by
    have hw0_eq : w0 = 0 := by dsimp only [w0]; rw [hv0_eq]
    exact ⟨qw, by rw [hqw, hw0_eq]; simp⟩
  have h23nu : ¬ (23 : ℤ) ∣ u := by
    intro ⟨k, hk⟩
    have : u0.val = 0 := by dsimp only [u0]; omega
    exact hu0_ne this
  have h23nY : ¬ (23 : ℤ) ∣ Y := by
    intro h23Y
    obtain ⟨v1, hv1⟩ := h23v
    obtain ⟨w1, hw1⟩ := h23w
    have h23u3 : (23 : ℤ) ∣ u ^ 3 := by
      have h1 : u ^ 3 = Y - 23 * (2 * 529 * v1 ^ 3 + 4 * 529 * w1 ^ 3 - 6 * 23 * u * v1 * w1) := by
        rw [← hnorm, hv1, hw1]; ring
      rw [h1]; exact dvd_sub h23Y (dvd_mul_right 23 _)
    have hp23 : Prime (23 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    exact h23nu (hp23.dvd_of_dvd_pow h23u3)
  have h529Z : (529 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Z - (2 : ℤ) ^ (23 * t)) 529).mp
    push_cast
    rw [hp0, hp_eq, ← hp1, neg_neg, sub_self]
  have h529vw : (529 : ℤ) ∣ v - w := by
    obtain ⟨v1, hv1⟩ := h23v
    obtain ⟨w1, hw1⟩ := h23w
    have hm3 := congrArg ((Int.castRingHom (ZMod 12167)).mapMatrix) hmat'
    rw [map_mul, map_pow, c2M_map, c2M_map, c2M_map] at hm3
    have hsplit3 : c2M (ZMod 12167) u v w =
        c2M (ZMod 12167) u 0 0 +
          (23 : Matrix (Fin 3) (Fin 3) (ZMod 12167)) * c2M (ZMod 12167) 0 v1 w1 := by
      rw [c2M_23 (ZMod 12167), c2M_mul, c2M_add, hv1, hw1]
      push_cast
      apply c2M_congr <;> ring
    rw [hsplit3, comm_add_23_pow23_zmod12167 (c2M_comm _ _ _ _ _ _),
      c2M_diag_pow, c2M_diag_pow, c2M_mul, c2M_529 (ZMod 12167), c2M_mul, c2M_add,
      c2M_mul] at hm3
    have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 12167) => M 2 0) hm3
    simp [c2M] at h20
    have h12167 : (12167 : ℤ) ∣ 529 * (u ^ 22 * (v1 - w1)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (529 * (u ^ 22 * (v1 - w1))) 12167).mp
      push_cast
      linear_combination -h20
    have h23_prod : (23 : ℤ) ∣ u ^ 22 * (v1 - w1) := by
      obtain ⟨k, hk⟩ := h12167
      exact ⟨k, by linarith only [hk]⟩
    have hp23 : Prime (23 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    have h23_sub : (23 : ℤ) ∣ v1 - w1 :=
      (hp23.dvd_mul.mp h23_prod).resolve_left (fun h => h23nu (hp23.dvd_of_dvd_pow h))
    obtain ⟨m, hm⟩ := h23_sub
    exact ⟨m, by rw [hv1, hw1]; linear_combination 23 * hm⟩
  exact ⟨h23v, h23w, h23nu, h23nY, h529Z, h529vw⟩

private theorem zmod8_check :
    ∀ u0 v0 w0 : Fin 8,
      let p := tepsPow23 (m := 8) (u0.val : ZMod 8) (v0.val : ZMod 8) (w0.val : ZMod 8)
      p.1 ^ 2 = 1 → p.2.1 = 0 → p.2.2 = 0 →
      u0.val % 2 = 1 ∧ v0.val % 2 = 1 ∧ w0.val = 4 ∧
      (u0.val + v0.val) % 8 = 4 ∧ p.1 + (u0.val : ZMod 8) = 0 := by decide

private theorem zmod8_pin {t : ℕ} {Z u v w : ℤ} (ht : 0 < t) (hZ : Odd Z)
    (hmat :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] ^ 1 *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23) :
    Odd u ∧ Odd v ∧ w % 8 = 4 ∧ (u + v) % 8 = 4 ∧ (Z + u) % 8 = 0 := by
  have hLHS :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] = c2M ℤ Z (-((2 : ℤ) ^ (23 * t))) 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]
  have heps : !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] = c2M ℤ (-1) 1 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [c2M]
  have hmat' : c2M ℤ Z (-((2 : ℤ) ^ (23 * t))) 0 = c2M ℤ (-1) 1 0 * c2M ℤ u v w ^ 23 := by
    rw [← hLHS, ← heps, ← pow_one (!![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1])]; exact hmat
  have hm8 := congrArg ((Int.castRingHom (ZMod 8)).mapMatrix) hmat'
  rw [map_mul, map_pow, c2M_map, c2M_map, c2M_map] at hm8
  set u0 : Fin 8 := ⟨(u % 8).toNat, by omega⟩
  set v0 : Fin 8 := ⟨(v % 8).toNat, by omega⟩
  set w0 : Fin 8 := ⟨(w % 8).toNat, by omega⟩
  have hcast8 : ∀ (x : ℤ) (x0 : Fin 8), (x0.val : ℤ) = x % 8 → (x : ZMod 8) = (x0.val : ZMod 8) := by
    intro x x0 hx
    have hdiv : x = 8 * (x / 8) + (x0.val : ℤ) := by omega
    have hc := congrArg (Int.cast (R := ZMod 8)) hdiv
    push_cast at hc
    rw [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_add] at hc
    exact hc
  have hu8 : (u : ZMod 8) = (u0.val : ZMod 8) := hcast8 u u0 (by dsimp only [u0]; omega)
  have hv8 : (v : ZMod 8) = (v0.val : ZMod 8) := hcast8 v v0 (by dsimp only [v0]; omega)
  have hw8 : (w : ZMod 8) = (w0.val : ZMod 8) := hcast8 w w0 (by dsimp only [w0]; omega)
  have h2pow : (2 : ZMod 8) ^ (23 * t) = 0 := by
    rw [show 23 * t = 3 + (23 * t - 3) by omega, pow_add,
      show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]
  have heps8 : c2M (ZMod 8) (-1 : ℤ) (1 : ℤ) (0 : ℤ) = c2M (ZMod 8) (-1) 1 0 := by simp
  rw [hu8, hv8, hw8, heps8, c2M_eps_pow23] at hm8
  set p := tepsPow23 (m := 8) (u0.val : ZMod 8) (v0.val : ZMod 8) (w0.val : ZMod 8)
  have hp0 : (Z : ZMod 8) = p.1 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 8) => M 0 0) hm8
    simpa [c2M, p] using h
  have hp1 : p.2.1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 8) => M 1 0) hm8
    simp only [c2M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_neg, Int.cast_pow, Int.cast_ofNat] at h
    rw [h2pow, neg_zero] at h
    exact h.symm
  have hp2 : p.2.2 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) (ZMod 8) => M 2 0) hm8
    simpa [c2M, p] using h.symm
  have hZsq : p.1 ^ 2 = 1 := by
    rw [← hp0]
    obtain ⟨k, hk⟩ := hZ
    have hdiv : Z ^ 2 = 8 * (k * (k + 1) / 2) + 1 := by
      have hev : ∃ m : ℤ, k * (k + 1) = 2 * m := by
        obtain ⟨j, hj | hj⟩ : ∃ j : ℤ, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
        · exact ⟨j * (2 * j + 1), by rw [hj]; ring⟩
        · exact ⟨(2 * j + 1) * (j + 1), by rw [hj]; ring⟩
      obtain ⟨m, hm⟩ := hev
      have hsq : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [hk, hsq, hm]; omega
    have hc := congrArg (Int.cast (R := ZMod 8)) hdiv
    push_cast at hc
    rw [show (8 : ZMod 8) = 0 by decide, zero_mul, zero_add] at hc
    exact hc
  obtain ⟨hu_odd, hv_odd, hw4, huv4, hZu0⟩ := zmod8_check u0 v0 w0 hZsq hp1 hp2
  have hZu_dvd : (8 : ℤ) ∣ Z + u := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Z + u) 8).mp
    push_cast
    rw [hp0, hu8]
    exact hZu0
  obtain ⟨m, hm⟩ := hZu_dvd
  refine ⟨⟨u / 2, by dsimp only [u0] at hu_odd; omega⟩,
    ⟨v / 2, by dsimp only [v0] at hv_odd; omega⟩,
    by dsimp only [w0] at hw4; omega,
    by dsimp only [u0, v0] at huv4; omega,
    by omega⟩

private theorem z277_pow23 : (2 : ZMod 277) ^ 23 = 217 := by
  have h := (nmp23_cast 277 2).symm
  rw [show nmp23 277 2 = 217 by decide] at h
  simpa using h

private theorem z277_pow46 : (2 : ZMod 277) ^ 46 = 276 := by
  have h : (2 : ZMod 277) ^ (23 * 2) = 276 := by
    rw [pow_mul, z277_pow23, show (217 : ZMod 277) ^ 2 = 276 by decide]
  exact h

private theorem z277_pow69 : (2 : ZMod 277) ^ 69 = 60 := by
  have h : (2 : ZMod 277) ^ (46 + 23) = 60 := by
    rw [pow_add, z277_pow46, z277_pow23, show (276 : ZMod 277) * 217 = 60 by decide]
  exact h

private theorem z277_pow92 : (2 : ZMod 277) ^ 92 = 1 := by
  have h : (2 : ZMod 277) ^ (46 * 2) = 1 := by
    rw [pow_mul, z277_pow46, show (276 : ZMod 277) ^ 2 = 1 by decide]
  exact h

private theorem zmod_eq_to_dvd (q : ℕ) {t : ℕ} {Z : ℤ}
    (h : (Z : ZMod q) = (2 : ZMod q) ^ (23 * t)) :
    (q : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Z - (2 : ℤ) ^ (23 * t)) q).mp
  push_cast; rw [h, sub_self]

private theorem odd_mod4 {t : ℕ} (hto : Odd t) : t % 4 = 1 ∨ t % 4 = 3 := by
  obtain ⟨k, hk⟩ := hto; omega

private theorem z277_mod_of_mod4_1 {t : ℕ} {Z : ℤ} (ht1 : t % 4 = 1)
    (hZ277 : (Z : ZMod 277) = (2 : ZMod 277) ^ (23 * t)) : Z % 277 = 217 := by
  have hpow : (2 : ZMod 277) ^ (23 * t) = 217 := by
    rw [show 23 * t = 92 * (t / 4) + 23 by omega, pow_add, pow_mul,
      z277_pow92, one_pow, one_mul, z277_pow23]
  rw [hpow] at hZ277
  obtain ⟨k, hk⟩ : (277 : ℤ) ∣ Z - 217 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Z - 217) 277).mp
    push_cast; rw [hZ277, sub_self]
  omega

private theorem z277_mod_of_mod4_3 {t : ℕ} {Z : ℤ} (ht3 : t % 4 = 3)
    (hZ277 : (Z : ZMod 277) = (2 : ZMod 277) ^ (23 * t)) : Z % 277 = 60 := by
  have hpow : (2 : ZMod 277) ^ (23 * t) = 60 := by
    rw [show 23 * t = 92 * (t / 4) + 69 by omega, pow_add, pow_mul,
      z277_pow92, one_pow, one_mul, z277_pow69]
  rw [hpow] at hZ277
  obtain ⟨k, hk⟩ : (277 : ℤ) ∣ Z - 60 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd (Z - 60) 277).mp
    push_cast; rw [hZ277, sub_self]
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 Y Z t r u v w ht hto hY hZ hcop h3Y hY5 hZ3 hZ3_2 hY9_1
    hZ3_47 hZ47 hd70 h16 h8 hr hnorm hmat
  obtain ⟨rfl, hZ277_eq⟩ := zmod277_annihilate hr hmat
  have h277_dvd : (277 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) := zmod_eq_to_dvd 277 hZ277_eq
  have h691_dvd : (691 : ℤ) ∣ Z - (2 : ℤ) ^ (23 * t) := zmod_eq_to_dvd 691 (zmod691_pin hmat)
  have hZ47' := zmod47_kill28 hmat hZ47
  obtain ⟨h23v, h23w, h23nu, h23nY, h529Z, h529vw⟩ := zmod23_529_lift hnorm hmat
  obtain ⟨hu_odd, hv_odd, hw8, huv8, hZu8⟩ := zmod8_pin ht hZ hmat
  have hmat1 :
      !![Z, 0, -(2 : ℤ) * (2 : ℤ) ^ (23 * t);
         -((2 : ℤ) ^ (23 * t)), Z, 0;
         0, -((2 : ℤ) ^ (23 * t)), Z] =
        !![(-1 : ℤ), 0, 2; 1, -1, 0; 0, 1, -1] *
        !![u, 2 * w, 2 * v; v, u, 2 * w; w, v, u] ^ 23 := by
    simpa only [pow_one] using hmat
  rcases odd_mod4 hto with ht1 | ht3
  · exact h1 Y Z t u v w ht ht1 hY hZ hcop h3Y hY5 hZ3 hZ3_2 hY9_1 hZ3_47 hZ47' hd70 h16 h8
      (z277_mod_of_mod4_1 ht1 hZ277_eq) h277_dvd h691_dvd h529Z h23nY h23nu h23v h23w h529vw
      hu_odd hv_odd hw8 huv8 hZu8 hnorm hmat1
  · exact h2 Y Z t u v w ht ht3 hY hZ hcop h3Y hY5 hZ3 hZ3_2 hY9_1 hZ3_47 hZ47' hd70 h16 h8
      (z277_mod_of_mod4_3 ht3 hZ277_eq) h277_dvd h691_dvd h529Z h23nY h23nu h23v h23w h529vw
      hu_odd hv_odd hw8 huv8 hZu8 hnorm hmat1

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H3_R1_H2_R1_H2_R1
