import OMAStatements.S_arxiv_2003_09570
open OMA.S_arxiv_2003_09570

private lemma odometer_sum_zero {B : Type*} [CStarAlgebra B] (s : Finset ℕ) (f : ℕ → B)
    (h : ∑ i ∈ s, star (f i) * f i = 0) (i : ℕ) (hi : i ∈ s) : f i = 0 := by
  let : PartialOrder B := CStarAlgebra.spectralOrder B
  let : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => star_mul_self_nonneg (f j))).mp h i hi

private lemma odometer_covariance {B : Type*} [CStarAlgebra B] (v : B)
    (a b : unitary B) (h : v * (a : B) = (b : B) * v) (k : ℤ) :
    v * (↑(a ^ k) : B) = (↑(b ^ k) : B) * v := by
  let c : unitary B →* B := (unitary B).subtype
  change v * c a = c b * v at h
  have hinv : v * c a⁻¹ = c b⁻¹ * v := calc
    v * c a⁻¹ = c b⁻¹ * (c b * v) * c a⁻¹ := by
      rw [← mul_assoc (c b⁻¹), ← c.map_mul, inv_mul_cancel, c.map_one, one_mul]
    _ = c b⁻¹ * v := by
      rw [← h]
      simp only [mul_assoc, ← c.map_mul, mul_inv_cancel, c.map_one, mul_one]
  change v * c (a ^ k) = c (b ^ k) * v
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
      simp only [zpow_add, zpow_one, c.map_mul, ← mul_assoc, ih]
      rw [mul_assoc (c (b ^ (k : ℤ))) v, h, ← mul_assoc]
  | pred k ih =>
      simp only [sub_eq_add_neg, zpow_add, zpow_neg_one, c.map_mul, ← mul_assoc, ih]
      rw [mul_assoc (c (b ^ (-(k : ℤ)))) v, hinv, ← mul_assoc]

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_09570.main := by
  intro B _ S V U _ hn _ hiso hcov hsum n z hnd
  let m : ℤ := (n : ℕ)
  let r : ℕ := (z % m).toNat
  have hm : 0 < m := by
    have := hn n n.property
    change 0 < ((n : ℕ) : ℤ)
    exact_mod_cast (show 0 < (n : ℕ) by omega)
  have hrCast : (r : ℤ) = z % m := Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hm))
  have hrLt : r < (n : ℕ) := by
    have hh := Int.emod_lt_of_pos z hm
    rw [← hrCast] at hh
    change (r : ℤ) < ((n : ℕ) : ℤ) at hh
    exact_mod_cast hh
  have hrNz : r ≠ 0 := by
    intro he
    apply hnd
    apply Int.dvd_iff_emod_eq_zero.mpr
    simpa [he] using hrCast.symm
  let s := Finset.range (n : ℕ)
  let x (i : ℕ) := star ((↑(U ^ i) : B) * V n) * V n
  have hx0 : x 0 = 1 := by simp [x, hiso n]
  have h0 : 0 ∈ s := Finset.mem_range.mpr (by omega)
  have hs : ∑ i ∈ s, star (x i) * x i = 1 := calc
    _ = star (V n) * (∑ i ∈ s, (↑(U ^ i) : B) * V n * star (V n) *
        star ((↑(U ^ i) : B))) * V n := by
      simp only [Finset.mul_sum, Finset.sum_mul, x, star_mul, star_star, mul_assoc]
    _ = 1 := by rw [hsum n, mul_one, hiso n]
  have hErase : ∑ i ∈ s.erase 0, star (x i) * x i = 0 := by
    apply add_right_cancel (b := (1 : B))
    simpa [hx0, hs] using Finset.sum_erase_add s (fun i => star (x i) * x i) h0
  have hx : x r = 0 :=
    odometer_sum_zero _ _ hErase _ (Finset.mem_erase.mpr ⟨hrNz, Finset.mem_range.mpr hrLt⟩)
  have hrZero : star (V n) * (↑(U ^ r) : B) * V n = 0 := by
    simpa [x, star_mul, mul_assoc] using congrArg star hx
  have hsplit : U ^ z = U ^ r * (U ^ (n : ℕ)) ^ (z / m) := calc
    _ = U ^ ((r : ℤ) + m * (z / m)) := by rw [hrCast, Int.emod_add_mul_ediv]
    _ = _ := by rw [zpow_add, zpow_mul]; simp [m]
  let c : unitary B →* B := (unitary B).subtype
  have hq := odometer_covariance (V n) U (U ^ (n : ℕ)) (hcov n) (z / m)
  change V n * c (U ^ (z / m)) = c ((U ^ (n : ℕ)) ^ (z / m)) * V n at hq
  change star (V n) * c (U ^ r) * V n = 0 at hrZero
  change star (V n) * c (U ^ z) * V n = 0
  rw [hsplit, c.map_mul, ← mul_assoc, mul_assoc (star (V n) * c (U ^ r)),
    ← hq, ← mul_assoc, hrZero, zero_mul]
