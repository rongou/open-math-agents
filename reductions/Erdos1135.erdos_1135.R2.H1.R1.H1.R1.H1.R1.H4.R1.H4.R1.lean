import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1

/-!
# A refinement of the thirty remaining accelerated Collatz classes

Each residue modulo 16384 has four lifts modulo 65536. The first sixteen
steps expand affinely on any such lift: translation by a power of two
preserves the relevant initial parity pattern. The kernel checks strict
descent within sixteen steps on 41 of the 120 lifted classes.
The remaining 79 classes are divided at 32768.

The parent reduction is by @tugayabdulla.
-/

namespace OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1

open Function Finset

/-- The remaining classes below 32768 modulo 65536. -/
def H1 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 8 = 3 → n % 65536 ∈ ([251, 763, 2043, 2811, 3323, 4347, 6139, 6395, 7419, 8443, 8955, 9467, 10235, 10491, 11003, 11515, 12539, 14331, 14587, 15099, 15355, 15611, 16379, 18427, 18683, 19195, 20731, 22523, 22779, 23291, 23547, 24315, 24827, 25339, 26875, 27387, 27899, 28923, 31483, 31739, 31995, 32507] : List ℕ) → ∃ k : ℕ, T^[k] n < n

/-- The remaining classes at or above 32768 modulo 65536. -/
def H2 : Prop :=
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 2048 < n → n % 8 = 3 → n % 65536 ∈ ([33019, 34811, 36091, 37115, 38907, 39163, 40699, 41211, 42235, 43003, 43259, 43771, 44283, 45307, 47355, 47867, 48123, 49147, 49403, 50427, 51195, 51963, 52475, 53499, 55547, 57083, 57339, 57595, 58107, 58619, 59387, 60155, 60667, 61691, 63739, 64763, 65531] : List ℕ) → ∃ k : ℕ, T^[k] n < n

private lemma step_shift :
    let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∀ r q : ℕ, T (r + 2 * q) = T r + (if r % 2 = 0 then 1 else 3) * q := by
  dsimp only
  intro r q
  rw [show (r + 2 * q) % 2 = r % 2 by omega]
  split <;> omega

private lemma affine_iterate :
    let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
    ∀ k r q : ℕ, T^[k] (r + 2 ^ k * q) = T^[k] r +
      (∏ i ∈ range k, if (T^[i] r) % 2 = 0 then 1 else 3) * q := by
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  change ∀ k r q : ℕ, T^[k] (r + 2 ^ k * q) = T^[k] r +
    (∏ i ∈ range k, if (T^[i] r) % 2 = 0 then 1 else 3) * q
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro r q
    let c := if r % 2 = 0 then 1 else (3 : ℕ)
    have hstep : T (r + 2 ^ (k + 1) * q) = T r + 2 ^ k * (c * q) := by
      rw [show 2 ^ (k + 1) * q = 2 * (2 ^ k * q) by rw [pow_succ]; ring]
      rw [show T (r + 2 * (2 ^ k * q)) = T r + c * (2 ^ k * q) from step_shift r _]
      ring
    rw [iterate_succ_apply, hstep, ih, iterate_succ_apply, prod_range_succ']
    simp only [iterate_succ_apply, iterate_zero_apply]
    change _ = T^[k] (T r) + (∏ i ∈ range k, if (T^[i] (T r)) % 2 = 0 then 1 else 3) * c * q
    ring

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro low high
  let T := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  let original : List ℕ := [251, 763, 1275, 2043, 2299, 2811, 3323, 4347, 6139, 6395, 6907, 7163, 7419, 7931, 8187, 8443, 8955, 9467, 10235, 10491, 11003, 11515, 12539, 14331, 14587, 15099, 15355, 15611, 16123, 16379]
  let left : List ℕ := [251, 763, 2043, 2811, 3323, 4347, 6139, 6395, 7419, 8443, 8955, 9467, 10235, 10491, 11003, 11515, 12539, 14331, 14587, 15099, 15355, 15611, 16379, 18427, 18683, 19195, 20731, 22523, 22779, 23291, 23547, 24315, 24827, 25339, 26875, 27387, 27899, 28923, 31483, 31739, 31995, 32507]
  let right : List ℕ := [33019, 34811, 36091, 37115, 38907, 39163, 40699, 41211, 42235, 43003, 43259, 43771, 44283, 45307, 47355, 47867, 48123, 49147, 49403, 50427, 51195, 51963, 52475, 53499, 55547, 57083, 57339, 57595, 58107, 58619, 59387, 60155, 60667, 61691, 63739, 64763, 65531]
  -- A zero entry marks a class deferred to H1 or H2.
  let steps : List ℕ := [0, 16, 0, 0, 0, 15, 16, 15, 15, 16, 15, 0, 0, 0, 0, 0, 15, 0, 15, 16, 0, 0, 16, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 15, 0, 15, 16, 15, 0, 15, 16, 0, 15, 16, 15, 16, 0, 0, 0, 15, 16, 15, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 16, 0, 0, 0, 16, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 15, 16, 15, 0, 16, 0, 0, 0, 0, 0, 16, 0, 0, 0, 16, 0, 0, 16, 0, 15, 0, 15, 16, 0, 16, 0, 0]
  let gain := fun k r : ℕ => ∏ i ∈ range k, if (T^[i] r) % 2 = 0 then 1 else 3
  let lower := fun r : ℕ => if 2048 < r then 0 else 1
  change ∀ n : ℕ, 2048 < n → n % 8 = 3 → n % 16384 ∈ original → ∃ k : ℕ, T^[k] n < n
  intro n hn h8 hm
  have table : ∀ i : Fin original.length, ∀ j : Fin 4,
      let r := original.get i + 16384 * j.val
      let k := steps.getD (4 * i.val + j.val) 0
      let slope := gain k r * 2 ^ (16 - k)
      r ∈ left ∨ r ∈ right ∨
      k ≤ 16 ∧ slope ≤ 65536 ∧ T^[k] r + slope * lower r < r + 65536 * lower r := by
    dsimp only [original, left, right, steps, gain, T, lower]
    decide +kernel
  let r := n % 65536
  let q := n / 65536
  have hform : r + 65536 * q = n := Nat.mod_add_div _ _
  have hr : r % 16384 = n % 16384 := Nat.mod_mod_of_dvd _ (by decide)
  have hrem : r < 65536 := Nat.mod_lt _ (by decide)
  let j : Fin 4 := ⟨r / 16384, by omega⟩
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hm
  have hid : original.get i + 16384 * j.val = r := by
    rw [hi]
    change n % 16384 + 16384 * (r / 16384) = r
    rw [← hr, Nat.mod_add_div]
  have hc := table i j
  dsimp only at hc
  rw [hid] at hc
  let k := steps.getD (4 * i.val + j.val) 0
  rcases hc with hl | hh | ⟨hk, hbound, hsmall⟩
  · exact low n hn h8 hl
  · exact high n hn h8 hh
  · let slope := gain k r * 2 ^ (16 - k)
    change slope ≤ 65536 at hbound
    change T^[k] r + slope * lower r < r + 65536 * lower r at hsmall
    have hb : lower r ≤ q := by
      dsimp [lower]
      split <;> omega
    have hpow : (2 : ℕ) ^ k * 2 ^ (16 - k) = 65536 := by
      rw [← pow_add, Nat.add_sub_of_le hk]
      decide
    have hn' : r + 2 ^ k * (2 ^ (16 - k) * q) = n := by
      rw [← mul_assoc, hpow, hform]
    refine ⟨k, ?_⟩
    have ha : T^[k] n = T^[k] r + slope * q := by
      have h := affine_iterate k r (2 ^ (16 - k) * q)
      change T^[k] (r + 2 ^ k * (2 ^ (16 - k) * q)) =
        T^[k] r + gain k r * (2 ^ (16 - k) * q) at h
      rw [hn', ← mul_assoc] at h
      exact h
    have hq : lower r + (q - lower r) = q := by omega
    rw [ha]
    calc
      T^[k] r + slope * q =
          (T^[k] r + slope * lower r) + slope * (q - lower r) := by
        rw [add_assoc, ← mul_add, hq]
      _ < (r + 65536 * lower r) + 65536 * (q - lower r) :=
        add_lt_add_of_lt_of_le hsmall (Nat.mul_le_mul_right _ hbound)
      _ = n := by rw [add_assoc, ← mul_add, hq, hform]

end OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
