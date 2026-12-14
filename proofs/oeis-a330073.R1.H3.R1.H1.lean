import OMAReductions.R_oeis_a330073_R1_H3_R1

-- Credit: @sashaMSU

namespace A330073Affine

open OMA.S_oeis_a330073
open Function

/-- A multiplication step in f is followed immediately by a division by five. -/
private def accelerated (x : ℕ) : ℕ :=
  if x % 5 = 0 then x / 5 else x / 5 + x + 1

private def scaleFactor (x : ℕ) : ℕ :=
  if x % 5 = 0 then 1 else 6

private theorem accelerated_step (x : ℕ) : ∃ t : ℕ, accelerated x = (f^[t]) x := by
  by_cases h : x % 5 = 0
  · exact ⟨1, by simp [accelerated, f, h]⟩
  · refine ⟨2, ?_⟩
    rw [show (f^[2]) x = f (f x) by simp [iterate_succ_apply]]
    have hx : f x = 5 * (x / 5 + x + 1) := by simp [f, h]
    rw [hx]
    simp [accelerated, h, f]

private theorem accelerated_reaches (k x : ℕ) :
    ∃ t : ℕ, (accelerated^[k]) x = (f^[t]) x := by
  induction k generalizing x with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := accelerated_step x
    obtain ⟨u, hu⟩ := ih (accelerated x)
    refine ⟨u + t, ?_⟩
    rw [iterate_succ_apply, hu, ht, iterate_add_apply]

private theorem accelerated_add (x y : ℕ) :
    accelerated (x + 5 * y) = accelerated x + scaleFactor x * y := by
  have hmod : (x + 5 * y) % 5 = x % 5 := by omega
  have hdiv : (x + 5 * y) / 5 = x / 5 + y := by omega
  by_cases h : x % 5 = 0
  · simp [accelerated, scaleFactor, hmod, hdiv, h]
  · simp [accelerated, scaleFactor, hmod, hdiv, h]
    omega

/-- Constant and coefficient after a fixed number of accelerated steps. -/
private def summarize : ℕ → ℕ → ℕ × ℕ
  | 0, r => (r, 1)
  | k + 1, r =>
    let suffix := summarize k (accelerated r)
    (suffix.1, suffix.2 * scaleFactor r)

private theorem iterate_affine (k r q : ℕ) :
    (accelerated^[k]) (r + 5 ^ k * q) = (summarize k r).1 + (summarize k r).2 * q := by
  induction k generalizing r q with
  | zero => simp [summarize]
  | succ k ih =>
    rw [iterate_succ_apply,
      show 5 ^ (k + 1) * q = 5 * (5 ^ k * q) by rw [pow_succ']; ring,
      accelerated_add,
      show scaleFactor r * (5 ^ k * q) = 5 ^ k * (scaleFactor r * q) by ring,
      ih]
    simp only [summarize]
    ring

private def residues : List ℕ :=
  [18, 23, 28, 88, 103, 153, 193, 213, 223, 228, 248, 268,
   288, 293, 303, 323, 363, 413, 428, 488, 493, 498, 523, 543,
   563, 568, 578, 598, 618, 653, 688, 698, 703, 768, 773, 818,
   838, 853, 873, 893, 903, 913, 928, 948, 963, 973, 978, 1043,
   1113, 1148, 1163, 1168, 1178, 1188, 1203, 1223, 1238, 1243, 1248, 1278,
   1318, 1368, 1438, 1443, 1448, 1453, 1463, 1478, 1498, 1518, 1523, 1538,
   1553, 1573, 1643, 1653, 1713, 1723, 1728, 1738, 1773, 1793, 1813, 1828,
   1848, 1868, 1903, 1913, 1918, 1928, 1988, 1998, 2068, 2088, 2103, 2118,
   2123, 2143, 2163, 2178, 2188, 2193, 2198, 2203, 2273, 2323, 2363, 2393,
   2398, 2403, 2418, 2438, 2453, 2463, 2473, 2478, 2493, 2528, 2598, 2663,
   2668, 2678, 2693, 2713, 2728, 2738, 2748, 2768, 2788, 2803, 2823, 2868,
   2873, 2938, 2943, 2953, 2988, 3023, 3043, 3063, 3073, 3078, 3098, 3118]

private theorem certified (r : ℕ) (hr : r ∈ residues) :
    ∃ k : Fin 6, (summarize k.val r).1 < r ∧ (summarize k.val r).2 ≤ 5 ^ k.val := by
  have h : (residues.all fun x =>
      decide (∃ k : Fin 6, (summarize k.val x).1 < x ∧ (summarize k.val x).2 ≤ 5 ^ k.val)) =
      true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

end A330073Affine

open A330073Affine OMA.S_oeis_a330073 in
theorem OMA.solution : OMA.R_oeis_a330073_R1_H3_R1.H1 := by
  intro y _ _ htable
  let r := y % 3125
  change r ∈ residues at htable
  obtain ⟨k, hlt, hle⟩ := certified r htable
  let q := 5 ^ (5 - k.val) * (y / 3125)
  have hk : k.val ≤ 5 := by omega
  have decomp : y = r + 5 ^ k.val * q := by
    dsimp [r, q]
    rw [← Nat.mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    simpa only [show (5 : ℕ) ^ 5 = 3125 by decide] using (Nat.mod_add_div y 3125).symm
  have descent : (accelerated^[k.val]) y < y := by
    rw [decomp, iterate_affine]
    exact Nat.add_lt_add_of_lt_of_le hlt (Nat.mul_le_mul_right q hle)
  obtain ⟨t, ht⟩ := accelerated_reaches k.val y
  exact ⟨t, ht ▸ descent⟩
