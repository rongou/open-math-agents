import OMAReductions.R_oeis_a000079_R2_H2_R1

/-!
Uniform merges modulo `8192`. Writing `n = 2^j t + r`, the parities of the first `j` shortcut
iterates are those of `r`, so `st^[j] (2^j t + r) = g j r * t + st^[j] r` where `g j r` is `3`
to the number of odd iterates. For each listed residue `r` a kernel check finds a `k ≤ 13` such
that the coefficient `g k r * 2^(13-k)` of `t = n / 8192` is below `8192`, the constant
`st^[k] r` is positive and below `r`, and (using `n % 9 = 5`, which fixes `t` modulo `9`) the
iterate is not divisible by `3`. That iterate is the smaller start `m` (with `l = 0`).
-/

/-- The shortcut map. -/
private def st (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Multiplier of `t` after `j` steps from `2^j t + r`. -/
private def g : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, r => (if r % 2 = 0 then 1 else 3) * g j (st r)

/-- The 241 residues of the step. -/
private def L : List ℕ := [191, 207, 231, 255, 287, 303, 347, 367, 383, 423, 463, 507, 539, 543, 575, 583, 615, 623, 679, 719, 735, 799, 815, 879, 923, 935, 975, 999, 1019, 1071, 1087, 1135, 1191, 1215, 1231, 1247, 1311, 1327, 1371, 1391, 1435, 1447, 1531, 1563, 1567, 1599, 1607, 1647, 1703, 1727, 1759, 1787, 1823, 1839, 1855, 1947, 1983, 1999, 2015, 2023, 2031, 2075, 2079, 2095, 2203, 2239, 2271, 2331, 2335, 2351, 2395, 2415, 2431, 2471, 2555, 2587, 2591, 2607, 2623, 2631, 2663, 2783, 2863, 2907, 2971, 2975, 3023, 3039, 3047, 3067, 3119, 3135, 3143, 3295, 3359, 3419, 3439, 3455, 3483, 3495, 3551, 3559, 3579, 3647, 3655, 3675, 3687, 3807, 3835, 3887, 3903, 3911, 3967, 3995, 4047, 4063, 4071, 4079, 4091, 4159, 4199, 4223, 4251, 4327, 4383, 4443, 4455, 4463, 4479, 4507, 4519, 4559, 4603, 4671, 4679, 4711, 4831, 4859, 4911, 4927, 4955, 4975, 5019, 5023, 5031, 5071, 5095, 5103, 5115, 5183, 5191, 5275, 5327, 5371, 5407, 5439, 5467, 5487, 5531, 5543, 5607, 5615, 5627, 5695, 5703, 5723, 5743, 5787, 5799, 5855, 5871, 5883, 5919, 5935, 5951, 5959, 5979, 6043, 6047, 6095, 6119, 6127, 6215, 6299, 6335, 6375, 6431, 6447, 6491, 6511, 6559, 6567, 6607, 6631, 6651, 6683, 6687, 6719, 6727, 6747, 6815, 6879, 6959, 6983, 7003, 7023, 7067, 7071, 7079, 7119, 7143, 7215, 7239, 7259, 7375, 7391, 7399, 7455, 7495, 7515, 7535, 7591, 7631, 7655, 7675, 7743, 7751, 7771, 7791, 7847, 7903, 7911, 7967, 7983, 8007, 8047, 8091, 8103, 8143, 8159, 8167]

private lemma st_lift (j t r : ℕ) :
    st (2 ^ (j + 1) * t + r) = 2 ^ j * ((if r % 2 = 0 then 1 else 3) * t) + st r := by
  have h1 : 2 ^ (j + 1) * t = 2 * (2 ^ j * t) := by ring
  have h2 : 2 ^ j * ((if r % 2 = 0 then 1 else 3) * t) =
      (if r % 2 = 0 then 1 else 3) * (2 ^ j * t) := by ring
  rw [h1, h2]
  generalize 2 ^ j * t = P
  unfold st
  split_ifs <;> omega

private lemma iter_lift (j : ℕ) : ∀ t r : ℕ, st^[j] (2 ^ j * t + r) = g j r * t + st^[j] r := by
  induction j with
  | zero => intro t r; simp [g]
  | succ j ih =>
    intro t r
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, st_lift, ih]
    simp only [g]
    ring

private lemma key : ∀ r ∈ L, ∃ k, k < 14 ∧ g k r * 2 ^ (13 - k) < 8192 ∧ st^[k] r < r ∧
    0 < st^[k] r ∧
    ∀ t, t < 9 → (2 * t + r) % 9 = 5 → (g k r * 2 ^ (13 - k) * t + st^[k] r) % 3 ≠ 0 := by
  decide +kernel

private lemma core (n : ℕ) (h9 : n % 9 = 5) (hL : n % 8192 ∈ L) :
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ st^[k] n = st^[l] m := by
  obtain ⟨k, hk, hG, hlt, hpos, hmod⟩ := key (n % 8192) hL
  obtain ⟨T, hT⟩ : ∃ T, T = n / 8192 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = n % 8192 := ⟨_, rfl⟩
  rw [← hr] at hG hlt hpos hmod
  have hn8 : n = 8192 * T + r := by omega
  have h13 : (2 : ℕ) ^ 13 = 8192 := by norm_num
  have hn : n = 2 ^ k * (2 ^ (13 - k) * T) + r := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : k ≤ 13), h13]
    exact hn8
  have hit := iter_lift k (2 ^ (13 - k) * T) r
  rw [← hn, ← mul_assoc] at hit
  generalize g k r * 2 ^ (13 - k) = G at hG hmod hit
  generalize st^[k] r = c at hlt hpos hmod hit
  have hGT : G * T ≤ 8192 * T := Nat.mul_le_mul_right T hG.le
  have hsplit : G * T = G * (T % 9) + 9 * (G * (T / 9)) := by
    rw [mul_left_comm 9 G, ← mul_add, Nat.mod_add_div]
  have h3 := hmod (T % 9) (Nat.mod_lt _ (by norm_num)) (by omega)
  refine ⟨G * T + c, k, 0, by omega, by omega, by omega, ?_⟩
  rw [hit]
  rfl

theorem OMA.solution : OMA.R_oeis_a000079_R2_H2_R1.H1 := by
  unfold OMA.R_oeis_a000079_R2_H2_R1.H1
  intro step n _ _ h9 _ _ _ hL
  exact core n h9 hL
