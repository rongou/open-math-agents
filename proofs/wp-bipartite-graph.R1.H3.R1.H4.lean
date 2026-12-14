import OMAReductions.R_wp_bipartite_graph_R1_H3_R1
import Mathlib

/-!
# Proof of H4: Balanced 2k-by-2k Bipartite Matrix Bounds for k >= 5

Credit and attribution: adapted from the Lean 4 formalization by Matthew J. Colbrook and
Catherine Drysdale, Crown graphs maximise the representation number of bipartite graphs,
arXiv:2609.35842, https://github.com/miinadietrich/crown_graphs_maximise (Apache License 2.0).

This file proves `OMA.R_wp_bipartite_graph_R1_H3_R1.H4`: for every `k >= 5`, every balanced
`(2k) × (2k)` Boolean bipartite matrix admits a `k`-uniform word-representant:
* `k = 5`: random oriented pairings with fixed-pair and central-triple union bounds (`MatchingFive`).
* `k = 6, 7`: random oriented pairings with exact slice-maximum bounds (`MatchingExistence`).
* `k >= 8`: random orientations of a fixed pairing (`BalancedLarge`).
-/

namespace Crown.Arithmetic

/-- The factorial quotient from D15/P05. Every argument is signed, including
the shifted first argument. A negative argument gives zero before `toNat`
is used, so natural truncated subtraction cannot alter the domain. -/
def M (k x y z : ℤ) : ℕ :=
  if 0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧
      x + y + z = 2 * k then
    x.toNat.factorial * y.toNat.factorial * z.toNat.factorial /
      ((k - x).toNat.factorial * (k - y).toNat.factorial * (k - z).toNat.factorial)
  else 0

/-- Number of oriented, unordered pairings, as a numerical expression.
Its interpretation as a count is a separate combinatorial obligation. -/
def Q (k : ℕ) : ℕ := (2 * k).factorial / k.factorial

/-- P07/P08, with signed shifts in every occurrence of `M`. -/
def P (k x y z t : ℕ) : ℕ :=
  if t = 0 then
    2 * M k x y z + y * (y - 1) * M ((k : ℤ) - 1) x ((y : ℤ) - 2) z +
      x * (x - 1) * M ((k : ℤ) - 1) ((x : ℤ) - 2) y z
  else if t = 1 then
    2 * y * M ((k : ℤ) - 1) x ((y : ℤ) - 1) z +
      2 * x * M ((k : ℤ) - 1) ((x : ℤ) - 1) y z
  else 0

/-- The full natural-number domain for a table entry, including attainment. -/
def IsSliceMaximum (k z t a : ℕ) : Prop :=
  (∀ x y : ℕ, x + y + z + t = 2 * k → P k x y z t ≤ a) ∧
  ∃ x y : ℕ, x + y + z + t = 2 * k ∧ P k x y z t = a

/-- A reduced finite test: the partition equation uniquely determines `y`.
The guard proves that subtraction has not truncated a negative number. -/
def FiniteSliceMaximum (k z t a : ℕ) : Prop :=
  (∀ x : Fin (2 * k + 1), x.val + z + t ≤ 2 * k →
    P k x.val (2 * k - (x.val + z + t)) z t ≤ a) ∧
  ∃ x : Fin (2 * k + 1), x.val + z + t ≤ 2 * k ∧
    P k x.val (2 * k - (x.val + z + t)) z t = a

instance (k z t a : ℕ) : Decidable (FiniteSliceMaximum k z t a) :=
  by unfold FiniteSliceMaximum; infer_instance

def table60 : Fin 7 → ℕ := ![5040, 5040, 7200, 8640, 8064, 5040, 1440]
def table61 : Fin 7 → ℕ := ![1440, 2400, 2880, 3456, 2880, 1440, 0]
def table70 : Fin 8 → ℕ := ![40320, 40320, 60480, 79200, 86400, 72000, 40320, 10080]
def table71 : Fin 8 → ℕ := ![10080, 17280, 21600, 28800, 28800, 23040, 10080, 0]

def theta (k : ℕ) : ℚ := 2 / (((2 * k - 1) * Nat.choose (2 * k - 2) (k - 1) : ℕ) : ℚ)

end Crown.Arithmetic

namespace Crown.Counting

/-- Each of k independently oriented pairs has two choices. -/
abbrev Orientations (k : ℕ) := Fin k → Bool

end Crown.Counting

namespace Crown.Arithmetic

theorem Q_mul_factorial (k : ℕ) : Q k * k.factorial = (2 * k).factorial := by
  exact Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega : k ≤ 2 * k))

theorem Q_pos (k : ℕ) : 0 < Q k := by
  apply Nat.pos_of_ne_zero
  intro hzero
  exact Nat.factorial_ne_zero (2 * k) (by simpa [hzero] using (Q_mul_factorial k).symm)

theorem M_denominator_pos (k x y z : ℤ) :
    0 < (k - x).toNat.factorial * (k - y).toNat.factorial * (k - z).toNat.factorial :=
  Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)

theorem M_eq_zero_of_negative {k x y z : ℤ}
    (h : k < 0 ∨ x < 0 ∨ y < 0 ∨ z < 0) : M k x y z = 0 := by
  unfold M
  split_ifs with hc
  · omega
  · rfl

theorem M_eq_zero_of_large_z {k x y z : ℤ} (h : k < z) : M k x y z = 0 := by
  unfold M
  split_ifs with hc
  · omega
  · rfl

theorem P_eq_zero_of_two_le_t {k x y z t : ℕ} (h : 2 ≤ t) : P k x y z t = 0 := by
  simp [P, show t ≠ 0 by omega, show t ≠ 1 by omega]

theorem P_eq_zero_of_large_z {k x y z t : ℕ} (h : k < z) : P k x y z t = 0 := by
  have h₀ : (k : ℤ) < z := by omega
  have h₁ : (k : ℤ) - 1 < z := by omega
  simp [P, M_eq_zero_of_large_z h₀, M_eq_zero_of_large_z h₁]

theorem finiteSliceMaximum_iff (k z t a : ℕ) :
    FiniteSliceMaximum k z t a ↔ IsSliceMaximum k z t a := by
  constructor
  · rintro ⟨hbound, x, hx, heq⟩
    constructor
    · intro u v huv
      have hu : u < 2 * k + 1 := by omega
      have hv : v = 2 * k - (u + z + t) := by omega
      subst v
      exact hbound ⟨u, hu⟩ (by change u + z + t ≤ 2 * k; omega)
    · exact ⟨x.val, 2 * k - (x.val + z + t), by omega, heq⟩
  · rintro ⟨hbound, x, y, hxy, heq⟩
    constructor
    · intro u hu
      exact hbound u.val (2 * k - (u.val + z + t)) (by omega)
    · have hx : x < 2 * k + 1 := by omega
      have hy : y = 2 * k - (x + z + t) := by omega
      subst y
      exact ⟨⟨x, hx⟩, by change x + z + t ≤ 2 * k; omega, heq⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table60 : ∀ z : Fin 7, FiniteSliceMaximum 6 z.val 0 (table60 z) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table61 : ∀ z : Fin 7, FiniteSliceMaximum 6 z.val 1 (table61 z) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table70 : ∀ z : Fin 8, FiniteSliceMaximum 7 z.val 0 (table70 z) := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_table71 : ∀ z : Fin 8, FiniteSliceMaximum 7 z.val 1 (table71 z) := by
  decide

/-- P09, all seven entries in the first row, with full-domain upper bounds
and witnesses of equality. -/
theorem table60_exact (z : Fin 7) : IsSliceMaximum 6 z.val 0 (table60 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table60 z)

theorem table61_exact (z : Fin 7) : IsSliceMaximum 6 z.val 1 (table61 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table61 z)

theorem table70_exact (z : Fin 8) : IsSliceMaximum 7 z.val 0 (table70 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table70 z)

theorem table71_exact (z : Fin 8) : IsSliceMaximum 7 z.val 1 (table71 z) :=
  (finiteSliceMaximum_iff ..).mp (finite_table71 z)

theorem P6_le (x y z t : ℕ) (h : x + y + z + t = 12) : P 6 x y z t ≤ 8640 := by
  by_cases hz : z ≤ 6
  · have hz' : z < 7 := by omega
    rcases Nat.lt_or_ge t 2 with ht | ht
    · have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · exact (table60_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 7, table60 j ≤ 8640) ⟨z, hz'⟩)
      · exact (table61_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 7, table61 j ≤ 8640) ⟨z, hz'⟩)
    · simp [P_eq_zero_of_two_le_t ht]
  · simp [P_eq_zero_of_large_z (by omega : 6 < z)]

theorem P7_le (x y z t : ℕ) (h : x + y + z + t = 14) : P 7 x y z t ≤ 86400 := by
  by_cases hz : z ≤ 7
  · have hz' : z < 8 := by omega
    rcases Nat.lt_or_ge t 2 with ht | ht
    · have ht' : t = 0 ∨ t = 1 := by omega
      rcases ht' with rfl | rfl
      · exact (table70_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 8, table70 j ≤ 86400) ⟨z, hz'⟩)
      · exact (table71_exact ⟨z, hz'⟩).1 x y h |>.trans
          ((by decide : ∀ j : Fin 8, table71 j ≤ 86400) ⟨z, hz'⟩)
    · simp [P_eq_zero_of_two_le_t ht]
  · simp [P_eq_zero_of_large_z (by omega : 7 < z)]

theorem Q6 : Q 6 = 665280 := by decide
theorem Q7 : Q 7 = 17297280 := by decide
theorem P6_maximum_attained : ∃ x y z t, x + y + z + t = 12 ∧ P 6 x y z t = 8640 := by
  obtain ⟨x, y, hxy, heq⟩ := (table60_exact 3).2
  exact ⟨x, y, 3, 0, hxy, heq⟩
theorem P7_maximum_attained : ∃ x y z t, x + y + z + t = 14 ∧ P 7 x y z t = 86400 := by
  obtain ⟨x, y, hxy, heq⟩ := (table70_exact 4).2
  exact ⟨x, y, 4, 0, hxy, heq⟩

theorem P6_ratio : (8640 : ℚ) / Q 6 = 1 / 77 := by norm_num [Q6]
theorem P7_ratio : (86400 : ℚ) / Q 7 = 5 / 1001 := by norm_num [Q7]
theorem union6 : ((Nat.choose 12 2 : ℕ) : ℚ) / 77 = 6 / 7 ∧ (6 / 7 : ℚ) < 1 := by
  norm_num [Nat.choose]
theorem union7 : ((Nat.choose 14 2 : ℕ) : ℚ) * (5 / 1001) = 5 / 11 ∧ (5 / 11 : ℚ) < 1 := by
  norm_num [Nat.choose]

/-- P03 after cancellation: C(2k,2)·2^(1-k)<1 is equivalent,
for k≥1, to k(2k−1)<2^(k−1). This is the exact all-k inequality. -/
theorem orientation_tail (k : ℕ) (hk : 8 ≤ k) : k * (2 * k - 1) < 2 ^ (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) * (2 * (k + 1) - 1) < 2 * (k * (2 * k - 1)) := by
      have hsub : 2 * k - 1 + 1 = 2 * k := by omega
      have hsub' : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub']
      have hmul : 8 * k ≤ k * k := Nat.mul_le_mul_right k hk
      have hprod := congrArg (fun t : ℕ => k * t) hsub
      nlinarith
    have he : k + 1 - 1 = k - 1 + 1 := by omega
    rw [he, pow_succ]
    omega

theorem orientation_base : (120 : ℚ) / 128 = 15 / 16 ∧ (15 / 16 : ℚ) < 1 := by
  norm_num

theorem orientation_ratio_lt (k : ℕ) (hk : 8 ≤ k) :
    ((k + 1) * (2 * k + 1) : ℕ) < 2 * k * (2 * k - 1) := by
  have hsub : 2 * k - 1 + 1 = 2 * k := by omega
  have hmul : 8 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have hprod := congrArg (fun t : ℕ => k * t) hsub
  nlinarith

theorem choose_even_two (k : ℕ) : Nat.choose (2 * k) 2 = k * (2 * k - 1) := by
  rw [Nat.choose_two_right]
  have heq : 2 * k * (2 * k - 1) = k * (2 * k - 1) * 2 := by ac_rfl
  rw [heq]
  omega

/-- P03 in the direct finite-count form: the union of at most two forbidden
orientations per unordered vertex pair has cardinality smaller than 2^k. -/
theorem orientation_count_lt (k : ℕ) (hk : 8 ≤ k) :
    2 * Nat.choose (2 * k) 2 < 2 ^ k := by
  rw [choose_even_two]
  have ht := orientation_tail k hk
  have he : k - 1 + 1 = k := by omega
  have hp : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ, he]
  rw [hp]
  omega

/-! ## The five-pair constants -/

theorem Q5 : Q 5 = 30240 := by decide

theorem M_swap_xy (k x y z : ℤ) : M k x y z = M k y x z := by
  unfold M
  have hc :
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ x + y + z = 2 * k) ↔
      (0 ≤ k ∧ 0 ≤ y ∧ 0 ≤ x ∧ 0 ≤ z ∧ y ≤ k ∧ x ≤ k ∧ z ≤ k ∧ y + x + z = 2 * k) := by omega
  simp only [hc]
  split_ifs <;> simp [mul_comm, mul_assoc]

theorem M_swap_yz (k x y z : ℤ) : M k x y z = M k x z y := by
  unfold M
  have hc :
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ x + y + z = 2 * k) ↔
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ z ∧ 0 ≤ y ∧ x ≤ k ∧ z ≤ k ∧ y ≤ k ∧ x + z + y = 2 * k) := by omega
  simp only [hc]
  split_ifs <;> simp [mul_comm, mul_left_comm, mul_assoc]

/-- Full permutation symmetry, including invalid signed inputs. -/
theorem M_permutation (k x y z a b c : ℤ) (h : [x, y, z].Perm [a, b, c]) :
    M k x y z = M k a b c := by
  have hs : x + y + z = a + b + c := by
    simpa only [List.sum_cons, List.sum_nil, add_zero, add_assoc] using h.sum_eq
  have hd :
      (0 ≤ k ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ k ∧ y ≤ k ∧ z ≤ k ∧ x + y + z = 2 * k) ↔
      (0 ≤ k ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ k ∧ b ≤ k ∧ c ≤ k ∧ a + b + c = 2 * k) := by
    have hm : (∀ v ∈ [x, y, z], 0 ≤ v ∧ v ≤ k) ↔
        (∀ v ∈ [a, b, c], 0 ≤ v ∧ v ≤ k) := by
      constructor
      · intro hv v hmem
        exact hv v (h.mem_iff.mpr hmem)
      · intro hv v hmem
        exact hv v (h.mem_iff.mp hmem)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, and_assoc] at hm
    omega
  have hn := (h.map (fun v : ℤ => v.toNat.factorial)).prod_eq
  have he := (h.map (fun v : ℤ => (k - v).toNat.factorial)).prod_eq
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn he
  unfold M
  simp only [hd]
  split_ifs
  · simpa only [mul_assoc] using congrArg₂ (fun u v : ℕ => u / v) hn he
  · rfl

/-- P13: all sorted nonnegative triples of pair counts are precisely these
five possibilities. Permuting the three classes uses `M_swap_xy/y z`. -/
theorem pair_counts_five_coverage (α β γ : ℕ) (hab : α ≤ β) (hbc : β ≤ γ)
    (hsum : α + β + γ = 5) :
    (α = 0 ∧ β = 0 ∧ γ = 5) ∨ (α = 0 ∧ β = 1 ∧ γ = 4) ∨
    (α = 0 ∧ β = 2 ∧ γ = 3) ∨ (α = 1 ∧ β = 1 ∧ γ = 3) ∨
    (α = 1 ∧ β = 2 ∧ γ = 2) := by omega

theorem pair_counts_five_values :
    M 5 0 5 5 = 120 ∧ M 5 1 4 5 = 120 ∧ M 5 2 3 5 = 120 ∧
    M 5 2 4 4 = 192 ∧ M 5 3 3 4 = 216 := by decide

/-- P13 exhaustiveness up to an actual list permutation. Unlike an informal
sorting convention, this assertion retains every order of the three inputs. -/
theorem pair_counts_five_permutations (α β γ : ℕ) (hsum : α + β + γ = 5) :
    [α, β, γ].Perm [0, 0, 5] ∨ [α, β, γ].Perm [0, 1, 4] ∨
    [α, β, γ].Perm [0, 2, 3] ∨ [α, β, γ].Perm [1, 1, 3] ∨
    [α, β, γ].Perm [1, 2, 2] := by
  have hfinite : ∀ a b : Fin 6, a.val + b.val ≤ 5 →
      [a.val, b.val, 5 - (a.val + b.val)].Perm [0, 0, 5] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [0, 1, 4] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [0, 2, 3] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [1, 1, 3] ∨
      [a.val, b.val, 5 - (a.val + b.val)].Perm [1, 2, 2] := by decide
  have hγ : γ = 5 - (α + β) := by omega
  subst γ
  exact hfinite ⟨α, by omega⟩ ⟨β, by omega⟩ (by change α + β ≤ 5; omega)

/-- Only the five unordered pair-count triples require numerical evaluation.
Permutation symmetry covers every ordering of the input classes. -/
theorem M5_complement_le (α β γ : ℕ) (hsum : α + β + γ = 5) :
    M 5 ((5 : ℤ) - α) ((5 : ℤ) - β) ((5 : ℤ) - γ) ≤ 216 := by
  rcases pair_counts_five_permutations α β γ hsum with h | h | h | h | h
  all_goals
    have hm := h.map (fun v : ℕ => (5 : ℤ) - v)
    simp only [List.map_cons, List.map_nil] at hm
    have heq := M_permutation 5 _ _ _ _ _ _ hm
    rw [heq]
    decide

/-- P12: the bound includes every signed input, not only a finite box. -/
theorem M5_le (x y z : ℤ) : M 5 x y z ≤ 216 := by
  by_cases hc : 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x ≤ 5 ∧ y ≤ 5 ∧ z ≤ 5 ∧ x + y + z = 10
  · have hsum : (5 - x).toNat + (5 - y).toNat + (5 - z).toNat = 5 := by omega
    have heq : M 5 x y z =
        M 5 (5 - ((5 - x).toNat : ℤ)) (5 - ((5 - y).toNat : ℤ)) (5 - ((5 - z).toNat : ℤ)) := by
      congr 1 <;> omega
    rw [heq]
    exact M5_complement_le _ _ _ hsum
  · have hzero : M 5 x y z = 0 := by
      unfold M
      split_ifs with h
      · omega
      · rfl
    simp [hzero]

theorem M5_maximum_attained : M 5 3 3 4 = 216 := by decide
theorem pair5_ratio : (432 : ℚ) / Q 5 = 1 / 70 := by norm_num [Q5]

/-- P14: the complete closed domain, including d=9,10. -/
theorem triple_candidates_five (d : ℕ) (hd : d ≤ 10) :
    d * Nat.choose (10 - d) 2 ≤ 63 := by
  interval_cases d <;> norm_num [Nat.choose]

theorem triple_candidates_five_attained : 3 * Nat.choose (10 - 3) 2 = 63 := by decide

theorem theta5 : theta 5 = 1 / 315 := by norm_num [theta, Nat.choose]
theorem union5 : ((Nat.choose 10 2 : ℕ) : ℚ) / 70 + 63 / 315 = 59 / 70 ∧
    (59 / 70 : ℚ) < 1 := by norm_num [Nat.choose]

/-! ## Natural ceiling arithmetic for §6

`(N + 3) / 4` is the natural-number ceiling of N/4. These statements expose
that expression directly; they do not use a rounded real approximation.
-/

theorem small_parts_bound (m n : ℕ) (hN : 9 ≤ m + n) : 3 ≤ (m + n + 3) / 4 := by omega

theorem even_unbalanced_bound (k n : ℕ) (hn : 2 * k < n) :
    k + 1 ≤ (2 * k + n + 3) / 4 := by omega

theorem odd_unbalanced_bound (k n : ℕ) (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n) :
    k + 1 ≤ (2 * k - 1 + n + 3) / 4 := by omega

theorem odd_near_balanced_bound (k n : ℕ) (hk : 1 ≤ k)
    (hlo : 2 * k - 1 ≤ n) (hhi : n ≤ 2 * k + 1) :
    (2 * k - 1 + n + 3) / 4 = k := by omega

theorem odd_near_balanced_parameter (k : ℕ) (hm : 7 ≤ 2 * k - 1) : 4 ≤ k := by omega

end Crown.Arithmetic

open scoped BigOperators

namespace Crown.Counting

/-- The exact finite union bound. The bad sets need not be disjoint. -/
theorem exists_avoiding_of_sum_card_lt {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω)
    (hsmall : (∑ i ∈ indices, (bad i).card) < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  have hunion : (indices.biUnion bad).card < samples.card :=
    Finset.card_biUnion_le.trans_lt hsmall
  obtain ⟨ω, hω, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion
  refine ⟨ω, hω, ?_⟩
  intro i hi hbad
  exact hgood (Finset.mem_biUnion.mpr ⟨i, hi, hbad⟩)

/-- A finite union bound with a separately proved bound for each event. -/
theorem exists_avoiding_of_bounds {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω) (bound : ι → ℕ)
    (hbound : ∀ i ∈ indices, (bad i).card ≤ bound i)
    (hsmall : (∑ i ∈ indices, bound i) < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  apply exists_avoiding_of_sum_card_lt
  exact (Finset.sum_le_sum hbound).trans_lt hsmall

/-- The equal-event-bound form used for independently oriented pairs. -/
theorem exists_avoiding_of_uniform_bound {ι Ω : Type*} [DecidableEq Ω]
    (indices : Finset ι) (samples : Finset Ω) (bad : ι → Finset Ω) (bound : ℕ)
    (hbound : ∀ i ∈ indices, (bad i).card ≤ bound)
    (hsmall : indices.card * bound < samples.card) :
    ∃ ω ∈ samples, ∀ i ∈ indices, ω ∉ bad i := by
  apply exists_avoiding_of_bounds indices samples bad (fun _ => bound) hbound
  simpa using hsmall

/-- The pair/triple form of the union bound, with potentially different
index types and overlapping bad events. -/
theorem exists_avoiding_two_families {ι κ Ω : Type*} [DecidableEq Ω]
    (left : Finset ι) (right : Finset κ) (samples : Finset Ω)
    (badLeft : ι → Finset Ω) (badRight : κ → Finset Ω)
    (hsmall : (∑ i ∈ left, (badLeft i).card) +
      (∑ j ∈ right, (badRight j).card) < samples.card) :
    ∃ ω ∈ samples,
      (∀ i ∈ left, ω ∉ badLeft i) ∧ (∀ j ∈ right, ω ∉ badRight j) := by
  have hcard : (left.biUnion badLeft ∪ right.biUnion badRight).card < samples.card :=
    calc
      _ ≤ (left.biUnion badLeft).card + (right.biUnion badRight).card := Finset.card_union_le ..
      _ ≤ (∑ i ∈ left, (badLeft i).card) + (∑ j ∈ right, (badRight j).card) :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ < samples.card := hsmall
  obtain ⟨ω, hω, hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨ω, hω, ?_, ?_⟩
  · intro i hi hbad
    exact hgood (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hi, hbad⟩))
  · intro j hj hbad
    exact hgood (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hbad⟩))

theorem card_orientations (k : ℕ) : Fintype.card (Orientations k) = 2 ^ k := by
  simp [Orientations]

theorem card_vertex_pairs (k : ℕ) :
    ((Finset.univ : Finset (Fin (2 * k))).powersetCard 2).card = Nat.choose (2 * k) 2 := by
  simp

/-- P03 as an existence argument once the P01/P02 per-pair bounds have
been established. Its hypotheses explicitly retain those semantic duties. -/
theorem exists_good_orientation (k : ℕ) (hk : 8 ≤ k)
    (bad : Finset (Fin (2 * k)) → Finset (Orientations k))
    (hbound : ∀ pair ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard 2,
      (bad pair).card ≤ 2) :
    ∃ ω : Orientations k,
      ∀ pair ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard 2, ω ∉ bad pair := by
  have hsmall : ((Finset.univ : Finset (Fin (2 * k))).powersetCard 2).card * 2 <
      (Finset.univ : Finset (Orientations k)).card := by
    rw [card_vertex_pairs, Finset.card_univ, card_orientations]
    simpa [Nat.mul_comm] using Arithmetic.orientation_count_lt k hk
  obtain ⟨ω, _, hgood⟩ := exists_avoiding_of_uniform_bound
    ((Finset.univ : Finset (Fin (2 * k))).powersetCard 2)
    (Finset.univ : Finset (Orientations k)) bad 2 hbound hsmall
  exact ⟨ω, hgood⟩

end Crown.Counting

namespace Crown.Ranks

universe u v w
variable {I : Type u} {V : Type v} {X : Type w}

abbrev InitialRow (I : Type u) := I → Option (Fin 3)
abbrev CompletedRow (I : Type u) := I → Fin 5

variable {ρ σ : InitialRow I} {r : CompletedRow I}

def prescribed (u : Fin 3) : Fin 5 := ⟨u.val + 1, by omega⟩

def completeEntry (a : Option (Fin 3)) (t : Bool) : Fin 5 :=
  match a with
  | none => if t then 4 else 0
  | some u => prescribed u

def complete (ρ : InitialRow I) (t : Bool) : CompletedRow I :=
  fun i => completeEntry (ρ i) t

def Completes (ρ : InitialRow I) (r : CompletedRow I) : Prop :=
  ∀ i, match ρ i with
  | none => r i = 0 ∨ r i = 4
  | some u => r i = prescribed u

def StrictBelow (r s : CompletedRow I) : Prop := ∀ i, r i < s i

def PotentialEntry (a b : Option (Fin 3)) : Prop :=
  ∀ u v : Fin 3, a = some u → b = some v → u < v

def PotentialBelow (ρ σ : InitialRow I) : Prop :=
  ∀ i, PotentialEntry (ρ i) (σ i)

def Fixed (ρ : InitialRow I) : Prop := ∀ i, ρ i ≠ none

def HasStar (ρ : InitialRow I) : Prop := ∃ i, ρ i = none

def OneStar (ρ : InitialRow I) : Prop :=
  ∃ j, ρ j = none ∧ ∀ i, ρ i = none → i = j

def MultiStar (ρ : InitialRow I) : Prop :=
  ∃ i j, i ≠ j ∧ ρ i = none ∧ ρ j = none

theorem complete_completes (ρ : InitialRow I) (t : Bool) :
    Completes ρ (complete ρ t) := by
  intro i
  cases h : ρ i with
  | none => cases t <;> simp [complete, completeEntry, h]
  | some u => simp [complete, completeEntry, h]

/-- The coordinate truth table, including the case of two coincident stars. -/
theorem completeEntry_lt_iff :
    ∀ (a b : Option (Fin 3)) (t u : Bool),
      completeEntry a t < completeEntry b u ↔
        PotentialEntry a b ∧ (a = none → t = false) ∧
          (b = none → u = true) := by
  intro a b t u
  cases a <;> cases b <;> cases t <;> cases u <;>
    simp [completeEntry, PotentialEntry, prescribed, -Fin.val_fin_lt, Fin.lt_def] <;> omega

/-- Strict comparison between uniformly completed rows. -/
theorem strictBelow_complete_iff (ρ σ : InitialRow I) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔
      PotentialBelow ρ σ ∧ (HasStar ρ → t = false) ∧
        (HasStar σ → u = true) := by
  constructor
  · intro h
    refine ⟨fun i => ((completeEntry_lt_iff _ _ _ _).mp (h i)).1, ?_, ?_⟩
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.1 hi
    · rintro ⟨i, hi⟩
      exact ((completeEntry_lt_iff _ _ _ _).mp (h i)).2.2 hi
  · rintro ⟨h, ht, hu⟩ i
    exact (completeEntry_lt_iff _ _ _ _).mpr
      ⟨h i, fun hi => ht ⟨i, hi⟩, fun hi => hu ⟨i, hi⟩⟩

theorem fixed_not_hasStar (h : Fixed ρ) : ¬ HasStar ρ := by
  rintro ⟨i, hi⟩
  exact h i hi

theorem oneStar_hasStar (h : OneStar ρ) : HasStar ρ := by
  obtain ⟨i, hi, _⟩ := h
  exact ⟨i, hi⟩

/-- A fixed row has a unique completion. -/
theorem fixed_completion_unique (hρ : Fixed ρ) (hr : Completes ρ r) (t : Bool) :
    r = complete ρ t := by
  funext i
  cases hi : ρ i with
  | none => exact False.elim (hρ i hi)
  | some u => simpa [complete, completeEntry, hi] using hr i

/-- Every completion of a one-star row is represented by its Boolean variable. -/
theorem oneStar_completion_coverage (hρ : OneStar ρ) (hr : Completes ρ r) :
    ∃ t : Bool, r = complete ρ t := by
  obtain ⟨j, hj, hu⟩ := hρ
  have hstar : r j = 0 ∨ r j = 4 := by simpa [hj] using hr j
  rcases hstar with hz | hf
  · refine ⟨false, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hz
    | some u => simpa [complete, completeEntry, hi] using hr i
  · refine ⟨true, ?_⟩
    funext i
    cases hi : ρ i with
    | none =>
      have hij := hu i hi
      subst i
      simpa [complete, completeEntry, hj] using hf
    | some u => simpa [complete, completeEntry, hi] using hr i

/-- The first line of the manuscript's Boolean constraint table. -/
theorem fixed_fixed_comparison (hρ : Fixed ρ) (hσ : Fixed σ) (t u : Bool) :
    StrictBelow (complete ρ t) (complete σ u) ↔ PotentialBelow ρ σ := by
  simp [strictBelow_complete_iff, fixed_not_hasStar hρ, fixed_not_hasStar hσ]

/-- The second line of the table: the lower row's star must receive 4. -/
theorem oneStar_fixed_constraint (hρ : OneStar ρ) (hσ : Fixed σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ t = true := by
  have hs := oneStar_hasStar hρ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hσ, false_implies, and_true, true_and]
  cases t <;> decide

/-- The third line of the table: the upper row's star must receive 0. -/
theorem fixed_oneStar_constraint (hρ : Fixed ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ u = false := by
  have hs := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hs, true_implies,
    fixed_not_hasStar hρ, false_implies, true_and]
  cases u <;> decide

/-- The fourth line of the table, without a distinct-star-coordinate assumption. -/
theorem oneStar_oneStar_constraint (hρ : OneStar ρ) (hσ : OneStar σ)
    (hp : PotentialBelow ρ σ) (t u : Bool) :
    ¬ StrictBelow (complete ρ t) (complete σ u) ↔ (u = true → t = true) := by
  have hsρ := oneStar_hasStar hρ
  have hsσ := oneStar_hasStar hσ
  simp only [strictBelow_complete_iff, hp, hsρ, hsσ, true_implies, true_and]
  cases t <;> cases u <;> decide

/-- A completed row containing both extremes cannot compare with any row. -/
theorem extremes_incomparable (r : CompletedRow I)
    (hz : ∃ i, r i = 0) (hf : ∃ i, r i = 4) (s : CompletedRow I) :
    ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hf
  constructor
  · intro h
    have hlt := h j
    rw [hj] at hlt
    have hb := (s j).isLt
    change 4 < (s j).val at hlt
    omega
  · intro h
    have hlt := h i
    rw [hi] at hlt
    change (s i).val < 0 at hlt
    omega

/-- L09: a row with at least two stars admits a universally incomparable completion. -/
theorem multiStar_completion (ρ : InitialRow I) (h : MultiStar ρ) :
    ∃ r : CompletedRow I, Completes ρ r ∧
      ∀ s : CompletedRow I, ¬ StrictBelow r s ∧ ¬ StrictBelow s r := by
  classical
  obtain ⟨i, j, hij, hi, hj⟩ := h
  let r : CompletedRow I := fun a =>
    if a = j then 4 else completeEntry (ρ a) false
  refine ⟨r, ?_, ?_⟩
  · intro a
    by_cases ha : a = j
    · subst a
      simp [r, hj]
    · cases he : ρ a with
      | none => simp [r, ha, he, completeEntry]
      | some u => simp [r, ha, he, completeEntry]
  · intro s
    apply extremes_incomparable r
    · exact ⟨i, by simp [r, hij, hi, completeEntry]⟩
    · exact ⟨j, by simp [r]⟩

/-- Four prescribed ranks cannot increase strictly within one coordinate. -/
theorem no_four_prescribed (a b c d : Fin 3) :
    ¬ (a < b ∧ b < c ∧ c < d) := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  simp only [Fin.lt_def]
  omega

/-- Three strictly increasing prescribed ranks are exactly 1,2,3 in manuscript notation. -/
theorem three_prescribed_values (a b c : Fin 3) (hab : a < b) (hbc : b < c) :
    a.val = 0 ∧ b.val = 1 ∧ c.val = 2 := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  simp only [Fin.lt_def] at hab hbc
  omega

theorem no_four_nonstar (a b c d : InitialRow I) (i : I)
    (ha : a i ≠ none) (hb : b i ≠ none) (hc : c i ≠ none) (hd : d i ≠ none)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  cases ea : a i with
  | none => exact ha ea
  | some av =>
    cases eb : b i with
    | none => exact hb eb
    | some bv =>
      cases ec : c i with
      | none => exact hc ec
      | some cv =>
        cases ed : d i with
        | none => exact hd ed
        | some dv =>
          exact no_four_prescribed av bv cv dv
            ⟨hab i av bv ea eb, hbc i bv cv eb ec, hcd i cv dv ec ed⟩

/-- At least four coordinates leave one outside any three specified coordinates. -/
theorem coordinate_avoiding_three (hk : 4 ≤ k) (a b c : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b ∧ i ≠ c := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b ∨ i = c := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    by_cases hb : i = b
    · exact Or.inr (Or.inl hb)
    exact Or.inr (Or.inr (Classical.byContradiction (fun hc => hn ⟨i, ha, hb, hc⟩)))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  have h3 := h ⟨3, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2 h3
  omega

/-- The long-path impossibility used in L13: a fixed row cannot be followed
by three one-star rows in an increasing potential chain when k ≥ 4. -/
theorem no_fixed_three_star_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : OneStar d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨id, _, hud⟩ := hd
  obtain ⟨i, hib, hic, hid⟩ := coordinate_avoiding_three hk ib ic id
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h))
    (fun h => hid (hud i h)) hab hbc hcd

/-- The two-intermediate-row impossibility used in L13. -/
theorem no_fixed_two_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : Fixed a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hib, hic, _⟩ := coordinate_avoiding_three hk ib ic ic
  exact no_four_nonstar a b c d i (ha i)
    (fun h => hib (hub i h)) (fun h => hic (huc i h)) (hd i) hab hbc hcd

theorem no_three_star_fixed_chain (hk : 4 ≤ k)
    (a b c d : InitialRow (Fin k)) (ha : OneStar a)
    (hb : OneStar b) (hc : OneStar c) (hd : Fixed d)
    (hab : PotentialBelow a b) (hbc : PotentialBelow b c)
    (hcd : PotentialBelow c d) : False := by
  obtain ⟨ia, _, hua⟩ := ha
  obtain ⟨ib, _, hub⟩ := hb
  obtain ⟨ic, _, huc⟩ := hc
  obtain ⟨i, hia, hib, hic⟩ := coordinate_avoiding_three hk ia ib ic
  exact no_four_nonstar a b c d i
    (fun h => hia (hua i h)) (fun h => hib (hub i h))
    (fun h => hic (huc i h)) (hd i) hab hbc hcd

/-! The abstract implication-closure argument used by the finite test. -/

/-- Closure of the directly forced-1 variables under directed implications. -/
inductive Forced (one : X → Prop) (edge : X → X → Prop) : X → Prop
  | seed {x} : one x → Forced one edge x
  | step {x y} : Forced one edge x → edge x y → Forced one edge y

def ValidChoice (one zero : X → Prop) (edge : X → X → Prop) (t : X → Bool) : Prop :=
  (∀ x, one x → t x = true) ∧ (∀ x, zero x → t x = false) ∧
    (∀ x y, edge x y → t x = true → t y = true)

theorem forced_true (h : ValidChoice one zero edge t) (hf : Forced one edge x) :
    t x = true := by
  induction hf with
  | seed ho => exact h.1 _ ho
  | step _ he ih => exact h.2.2 _ _ he ih

/-- L11's implication-closure criterion; it holds without a finiteness restriction.
The separate obstruction from a fixed/fixed pair is handled by the rank table. -/
theorem choice_exists_iff (one zero : X → Prop) (edge : X → X → Prop) :
    (∃ t, ValidChoice one zero edge t) ↔
      ¬ ∃ x, Forced one edge x ∧ zero x := by
  classical
  constructor
  · rintro ⟨t, ht⟩ ⟨x, hf, hz⟩
    have htrue := forced_true ht hf
    have hfalse := ht.2.1 x hz
    simp [htrue] at hfalse
  · intro hn
    let t : X → Bool := fun x => decide (Forced one edge x)
    refine ⟨t, ?_, ?_, ?_⟩
    · intro x hx
      exact decide_eq_true (Forced.seed hx)
    · intro x hx
      apply decide_eq_false
      intro hf
      exact hn ⟨x, hf, hx⟩
    · intro x y he hx
      have hf : Forced one edge x := of_decide_eq_true hx
      exact decide_eq_true (Forced.step hf he)

def DirectOne (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ u, Fixed (rows u) ∧ PotentialBelow (rows b) (rows u)

def DirectZero (rows : V → InitialRow I) (b : V) : Prop :=
  OneStar (rows b) ∧ ∃ l, Fixed (rows l) ∧ PotentialBelow (rows l) (rows b)

def Implies (rows : V → InitialRow I) (b c : V) : Prop :=
  OneStar (rows b) ∧ OneStar (rows c) ∧ PotentialBelow (rows c) (rows b)

/-- With k ≥ 4, every forced variable is direct or one implication from direct. -/
theorem forced_short (hk : 4 ≤ k) (rows : V → InitialRow (Fin k))
    (hf : Forced (DirectOne rows) (Implies rows) b) :
    DirectOne rows b ∨
      (OneStar (rows b) ∧ ∃ c u, OneStar (rows c) ∧ Fixed (rows u) ∧
        PotentialBelow (rows b) (rows c) ∧ PotentialBelow (rows c) (rows u)) := by
  induction hf with
  | seed h => exact Or.inl h
  | @step x y _ he ih =>
    rcases ih with hd | ⟨_, c, u, hc, hu, hxc, hcu⟩
    · obtain ⟨hx, u, hu, hxu⟩ := hd
      exact Or.inr ⟨he.2.1, x, u, hx, hu, he.2.2, hxu⟩
    · exact False.elim (no_three_star_fixed_chain hk (rows y) (rows x)
        (rows c) (rows u) he.2.1 he.1 hc hu he.2.2 hxc hcu)

/-- L12's implication part: a contradictory closure contains a direct conflict. -/
theorem forced_zero_iff_direct (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ b, Forced (DirectOne rows) (Implies rows) b ∧ DirectZero rows b) ↔
      ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  constructor
  · rintro ⟨b, hf, hz⟩
    rcases forced_short hk rows hf with hd | ⟨hb, c, u, hc, hu, hbc, hcu⟩
    · exact ⟨b, hd, hz⟩
    · obtain ⟨_, l, hl, hlb⟩ := hz
      exact False.elim (no_fixed_two_star_fixed_chain hk (rows l) (rows b)
        (rows c) (rows u) hl hb hc hu hlb hbc hcu)
  · rintro ⟨b, ho, hz⟩
    exact ⟨b, Forced.seed ho, hz⟩

theorem rank_choice_exists_iff (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    (∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t) ↔
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [choice_exists_iff, forced_zero_iff_direct hk rows]

def Feasible (rows : V → InitialRow I) : Prop :=
  ∃ r : V → CompletedRow I, (∀ b, Completes (rows b) (r b)) ∧
    ∀ b c, ¬ StrictBelow (r b) (r c)

/-- With a nonempty coordinate type, including equal row indices in `Feasible`
is equivalent to the manuscript's restriction to distinct vertices. -/
theorem feasible_iff_distinct [Nonempty I] (rows : V → InitialRow I) :
    Feasible rows ↔ ∃ r : V → CompletedRow I,
      (∀ b, Completes (rows b) (r b)) ∧
        ∀ b c, b ≠ c → ¬ StrictBelow (r b) (r c) := by
  constructor
  · rintro ⟨r, hr, hn⟩
    exact ⟨r, hr, fun b c _ => hn b c⟩
  · rintro ⟨r, hr, hn⟩
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hbc : b = c
    · subst c
      obtain ⟨i⟩ := ‹Nonempty I›
      exact Nat.lt_irrefl _ (hlt i)
    · exact hn b c hbc hlt

def NoFixedPair (rows : V → InitialRow I) : Prop :=
  ∀ b c, Fixed (rows b) → Fixed (rows c) → ¬ PotentialBelow (rows b) (rows c)

theorem fixed_or_oneStar_of_not_multiStar (ρ : InitialRow I) (h : ¬ MultiStar ρ) :
    Fixed ρ ∨ OneStar ρ := by
  classical
  by_cases hs : HasStar ρ
  · obtain ⟨j, hj⟩ := hs
    refine Or.inr ⟨j, hj, ?_⟩
    intro i hi
    exact Classical.byContradiction (fun hij => h ⟨i, j, hij, hi, hj⟩)
  · exact Or.inl (fun i hi => hs ⟨i, hi⟩)

/-- L09--L11 combined: the rank completion problem is exactly its Boolean system
together with the absence of fixed-pair obstructions. -/
theorem feasible_iff_constraints (rows : V → InitialRow I) :
    Feasible rows ↔ NoFixedPair rows ∧
      ∃ t, ValidChoice (DirectOne rows) (DirectZero rows) (Implies rows) t := by
  classical
  constructor
  · rintro ⟨r, hr, hn⟩
    have hp : NoFixedPair rows := by
      intro b c hb hc hbc
      apply hn b c
      rw [fixed_completion_unique hb (hr b) false,
        fixed_completion_unique hc (hr c) false]
      exact (fixed_fixed_comparison hb hc false false).mpr hbc
    let t : V → Bool := fun b =>
      if h : OneStar (rows b) then
        Classical.choose (oneStar_completion_coverage h (hr b)) else false
    have ht : ∀ b, OneStar (rows b) → r b = complete (rows b) (t b) := by
      intro b hb
      simp only [t, dif_pos hb]
      exact Classical.choose_spec (oneStar_completion_coverage hb (hr b))
    refine ⟨hp, t, ?_, ?_, ?_⟩
    · rintro b ⟨hb, u, hu, hbu⟩
      apply (oneStar_fixed_constraint hb hu hbu (t b) false).mp
      rw [← ht b hb, ← fixed_completion_unique hu (hr u) false]
      exact hn b u
    · rintro b ⟨hb, l, hl, hlb⟩
      apply (fixed_oneStar_constraint hl hb hlb false (t b)).mp
      rw [← fixed_completion_unique hl (hr l) false, ← ht b hb]
      exact hn l b
    · rintro b c ⟨hb, hc, hcb⟩ hbt
      apply (oneStar_oneStar_constraint hc hb hcb (t c) (t b)).mp _ hbt
      rw [← ht c hc, ← ht b hb]
      exact hn c b
  · rintro ⟨hp, t, ht⟩
    let r : V → CompletedRow I := fun b =>
      if h : MultiStar (rows b) then Classical.choose (multiStar_completion (rows b) h)
      else complete (rows b) (t b)
    have hr : ∀ b, Completes (rows b) (r b) := by
      intro b
      by_cases hb : MultiStar (rows b)
      · simpa only [r, dif_pos hb] using
          (Classical.choose_spec (multiStar_completion (rows b) hb)).1
      · simpa only [r, dif_neg hb] using complete_completes (rows b) (t b)
    refine ⟨r, hr, ?_⟩
    intro b c hlt
    by_cases hb : MultiStar (rows b)
    · have hi := (Classical.choose_spec (multiStar_completion (rows b) hb)).2 (r c)
      exact hi.1 (by simpa only [r, dif_pos hb] using hlt)
    by_cases hc : MultiStar (rows c)
    · have hi := (Classical.choose_spec (multiStar_completion (rows c) hc)).2 (r b)
      exact hi.2 (by simpa only [r, dif_pos hc] using hlt)
    have hcomp : StrictBelow (complete (rows b) (t b)) (complete (rows c) (t c)) := by
      simpa only [r, dif_neg hb, dif_neg hc] using hlt
    obtain ⟨hpot, htb, htc⟩ := (strictBelow_complete_iff _ _ _ _).mp hcomp
    rcases fixed_or_oneStar_of_not_multiStar (rows b) hb with hbf | hbs
    · rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · exact hp b c hbf hcf hpot
      · have hzero := ht.2.1 c ⟨hcs, b, hbf, hpot⟩
        have hone := htc (oneStar_hasStar hcs)
        simp [hzero] at hone
    · have hzero := htb (oneStar_hasStar hbs)
      rcases fixed_or_oneStar_of_not_multiStar (rows c) hc with hcf | hcs
      · have hone := ht.1 b ⟨hbs, c, hcf, hpot⟩
        simp [hzero] at hone
      · have hone := ht.2.2 c b ⟨hcs, hbs, hpot⟩ (htc (oneStar_hasStar hcs))
        simp [hzero] at hone

/-- L12: complete obstruction classification for arbitrary rank families, k ≥ 4. -/
theorem feasible_iff_no_obstructions (hk : 4 ≤ k) (rows : V → InitialRow (Fin k)) :
    Feasible rows ↔ NoFixedPair rows ∧
      ¬ ∃ b, DirectOne rows b ∧ DirectZero rows b := by
  rw [feasible_iff_constraints, rank_choice_exists_iff hk rows]

/-- The rank pattern in the central row obstruction is forced: off its star,
the lower, central and upper prescribed ranks are exactly 1,2,3. -/
theorem central_triple_values (l c u : InitialRow I) (j : I)
    (hl : Fixed l) (hc : OneStar c) (hu : Fixed u) (hj : c j = none)
    (hlc : PotentialBelow l c) (hcu : PotentialBelow c u) :
    ∀ i, i ≠ j → l i = some 0 ∧ c i = some 1 ∧ u i = some 2 := by
  obtain ⟨j', _, huniq⟩ := hc
  intro i hij
  have hc' : c i ≠ none := fun he => hij ((huniq i he).trans (huniq j hj).symm)
  cases el : l i with
  | none => exact False.elim (hl i el)
  | some lv =>
    cases ec : c i with
    | none => exact False.elim (hc' ec)
    | some cv =>
      cases eu : u i with
      | none => exact False.elim (hu i eu)
      | some uv =>
        obtain ⟨h0, h1, h2⟩ := three_prescribed_values lv cv uv
          (hlc i lv cv el ec) (hcu i cv uv ec eu)
        exact ⟨congrArg some (Fin.ext h0),
          congrArg some (Fin.ext h1), congrArg some (Fin.ext h2)⟩


end Crown.Ranks

/-!
# Independently orienting a fixed pairing

An input row gives the two adjacency bits at each pair. An orientation either
retains or exchanges the endpoints. This module establishes the at-most-two
bad-orientation bound of P01/P02 directly from these neighbourhood bits.
The values `some 0`, `some 1`, `some 2` use the rank encoding of `Crown.Ranks`
and therefore represent the manuscript's prescribed ranks 1, 2, 3.
-/

namespace Crown.Orientations

open Crown.Ranks

abbrev NeighbourRow (I : Type*) := I → Bool × Bool

def entry : Bool × Bool → Bool → Option (Fin 3)
  | (false, false), _ => none
  | (true, true), _ => some 1
  | (true, false), o => if o then some 2 else some 0
  | (false, true), o => if o then some 0 else some 2

def row {I : Type*} (N : NeighbourRow I) (o : I → Bool) : InitialRow I :=
  fun i => entry (N i) (o i)

def zeroRow {I : Type*} (N : NeighbourRow I) (o : I → Bool) : CompletedRow I :=
  complete (row N o) false

def DoubleStar {I : Type*} (N : NeighbourRow I) : Prop :=
  ∃ i j, i ≠ j ∧ N i = (false, false) ∧ N j = (false, false)

/-- Multi-star rows are completed with both extremes, so only the other
rows contribute bad events. The remaining stars receive zero. -/
def PairBad {I : Type*} (N M : NeighbourRow I) (o : I → Bool) : Prop :=
  ¬ DoubleStar N ∧ ¬ DoubleStar M ∧
    (StrictBelow (zeroRow N o) (zeroRow M o) ∨ StrictBelow (zeroRow M o) (zeroRow N o))

noncomputable def badOrientations {k : ℕ} (N M : NeighbourRow (Fin k)) :
    Finset (Counting.Orientations k) := by
  classical
  exact Finset.univ.filter (PairBad N M)

noncomputable def directedBad {k : ℕ} (N M : NeighbourRow (Fin k)) :
    Finset (Counting.Orientations k) := by
  classical
  exact Finset.univ.filter (fun o => StrictBelow (zeroRow N o) (zeroRow M o))

theorem entry_none_iff : ∀ p : Bool × Bool, ∀ o : Bool,
    entry p o = none ↔ p = (false, false) := by decide

/-- A strict comparison of two prescribed ranks can hold for at most one
of the two orientations of the same pair. -/
theorem prescribed_comparison_orientation_unique :
    ∀ p q : Bool × Bool, ∀ a b : Bool,
      p ≠ (false, false) → q ≠ (false, false) →
      completeEntry (entry p a) false < completeEntry (entry q a) false →
      completeEntry (entry p b) false < completeEntry (entry q b) false → a = b := by decide

theorem doubleStar_iff {I : Type*} (N : NeighbourRow I) (o : I → Bool) :
    DoubleStar N ↔ MultiStar (row N o) := by
  simp only [DoubleStar, MultiStar, row, entry_none_iff]

theorem fixed_iff {I : Type*} (N : NeighbourRow I) (o : I → Bool) :
    Fixed (row N o) ↔ ∀ i, N i ≠ (false, false) := by
  constructor
  · intro h i hi
    exact h i ((entry_none_iff (N i) (o i)).mpr hi)
  · intro h i hi
    exact h i ((entry_none_iff (N i) (o i)).mp hi)

theorem pairBad_swap {I : Type*} (N M : NeighbourRow I) (o : I → Bool) :
    PairBad N M o ↔ PairBad M N o := by
  constructor <;> rintro ⟨hN, hM, h⟩ <;> exact ⟨hM, hN, h.symm⟩

theorem mem_badOrientations {k : ℕ} (N M : NeighbourRow (Fin k)) (o : Counting.Orientations k) :
    o ∈ badOrientations N M ↔ PairBad N M o := by
  classical
  simp [badOrientations]

theorem strict_zero_upper_fixed {I : Type*} (N M : NeighbourRow I) (o : I → Bool)
    (h : StrictBelow (zeroRow N o) (zeroRow M o)) : ∀ i, M i ≠ (false, false) := by
  intro i hi
  have hz : zeroRow M o i = 0 := by
    simp [zeroRow, complete, row, entry, hi, completeEntry]
  have hlt := h i
  rw [hz] at hlt
  exact Nat.not_lt_zero _ hlt

theorem bad_card_le_two_of_star {k : ℕ} (N M : NeighbourRow (Fin k))
    (j : Fin k) (hj : N j = (false, false)) : (badOrientations N M).card ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun o : Counting.Orientations k => o j) (badOrientations N M) := by
    intro a ha b hb hab
    have ha' := (mem_badOrientations N M a).mp ha
    have hb' := (mem_badOrientations N M b).mp hb
    have hforwardA : StrictBelow (zeroRow N a) (zeroRow M a) :=
      ha'.2.2.resolve_right (fun h => strict_zero_upper_fixed M N a h j hj)
    have hforwardB : StrictBelow (zeroRow N b) (zeroRow M b) :=
      hb'.2.2.resolve_right (fun h => strict_zero_upper_fixed M N b h j hj)
    funext i
    by_cases hij : i = j
    · simpa [hij] using hab
    · have hNi : N i ≠ (false, false) := fun hi => ha'.1 ⟨i, j, hij, hi, hj⟩
      exact prescribed_comparison_orientation_unique (N i) (M i) (a i) (b i)
        hNi (strict_zero_upper_fixed N M a hforwardA i) (hforwardA i) (hforwardB i)
  have hcard := Finset.card_le_card_of_injOn (fun o : Counting.Orientations k => o j)
    (t := (Finset.univ : Finset Bool)) (fun _ _ => Finset.mem_univ _) hinj
  simpa using hcard

theorem directed_bad_card_le_one {k : ℕ} (N M : NeighbourRow (Fin k))
    (hN : ∀ i, N i ≠ (false, false)) (hM : ∀ i, M i ≠ (false, false)) :
    (directedBad N M).card ≤ 1 := by
  classical
  unfold directedBad
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  funext i
  exact prescribed_comparison_orientation_unique (N i) (M i) (a i) (b i)
    (hN i) (hM i) (ha' i) (hb' i)

/-- P01/P02: every unordered pair of rows excludes at most two orientations,
with no restriction on repeated or empty neighbourhoods. -/
theorem bad_card_le_two {k : ℕ} (N M : NeighbourRow (Fin k)) :
    (badOrientations N M).card ≤ 2 := by
  classical
  by_cases hN : ∃ j, N j = (false, false)
  · obtain ⟨j, hj⟩ := hN
    exact bad_card_le_two_of_star N M j hj
  by_cases hM : ∃ j, M j = (false, false)
  · obtain ⟨j, hj⟩ := hM
    have heq : badOrientations N M = badOrientations M N := by
      ext o
      simp only [mem_badOrientations, pairBad_swap N M o]
    rw [heq]
    exact bad_card_le_two_of_star M N j hj
  have hN' : ∀ i, N i ≠ (false, false) := by simpa using hN
  have hM' : ∀ i, M i ≠ (false, false) := by simpa using hM
  let left := directedBad N M
  let right := directedBad M N
  have hsub : badOrientations N M ⊆ left ∪ right := by
    intro o ho
    have h := ((mem_badOrientations N M o).mp ho).2.2
    simpa [left, right, directedBad] using h
  have hleft : left.card ≤ 1 := directed_bad_card_le_one N M hN' hM'
  have hright : right.card ≤ 1 := directed_bad_card_le_one M N hM' hN'
  calc
    _ ≤ (left ∪ right).card := Finset.card_le_card hsub
    _ ≤ left.card + right.card := Finset.card_union_le ..
    _ ≤ 2 := by omega

theorem not_doubleStar_of_fixed {I : Type*} (N : NeighbourRow I) (o : I → Bool)
    (h : Fixed (row N o)) : ¬ DoubleStar N := by
  intro hd
  obtain ⟨i, j, hij, hi, hj⟩ := (doubleStar_iff N o).mp hd
  exact h i hi

theorem not_doubleStar_of_oneStar {I : Type*} (N : NeighbourRow I) (o : I → Bool)
    (h : OneStar (row N o)) : ¬ DoubleStar N := by
  obtain ⟨j, hj, huniq⟩ := h
  intro hd
  obtain ⟨a, b, hab, ha, hb⟩ := (doubleStar_iff N o).mp hd
  exact hab ((huniq a ha).trans (huniq b hb).symm)

/-- Excluding the bad events really gives the manuscript's feasibility
predicate. Multi-star rows are restored by the already proved rank lemma. -/
theorem feasible_of_no_pairBad {I V : Type*} [Nonempty I]
    (N : V → NeighbourRow I) (o : I → Bool)
    (hgood : ∀ b c, b ≠ c → ¬ PairBad (N b) (N c) o) :
    Feasible (fun b => row (N b) o) := by
  classical
  have hnone : ∀ b, ¬ DirectOne (fun b => row (N b) o) b := by
    rintro b ⟨hb, c, hc, hpot⟩
    have hbc : b ≠ c := by
      intro heq
      subst c
      exact fixed_not_hasStar hc (oneStar_hasStar hb)
    apply hgood b c hbc
    refine ⟨not_doubleStar_of_oneStar (N b) o hb,
      not_doubleStar_of_fixed (N c) o hc, Or.inl ?_⟩
    exact (strictBelow_complete_iff (row (N b) o) (row (N c) o) false false).mpr
      ⟨hpot, fun _ => rfl, fun hs => False.elim (fixed_not_hasStar hc hs)⟩
  apply (feasible_iff_constraints _).mpr
  constructor
  · intro b c hb hc hpot
    have hs := (fixed_fixed_comparison hb hc false false).mpr hpot
    by_cases hbc : b = c
    · subst c
      exact Nat.lt_irrefl _ (hs (Classical.arbitrary I))
    · exact hgood b c hbc ⟨not_doubleStar_of_fixed (N b) o hb,
        not_doubleStar_of_fixed (N c) o hc, Or.inl hs⟩
  · refine ⟨fun _ => false, ?_, ?_, ?_⟩
    · intro b hb
      exact False.elim (hnone b hb)
    · intro b hb
      rfl
    · intro b c hedge hb
      exact hb

noncomputable def badPairFamily {k : ℕ} (N : Fin (2 * k) → NeighbourRow (Fin k))
    (pair : Finset (Fin (2 * k))) : Finset (Counting.Orientations k) := by
  classical
  exact Finset.univ.filter (fun o =>
    ∃ b ∈ pair, ∃ c ∈ pair, b ≠ c ∧ PairBad (N b) (N c) o)

theorem badPairFamily_pair {k : ℕ} (N : Fin (2 * k) → NeighbourRow (Fin k))
    (b c : Fin (2 * k)) (hbc : b ≠ c) :
    badPairFamily N {b, c} = badOrientations (N b) (N c) := by
  classical
  ext o
  simp only [badPairFamily, Finset.mem_filter, Finset.mem_univ, true_and, mem_badOrientations]
  constructor
  · rintro ⟨u, hu, v, hv, huv, hbad⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact hbad
    · exact (pairBad_swap _ _ _).mp hbad
    · exact False.elim (huv rfl)
  · intro hbad
    exact ⟨b, by simp, c, by simp, hbc, hbad⟩

/-- P01--P03: every set of 2k neighbourhood rows on a fixed k-pair
partition has a feasible orientation when k≥8. All row values are allowed,
including duplicate, empty and complete neighbourhoods. -/
theorem exists_feasible_orientation (k : ℕ) (hk : 8 ≤ k)
    (N : Fin (2 * k) → NeighbourRow (Fin k)) :
    ∃ o : Counting.Orientations k, Feasible (fun b => row (N b) o) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hbound : ∀ pair ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard 2,
      (badPairFamily N pair).card ≤ 2 := by
    intro pair hp
    obtain ⟨b, c, hbc, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    rw [badPairFamily_pair N b c hbc]
    exact bad_card_le_two (N b) (N c)
  obtain ⟨o, ho⟩ := Counting.exists_good_orientation k hk (badPairFamily N) hbound
  refine ⟨o, feasible_of_no_pairBad N o ?_⟩
  intro b c hbc hbad
  have hp : ({b, c} : Finset (Fin (2 * k))) ∈
      (Finset.univ : Finset (Fin (2 * k))).powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _, by simp [hbc]⟩
  apply ho {b, c} hp
  rw [badPairFamily_pair N b c hbc]
  exact (mem_badOrientations (N b) (N c) o).mpr hbad


end Crown.Orientations

namespace Crown.Orders

open scoped BigOperators

variable {V : Type*} [Fintype V]

noncomputable def enumeration : List V := (Finset.univ : Finset V).toList

theorem mem_enumeration (b : V) : b ∈ enumeration (V := V) := by
  simp [enumeration]

theorem enumeration_nodup : (enumeration (V := V)).Nodup := Finset.nodup_toList _

noncomputable def sortByKey {K : Type*} [LinearOrder K] (key : V → K) : List V :=
  (enumeration (V := V)).mergeSort (fun b c => key b ≤ key c)

theorem sortByKey_perm {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Perm enumeration := List.mergeSort_perm _ _

theorem sortByKey_nodup {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Nodup := (sortByKey_perm key).nodup_iff.mpr enumeration_nodup

theorem mem_sortByKey {K : Type*} [LinearOrder K] (key : V → K) (b : V) :
    b ∈ sortByKey key := (sortByKey_perm key).mem_iff.mpr (mem_enumeration b)

theorem sortByKey_pairwise {K : Type*} [LinearOrder K] (key : V → K) :
    (sortByKey key).Pairwise (fun b c => key b ≤ key c) := by
  let rel : V → V → Prop := fun b c => key b ≤ key c
  let : IsTrans V rel := ⟨fun _ _ _ => le_trans⟩
  let : Std.Total rel := ⟨fun _ _ => le_total _ _⟩
  exact List.pairwise_mergeSort' rel enumeration

variable [DecidableEq V]

def Before (l : List V) (b c : V) : Prop := l.idxOf b < l.idxOf c

theorem key_le_of_before {K : Type*} [LinearOrder K] (key : V → K)
    (h : Before (sortByKey key) b c) : key b ≤ key c := by
  have hb := List.idxOf_lt_length_iff.mpr (mem_sortByKey key b)
  have hc := List.idxOf_lt_length_iff.mpr (mem_sortByKey key c)
  have hs := List.pairwise_iff_getElem.mp (sortByKey_pairwise key)
    _ _ hb hc h
  simpa using hs

omit [Fintype V] in
theorem before_or_before (l : List V) (hb : b ∈ l) (_hc : c ∈ l) (hbc : b ≠ c) :
    Before l b c ∨ Before l c b := by
  have hn : l.idxOf b ≠ l.idxOf c := fun h => hbc ((List.idxOf_inj hb).mp h)
  exact lt_or_gt_of_ne hn

variable {k : ℕ}

def rankSum (r : V → Ranks.CompletedRow (Fin k)) (b : V) : ℕ :=
  ∑ i, (r b i).val

noncomputable def firstKey (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) (b : V) :
    ℕ ×ₗ (ℕᵒᵈ ×ₗ ℕ) :=
  toLex ((r b z).val, toLex (OrderDual.toDual (rankSum r b), enumeration.idxOf b))

noncomputable def firstOrder (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k) : List V :=
  sortByKey (firstKey r z)

noncomputable def laterKey (r : V → Ranks.CompletedRow (Fin k))
    (z i : Fin k) (b : V) : ℕ ×ₗ ℕᵒᵈ :=
  toLex ((r b i).val, OrderDual.toDual ((firstOrder r z).idxOf b))

noncomputable def orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) : List V :=
  if i = z then firstOrder r z else sortByKey (laterKey r z i)

theorem orders_nodup (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) :
    (orders r z i).Nodup := by
  unfold orders firstOrder
  split <;> apply sortByKey_nodup

theorem mem_orders (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k) (b : V) :
    b ∈ orders r z i := by
  unfold orders firstOrder
  split <;> apply mem_sortByKey

theorem first_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z : Fin k)
    (h : Before (firstOrder r z) b c) :
    (r b z).val ≤ (r c z).val ∧
      ((r b z).val = (r c z).val → rankSum r c ≤ rankSum r b) := by
  have hh := key_le_of_before (firstKey r z) h
  have hh' := Prod.Lex.toLex_le_toLex'.mp hh
  refine ⟨hh'.1, ?_⟩
  intro he
  have hh'' := Prod.Lex.toLex_le_toLex'.mp (hh'.2 he)
  exact hh''.1

theorem later_key_consequences (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (sortByKey (laterKey r z i)) b c) :
    (r b i).val ≤ (r c i).val ∧
      ((r b i).val = (r c i).val →
        (firstOrder r z).idxOf c ≤ (firstOrder r z).idxOf b) := by
  exact Prod.Lex.toLex_le_toLex'.mp (key_le_of_before (laterKey r z i) h)

theorem coordinate_mono (r : V → Ranks.CompletedRow (Fin k)) (z i : Fin k)
    (h : Before (orders r z i) b c) : r b i ≤ r c i := by
  by_cases hi : i = z
  · subst i
    have h' : Before (firstOrder r z) b c := by simpa [orders] using h
    exact (first_key_consequences r z h').1
  · have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h
    exact (later_key_consequences r z i h').1

/-- Constant relative order in all constructed permutations forces a strict
all-coordinate comparison. The strict sum argument needs a second coordinate. -/
theorem all_before_strict (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (z : Fin k) (h : ∀ i, Before (orders r z i) b c) : Ranks.StrictBelow (r b) (r c) := by
  have hz : Before (firstOrder r z) b c := by simpa [orders] using h z
  have hle : ∀ i, (r b i).val ≤ (r c i).val := fun i => coordinate_mono r z i (h i)
  have hstrict : ∀ i, i ≠ z → (r b i).val < (r c i).val := by
    intro i hi
    have h' : Before (sortByKey (laterKey r z i)) b c := by
      simpa [orders, hi] using h i
    have he := (later_key_consequences r z i h').2
    change (firstOrder r z).idxOf b < (firstOrder r z).idxOf c at hz
    have hneq : (r b i).val ≠ (r c i).val := fun hh => (not_le_of_gt hz) (he hh)
    exact lt_of_le_of_ne (hle i) hneq
  have hzlt : (r b z).val < (r c z).val := by
    have hneq : (r b z).val ≠ (r c z).val := by
      intro he
      have hsumle := (first_key_consequences r z hz).2 he
      have hother : ∃ i : Fin k, i ≠ z := by
        by_cases hz0 : z = ⟨0, by omega⟩
        · exact ⟨⟨1, by omega⟩, by rw [hz0]; simp [Fin.ext_iff]⟩
        · exact ⟨⟨0, by omega⟩, Ne.symm hz0⟩
      obtain ⟨i, hi⟩ := hother
      have hsumlt : rankSum r b < rankSum r c :=
        Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hstrict i hi⟩
      exact (not_le_of_gt hsumlt) hsumle
    exact lt_of_le_of_ne (hle z) hneq
  intro i
  by_cases hi : i = z
  · simpa [hi] using hzlt
  · exact hstrict i hi

/-- L04: actual permutations, nondecreasing in their own coordinates, with both
relative orders for each distinct pair. -/
theorem coordinate_orders (hk : 2 ≤ k) (r : V → Ranks.CompletedRow (Fin k))
    (hn : ∀ b c, b ≠ c → ¬ Ranks.StrictBelow (r b) (r c)) :
    ∃ π : Fin k → List V,
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  classical
  let z : Fin k := ⟨0, by omega⟩
  refine ⟨orders r z, fun i => ⟨orders_nodup r z i, mem_orders r z i⟩,
    fun i b c h => coordinate_mono r z i h, ?_⟩
  have hex : ∀ b c, b ≠ c → ∃ i, Before (orders r z i) b c := by
    intro b c hbc
    by_contra! hnone
    have hall : ∀ i, Before (orders r z i) c b := by
      intro i
      exact (before_or_before _ (mem_orders r z i b) (mem_orders r z i c) hbc).resolve_left
        (hnone i)
    exact hn c b (Ne.symm hbc) (all_before_strict hk r z hall)
  intro b c hbc
  exact ⟨hex b c hbc, hex c b (Ne.symm hbc)⟩

/-- A feasible initial rank family supplies all rank and permutation data used
by the block construction, without an extra ordering hypothesis. -/
theorem feasible_coordinate_orders (hk : 2 ≤ k)
    (rows : V → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    ∃ (r : V → Ranks.CompletedRow (Fin k)) (π : Fin k → List V),
      (∀ b, Ranks.Completes (rows b) (r b)) ∧
      (∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) ∧
      (∀ i b c, Before (π i) b c → r b i ≤ r c i) ∧
      ∀ b c, b ≠ c → (∃ i, Before (π i) b c) ∧ (∃ i, Before (π i) c b) := by
  obtain ⟨r, hr, hn⟩ := hf
  obtain ⟨π, hπ, hm, hb⟩ := coordinate_orders hk r (fun b c _ => hn b c)
  exact ⟨r, π, hr, hπ, hm, hb⟩


end Crown.Orders

/-!
# Uniform word representations

These definitions express the graph invariant used by Colbrook and Drysdale,
*Crown graphs maximise the representation number of bipartite graphs*.
The alternation relation concerns distinct vertices; a uniform representation
uses every vertex with positive multiplicity. Lists and simple graphs use
Mathlib's standard definitions.
-/

namespace Crown

/-- Restrict a word to two letters, retaining their original order. -/
def restrictPair {V : Type*} [DecidableEq V] (w : List V) (a b : V) : List V :=
  w.filter fun x => x = a ∨ x = b

/-- Two letters alternate when their restricted word has unequal neighbours. -/
def Alternates {V : Type*} [DecidableEq V] (w : List V) (a b : V) : Prop :=
  (restrictPair w a b).IsChain (· ≠ ·)

/-- Every letter occurs exactly `k` times. Positivity is supplied by `Represents`. -/
def Uniform {V : Type*} [DecidableEq V] (k : ℕ) (w : List V) : Prop :=
  ∀ v, w.count v = k

/-- A positive uniform representation captures every edge and every nonedge. -/
def Represents {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (k : ℕ) (w : List V) : Prop :=
  0 < k ∧ Uniform k w ∧ ∀ a b, a ≠ b → (G.Adj a b ↔ Alternates w a b)

/-- A graph has a representation in which every letter occurs `k` times. -/
def KRepresentable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ w, Represents G k w

/-- Existence of a positive uniform word representation. -/
def Representable {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ k, KRepresentable G k

/-- Least positive uniform multiplicity, or zero for a nonrepresentable graph.
Results using this invariant must establish representability independently. -/
noncomputable def representationNumber {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) : ℕ := by
  classical
  exact if h : Representable G then Nat.find h else 0

/-- The crown has two sides of size `n`, with only equal-index cross edges deleted. -/
def crownGraph (n : ℕ) : SimpleGraph (Bool × Fin n) where
  Adj a b := a.1 ≠ b.1 ∧ a.2 ≠ b.2
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Natural-number ceiling of division by four. -/
def quarterCeil (n : ℕ) : ℕ := (n + 3) / 4

/-- Natural-number ceiling of division by two. -/
def halfCeil (n : ℕ) : ℕ := (n + 1) / 2

/-- Exact crown value claimed in the manuscript, including all small orders. -/
def crownValue (n : ℕ) : ℕ :=
  if n ≤ 3 then 2 else if n = 4 then 3 else halfCeil n

end Crown

/-!
# Elementary properties of uniform representations

These lemmas connect positive multiplicity, least multiplicity and word length.
In particular the default zero value for a nonrepresentable graph never supplies
a representation or a spurious positive representation-number conclusion.
-/

namespace Crown

variable {V : Type*} [DecidableEq V]

theorem restrictPair_comm (w : List V) (a b : V) :
    restrictPair w a b = restrictPair w b a := by
  simp [restrictPair, or_comm]

theorem alternates_comm (w : List V) (a b : V) :
    Alternates w a b ↔ Alternates w b a := by
  rw [Alternates, Alternates, restrictPair_comm]

theorem kRepresentable_pos {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) : 0 < k := by
  obtain ⟨w, hw⟩ := h
  exact hw.1

theorem representationNumber_spec {G : SimpleGraph V} (h : Representable G) :
    KRepresentable G (representationNumber G) := by
  classical
  simpa [representationNumber, h] using Nat.find_spec h

theorem representationNumber_pos {G : SimpleGraph V} (h : Representable G) :
    0 < representationNumber G :=
  kRepresentable_pos (representationNumber_spec h)

theorem representationNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) : representationNumber G ≤ k := by
  classical
  have hex : Representable G := ⟨k, h⟩
  simpa [representationNumber, hex] using Nat.find_min' hex h

theorem representationNumber_eq_zero_iff {G : SimpleGraph V} :
    representationNumber G = 0 ↔ ¬Representable G := by
  classical
  constructor
  · intro hz hr
    have := representationNumber_pos hr
    omega
  · intro hr
    simp [representationNumber, hr]

theorem sum_counts [Fintype V] (w : List V) :
    (∑ v : V, w.count v) = w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp [List.count_cons, Finset.sum_add_distrib, ih]

theorem uniform_length [Fintype V] {k : ℕ} {w : List V}
    (h : Uniform k w) : w.length = Fintype.card V * k := by
  calc
    w.length = ∑ v : V, w.count v := (sum_counts w).symm
    _ = ∑ _v : V, k := Finset.sum_congr rfl (fun v _ => h v)
    _ = Fintype.card V * k := by simp

theorem restrictPair_append (u w : List V) (a b : V) :
    restrictPair (u ++ w) a b = restrictPair u a b ++ restrictPair w a b := by
  simp [restrictPair]

theorem restrictPair_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    restrictPair (w.map f) (f a) (f b) = (restrictPair w a b).map f := by
  unfold restrictPair
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : x = a ∨ x = b <;> simp [hf.eq_iff, hx] <;>
      simpa only [Bool.decide_or] using ih

theorem alternates_map {W : Type*} [DecidableEq W]
    (f : V → W) (hf : Function.Injective f) (w : List V) (a b : V) :
    Alternates (w.map f) (f a) (f b) ↔ Alternates w a b := by
  simp only [Alternates, restrictPair_map f hf, List.isChain_map, hf.ne_iff]

theorem isChain_of_sublist_append {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (hc : List.IsChain R l₂) (h : l₁ <:+: l₂) : List.IsChain R l₁ := by
  rcases h with ⟨s, t, rfl⟩
  exact ((List.isChain_append.mp hc).1 |> List.isChain_append.mp).2.1

/-- A repeated letter inside a restricted word prevents alternation. -/
theorem not_alternates_of_repeat {w : List V} {a b x : V}
    (h : [x, x] <:+: restrictPair w a b) : ¬Alternates w a b := by
  intro hc
  have hx := isChain_of_sublist_append hc h
  simp at hx

/-- A representing word transports along an equivalence of labelled graphs. -/
theorem represents_equiv {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : V ≃ W)
    (he : ∀ a b, H.Adj (e a) (e b) ↔ G.Adj a b)
    {k : ℕ} {w : List V} (h : Represents G k w) :
    Represents H k (w.map e) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    simpa only [List.count_map_of_injective w e e.injective] using h.2.1 u
  · intro a b hab
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he, alternates_map e e.injective]
    exact h.2.2 a b (fun hh => hab (congrArg e hh))


/-- Deletion of all letters outside a vertex predicate, with the retained
letters regarded as vertices of the induced graph. -/
def restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) : List {v // p v} :=
  w.filterMap fun v => if h : p v then some ⟨v, h⟩ else none

omit [DecidableEq V] in
theorem map_restrictVertices (p : V → Prop) [DecidablePred p] (w : List V) :
    (restrictVertices p w).map Subtype.val = w.filter (fun v => decide (p v)) := by
  unfold restrictVertices
  induction w with
  | nil => rfl
  | cons x w ih =>
    by_cases hx : p x <;> simpa [hx] using ih

theorem restrictPair_filter (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : V) (ha : p a) (hb : p b) :
    restrictPair (w.filter fun v => decide (p v)) a b = restrictPair w a b := by
  unfold restrictPair
  rw [List.filter_filter]
  congr 1
  funext x
  by_cases hx : x = a ∨ x = b
  · have hp : p x := hx.elim (fun h => h ▸ ha) (fun h => h ▸ hb)
    simp [hx, hp]
  · simp [hx]

theorem alternates_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a b : {v // p v}) :
    Alternates (restrictVertices p w) a b ↔ Alternates w a.val b.val := by
  rw [← alternates_map Subtype.val Subtype.val_injective, map_restrictVertices]
  simp only [Alternates, restrictPair_filter p w a.val b.val a.property b.property]

theorem count_restrictVertices (p : V → Prop) [DecidablePred p]
    (w : List V) (a : {v // p v}) : (restrictVertices p w).count a = w.count a.val := by
  rw [← List.count_map_of_injective (restrictVertices p w) Subtype.val
    Subtype.val_injective, map_restrictVertices]
  exact List.count_filter (by simp [a.property])

/-- Induced-subgraph deletion preserves the same positive multiplicity. -/
theorem represents_induce {G : SimpleGraph V} {k : ℕ} {w : List V}
    (h : Represents G k w) (p : V → Prop) [DecidablePred p] :
    Represents (G.induce {v | p v}) k (restrictVertices p w) := by
  refine ⟨h.1, fun a => ?_, fun a b hab => ?_⟩
  · have ha := (count_restrictVertices p w a).trans (h.2.1 a.val)
    have hcount : @List.count _ instBEqOfDecidableEq a (restrictVertices p w) =
        @List.count _ Subtype.instBEq a (restrictVertices p w) := by
      apply List.countP_congr
      intro x _
      simp only [beq_iff_eq]
    exact hcount.trans ha
  · rw [alternates_restrictVertices]
    exact h.2.2 a.val b.val (fun he => hab (Subtype.ext he))

theorem kRepresentable_induce {G : SimpleGraph V} {k : ℕ}
    (h : KRepresentable G k) (p : V → Prop) [DecidablePred p] :
    KRepresentable (G.induce {v | p v}) k := by
  obtain ⟨w, hw⟩ := h
  exact ⟨restrictVertices p w, represents_induce hw p⟩


/-- Multiplicity one forces every distinct pair to be adjacent. -/
theorem one_uniform_complete {G : SimpleGraph V} (h : KRepresentable G 1) :
    ∀ a b, a ≠ b → G.Adj a b := by
  obtain ⟨w, hw⟩ := h
  have hnd : w.Nodup := List.nodup_iff_count.mpr (fun a => by rw [hw.2.1 a])
  intro a b hab
  apply (hw.2.2 a b hab).mpr
  exact (hnd.filter _).isChain

theorem two_le_representationNumber_of_nonedge {G : SimpleGraph V}
    (hr : Representable G) {a b : V} (hab : a ≠ b) (hn : ¬G.Adj a b) :
    2 ≤ representationNumber G := by
  have hp := representationNumber_pos hr
  have hs := representationNumber_spec hr
  by_contra h
  have he : representationNumber G = 1 := by omega
  rw [he] at hs
  exact hn (one_uniform_complete hs a b hab)


/-- A representation of a larger graph restricts along any induced embedding. -/
theorem kRepresentable_of_inducedEmbedding {W : Type*} [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : V ↪ W)
    (he : ∀ a b, G.Adj a b ↔ H.Adj (f a) (f b)) {k : ℕ}
    (h : KRepresentable H k) : KRepresentable G k := by
  classical
  obtain ⟨w, hw⟩ := kRepresentable_induce h (fun v => v ∈ Set.range f)
  let e : V ≃ Set.range f := Equiv.ofInjective f f.injective
  refine ⟨w.map e.symm, represents_equiv e.symm ?_ hw⟩
  intro a b
  have ha : f (e.symm a) = a.val := congrArg Subtype.val (e.apply_symm_apply a)
  have hb : f (e.symm b) = b.val := congrArg Subtype.val (e.apply_symm_apply b)
  simpa only [SimpleGraph.induce_adj, ha, hb] using he (e.symm a) (e.symm b)


/-- The least multiplicity gives the least length among all positive uniform
representations, with an attaining word. -/
theorem minimum_uniform_length [Fintype V] {G : SimpleGraph V}
    (hr : Representable G) :
    ∃ w, Represents G (representationNumber G) w ∧
      w.length = Fintype.card V * representationNumber G ∧
      ∀ k u, Represents G k u → w.length ≤ u.length := by
  obtain ⟨w, hw⟩ := representationNumber_spec hr
  refine ⟨w, hw, uniform_length hw.2.1, ?_⟩
  intro k u hu
  rw [uniform_length hw.2.1, uniform_length hu.2.1]
  exact Nat.mul_le_mul_left _ (representationNumber_le ⟨u, hu⟩)


end Crown

/-!
# The explicit five-gap word

The alphabet is the disjoint union of the paired part `Fin k × Bool` and
the other vertex part `B`.  Boolean `false` labels x and `true` labels y.
The definitions below are literally the words W_i, D_i and their concatenation
from equations (2.3)--(2.4) of the Colbrook–Drysdale manuscript, with zero-based
indices. The construction adapts the method of Mozhui and Krishna, Section 2,
*On the conjecture of the representation number of bipartite graphs*
(arXiv:2506.01057v1), as developed in that manuscript.
-/

namespace Crown.Blocks

open scoped BigOperators

variable {k : ℕ} {B : Type*} [DecidableEq B]

abbrev Alphabet (k : ℕ) (B : Type*) := Sum (Fin k × Bool) B

-- Use the equality test chosen by `Crown.Uniform`, including on the sum type.
local instance : BEq (Alphabet k B) := ⟨fun a b => decide (a = b)⟩
local instance : LawfulBEq (Alphabet k B) where
  eq_of_beq := of_decide_eq_true
  rfl := of_decide_eq_self_eq_true _

def x (i : Fin k) : Alphabet k B := Sum.inl (i, false)
def y (i : Fin k) : Alphabet k B := Sum.inl (i, true)

def gap (rank : B → Fin 5) (π : List B) (j : Fin 5) : List (Alphabet k B) :=
  (π.filter fun b => rank b = j).map Sum.inr

def block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    List (Alphabet k B) :=
  gap (fun b => r b i) (π i) 0 ++ [x i] ++
  gap (fun b => r b i) (π i) 1 ++ [y i] ++
  gap (fun b => r b i) (π i) 2 ++ [x i] ++
  gap (fun b => r b i) (π i) 3 ++ [y i] ++
  gap (fun b => r b i) (π i) 4

def retained (i : Fin k) : List (Fin k) :=
  (List.finRange k).filter fun j => j ≠ i ∧ j ≠ finRotate k i

def separator (i : Fin k) : List (Alphabet k B) :=
  (retained i).map y ++ (retained i).map x

def word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) :
    List (Alphabet k B) :=
  (List.finRange k).flatMap fun i => block r π i ++ separator i

theorem count_gap_left (rank : B → Fin 5) (π : List B) (j : Fin 5)
    (a : Fin k × Bool) : (gap rank π j).count (Sum.inl a) = 0 := by
  simp [gap, List.count_eq_zero]

theorem count_gap_right (rank : B → Fin 5) (π : List B) (j : Fin 5) (b : B) :
    (gap rank π j : List (Alphabet k B)).count (Sum.inr b) =
      if rank b = j then π.count b else 0 := by
  rw [gap, List.count_map_of_injective _ Sum.inr Sum.inr_injective]
  by_cases h : rank b = j
  · simp [h]
  · simp [h, List.count_eq_zero]

theorem count_block_left (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i).count (Sum.inl (j, side)) = if j = i then 2 else 0 := by
  simp only [block, List.count_append, count_gap_left]
  by_cases h : j = i
  · subst j
    cases side <;> simp [x, y]
  · cases side <;> simp [x, y, h, Ne.symm h]

theorem count_block_right (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (b : B) : (block r π i).count (Sum.inr b) = (π i).count b := by
  have hb : r b i = 0 ∨ r b i = 1 ∨ r b i = 2 ∨ r b i = 3 ∨ r b i = 4 := by
    have hv := (r b i).isLt
    simp only [Fin.ext_iff]
    omega
  rcases hb with hb | hb | hb | hb | hb <;>
    simp [block, x, y, count_gap_right, hb]

theorem count_side_list (is : List (Fin k)) (a b : Bool) (j : Fin k) :
    (is.map (fun i => Sum.inl (i, a) : Fin k → Alphabet k B)).count (Sum.inl (j, b)) =
      if a = b then is.count j else 0 := by
  induction is with
  | nil => simp
  | cons i is ih =>
    cases a <;> cases b <;> simp [ih, List.count_cons]

theorem count_retained (i j : Fin k) :
    (retained i).count j = if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  simp only [retained]
  split_ifs with h
  · rw [List.count_filter (by simpa only [decide_eq_true_eq] using h), List.count_finRange]
  · apply List.count_eq_zero.mpr
    simpa only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] using h

theorem count_separator_left (i j : Fin k) (side : Bool) :
    (separator i : List (Alphabet k B)).count (Sum.inl (j, side)) =
      if j ≠ i ∧ j ≠ finRotate k i then 1 else 0 := by
  rw [separator, List.count_append]
  change ((retained i).map (fun j => Sum.inl (j, true) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) +
    ((retained i).map (fun j => Sum.inl (j, false) : Fin k → Alphabet k B)).count
      (Sum.inl (j, side)) = _
  rw [count_side_list, count_side_list]
  cases side <;> simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true,
    zero_add, add_zero, count_retained]

theorem count_separator_right (i : Fin k) (b : B) :
    (separator i : List (Alphabet k B)).count (Sum.inr b) = 0 := by
  simp [separator, x, y, List.count_eq_zero]

theorem rotate_ne (hk : 2 ≤ k) (i : Fin k) : finRotate k i ≠ i := by
  cases k with
  | zero => omega
  | succ n =>
    intro h
    have hv := congrArg Fin.val h
    rw [coe_finRotate] at hv
    split_ifs at hv with hi
    · simp [hi] at hv
      omega
    · omega

theorem count_block_separator_balance (hk : 2 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) :
    (block r π i ++ separator i).count (Sum.inl (j, side)) +
      (if j = finRotate k i then 1 else 0) = 1 + (if j = i then 1 else 0) := by
  have hi := rotate_ne hk i
  simp only [List.count_append, count_block_left, count_separator_left]
  by_cases hji : j = i <;> by_cases hjr : j = finRotate k i <;>
    simp_all

theorem count_word_eq_sum (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a : Alphabet k B) :
    (word r π).count a = ∑ i : Fin k, (block r π i ++ separator i).count a := by
  rw [word, List.count_flatMap, ← List.sum_toFinset _ (List.nodup_finRange k)]
  simp

/-- Each letter has exactly k occurrences in the displayed construction.
Uniformity already holds for k = 2; the representation proof requires k ≥ 3. -/
theorem word_uniform (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k))
    (π : Fin k → List B) (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) :
    Crown.Uniform k (word r π) := by
  intro a
  rw [count_word_eq_sum]
  cases a with
  | inr b =>
    have hc : ∀ i, (block r π i ++ separator i).count (Sum.inr b) = 1 := by
      intro i
      simp only [List.count_append, count_block_right, count_separator_right, Nat.add_zero]
      exact List.count_eq_one_of_mem (hπ i).1 ((hπ i).2 b)
    simp [hc]
  | inl a =>
    obtain ⟨j, side⟩ := a
    have hs := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl
      (fun i _ => count_block_separator_balance hk r π i j side)
    have hr : (∑ i : Fin k, if j = finRotate k i then 1 else 0) = 1 := by
      rw [Equiv.sum_comp (finRotate k) (fun i => if j = i then (1 : ℕ) else 0)]
      simp
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hr] at hs
    have hone : (∑ _i : Fin k, (1 : ℕ)) = k := by simp
    have hj : (∑ i : Fin k, if j = i then (1 : ℕ) else 0) = 1 := by simp
    rw [hone, hj] at hs
    omega

theorem restrictPair_cons (d : B) (l : List B) (b c : B) :
    Crown.restrictPair (d :: l) b c =
      if d = b ∨ d = c then d :: Crown.restrictPair l b c else Crown.restrictPair l b c := by
  simp [Crown.restrictPair, List.filter_cons]

theorem restrictPair_of_not_mem_left (l : List B) (b c : B) (hb : b ∉ l) :
    Crown.restrictPair l b c = l.filter (fun x => x = c) := by
  apply List.filter_congr
  intro d hd
  have hdb : d ≠ b := fun he => hb (he ▸ hd)
  simp [hdb]

/-- Restriction of a permutation to two distinct letters remembers their relative order. -/
theorem restrictPair_permutation (l : List B) (hn : l.Nodup) (b c : B)
    (hb : b ∈ l) (hc : c ∈ l) (hbc : b ≠ c) :
    Crown.restrictPair l b c = if l.idxOf b < l.idxOf c then [b, c] else [c, b] := by
  induction l with
  | nil => simp at hb
  | cons d l ih =>
    have hn' := List.nodup_cons.mp hn
    by_cases hdb : d = b
    · subst d
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hbc)
      have ht : Crown.restrictPair l b c = [c] := by
        rw [restrictPair_of_not_mem_left l b c hn'.1, List.filter_eq,
          List.count_eq_one_of_mem hn'.2 hcl]
        rfl
      simp [restrictPair_cons, ht, hbc]
    by_cases hdc : d = c
    · subst d
      have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left hbc
      have ht : Crown.restrictPair l b c = [b] := by
        rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left l c b hn'.1,
          List.filter_eq, List.count_eq_one_of_mem hn'.2 hbl]
        rfl
      simp [restrictPair_cons, ht, hbc.symm]
    · have hbl : b ∈ l := (List.mem_cons.mp hb).resolve_left (Ne.symm hdb)
      have hcl : c ∈ l := (List.mem_cons.mp hc).resolve_left (Ne.symm hdc)
      have hh := ih hn'.2 hbl hcl
      simpa [restrictPair_cons, Orders.Before, List.idxOf_cons, hdb, hdc,
        Ne.symm hdb, Ne.symm hdc] using hh

def buckets (rank : B → Fin 5) (l : List B) : List B :=
  l.filter (fun b => rank b = 0) ++ l.filter (fun b => rank b = 1) ++
    l.filter (fun b => rank b = 2) ++ l.filter (fun b => rank b = 3) ++
      l.filter (fun b => rank b = 4)

omit [DecidableEq B] in
/-- Nondecreasing ranks make the five rank classes consecutive subwords. -/
theorem buckets_eq (rank : B → Fin 5) (l : List B)
    (hs : l.Pairwise (fun b c => rank b ≤ rank c)) : buckets rank l = l := by
  induction l with
  | nil => simp [buckets]
  | cons d l ih =>
    obtain ⟨hd, hl⟩ := List.pairwise_cons.mp hs
    have hz : ∀ j : Fin 5, j < rank d → l.filter (fun b => rank b = j) = [] := by
      intro j hj
      apply List.filter_eq_nil_iff.mpr
      intro b hb he
      have he' : rank b = j := of_decide_eq_true he
      have hh := hd b hb
      rw [he'] at hh
      exact (not_le_of_gt hj) hh
    have hi := ih hl
    have hr : rank d = 0 ∨ rank d = 1 ∨ rank d = 2 ∨ rank d = 3 ∨ rank d = 4 := by
      have hv := (rank d).isLt
      simp only [Fin.ext_iff]
      omega
    conv_rhs => rw [← hi]
    rcases hr with hr | hr | hr | hr | hr <;>
      simp [buckets, hr, hz]

theorem pairwise_of_before (l : List B) (hn : l.Nodup) (rank : B → Fin 5)
    (hm : ∀ b c, Orders.Before l b c → rank b ≤ rank c) :
    l.Pairwise (fun b c => rank b ≤ rank c) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  apply hm
  simpa only [Orders.Before, hn.idxOf_getElem i hi, hn.idxOf_getElem j hj] using hij

def rightProjection (w : List (Alphabet k B)) : List B := w.filterMap Sum.getRight?

omit [DecidableEq B] in
theorem rightProjection_block (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (hs : (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (block r π i) = π i := by
  simpa [rightProjection, block, gap, x, y, List.filterMap_map, List.filterMap_cons,
    Sum.getRight?, Function.comp_def,
    buckets] using buckets_eq (fun b => r b i) (π i) hs

omit [DecidableEq B] in
theorem rightProjection_separator (i : Fin k) :
    rightProjection (separator i : List (Alphabet k B)) = [] := by
  simp [rightProjection, separator, x, y, List.filterMap_map, Function.comp_def]

omit [DecidableEq B] in
theorem rightProjection_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i)) :
    rightProjection (word r π) = (List.finRange k).flatMap π := by
  simp only [rightProjection, word, List.filterMap_flatMap]
  apply List.flatMap_congr
  intro i _
  change rightProjection (block r π i ++ separator i) = π i
  simp only [rightProjection, List.filterMap_append]
  change rightProjection (block r π i) ++ rightProjection (separator i) = π i
  rw [rightProjection_block r π i (hs i), rightProjection_separator, List.append_nil]

theorem restrictPair_rightProjection (w : List (Alphabet k B)) (b c : B) :
    Crown.restrictPair w (Sum.inr b) (Sum.inr c) =
      (Crown.restrictPair (rightProjection w) b c).map Sum.inr := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | inl a => simpa [Crown.restrictPair, rightProjection, List.filterMap_cons] using ih
    | inr a =>
      by_cases h : a = b ∨ a = c <;>
        simp [Crown.restrictPair, rightProjection, h] at ih ⊢ <;> exact ih

omit [DecidableEq B] in
theorem block_infix_word (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : block r π i <:+: word r π := by
  obtain ⟨as, bs, he⟩ := List.mem_iff_append.mp (List.mem_finRange i)
  refine ⟨as.flatMap (fun j => block r π j ++ separator j),
    separator i ++ bs.flatMap (fun j => block r π j ++ separator j), ?_⟩
  simp [word, he, List.flatMap_append, List.append_assoc]

theorem restrict_gap_left_pair (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a b : Fin k × Bool) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inl b) = [] := by
  simp [Crown.restrictPair, gap, List.filter_map, Function.comp_def]

theorem different_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (s t : Bool) (hij : i ≠ j) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, s)) (Sum.inl (j, t)) := by
  have hr : Crown.restrictPair (block r π i) (Sum.inl (i, s)) (Sum.inl (j, t)) =
      [Sum.inl (i, s), Sum.inl (i, s)] := by
    simp only [block, Crown.restrictPair_append, restrict_gap_left_pair]
    cases s <;> cases t <;>
      simp [Crown.restrictPair, x, y, hij]
  apply Crown.not_alternates_of_repeat (x := Sum.inl (i, s))
  rw [← hr]
  exact List.IsInfix.filter _ (block_infix_word r π i)

def pairChunk (b c : B) (t : Bool) : List B := if t then [b, c] else [c, b]

omit [DecidableEq B] in
theorem pairChunk_front_eq (b c : B) (s t : Bool) (w : List B)
    (hc : (pairChunk b c s ++ pairChunk b c t ++ w).IsChain (· ≠ ·)) : s = t := by
  cases s <;> cases t <;> first | rfl | simp [pairChunk, List.isChain_cons_cons] at hc

omit [DecidableEq B] in
theorem pairChunks_same_head (b c : B) (t : Bool) (ts : List Bool)
    (hc : (pairChunk b c t ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·)) :
    ∀ u ∈ ts, u = t := by
  induction ts generalizing t with
  | nil => simp
  | cons s ts ih =>
    have he : t = s := pairChunk_front_eq b c t s (ts.flatMap (pairChunk b c))
      (by simpa only [List.flatMap_cons, List.append_assoc] using hc)
    have ht : (pairChunk b c s ++ ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
      cases t <;> exact hc.tail.tail
    intro u hu
    rcases List.mem_cons.mp hu with hus | hu
    · exact hus.trans he.symm
    · exact (ih s ht u hu).trans he.symm

omit [DecidableEq B] in
theorem pairChunks_nonchain (b c : B) (ts : List Bool)
    (hf : false ∈ ts) (ht : true ∈ ts) :
    ¬ (ts.flatMap (pairChunk b c)).IsChain (· ≠ ·) := by
  intro hc
  cases ts with
  | nil => simp at hf
  | cons s ts =>
    have hh := pairChunks_same_head b c s ts hc
    cases s with
    | false => exact Bool.noConfusion (hh true (by simpa using ht))
    | true => exact Bool.noConfusion (hh false (by simpa using hf))

theorem permutations_nonedge (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i) (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates ((List.finRange k).flatMap π) b c := by
  let ts : List Bool := (List.finRange k).map fun i => decide ((π i).idxOf b < (π i).idxOf c)
  have hrestrict : Crown.restrictPair ((List.finRange k).flatMap π) b c =
      ts.flatMap (pairChunk b c) := by
    simp only [Crown.restrictPair, List.filter_flatMap, ts, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    simpa only [Crown.restrictPair, pairChunk, decide_eq_true_eq] using
      restrictPair_permutation (π i) (hπ i).1 b c ((hπ i).2 b) ((hπ i).2 c) hbc
  have htrue : true ∈ ts := by
    obtain ⟨i, hi⟩ := hf
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_true hi⟩
  have hfalse : false ∈ ts := by
    obtain ⟨i, hi⟩ := hr
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, decide_eq_false (not_lt_of_gt hi)⟩
  unfold Crown.Alternates
  rw [hrestrict]
  exact pairChunks_nonchain b c ts hfalse htrue

theorem right_pair_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (b c : B) (hbc : b ≠ c)
    (hf : ∃ i, Orders.Before (π i) b c) (hr : ∃ i, Orders.Before (π i) c b) :
    ¬ Crown.Alternates (word r π) (Sum.inr b) (Sum.inr c) := by
  have hs : ∀ i, (π i).Pairwise (fun b c => r b i ≤ r c i) :=
    fun i => pairwise_of_before (π i) (hπ i).1 (fun b => r b i) (hm i)
  unfold Crown.Alternates
  rw [restrictPair_rightProjection, rightProjection_word r π hs, List.isChain_map]
  simpa only [Sum.inr.injEq, ne_eq, Crown.Alternates] using permutations_nonedge π hπ b c hbc hf hr

theorem restrict_block_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) : Crown.restrictPair (block r π j) (x i) (y i) =
      if j = i then [x i, y i, x i, y i] else [] := by
  simp only [block, x, y, Crown.restrictPair_append, restrict_gap_left_pair]
  by_cases h : j = i
  · subst j
    simp [Crown.restrictPair]
  · simp [Crown.restrictPair, h]

theorem restrict_side_list (js : List (Fin k)) (side : Bool) (i : Fin k) :
    Crown.restrictPair (js.map (fun j => Sum.inl (j, side) : Fin k → Alphabet k B))
      (x i) (y i) = List.replicate (js.count i) (Sum.inl (i, side)) := by
  cases side <;>
    simp [Crown.restrictPair, x, y, List.filter_map, Function.comp_def,
      List.filter_eq, List.map_replicate]

theorem restrict_separator_same_pair (i j : Fin k) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (x i) (y i) =
      if i ≠ j ∧ i ≠ finRotate k j then [y i, x i] else [] := by
  rw [separator, Crown.restrictPair_append]
  change Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, true))) (x i) (y i) ++
    Crown.restrictPair ((retained j).map (fun j => Sum.inl (j, false))) (x i) (y i) = _
  rw [restrict_side_list, restrict_side_list, count_retained]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, x, y, -finRotate_apply]

def pairTokens (i j : Fin k) : List Bool :=
  (if j = i then [true, true] else []) ++
    if i ≠ j ∧ i ≠ finRotate k j then [false] else []

theorem restrict_word_same_pair (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) : Crown.restrictPair (word r π) (x i) (y i) =
      ((List.finRange k).flatMap (pairTokens i)).flatMap (pairChunk (x i : Alphabet k B) (y i)) := by
  simp only [word, Crown.restrictPair, List.filter_flatMap, List.flatMap_assoc]
  apply List.flatMap_congr
  intro j _
  change Crown.restrictPair (block r π j ++ separator j) (x i) (y i) = _
  rw [Crown.restrictPair_append, restrict_block_same_pair, restrict_separator_same_pair]
  by_cases hj : j = i <;> by_cases hi : i ≠ j ∧ i ≠ finRotate k j <;>
    simp [pairTokens, pairChunk, hj, hi, -finRotate_apply]

theorem coordinate_avoiding_two (hk : 3 ≤ k) (a b : Fin k) :
    ∃ i : Fin k, i ≠ a ∧ i ≠ b := by
  classical
  apply Classical.byContradiction
  intro hn
  have h : ∀ i : Fin k, i = a ∨ i = b := by
    intro i
    by_cases ha : i = a
    · exact Or.inl ha
    exact Or.inr (Classical.byContradiction (fun hb => hn ⟨i, ha, hb⟩))
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  have h2 := h ⟨2, by omega⟩
  simp only [Fin.ext_iff] at h0 h1 h2
  omega

theorem same_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B) (i : Fin k) :
    ¬ Crown.Alternates (word r π) (x i) (y i) := by
  have ht : true ∈ (List.finRange k).flatMap (pairTokens i) := by
    exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, by simp [pairTokens]⟩
  have hf : false ∈ (List.finRange k).flatMap (pairTokens i) := by
    obtain ⟨j, hji, hjr⟩ := coordinate_avoiding_two hk i ((finRotate k).symm i)
    have hir : i ≠ finRotate k j := by
      intro he
      apply hjr
      rw [he, Equiv.symm_apply_apply]
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      by simp [pairTokens, hji, Ne.symm hji, hir, -finRotate_apply]⟩
  unfold Crown.Alternates
  rw [restrict_word_same_pair]
  exact pairChunks_nonchain (x i) (y i) _ hf ht

def RankAdjacent (q : Fin 5) (side : Bool) : Prop :=
  if side then q = 2 ∨ q = 3 else q = 1 ∨ q = 2

def beforeCount (q : Fin 5) (side : Bool) : ℕ :=
  (q.val + if side then 0 else 1) / 2

def crossLocal (q : Fin 5) (side : Bool) (a b : Alphabet k B) : List (Alphabet k B) :=
  List.replicate (beforeCount q side) a ++ [b] ++
    List.replicate (2 - beforeCount q side) a

theorem rank_cases (q : Fin 5) : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by
  have hq := q.isLt
  simp only [Fin.ext_iff]
  omega

omit [DecidableEq B] in
theorem crossLocal_edge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : RankAdjacent q side) : crossLocal q side a b = [a, b, a] := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount] at h ⊢

omit [DecidableEq B] in
theorem crossLocal_nonedge (q : Fin 5) (side : Bool) (a b : Alphabet k B)
    (h : ¬ RankAdjacent q side) : ¬ (crossLocal q side a b).IsChain (· ≠ ·) := by
  rcases rank_cases q with hq | hq | hq | hq | hq <;> subst q <;> cases side <;>
    simp [RankAdjacent, crossLocal, beforeCount, List.isChain_cons_cons] at h ⊢

theorem restrict_gap_cross (rank : B → Fin 5) (π : List B) (q : Fin 5)
    (a : Fin k × Bool) (b : B) (hb : π.count b = 1) :
    Crown.restrictPair (gap rank π q) (Sum.inl a) (Sum.inr b) =
      if rank b = q then [Sum.inr b] else [] := by
  rw [restrictPair_of_not_mem_left _ _ _ (by simp [gap]), List.filter_eq, count_gap_right]
  by_cases h : rank b = q <;> simp [h, hb]

theorem restrict_block_cross (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1) :
    Crown.restrictPair (block r π j) (Sum.inl (i, side)) (Sum.inr b) =
      if j = i then crossLocal (r b i) side (Sum.inl (i, side)) (Sum.inr b)
      else [Sum.inr b] := by
  simp only [block, Crown.restrictPair_append, restrict_gap_cross _ _ _ _ _ hb]
  by_cases hji : j = i
  · subst j
    rcases rank_cases (r b i) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, crossLocal, beforeCount]
  · rcases rank_cases (r b j) with hq | hq | hq | hq | hq <;> cases side <;>
      simp [Crown.restrictPair, x, y, hq, hji]

theorem restrict_separator_cross (i j : Fin k) (side : Bool) (b : B) :
    Crown.restrictPair (separator j : List (Alphabet k B)) (Sum.inl (i, side)) (Sum.inr b) =
      if i ≠ j ∧ i ≠ finRotate k j then [Sum.inl (i, side)] else [] := by
  rw [Crown.restrictPair_comm, restrictPair_of_not_mem_left _ _ _
    (by simp [separator, x, y]), List.filter_eq, count_separator_left]
  by_cases h : i ≠ j ∧ i ≠ finRotate k j <;> simp [h, -finRotate_apply]

theorem cross_nonedge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : (π i).count b = 1)
    (hn : ¬ RankAdjacent (r b i) side) :
    ¬ Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  intro hc
  have hi := List.IsInfix.filter
    (fun a => decide (a = Sum.inl (i, side) ∨ a = Sum.inr b)) (block_infix_word r π i)
  have hlocal := Crown.isChain_of_sublist_append hc hi
  change (Crown.restrictPair (block r π i) (Sum.inl (i, side)) (Sum.inr b)).IsChain (· ≠ ·) at hlocal
  rw [restrict_block_cross r π i i side b hb, if_pos rfl] at hlocal
  exact crossLocal_nonedge (r b i) side (Sum.inl (i, side)) (Sum.inr b) hn hlocal

def edgeCell (a b : Alphabet k B) (i j : Fin k) : List (Alphabet k B) :=
  if j = i then [a, b, a] else if i = finRotate k j then [b] else [b, a]

omit [DecidableEq B] in
theorem edgeCell_nonempty (a b : Alphabet k B) (i j : Fin k) : edgeCell a b i j ≠ [] := by
  unfold edgeCell
  split_ifs <;> simp

omit [DecidableEq B] in
theorem edgeCell_chain (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    (edgeCell a b i j).IsChain (· ≠ ·) := by
  unfold edgeCell
  split_ifs <;> simp [List.isChain_cons_cons, hab, Ne.symm hab]

omit [DecidableEq B] in
theorem edgeCell_boundary (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i j : Fin k) :
    ∀ u ∈ (edgeCell a b i j).getLast?, ∀ v ∈ (edgeCell a b i (finRotate k j)).head?, u ≠ v := by
  by_cases hji : j = i
  · subst j
    have hi := rotate_ne hk i
    simp only [edgeCell, if_neg hi]
    split_ifs <;> simp [hab]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := Ne.symm (rotate_ne hk j)
      simp [edgeCell, hir, hjr, Ne.symm hab, -finRotate_apply]
    · simp only [edgeCell, if_neg hji, if_neg hir, if_neg (Ne.symm hir)]
      split_ifs <;> simp [hab]

theorem finRange_successor_chain (k : ℕ) :
    (List.finRange k).IsChain (fun i j => j = finRotate k i) := by
  apply List.isChain_iff_getElem.mpr
  intro n hn
  simp only [List.length_finRange] at hn
  simp only [List.getElem_finRange]
  cases k with
  | zero => omega
  | succ m => exact (finRotate_of_lt (by omega : n < m)).symm

omit [DecidableEq B] in
theorem edgeCells_chain (hk : 2 ≤ k) (a b : Alphabet k B) (hab : a ≠ b) (i : Fin k) :
    ((List.finRange k).flatMap (edgeCell a b i)).IsChain (· ≠ ·) := by
  rw [List.flatMap_def]
  apply (List.isChain_flatten ?_).mpr
  · refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact edgeCell_chain a b hab i j
    · rw [List.isChain_map]
      apply (finRange_successor_chain k).imp
      intro j l he
      subst l
      exact edgeCell_boundary hk a b hab i j
  · intro he
    obtain ⟨j, _, hj⟩ := List.mem_map.mp he
    exact edgeCell_nonempty a b i j hj

theorem restrict_cell_edge (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i j : Fin k) (side : Bool) (b : B) (hb : (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.restrictPair (block r π j ++ separator j) (Sum.inl (i, side)) (Sum.inr b) =
      edgeCell (Sum.inl (i, side)) (Sum.inr b) i j := by
  rw [Crown.restrictPair_append, restrict_block_cross r π i j side b hb,
    restrict_separator_cross]
  by_cases hji : j = i
  · subst j
    simp [edgeCell, crossLocal_edge _ _ _ _ he]
  · by_cases hir : i = finRotate k j
    · have hjr : j ≠ finRotate k j := fun hh => hji (hh.trans hir.symm)
      simp [edgeCell, hir, hjr, -finRotate_apply]
    · simp [edgeCell, hji, Ne.symm hji, hir, -finRotate_apply]

theorem cross_edge (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1)
    (he : RankAdjacent (r b i) side) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) := by
  have hw : Crown.restrictPair (word r π) (Sum.inl (i, side)) (Sum.inr b) =
      (List.finRange k).flatMap (edgeCell (Sum.inl (i, side)) (Sum.inr b) i) := by
    simp only [word, Crown.restrictPair, List.filter_flatMap]
    apply List.flatMap_congr
    intro j _
    exact restrict_cell_edge r π i j side b (hb j) he
  unfold Crown.Alternates
  rw [hw]
  exact edgeCells_chain hk _ _ (by simp) i

theorem cross_iff (hk : 2 ≤ k) (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (i : Fin k) (side : Bool) (b : B) (hb : ∀ j, (π j).count b = 1) :
    Crown.Alternates (word r π) (Sum.inl (i, side)) (Sum.inr b) ↔ RankAdjacent (r b i) side := by
  constructor
  · intro ha
    exact Classical.byContradiction (fun hn => cross_nonedge r π i side b (hb i) hn ha)
  · exact cross_edge hk r π i side b hb

theorem left_pair_nonedge (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (a b : Fin k × Bool) (hab : a ≠ b) :
    ¬ Crown.Alternates (word r π) (Sum.inl a) (Sum.inl b) := by
  obtain ⟨i, s⟩ := a
  obtain ⟨j, t⟩ := b
  by_cases hij : i = j
  · subst j
    cases s <;> cases t
    · exact False.elim (hab rfl)
    · exact same_pair_nonedge hk r π i
    · rw [Crown.alternates_comm]
      exact same_pair_nonedge hk r π i
    · exact False.elim (hab rfl)
  · exact different_pair_nonedge r π i j s t hij

def rankGraph (r : B → Ranks.CompletedRow (Fin k)) : SimpleGraph (Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => RankAdjacent (r b p.1) p.2
    | Sum.inr b, Sum.inl p => RankAdjacent (r b p.1) p.2
    | _, _ => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

/-- L06--L07: the explicit construction represents the graph prescribed by
the completed ranks, and has exactly k occurrences of every vertex. -/
theorem word_represents_rankGraph (hk : 3 ≤ k)
    (r : B → Ranks.CompletedRow (Fin k)) (π : Fin k → List B)
    (hπ : ∀ i, (π i).Nodup ∧ ∀ b, b ∈ π i)
    (hm : ∀ i b c, Orders.Before (π i) b c → r b i ≤ r c i)
    (ho : ∀ b c, b ≠ c → (∃ i, Orders.Before (π i) b c) ∧
      (∃ i, Orders.Before (π i) c b)) :
    Crown.Represents (rankGraph r) k (word r π) := by
  have hk2 : 2 ≤ k := by omega
  have hc : ∀ b j, (π j).count b = 1 :=
    fun b j => List.count_eq_one_of_mem (hπ j).1 ((hπ j).2 b)
  refine ⟨by omega, word_uniform hk2 r π hπ, ?_⟩
  intro a b hab
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have hn := left_pair_nonedge hk r π a b (fun he => hab (congrArg Sum.inl he))
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩
    | inr b => exact (cross_iff hk2 r π a.1 a.2 b (hc b)).symm
  | inr a =>
    cases b with
    | inl b =>
      rw [Crown.alternates_comm]
      exact (cross_iff hk2 r π b.1 b.2 a (hc a)).symm
    | inr b =>
      have hab' : a ≠ b := fun he => hab (congrArg Sum.inr he)
      have hn := right_pair_nonedge r π hπ hm a b hab' (ho a b hab').1 (ho a b hab').2
      exact ⟨False.elim, fun ha => False.elim (hn ha)⟩

/-- The graph of an initial rank table. Choosing zero for stars specifies
its adjacency only; it makes no assertion that this completion is feasible. -/
def initialRankGraph (rows : B → Ranks.InitialRow (Fin k)) : SimpleGraph (Alphabet k B) :=
  rankGraph (fun b => Ranks.complete (rows b) false)

theorem completion_preserves_adjacency (ρ : Ranks.InitialRow (Fin k))
    (r : Ranks.CompletedRow (Fin k)) (hr : Ranks.Completes ρ r) (i : Fin k) (side : Bool) :
    RankAdjacent (r i) side ↔ RankAdjacent (Ranks.complete ρ false i) side := by
  cases hi : ρ i with
  | none =>
    have he : r i = 0 ∨ r i = 4 := by simpa [hi] using hr i
    rcases he with he | he <;> cases side <;>
      simp [RankAdjacent, Ranks.complete, Ranks.completeEntry, hi, he]
  | some u =>
    have he : r i = Ranks.prescribed u := by simpa [hi] using hr i
    simp [Ranks.complete, Ranks.completeEntry, hi, he]

theorem completion_graph_eq (rows : B → Ranks.InitialRow (Fin k))
    (r : B → Ranks.CompletedRow (Fin k)) (hr : ∀ b, Ranks.Completes (rows b) (r b)) :
    rankGraph r = initialRankGraph rows := by
  apply SimpleGraph.ext
  funext a b
  apply propext
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact completion_preserves_adjacency (rows b) (r b) (hr b) a.1 a.2
  | inr a =>
    cases b with
    | inl b => exact completion_preserves_adjacency (rows a) (r a) (hr a) b.1 b.2
    | inr b => rfl

/-- A feasible oriented rank table gives a genuine k-uniform graph representation.
The vertex type contains every paired endpoint and every row label, including
distinct labels with identical rows. -/
theorem feasible_representable [Fintype B] (hk : 3 ≤ k)
    (rows : B → Ranks.InitialRow (Fin k)) (hf : Ranks.Feasible rows) :
    Crown.KRepresentable (initialRankGraph rows) k := by
  obtain ⟨r, π, hr, hπ, hm, ho⟩ := Orders.feasible_coordinate_orders (by omega : 2 ≤ k) rows hf
  rw [← completion_graph_eq rows r hr]
  exact ⟨word r π, word_represents_rankGraph hk r π hπ hm ho⟩


end Crown.Blocks

/-!
# Balanced bipartite graphs with at least sixteen vertices in each part

The raw adjacency bits remain unrestricted. The orientation supplied by
`Crown.Orientations` exchanges the two endpoints of selected pairs; the
explicit equivalence below transports the constructed word back to the
original graph. Thus no feasibility assumption occurs in the conclusion.
-/

namespace Crown.BalancedLarge

variable {k : ℕ} {B : Type*}

def bit (p : Bool × Bool) (side : Bool) : Bool := if side then p.2 else p.1

def rawGraph (N : B → Orientations.NeighbourRow (Fin k)) :
    SimpleGraph (Blocks.Alphabet k B) where
  Adj a b := match a, b with
    | Sum.inl p, Sum.inr b => bit (N b p.1) p.2 = true
    | Sum.inr b, Sum.inl p => bit (N b p.1) p.2 = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

def endpointSwap (o : Fin k → Bool) : (Fin k × Bool) ≃ (Fin k × Bool) where
  toFun p := (p.1, xor p.2 (o p.1))
  invFun p := (p.1, xor p.2 (o p.1))
  left_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]
  right_inv := by rintro ⟨i, s⟩; cases s <;> cases h : o i <;> simp [h]

def alphabetSwap (o : Fin k → Bool) : Blocks.Alphabet k B ≃ Blocks.Alphabet k B :=
  Equiv.sumCongr (endpointSwap o) (Equiv.refl B)

theorem entry_adjacent : ∀ p : Bool × Bool, ∀ o s : Bool,
    Blocks.RankAdjacent (Ranks.completeEntry (Orientations.entry p o) false) s ↔
      bit p (xor s o) = true := by
  rintro ⟨a, b⟩ o s
  cases a <;> cases b <;> cases o <;> cases s <;>
    simp [Blocks.RankAdjacent, Ranks.completeEntry, Ranks.prescribed, Orientations.entry, bit]

theorem swap_adj (N : B → Orientations.NeighbourRow (Fin k)) (o : Fin k → Bool)
    (a b : Blocks.Alphabet k B) :
    (rawGraph N).Adj (alphabetSwap o a) (alphabetSwap o b) ↔
      (Blocks.initialRankGraph (fun b => Orientations.row (N b) o)).Adj a b := by
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => exact (entry_adjacent (N b a.1) (o a.1) a.2).symm
  | inr a =>
    cases b with
    | inl b => exact (entry_adjacent (N a b.1) (o b.1) b.2).symm
    | inr b => rfl

/-- P03 followed by the full block construction: every unrestricted
2k-row adjacency table has a k-uniform representative for k≥8. -/
theorem raw_representable (k : ℕ) (hk : 8 ≤ k)
    (N : Fin (2 * k) → Orientations.NeighbourRow (Fin k)) :
    Crown.KRepresentable (rawGraph N) k := by
  obtain ⟨o, ho⟩ := Orientations.exists_feasible_orientation k hk N
  obtain ⟨w, hw⟩ := Blocks.feasible_representable (by omega : 3 ≤ k)
    (fun b => Orientations.row (N b) o) ho
  exact ⟨w.map (alphabetSwap o), Crown.represents_equiv (alphabetSwap o) (swap_adj N o) hw⟩

/-- A bipartite graph with arbitrary Boolean adjacency matrix. -/
def matrixGraph {A B : Type*} (M : A → B → Bool) : SimpleGraph (A ⊕ B) where
  Adj a b := match a, b with
    | Sum.inl a, Sum.inr b => M a b = true
    | Sum.inr b, Sum.inl a => M a b = true
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> exact id⟩
  loopless := ⟨by intro a; cases a <;> simp⟩

noncomputable def pairEquiv (k : ℕ) : (Fin k × Bool) ≃ Fin (2 * k) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

/-- Every bipartite graph with two labelled parts of size 2k is
k-representable when k≥8. No condition is imposed on its adjacency matrix. -/
theorem matrix_representable (k : ℕ) (hk : 8 ≤ k)
    (M : Fin (2 * k) → Fin (2 * k) → Bool) :
    Crown.KRepresentable (matrixGraph M) k := by
  let N : Fin (2 * k) → Orientations.NeighbourRow (Fin k) :=
    fun b i => (M (pairEquiv k (i, false)) b, M (pairEquiv k (i, true)) b)
  let e := Equiv.sumCongr (pairEquiv k) (Equiv.refl (Fin (2 * k)))
  obtain ⟨w, hw⟩ := raw_representable k hk N
  refine ⟨w.map e, Crown.represents_equiv e ?_ hw⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.BalancedLarge

/-! Transport of the block construction along an arbitrary pairing of one
part of a bipartite graph. The feasibility hypothesis is explicit here;
the counting and certificate arguments supply it in the applications. -/

namespace Crown.PairingWords

open Crown.BalancedLarge

variable {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B] {k : ℕ}

def neighbours (p : (Fin k × Bool) ≃ A) (M : A → B → Bool) :
    B → Orientations.NeighbourRow (Fin k) :=
  fun b i => (M (p (i, false)) b, M (p (i, true)) b)

theorem of_feasible (hk : 3 ≤ k) (p : (Fin k × Bool) ≃ A)
    (M : A → B → Bool)
    (h : Ranks.Feasible (fun b => Orientations.row (neighbours p M b) (fun _ => false))) :
    KRepresentable (matrixGraph M) k := by
  classical
  obtain ⟨w, hw⟩ := Blocks.feasible_representable hk _ h
  have hr : KRepresentable (rawGraph (neighbours p M)) k :=
    ⟨w.map (alphabetSwap (fun _ => false)),
      represents_equiv (alphabetSwap (fun _ => false))
        (swap_adj (neighbours p M) (fun _ => false)) hw⟩
  obtain ⟨v, hv⟩ := hr
  let e := Equiv.sumCongr p (Equiv.refl B)
  refine ⟨v.map e, represents_equiv e ?_ hv⟩
  intro a b
  cases a with
  | inl a =>
    cases b with
    | inl b => rfl
    | inr b => cases a with | mk i s => cases s <;> rfl
  | inr a =>
    cases b with
    | inl b => cases b with | mk i s => cases s <;> rfl
    | inr b => rfl


end Crown.PairingWords

section MatchingSection
noncomputable local instance (priority := 10) classicalPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

open scoped BigOperators

namespace Crown.Matchings

abbrev FirstSets (k : ℕ) := {s : Finset (Fin (2 * k)) // s.card = k}
abbrev First {k : ℕ} (s : FirstSets k) := {v : Fin (2 * k) // v ∈ s.val}
abbrev Second {k : ℕ} (s : FirstSets k) := {v : Fin (2 * k) // v ∉ s.val}
abbrev OrientedPairing (k : ℕ) := Σ s : FirstSets k, First s ≃ Second s

/-- The same oriented pairing model on any finite vertex type. The
bijection itself forces the two endpoint sets to have equal cardinality. -/
abbrev PairingOn (V : Type*) [DecidableEq V] :=
  Σ s : Finset V, {v : V // v ∈ s} ≃ {v : V // v ∉ s}

def relabel {V W : Type*} [DecidableEq V] [DecidableEq W] (e : V ≃ W) :
    PairingOn V ≃ PairingOn W :=
  Equiv.sigmaCongr e.finsetCongr (fun s => Equiv.equivCongr
    (Equiv.subtypeEquiv e (by intro v; simp))
    (Equiv.subtypeEquiv e (by intro v; simp)))

theorem pairingOn_half_card (k : ℕ) (p : PairingOn (Fin (2 * k))) : p.1.card = k := by
  have h := Fintype.card_congr p.2
  simp only [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] at h
  omega

def constrainedEquiv (k : ℕ) : OrientedPairing k ≃ PairingOn (Fin (2 * k)) where
  toFun p := ⟨p.1.val, p.2⟩
  invFun p := ⟨⟨p.1, pairingOn_half_card k p⟩, p.2⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

theorem card_firstSets (k : ℕ) : Fintype.card (FirstSets k) = Nat.choose (2 * k) k := by
  simp [FirstSets]

theorem card_first {k : ℕ} (s : FirstSets k) : Fintype.card (First s) = k := by
  simpa using s.property

theorem card_second {k : ℕ} (s : FirstSets k) : Fintype.card (Second s) = k := by
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_fin, card_first]
  omega

noncomputable def firstCoordinates {k : ℕ} (s : FirstSets k) : Fin k ≃ First s :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_first])

/-- An explicit coordinate presentation of the unordered pairs. -/
noncomputable def coordinates {k : ℕ} (p : OrientedPairing k) : Fin k × Bool ≃ Fin (2 * k) :=
  ((Equiv.prodComm (Fin k) Bool).trans (Equiv.boolProdEquivSum (Fin k))).trans
    ((Equiv.sumCongr (firstCoordinates p.1) ((firstCoordinates p.1).trans p.2)).trans
      (Equiv.sumCompl (fun v : Fin (2 * k) => v ∈ p.1.val)))

theorem coordinates_first {k : ℕ} (p : OrientedPairing k) (i : Fin k) :
    coordinates p (i, false) = (firstCoordinates p.1 i).val := rfl

theorem coordinates_second {k : ℕ} (p : OrientedPairing k) (i : Fin k) :
    coordinates p (i, true) = (p.2 (firstCoordinates p.1 i)).val := rfl

theorem coordinates_first_mem {k : ℕ} (p : OrientedPairing k) (i : Fin k) :
    coordinates p (i, false) ∈ p.1.val := (firstCoordinates p.1 i).property

theorem coordinates_second_not_mem {k : ℕ} (p : OrientedPairing k) (i : Fin k) :
    coordinates p (i, true) ∉ p.1.val := (p.2 (firstCoordinates p.1 i)).property

theorem coordinates_pair_distinct {k : ℕ} (p : OrientedPairing k) (i : Fin k) :
    coordinates p (i, false) ≠ coordinates p (i, true) := by
  intro heq
  have h := (coordinates p).injective heq
  cases Prod.mk.inj h |>.2

/-- The pairs cover the entire vertex set, with unique pair and endpoint
coordinates. This includes k=0, when both sides of the equivalence are empty. -/
theorem coordinates_coverage {k : ℕ} (p : OrientedPairing k) (v : Fin (2 * k)) :
    ∃! q : Fin k × Bool, coordinates p q = v :=
  (coordinates p).bijective.existsUnique v

theorem card_pairing_fiber {k : ℕ} (s : FirstSets k) :
    Fintype.card (First s ≃ Second s) = k.factorial := by
  let e : First s ≃ Second s := Fintype.equivOfCardEq (by rw [card_first, card_second])
  rw [Fintype.card_equiv e, card_first]

theorem choose_mul_factorial_eq_Q (k : ℕ) :
    Nat.choose (2 * k) k * k.factorial = Arithmetic.Q k := by
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  have he : 2 * k - k = k := by omega
  rw [he] at h
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
  exact h.trans (Arithmetic.Q_mul_factorial k).symm

/-- P04: exact cardinality of the oriented, unordered pairing sample space. -/
theorem card_orientedPairing (k : ℕ) : Fintype.card (OrientedPairing k) = Arithmetic.Q k := by
  calc
    Fintype.card (OrientedPairing k) = ∑ s : FirstSets k, k.factorial := by
      rw [Fintype.card_sigma]
      exact Finset.sum_congr rfl (fun s _ => card_pairing_fiber s)
    _ = Nat.choose (2 * k) k * k.factorial := by simp
    _ = Arithmetic.Q k := choose_mul_factorial_eq_Q k

theorem card_pairingOn {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ)
    (hV : Fintype.card V = 2 * k) : Fintype.card (PairingOn V) = Arithmetic.Q k := by
  let e : V ≃ Fin (2 * k) := Fintype.equivOfCardEq (by simpa using hV)
  calc
    Fintype.card (PairingOn V) = Fintype.card (PairingOn (Fin (2 * k))) :=
      Fintype.card_congr (relabel e)
    _ = Fintype.card (OrientedPairing k) := Fintype.card_congr (constrainedEquiv k).symm
    _ = Arithmetic.Q k := card_orientedPairing k

/-- Fixing the first-endpoint set leaves exactly the bijection as free data. -/
def firstSetFiberEquiv {k : ℕ} (s : FirstSets k) :
    {p : OrientedPairing k // p.1 = s} ≃ (First s ≃ Second s) where
  toFun p := by
    rcases p with ⟨⟨t, e⟩, h⟩
    cases h
    exact e
  invFun e := ⟨⟨s, e⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨t, e⟩, h⟩
    cases h
    rfl
  right_inv := by intro e; rfl

theorem card_firstSetFiber {k : ℕ} (s : FirstSets k) :
    Fintype.card {p : OrientedPairing k // p.1 = s} = k.factorial := by
  rw [Fintype.card_congr (firstSetFiberEquiv s), card_pairing_fiber]

/-- Rearranging the data of an event determined only by its first endpoints. -/
def selectedFirstSetsEquiv {k : ℕ} (T : Finset (FirstSets k)) :
    {p : OrientedPairing k // p.1 ∈ T} ≃
      (Σ s : {s : FirstSets k // s ∈ T}, First s.val ≃ Second s.val) where
  toFun p := ⟨⟨p.val.1, p.property⟩, p.val.2⟩
  invFun q := ⟨⟨q.1.val, q.2⟩, q.1.property⟩
  left_inv := by intro p; rfl
  right_inv := by intro q; rfl

/-- Exact uniformity of the first-endpoint sets in the pairing sample space.
This supplies the conditional uniformity calculation needed in P15 after
the specified central pair has been deleted. -/
theorem card_selectedFirstSets {k : ℕ} (T : Finset (FirstSets k)) :
    Fintype.card {p : OrientedPairing k // p.1 ∈ T} = T.card * k.factorial := by
  rw [Fintype.card_congr (selectedFirstSetsEquiv T), Fintype.card_sigma]
  simp_rw [card_pairing_fiber]
  simp

theorem card_selectedFirstSets_le_two {k : ℕ} (T : Finset (FirstSets k)) (hT : T.card ≤ 2) :
    Fintype.card {p : OrientedPairing k // p.1 ∈ T} ≤ 2 * k.factorial := by
  rw [card_selectedFirstSets]
  exact Nat.mul_le_mul_right _ hT

/-- Removing a prescribed image from a bijection. -/
def deleteImage {A B : Type*} (a : A) (b : B) (e : A ≃ B) (he : e a = b) :
    {x : A // x ≠ a} ≃ {y : B // y ≠ b} :=
  Equiv.subtypeEquiv e (by intro x; rw [← he, e.injective.ne_iff])

/-- Reinserting the prescribed image gives a bijection on the full types. -/
def insertImage {A B : Type*} [DecidableEq A] [DecidableEq B] (a : A) (b : B)
    (e : {x : A // x ≠ a} ≃ {y : B // y ≠ b}) : A ≃ B where
  toFun x := if h : x = a then b else (e ⟨x, h⟩).val
  invFun y := if h : y = b then a else (e.symm ⟨y, h⟩).val
  left_inv x := by
    by_cases h : x = a
    · simp [h]
    · simp [h, (e ⟨x, h⟩).property]
  right_inv y := by
    by_cases h : y = b
    · simp [h]
    · simp [h, (e.symm ⟨y, h⟩).property]

def prescribedImageEquiv {A B : Type*} [DecidableEq A] [DecidableEq B] (a : A) (b : B) :
    {e : A ≃ B // e a = b} ≃ ({x : A // x ≠ a} ≃ {y : B // y ≠ b}) where
  toFun e := deleteImage a b e.val e.property
  invFun e := ⟨insertImage a b e, by simp [insertImage]⟩
  left_inv e := by
    apply Subtype.ext
    ext x
    by_cases hx : x = a
    · simp [insertImage, hx, e.property]
    · simp [insertImage, deleteImage, hx]
  right_inv e := by
    ext x
    simp [deleteImage, insertImage, x.property]

theorem card_prescribedImage {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (a : A) (b : B)
    (hcard : Fintype.card A = Fintype.card B) :
    Fintype.card {e : A ≃ B // e a = b} = (Fintype.card A - 1).factorial := by
  rw [Fintype.card_congr (prescribedImageEquiv a b)]
  have hc : Fintype.card {x : A // x ≠ a} = Fintype.card {y : B // y ≠ b} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_unique, hcard]
  let e : {x : A // x ≠ a} ≃ {y : B // y ≠ b} := Fintype.equivOfCardEq hc
  rw [Fintype.card_equiv e]
  simp only [Fintype.card_subtype_compl, Fintype.card_unique]

/-- For a fixed first-endpoint set, prescribing a pair leaves (k-1)!
bijections. This counts actual pairs in the full unordered matching model. -/
theorem card_fixedFirstSet_prescribedPair {k : ℕ} (s : FirstSets k)
    (a : First s) (b : Second s) :
    Fintype.card {e : First s ≃ Second s // e a = b} = (k - 1).factorial := by
  rw [card_prescribedImage a b (by rw [card_first, card_second]), card_first]

section PrescribedPair

variable (V : Type*) [Fintype V] [DecidableEq V]

abbrev PrescribedFirstSets := {s : Finset (Bool ⊕ V) //
  Sum.inl false ∈ s ∧ Sum.inl true ∉ s}

def residualFirstSet (s : PrescribedFirstSets V) : Finset V :=
  Finset.univ.filter (fun v => Sum.inr v ∈ s.val)

def prescribedFirstSetsEquiv : PrescribedFirstSets V ≃ Finset V where
  toFun := residualFirstSet V
  invFun t := ⟨insert (Sum.inl false) (t.map ⟨Sum.inr, Sum.inr_injective⟩), by simp⟩
  left_inv s := by
    apply Subtype.ext
    ext v
    cases v with
    | inl b => cases b <;> simp [residualFirstSet, s.property.1, s.property.2]
    | inr v => simp [residualFirstSet]
  right_inv t := by
    ext v
    simp [residualFirstSet]

abbrev PairFirst (s : PrescribedFirstSets V) := {v : Bool ⊕ V // v ∈ s.val}
abbrev PairSecond (s : PrescribedFirstSets V) := {v : Bool ⊕ V // v ∉ s.val}

def removedFirstEquiv (s : PrescribedFirstSets V) :
    {x : PairFirst V s // x ≠ ⟨Sum.inl false, s.property.1⟩} ≃
      {v : V // v ∈ residualFirstSet V s} where
  toFun x := by
    rcases x with ⟨⟨x, hx⟩, hne⟩
    cases x with
    | inl b =>
      cases b with
      | false => exact False.elim (hne (Subtype.ext rfl))
      | true => exact False.elim (s.property.2 hx)
    | inr v => exact ⟨v, by simpa [residualFirstSet] using hx⟩
  invFun v := ⟨⟨Sum.inr v.val, by simpa [residualFirstSet] using v.property⟩,
    by intro h; cases congrArg Subtype.val h⟩
  left_inv x := by
    rcases x with ⟨⟨x, hx⟩, hne⟩
    cases x with
    | inl b =>
      cases b with
      | false => exact False.elim (hne (Subtype.ext rfl))
      | true => exact False.elim (s.property.2 hx)
    | inr v => rfl
  right_inv v := rfl

def removedSecondEquiv (s : PrescribedFirstSets V) :
    {x : PairSecond V s // x ≠ ⟨Sum.inl true, s.property.2⟩} ≃
      {v : V // v ∉ residualFirstSet V s} where
  toFun x := by
    rcases x with ⟨⟨x, hx⟩, hne⟩
    cases x with
    | inl b =>
      cases b with
      | false => exact False.elim (hx s.property.1)
      | true => exact False.elim (hne (Subtype.ext rfl))
    | inr v => exact ⟨v, by simpa [residualFirstSet] using hx⟩
  invFun v := ⟨⟨Sum.inr v.val, by simpa [residualFirstSet] using v.property⟩,
    by intro h; cases congrArg Subtype.val h⟩
  left_inv x := by
    rcases x with ⟨⟨x, hx⟩, hne⟩
    cases x with
    | inl b =>
      cases b with
      | false => exact False.elim (hx s.property.1)
      | true => exact False.elim (hne (Subtype.ext rfl))
    | inr v => rfl
  right_inv v := rfl

/-- Actual oriented pairings containing the prescribed pair false → true.
The remaining vertices are arbitrary; there is no ordering of the other pairs. -/
abbrev PrescribedPair := Σ s : PrescribedFirstSets V,
  {e : PairFirst V s ≃ PairSecond V s //
    e ⟨Sum.inl false, s.property.1⟩ = ⟨Sum.inl true, s.property.2⟩}

def DirectedPair {W : Type*} [DecidableEq W] (p : PairingOn W) (a b : W) : Prop :=
  a ∈ p.1 ∧ b ∉ p.1 ∧ ∀ ha hb, p.2 ⟨a, ha⟩ = ⟨b, hb⟩

theorem directedPair_relabel {A B : Type*} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (p : PairingOn A) (a b : A) :
    DirectedPair (relabel e p) (e a) (e b) ↔ DirectedPair p a b := by
  let e₁ : {v : A // v ∈ p.1} ≃ {v : B // v ∈ e.finsetCongr p.1} := Equiv.subtypeEquiv e (by intro v; simp : ∀ v, v ∈ p.1 ↔ e v ∈ e.finsetCongr p.1)
  let e₂ : {v : A // v ∉ p.1} ≃ {v : B // v ∉ e.finsetCongr p.1} := Equiv.subtypeEquiv e (by intro v; simp : ∀ v, v ∉ p.1 ↔ e v ∉ e.finsetCongr p.1)
  change DirectedPair ⟨e.finsetCongr p.1, e₁.symm.trans (p.2.trans e₂)⟩ (e a) (e b) ↔ _
  constructor
  · rintro ⟨ha, hb, he⟩
    refine ⟨by simpa using ha, by simpa using hb, ?_⟩
    intro h1 h2
    have hx : e₁.symm ⟨e a, ha⟩ = ⟨a, h1⟩ := by
      apply Subtype.ext
      exact e.symm_apply_apply a
    have h := congrArg Subtype.val (he ha hb)
    change e ((p.2 (e₁.symm ⟨e a, ha⟩)).val) = e b at h
    rw [hx] at h
    exact Subtype.ext (e.injective h)
  · rintro ⟨ha, hb, he⟩
    refine ⟨by simpa using ha, by simpa using hb, ?_⟩
    intro h1 h2
    apply Subtype.ext
    change e ((p.2 (e₁.symm ⟨e a, h1⟩)).val) = e b
    have hx : e₁.symm ⟨e a, h1⟩ = ⟨a, ha⟩ := by
      apply Subtype.ext
      exact e.symm_apply_apply a
    rw [hx, he ha hb]
def prescribedPairEventEquiv : PrescribedPair V ≃
    {p : PairingOn (Bool ⊕ V) // DirectedPair p (Sum.inl false) (Sum.inl true)} where
  toFun p := ⟨⟨p.1.val, p.2.val⟩, p.1.property.1, p.1.property.2,
    fun _ _ => p.2.property⟩
  invFun p := ⟨⟨p.val.1, p.property.1, p.property.2.1⟩,
    p.val.2, p.property.2.2 _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

def deletePrescribedPair : PrescribedPair V ≃ PairingOn V :=
  Equiv.sigmaCongr (prescribedFirstSetsEquiv V) (fun s =>
    (prescribedImageEquiv (⟨Sum.inl false, s.property.1⟩ : PairFirst V s) (⟨Sum.inl true, s.property.2⟩ : PairSecond V s)).trans
      (Equiv.equivCongr (removedFirstEquiv V s) (removedSecondEquiv V s)))

theorem card_prescribedPair (k : ℕ) (hV : Fintype.card V = 2 * k) :
    Fintype.card (PrescribedPair V) = Arithmetic.Q k := by
  rw [Fintype.card_congr (deletePrescribedPair V), card_pairingOn k hV]

theorem card_directedPair_event (k : ℕ) (hV : Fintype.card V = 2 * k) :
    Fintype.card {p : PairingOn (Bool ⊕ V) //
      DirectedPair p (Sum.inl false) (Sum.inl true)} = Arithmetic.Q k := by
  classical
  rw [← Fintype.card_congr (prescribedPairEventEquiv V), card_prescribedPair V k hV]

theorem card_reversePair_event (k : ℕ) (hV : Fintype.card V = 2 * k) :
    Fintype.card {p : PairingOn (Bool ⊕ V) //
      DirectedPair p (Sum.inl true) (Sum.inl false)} = Arithmetic.Q k := by
  let swap := Equiv.sumCongr Equiv.boolNot (Equiv.refl V)
  let e : {p : PairingOn (Bool ⊕ V) // DirectedPair p (Sum.inl true) (Sum.inl false)} ≃
      {p : PairingOn (Bool ⊕ V) // DirectedPair p (Sum.inl false) (Sum.inl true)} :=
    Equiv.subtypeEquiv (relabel swap) (fun p =>
      (directedPair_relabel swap p (Sum.inl true) (Sum.inl false)).symm)
  rw [Fintype.card_congr e]
  exact card_directedPair_event V k hV

theorem card_unorientedPair_event (k : ℕ) (hV : Fintype.card V = 2 * k) :
    Fintype.card {p : PairingOn (Bool ⊕ V) //
      DirectedPair p (Sum.inl false) (Sum.inl true) ∨
      DirectedPair p (Sum.inl true) (Sum.inl false)} = 2 * Arithmetic.Q k := by
  rw [Fintype.card_subtype_or_disjoint]
  · rw [card_directedPair_event V k hV, card_reversePair_event V k hV]
    omega
  · exact fun _ hf hg p hp => (hg p hp).2.1 (hf p hp).1

end PrescribedPair

abbrev ResidualVertices {V : Type*} (a b : V) := {v : V // v ≠ a ∧ v ≠ b}

def twoVertexEquiv {V : Type*} [DecidableEq V] (a b : V) (hab : a ≠ b) :
    Bool ⊕ ResidualVertices a b ≃ V where
  toFun x := match x with
    | Sum.inl false => a
    | Sum.inl true => b
    | Sum.inr v => v.val
  invFun v := if ha : v = a then Sum.inl false
    else if hb : v = b then Sum.inl true else Sum.inr ⟨v, ha, hb⟩
  left_inv x := by
    cases x with
    | inl s => cases s <;> simp [Ne.symm hab]
    | inr v => simp [v.property.1, v.property.2]
  right_inv v := by
    by_cases ha : v = a
    · simp [ha]
    · by_cases hb : v = b <;> simp [ha, hb, Ne.symm hab]

def deletePairEvent {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) :
    {p : PairingOn V // DirectedPair p a b} ≃ PairingOn (ResidualVertices a b) := by
  let e := twoVertexEquiv a b hab
  let er : {p : PairingOn (Bool ⊕ ResidualVertices a b) //
      DirectedPair p (Sum.inl false) (Sum.inl true)} ≃
      {p : PairingOn V // DirectedPair p a b} :=
    Equiv.subtypeEquiv (relabel e) (fun p =>
      (directedPair_relabel e p (Sum.inl false) (Sum.inl true)).symm)
  exact er.symm.trans ((prescribedPairEventEquiv (ResidualVertices a b)).symm.trans
    (deletePrescribedPair (ResidualVertices a b)))

theorem card_residualVertices {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) :
    Fintype.card (ResidualVertices a b) + 2 = Fintype.card V := by
  have h := Fintype.card_congr (twoVertexEquiv a b hab)
  simpa [Nat.add_comm] using h

theorem card_directedPair_any {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (hV : Fintype.card V = 2 * (k + 1)) (a b : V) (hab : a ≠ b) :
    Fintype.card {p : PairingOn V // DirectedPair p a b} = Arithmetic.Q k := by
  have hc := card_residualVertices a b hab
  rw [hV] at hc
  rw [Fintype.card_congr (deletePairEvent a b hab), card_pairingOn k (by omega)]

theorem card_unorientedPair_any {V : Type*} [Fintype V] [DecidableEq V]
    (k : ℕ) (hV : Fintype.card V = 2 * (k + 1)) (a b : V) (hab : a ≠ b) :
    Fintype.card {p : PairingOn V // DirectedPair p a b ∨ DirectedPair p b a} =
      2 * Arithmetic.Q k := by
  rw [Fintype.card_subtype_or_disjoint]
  · rw [card_directedPair_any k hV a b hab, card_directedPair_any k hV b a (Ne.symm hab)]
    omega
  · exact fun _ hf hg p hp => (hg p hp).2.1 (hf p hp).1

noncomputable def residualPairing (k : ℕ) :
    PrescribedPair (Fin (2 * k)) ≃ OrientedPairing k :=
  (deletePrescribedPair (Fin (2 * k))).trans (constrainedEquiv k).symm

/-- After deleting a specified oriented pair, the first endpoint sets of
the residual unordered pairs are exactly uniform. -/
theorem card_prescribedPair_residualSets (k : ℕ) (T : Finset (FirstSets k)) :
    Fintype.card {p : PrescribedPair (Fin (2 * k)) // (residualPairing k p).1 ∈ T} =
      T.card * k.factorial := by
  classical
  let e : {p : PrescribedPair (Fin (2 * k)) // (residualPairing k p).1 ∈ T} ≃
      {p : OrientedPairing k // p.1 ∈ T} :=
    Equiv.subtypeEquiv (residualPairing k) (fun _ => Iff.rfl)
  rw [Fintype.card_congr e, card_selectedFirstSets]

theorem Q_succ (k : ℕ) : Arithmetic.Q (k + 1) =
    2 * (2 * k + 1) * Arithmetic.Q k := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (k + 1))
  rw [Arithmetic.Q_mul_factorial]
  have he : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [he, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  rw [← Arithmetic.Q_mul_factorial k]
  ring

theorem prescribedPair_probability (k : ℕ) :
    (2 * Arithmetic.Q k : ℚ) / Arithmetic.Q (k + 1) = 1 / (2 * k + 1) := by
  rw [Q_succ]
  have hQ : (Arithmetic.Q k : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Arithmetic.Q_pos k))
  push_cast
  field_simp

theorem residual_at_most_two (k : ℕ) (T : Finset (FirstSets k)) (hT : T.card ≤ 2) :
    Fintype.card {p : PrescribedPair (Fin (2 * k)) // (residualPairing k p).1 ∈ T} ≤
      2 * k.factorial := by
  rw [card_prescribedPair_residualSets]
  exact Nat.mul_le_mul_right _ hT

theorem directedPair_delete_prescribed {V : Type*} [Fintype V] [DecidableEq V]
    (p : PrescribedPair V) (x y : V) :
    DirectedPair (deletePrescribedPair V p) x y ↔
      DirectedPair (prescribedPairEventEquiv V p).val (Sum.inr x) (Sum.inr y) := by
  let s := p.1
  let ea := removedFirstEquiv V s
  let eb := removedSecondEquiv V s
  let ed := deleteImage (⟨Sum.inl false,s.property.1⟩ : PairFirst V s)
    (⟨Sum.inl true,s.property.2⟩ : PairSecond V s) p.2.val p.2.property
  change DirectedPair ⟨residualFirstSet V s,ea.symm.trans (ed.trans eb)⟩ x y ↔
    DirectedPair ⟨s.val,p.2.val⟩ (Sum.inr x) (Sum.inr y)
  constructor
  · rintro ⟨hx,hy,he⟩
    have hx' : Sum.inr x ∈ s.val := (Finset.mem_filter.mp hx).2
    have hy' : Sum.inr y ∉ s.val := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    refine ⟨hx',hy',?_⟩
    intro h1 h2
    have hh := he hx hy
    change eb (ed (ea.symm ⟨x,hx⟩)) = ⟨y,hy⟩ at hh
    have hd := eb.injective (hh.trans (eb.apply_symm_apply ⟨y,hy⟩).symm)
    have hv := congrArg (fun z => z.val.val) hd
    exact Subtype.ext hv
  · rintro ⟨hx,hy,he⟩
    have hx' : x ∈ residualFirstSet V s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    have hy' : y ∉ residualFirstSet V s := fun h => hy (Finset.mem_filter.mp h).2
    refine ⟨hx',hy',?_⟩
    intro h1 h2
    change eb (ed (ea.symm ⟨x,h1⟩)) = ⟨y,h2⟩
    apply eb.symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    exact he hx hy

theorem directedPair_delete_any {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (p : {p : PairingOn V // DirectedPair p a b})
    (x y : ResidualVertices a b) :
    DirectedPair (deletePairEvent a b hab p) x y ↔ DirectedPair p.val x.val y.val := by
  let e := twoVertexEquiv a b hab
  let er : {p : PairingOn (Bool ⊕ ResidualVertices a b) //
      DirectedPair p (Sum.inl false) (Sum.inl true)} ≃
      {p : PairingOn V // DirectedPair p a b} :=
    Equiv.subtypeEquiv (relabel e) (fun p =>
      (directedPair_relabel e p (Sum.inl false) (Sum.inl true)).symm)
  let q := er.symm p
  have hp : relabel e q.val = p.val := congrArg Subtype.val (er.apply_symm_apply p)
  change DirectedPair (deletePrescribedPair (ResidualVertices a b)
    ((prescribedPairEventEquiv (ResidualVertices a b)).symm q)) x y ↔ _
  rw [directedPair_delete_prescribed]
  change DirectedPair q.val (Sum.inr x) (Sum.inr y) ↔ _
  have hh := directedPair_relabel e q.val (Sum.inr x) (Sum.inr y)
  rw [hp] at hh
  exact hh.symm

def Respects {V : Type*} [DecidableEq V] (p : PairingOn V) (R : V → V → Prop) : Prop :=
  ∀ a b, DirectedPair p a b → R a b

theorem respects_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (p : PairingOn V) (R : W → W → Prop) :
    Respects (relabel e p) R ↔ Respects p (fun a b => R (e a) (e b)) := by
  constructor
  · intro h a b hab
    exact h (e a) (e b) ((directedPair_relabel e p a b).mpr hab)
  · intro h a b hab
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact h a b ((directedPair_relabel e p a b).mp hab)

theorem directedPair_same_second {V : Type*} [DecidableEq V] (p : PairingOn V)
    (a b c : V) (ha : DirectedPair p a c) (hb : DirectedPair p b c) : a = b := by
  have h := p.2.injective ((ha.2.2 ha.1 ha.2.1).trans (hb.2.2 hb.1 hb.2.1).symm)
  exact congrArg Subtype.val h

/-- Deleting a specified pair preserves every other oriented edge.
Consequently any restriction on the other edges is exactly a restriction
on the residual pairing, not merely an upper bound. -/
theorem respects_deletePair {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (p : {p : PairingOn V // DirectedPair p a b})
    (R : V → V → Prop) :
    Respects (deletePairEvent a b hab p) (fun x y => R x.val y.val) ↔
      ∀ x y, DirectedPair p.val x y → x = a ∨ R x y := by
  constructor
  · intro h x y hxy
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      have hxb : x ≠ b := fun he => p.property.2.1 (he ▸ hxy.1)
      have hya : y ≠ a := fun he => hxy.2.1 (he.symm ▸ p.property.1)
      have hyb : y ≠ b := by
        intro he
        subst y
        exact hxa (directedPair_same_second p.val x a b hxy p.property)
      exact h ⟨x,hxa,hxb⟩ ⟨y,hya,hyb⟩
        ((directedPair_delete_any a b hab p _ _).mpr hxy)
  · intro h x y hxy
    have hh := h x.val y.val ((directedPair_delete_any a b hab p x y).mp hxy)
    exact hh.resolve_left x.property.1

def ExceptPairEvent {V : Type*} [DecidableEq V] (p : PairingOn V)
    (a b : V) (R : V → V → Prop) : Prop :=
  DirectedPair p a b ∧ ∀ x y, DirectedPair p x y → x = a ∨ R x y

noncomputable def exceptPairEventEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (R : V → V → Prop) :
    {p : PairingOn V // ExceptPairEvent p a b R} ≃
      {q : PairingOn (ResidualVertices a b) // Respects q (fun x y => R x.val y.val)} := by
  let e₁ : {p : PairingOn V // ExceptPairEvent p a b R} ≃
      {p : {p : PairingOn V // DirectedPair p a b} //
        ∀ x y, DirectedPair p.val x y → x = a ∨ R x y} :=
    { toFun := fun p => ⟨⟨p.val,p.property.1⟩,p.property.2⟩
      invFun := fun p => ⟨p.val.val,p.val.property,p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : {p : {p : PairingOn V // DirectedPair p a b} //
        ∀ x y, DirectedPair p.val x y → x = a ∨ R x y} ≃
      {q : PairingOn (ResidualVertices a b) // Respects q (fun x y => R x.val y.val)} :=
    Equiv.subtypeEquiv (deletePairEvent a b hab)
      (fun p => (respects_deletePair a b hab p R).symm)
  exact e₁.trans e₂

theorem card_exceptPairEvent {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (R : V → V → Prop) :
    Fintype.card {p : PairingOn V // ExceptPairEvent p a b R} =
      Fintype.card {q : PairingOn (ResidualVertices a b) // Respects q (fun x y => R x.val y.val)} :=
  Fintype.card_congr (exceptPairEventEquiv a b hab R)

theorem directedPair_same_first {V : Type*} [DecidableEq V] (p : PairingOn V)
    (a b c : V) (ha : DirectedPair p a b) (hb : DirectedPair p a c) : b = c := by
  have h := (ha.2.2 ha.1 ha.2.1).symm.trans (hb.2.2 hb.1 hb.2.1)
  exact congrArg Subtype.val h

def OneExceptional {V : Type*} [DecidableEq V] (p : PairingOn V)
    (R : V → V → Prop) (E : Finset (V × V)) : Prop :=
  ∃ e : {e : V × V // e ∈ E}, ExceptPairEvent p e.val.1 e.val.2 R

noncomputable def oneExceptionEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (E : Finset (V × V)) (hbad : ∀ e ∈ E, ¬ R e.1 e.2) :
    (Σ e : {e : V × V // e ∈ E}, {p : PairingOn V // ExceptPairEvent p e.val.1 e.val.2 R}) ≃
      {p : PairingOn V // OneExceptional p R E} :=
  Equiv.ofBijective (fun r => ⟨r.2.val,⟨r.1,r.2.property⟩⟩) ⟨by
    rintro ⟨e,p⟩ ⟨f,q⟩ h
    have hpq : p.val = q.val := congrArg Subtype.val h
    have hq : DirectedPair p.val f.val.1 f.val.2 := hpq.symm ▸ q.property.1
    have hfirst : e.val.1 = f.val.1 := by
      rcases p.property.2 f.val.1 f.val.2 hq with he | hr
      · exact he.symm
      · exact False.elim (hbad f.val f.property hr)
    have hq' : DirectedPair p.val e.val.1 f.val.2 :=
      Eq.mp (congrArg (fun v => DirectedPair p.val v f.val.2) hfirst.symm) hq
    have hsecond := directedPair_same_first p.val e.val.1 e.val.2 f.val.2 p.property.1 hq'
    have hef : e = f := Subtype.ext (Prod.ext hfirst hsecond)
    cases hef
    exact congrArg (Sigma.mk e) (Subtype.ext hpq), by
    rintro ⟨p,⟨e,he⟩⟩
    exact ⟨⟨e,⟨p,he⟩⟩,rfl⟩⟩

theorem card_oneExceptional {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (E : Finset (V × V)) (hbad : ∀ e ∈ E, ¬ R e.1 e.2) :
    Fintype.card {p : PairingOn V // OneExceptional p R E} =
      ∑ e : {e : V × V // e ∈ E},
        Fintype.card {p : PairingOn V // ExceptPairEvent p e.val.1 e.val.2 R} := by
  rw [← Fintype.card_congr (oneExceptionEquiv R E hbad), Fintype.card_sigma]

theorem card_ordinary_or_oneExceptional {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (E : Finset (V × V)) (hbad : ∀ e ∈ E, ¬ R e.1 e.2) :
    Fintype.card {p : PairingOn V // Respects p R ∨ OneExceptional p R E} =
      Fintype.card {p : PairingOn V // Respects p R} +
        ∑ e : {e : V × V // e ∈ E},
          Fintype.card {p : PairingOn V // ExceptPairEvent p e.val.1 e.val.2 R} := by
  rw [Fintype.card_subtype_or_disjoint]
  · rw [card_oneExceptional R E hbad]
  · intro q hR hE p hp
    obtain ⟨e,he⟩ := hE p hp
    exact hbad e.val e.property (hR p hp e.val.1 e.val.2 he.1)

def residualSwap {V : Type*} (a b : V) : ResidualVertices a b ≃ ResidualVertices b a :=
  Equiv.subtypeEquivProp (by funext v; exact propext and_comm)

noncomputable def reverseExceptPairEquiv {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (R : V → V → Prop) :
    {p : PairingOn V // ExceptPairEvent p a b R} ≃
      {p : PairingOn V // ExceptPairEvent p b a R} := by
  let e : {q : PairingOn (ResidualVertices a b) // Respects q (fun x y => R x.val y.val)} ≃
      {q : PairingOn (ResidualVertices b a) // Respects q (fun x y => R x.val y.val)} :=
    Equiv.subtypeEquiv (relabel (residualSwap a b)) (fun q =>
      (respects_relabel (residualSwap a b) q (fun x y => R x.val y.val)).symm)
  exact (exceptPairEventEquiv a b hab R).trans
    (e.trans (exceptPairEventEquiv b a (Ne.symm hab) R).symm)

theorem card_exceptPair_reverse {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (R : V → V → Prop) :
    Fintype.card {p : PairingOn V // ExceptPairEvent p a b R} =
      Fintype.card {p : PairingOn V // ExceptPairEvent p b a R} :=
  Fintype.card_congr (reverseExceptPairEquiv a b hab R)

theorem natCard_exceptPairEvent {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (R : V → V → Prop) :
    Nat.card {p : PairingOn V // ExceptPairEvent p a b R} =
      Nat.card {q : PairingOn (ResidualVertices a b) // Respects q (fun x y => R x.val y.val)} :=
  Nat.card_congr (exceptPairEventEquiv a b hab R)

theorem natCard_oneExceptional {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (E : Finset (V × V)) (hbad : ∀ e ∈ E, ¬ R e.1 e.2) :
    Nat.card {p : PairingOn V // OneExceptional p R E} =
      ∑ e : {e : V × V // e ∈ E}, Nat.card {p : PairingOn V // ExceptPairEvent p e.val.1 e.val.2 R} := by
  rw [← Nat.card_congr (oneExceptionEquiv R E hbad), Nat.card_sigma]

theorem natCard_exceptPair_reverse {V : Type*} [Fintype V] [DecidableEq V]
    (a b : V) (hab : a ≠ b) (R : V → V → Prop) :
    Nat.card {p : PairingOn V // ExceptPairEvent p a b R} =
      Nat.card {p : PairingOn V // ExceptPairEvent p b a R} :=
  Nat.card_congr (reverseExceptPairEquiv a b hab R)


end Crown.Matchings

open scoped BigOperators

namespace Crown.MatchingCounts


abbrev Selection (n r : ℕ) := {s : Finset (Fin n) // s.card = r}
abbrev Selected {n r : ℕ} (s : Selection n r) := {v : Fin n // v ∈ s.val}
abbrev Rejected {n r : ℕ} (s : Selection n r) := {v : Fin n // v ∉ s.val}

/-- XZ chooses which X vertices pair with Z; ZY and YZ choose the two
sets paired from Z to Y. All remaining X and Y vertices pair together. -/
abbrev Configuration (α β γ : ℕ) :=
  Σ XZ : Selection (α + β) β,
  Σ ZY : Selection (β + γ) γ,
  Σ YZ : Selection (α + γ) γ,
    (Selected XZ ≃ Rejected ZY) ×
      (Selected ZY ≃ Selected YZ) × (Rejected XZ ≃ Rejected YZ)

theorem card_selection (n r : ℕ) : Fintype.card (Selection n r) = Nat.choose n r := by
  simp [Selection]

theorem card_selected {n r : ℕ} (s : Selection n r) : Fintype.card (Selected s) = r := by
  simpa using s.property

theorem card_rejected {n r : ℕ} (s : Selection n r) : Fintype.card (Rejected s) = n - r := by
  rw [Fintype.card_subtype_compl]
  simp only [Fintype.card_fin, card_selected]

theorem card_equiv_of_cards {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (n : ℕ)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    Fintype.card (A ≃ B) = n.factorial := by
  let e : A ≃ B := Fintype.equivOfCardEq (hA.trans hB.symm)
  rw [Fintype.card_equiv e, hA]

set_option synthInstance.maxSize 1024 in
theorem card_configuration_fiber (α β γ : ℕ)
    (XZ : Selection (α + β) β) (ZY : Selection (β + γ) γ) (YZ : Selection (α + γ) γ) :
    Fintype.card ((Selected XZ ≃ Rejected ZY) ×
      (Selected ZY ≃ Selected YZ) × (Rejected XZ ≃ Rejected YZ)) =
        β.factorial * (γ.factorial * α.factorial) := by
  rw [Fintype.card_prod, Fintype.card_prod]
  rw [card_equiv_of_cards β (card_selected XZ) (by rw [card_rejected]; omega)]
  rw [card_equiv_of_cards γ (card_selected ZY) (card_selected YZ)]
  rw [card_equiv_of_cards α (by rw [card_rejected]; omega) (by rw [card_rejected]; omega)]

set_option synthInstance.maxSize 1024 in
theorem card_configuration (α β γ : ℕ) : Fintype.card (Configuration α β γ) =
    Nat.choose (α + β) β * Nat.choose (α + γ) γ * Nat.choose (β + γ) γ *
      β.factorial * γ.factorial * α.factorial := by
  change Fintype.card (Σ XZ : Selection (α + β) β,
    Σ ZY : Selection (β + γ) γ, Σ YZ : Selection (α + γ) γ,
      (Selected XZ ≃ Rejected ZY) ×
        (Selected ZY ≃ Selected YZ) × (Rejected XZ ≃ Rejected YZ)) = _
  simp_rw [Fintype.card_sigma, card_configuration_fiber]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_selection]
  ac_rfl

set_option synthInstance.maxSize 1024 in
theorem configuration_count_factorial (α β γ : ℕ) :
    Fintype.card (Configuration α β γ) * (α.factorial * β.factorial * γ.factorial) =
      (α + β).factorial * (α + γ).factorial * (β + γ).factorial := by
  rw [card_configuration]
  have hx := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left β α)
  have hy := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left γ α)
  have hz := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left γ β)
  simp only [Nat.add_sub_cancel_right] at hx hy hz
  calc
    _ = (Nat.choose (α + β) β * β.factorial * α.factorial) *
        (Nat.choose (α + γ) γ * γ.factorial * α.factorial) *
        (Nat.choose (β + γ) γ * γ.factorial * β.factorial) := by ac_rfl
    _ = _ := by rw [hx, hy, hz]

set_option synthInstance.maxSize 1024 in
theorem card_configuration_eq_M (α β γ : ℕ) : Fintype.card (Configuration α β γ) =
    Arithmetic.M ((α + β + γ : ℕ) : ℤ) ((α + β : ℕ) : ℤ) ((α + γ : ℕ) : ℤ) ((β + γ : ℕ) : ℤ) := by
  unfold Arithmetic.M
  split_ifs with hc
  · have hx : (((α + β + γ : ℕ) : ℤ) - (α + β : ℕ)).toNat = γ := by omega
    have hy : (((α + β + γ : ℕ) : ℤ) - (α + γ : ℕ)).toNat = β := by omega
    have hz : (((α + β + γ : ℕ) : ℤ) - (β + γ : ℕ)).toNat = α := by omega
    simp only [Int.toNat_natCast, hx, hy, hz]
    have hp : γ.factorial * β.factorial * α.factorial =
        α.factorial * β.factorial * γ.factorial := by ac_rfl
    rw [hp, ← configuration_count_factorial]
    exact (Nat.mul_div_cancel _
      (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos α) (Nat.factorial_pos β)) (Nat.factorial_pos γ))).symm
  · exfalso
    apply hc
    omega


section RestrictedEmbeddings

variable (A B C D : Type*)

abbrev RestrictedEmbedding :=
  {e : B ⊕ A ↪ C ⊕ D // ∀ b, ∃ c, e (Sum.inl b) = Sum.inl c}

abbrev AvoidRange (f : B ↪ C) :=
  {y : C ⊕ D // ∀ b, y ≠ Sum.inl (f b)}

abbrev RestrictedData := Σ f : B ↪ C, A ↪ AvoidRange B C D f

def extractEmbedding (e : RestrictedEmbedding A B C D) : B ↪ C where
  toFun b := (e.val (Sum.inl b)).getLeft (by
    obtain ⟨c,hc⟩ := e.property b
    simp [hc])
  inj' := by
    intro b₁ b₂ h
    have h₁ := Sum.inl_getLeft (e.val (Sum.inl b₁)) (by obtain ⟨c,hc⟩ := e.property b₁; simp [hc])
    have h₂ := Sum.inl_getLeft (e.val (Sum.inl b₂)) (by obtain ⟨c,hc⟩ := e.property b₂; simp [hc])
    have he : e.val (Sum.inl b₁) = e.val (Sum.inl b₂) := h₁.symm.trans ((congrArg Sum.inl h).trans h₂)
    exact Sum.inl_injective (e.val.injective he)

theorem extractEmbedding_spec (e : RestrictedEmbedding A B C D) (b : B) :
    e.val (Sum.inl b) = Sum.inl (extractEmbedding A B C D e b) :=
  (Sum.inl_getLeft _ _).symm
noncomputable def restrictedEmbeddingEquiv : RestrictedEmbedding A B C D ≃ RestrictedData A B C D where
  toFun e := ⟨extractEmbedding A B C D e,
    ⟨fun a => ⟨e.val (Sum.inr a), by
      intro b h
      have he := e.val.injective (h.trans (extractEmbedding_spec A B C D e b).symm)
      cases he⟩,
      by intro a₁ a₂ h; exact Sum.inr_injective (e.val.injective (congrArg Subtype.val h))⟩⟩
  invFun q := ⟨⟨fun x => match x with
      | Sum.inl b => Sum.inl (q.1 b)
      | Sum.inr a => (q.2 a).val,
    by
      intro x y h
      cases x with
      | inl b =>
        cases y with
        | inl c => exact congrArg Sum.inl (q.1.injective (Sum.inl_injective h))
        | inr a => exact False.elim ((q.2 a).property b h.symm)
      | inr a =>
        cases y with
        | inl b => exact False.elim ((q.2 a).property b h)
        | inr c => exact congrArg Sum.inr (q.2.injective (Subtype.ext h))⟩,
    fun b => ⟨q.1 b, rfl⟩⟩
  left_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro x
    cases x with
    | inl b => exact (extractEmbedding_spec A B C D e b).symm
    | inr a => rfl
  right_inv _ := rfl

theorem card_avoidRange [Fintype B] [Fintype C] [Fintype D] (f : B ↪ C) :
    Fintype.card (AvoidRange B C D f) = Fintype.card C + Fintype.card D - Fintype.card B := by
  let j : B ↪ C ⊕ D := f.trans Function.Embedding.inl
  let e : AvoidRange B C D f ≃ {y : C ⊕ D // y ∉ Set.range j} :=
    Equiv.subtypeEquivProp (by
      funext y
      apply propext
      simp only [Set.mem_range, not_exists, j, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply, ne_eq]
      simp only [eq_comm])
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_range, Fintype.card_sum]

theorem card_restrictedEmbedding [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (hcard : Fintype.card A + Fintype.card B = Fintype.card C + Fintype.card D) :
    Fintype.card (RestrictedEmbedding A B C D) =
      (Fintype.card C).descFactorial (Fintype.card B) * (Fintype.card A).factorial := by
  rw [Fintype.card_congr (restrictedEmbeddingEquiv A B C D), Fintype.card_sigma]
  have hterm (f : B ↪ C) : Fintype.card (A ↪ AvoidRange B C D f) = (Fintype.card A).factorial := by
    rw [Fintype.card_embedding_eq, card_avoidRange]
    have he : Fintype.card C + Fintype.card D - Fintype.card B = Fintype.card A := by omega
    rw [he, Nat.descFactorial_self]
  simp_rw [hterm]
  simp [Fintype.card_embedding_eq]

noncomputable def equivEmbeddingOfCardEq {E F : Type*} [Fintype E] [Fintype F]
    (hc : Fintype.card E = Fintype.card F) : (E ≃ F) ≃ (E ↪ F) where
  toFun e := e.toEmbedding
  invFun e := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,hc⟩)
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

abbrev RestrictedEquiv :=
  {e : B ⊕ A ≃ C ⊕ D // ∀ b, ∃ c, e (Sum.inl b) = Sum.inl c}

theorem card_restrictedEquiv [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (hcard : Fintype.card A + Fintype.card B = Fintype.card C + Fintype.card D) :
    Fintype.card (RestrictedEquiv A B C D) =
      (Fintype.card C).descFactorial (Fintype.card B) * (Fintype.card A).factorial := by
  have hc : Fintype.card (B ⊕ A) = Fintype.card (C ⊕ D) := by
    simp only [Fintype.card_sum]
    omega
  let e : RestrictedEquiv A B C D ≃ RestrictedEmbedding A B C D :=
    Equiv.subtypeEquiv (equivEmbeddingOfCardEq hc) (fun _ => Iff.rfl)
  rw [Fintype.card_congr e, card_restrictedEmbedding A B C D hcard]
theorem natCard_restrictedEquiv [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (hcard : Fintype.card A + Fintype.card B = Fintype.card C + Fintype.card D) :
    Nat.card (RestrictedEquiv A B C D) =
      (Fintype.card C).descFactorial (Fintype.card B) * (Fintype.card A).factorial := by
  rw [Nat.card_eq_fintype_card]
  exact card_restrictedEquiv A B C D hcard
end RestrictedEmbeddings

abbrev CrossPairing (α β γ : ℕ) :=
  Σ t : Selection (β + γ) γ,
    RestrictedEquiv (Fin (α + β)) (Selected t) (Fin (α + γ)) (Rejected t)

set_option maxHeartbeats 400000 in
set_option synthInstance.maxSize 1024 in
theorem card_crossPairing (α β γ : ℕ) : Fintype.card (CrossPairing α β γ) =
    Arithmetic.M ((α+β+γ : ℕ) : ℤ) ((α+β : ℕ) : ℤ) ((α+γ : ℕ) : ℤ) ((β+γ : ℕ) : ℤ) := by
  rw [← card_configuration_eq_M, card_configuration]
  rw [← Nat.card_eq_fintype_card]
  change Nat.card (Σ t : Selection (β+γ) γ,
    RestrictedEquiv (Fin (α+β)) (Selected t) (Fin (α+γ)) (Rejected t)) = _
  rw [Nat.card_sigma]
  have hterm (t : Selection (β+γ) γ) :
      Nat.card (RestrictedEquiv (Fin (α+β)) (Selected t) (Fin (α+γ)) (Rejected t)) =
      (α+γ).descFactorial γ * (α+β).factorial := by
    have hc : Fintype.card (Fin (α+β)) + Fintype.card (Selected t) =
        Fintype.card (Fin (α+γ)) + Fintype.card (Rejected t) := by
      rw [Fintype.card_fin, Fintype.card_fin, card_selected, card_rejected]
      omega
    have hh := natCard_restrictedEquiv (Fin (α+β)) (Selected t) (Fin (α+γ)) (Rejected t) hc
    exact hh.trans (by rw [Fintype.card_fin, Fintype.card_fin, card_selected])
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_selection,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hx := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left β α)
  simp only [Nat.add_sub_cancel_right] at hx
  rw [← hx]
  ac_rfl
section ClassSets


variable (X Y Z : Type*) [Fintype X] [Fintype Y] [Fintype Z]

abbrev ClassVertices := X ⊕ (Y ⊕ Z)
abbrev ClassFirstSets := {s : Finset (ClassVertices X Y Z) //
  (∀ x, Sum.inl x ∈ s) ∧ (∀ y, Sum.inr (Sum.inl y) ∉ s)}

noncomputable def classZSet (s : ClassFirstSets X Y Z) : Finset Z :=
  Finset.univ.filter (fun z => Sum.inr (Sum.inr z) ∈ s.val)

noncomputable def classSetEquiv : ClassFirstSets X Y Z ≃ Finset Z where
  toFun := classZSet X Y Z
  invFun t := ⟨Finset.univ.filter (fun v => match v with
    | Sum.inl _ => True
    | Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr z) => z ∈ t), by simp⟩
  left_inv s := by
    apply Subtype.ext
    ext v
    cases v with
    | inl x => simp [classZSet, s.property.1 x]
    | inr v => cases v with
      | inl y => simp [classZSet, s.property.2 y]
      | inr z => simp [classZSet]
  right_inv t := by ext z; simp [classZSet]

noncomputable def classFirstEquiv (s : ClassFirstSets X Y Z) :
    {v : ClassVertices X Y Z // v ∈ s.val} ≃ ({z : Z // z ∈ classZSet X Y Z s} ⊕ X) where
  toFun v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inl x => exact Sum.inr x
    | inr v => cases v with
      | inl y => exact False.elim (s.property.2 y hv)
      | inr z => exact Sum.inl ⟨z, by simpa [classZSet] using hv⟩
  invFun v := match v with
    | Sum.inl z => ⟨Sum.inr (Sum.inr z.val), (Finset.mem_filter.mp z.property).2⟩
    | Sum.inr x => ⟨Sum.inl x, s.property.1 x⟩
  left_inv v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inl x => rfl
    | inr v => cases v with
      | inl y => exact False.elim (s.property.2 y hv)
      | inr z => rfl
  right_inv v := by cases v <;> rfl

noncomputable def classSecondEquiv (s : ClassFirstSets X Y Z) :
    {v : ClassVertices X Y Z // v ∉ s.val} ≃ (Y ⊕ {z : Z // z ∉ classZSet X Y Z s}) where
  toFun v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inl x => exact False.elim (hv (s.property.1 x))
    | inr v => cases v with
      | inl y => exact Sum.inl y
      | inr z => exact Sum.inr ⟨z, by simpa [classZSet] using hv⟩
  invFun v := match v with
    | Sum.inl y => ⟨Sum.inr (Sum.inl y), s.property.2 y⟩
    | Sum.inr z => ⟨Sum.inr (Sum.inr z.val), fun h => z.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
  left_inv v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inl x => exact False.elim (hv (s.property.1 x))
    | inr v => cases v with
      | inl y => rfl
      | inr z => rfl
  right_inv v := by cases v <;> rfl

omit [Fintype X] [Fintype Y] in
theorem classSecondEquiv_symm_inl (s : ClassFirstSets X Y Z) (y : Y) :
    ((classSecondEquiv X Y Z s).symm (Sum.inl y)).val = Sum.inr (Sum.inl y) := rfl
omit [Fintype X] [Fintype Y] in
theorem classSecondEquiv_inl (s : ClassFirstSets X Y Z)
    (v : {v : ClassVertices X Y Z // v ∉ s.val}) (y : Y) :
    classSecondEquiv X Y Z s v = Sum.inl y ↔ v.val = Sum.inr (Sum.inl y) := by
  constructor
  · intro h
    have hh := congrArg (fun z => ((classSecondEquiv X Y Z s).symm z).val) h
    simpa only [Equiv.symm_apply_apply, classSecondEquiv_symm_inl] using hh
  · intro h
    have hh : v = (classSecondEquiv X Y Z s).symm (Sum.inl y) := Subtype.ext (h.trans (classSecondEquiv_symm_inl X Y Z s y).symm)
    rw [hh, Equiv.apply_symm_apply]

def ZtoY (s : ClassFirstSets X Y Z)
    (e : {v : ClassVertices X Y Z // v ∈ s.val} ≃ {v : ClassVertices X Y Z // v ∉ s.val}) : Prop :=
  ∀ z hz, ∃ y, (e ⟨Sum.inr (Sum.inr z), hz⟩).val = Sum.inr (Sum.inl y)

abbrev ClassPairing := Σ s : ClassFirstSets X Y Z,
  {e : {v : ClassVertices X Y Z // v ∈ s.val} ≃ {v : ClassVertices X Y Z // v ∉ s.val} // ZtoY X Y Z s e}

noncomputable def classFiberEquiv (s : ClassFirstSets X Y Z) :
    {e : {v : ClassVertices X Y Z // v ∈ s.val} ≃ {v : ClassVertices X Y Z // v ∉ s.val} // ZtoY X Y Z s e} ≃
      RestrictedEquiv X {z : Z // z ∈ classZSet X Y Z s} Y {z : Z // z ∉ classZSet X Y Z s} :=
  Equiv.subtypeEquiv (Equiv.equivCongr (classFirstEquiv X Y Z s) (classSecondEquiv X Y Z s)) (by
    intro e
    constructor
    · intro h z
      have hz : Sum.inr (Sum.inr z.val) ∈ s.val := (Finset.mem_filter.mp z.property).2
      obtain ⟨y,hy⟩ := h z.val hz
      refine ⟨y, ?_⟩
      change classSecondEquiv X Y Z s (e ⟨Sum.inr (Sum.inr z.val), hz⟩) = Sum.inl y
      exact (classSecondEquiv_inl X Y Z s _ y).mpr hy
    · intro h z hz
      let z' : {z : Z // z ∈ classZSet X Y Z s} := ⟨z, by simpa [classZSet] using hz⟩
      obtain ⟨y,hy⟩ := h z'
      refine ⟨y, ?_⟩
      apply (classSecondEquiv_inl X Y Z s _ y).mp
      exact hy)

noncomputable def classPairingEquiv : ClassPairing X Y Z ≃
    (Σ t : Finset Z, RestrictedEquiv X {z : Z // z ∈ t} Y {z : Z // z ∉ t}) :=
  Equiv.sigmaCongr (classSetEquiv X Y Z) (classFiberEquiv X Y Z)

/-- The full pairing event with directions XY, XZ and ZY. First endpoints
include every X vertex and no Y vertex; each first Z vertex pairs to Y. -/
def DirectedCrossEvent (p : Matchings.PairingOn (ClassVertices X Y Z)) : Prop :=
  (∀ x, Sum.inl x ∈ p.1) ∧ (∀ y, Sum.inr (Sum.inl y) ∉ p.1) ∧
    ∀ z hz, ∃ y, (p.2 ⟨Sum.inr (Sum.inr z), hz⟩).val = Sum.inr (Sum.inl y)

def CrossDirection : ClassVertices X Y Z → ClassVertices X Y Z → Prop
  | Sum.inl _, Sum.inr (Sum.inl _) => True
  | Sum.inl _, Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | _, _ => False

omit [Fintype X] [Fintype Y] [Fintype Z] in
theorem directedCrossEvent_iff (p : Matchings.PairingOn (ClassVertices X Y Z)) :
    DirectedCrossEvent X Y Z p ↔
      ∀ a, CrossDirection X Y Z a.val (p.2 a).val := by
  constructor
  · rintro ⟨hx,hy,hz⟩ a
    rcases a with ⟨a,ha⟩
    cases a with
    | inl x =>
      have hnot := (p.2 ⟨Sum.inl x,ha⟩).property
      cases he : (p.2 ⟨Sum.inl x,ha⟩).val with
      | inl x' => rw [he] at hnot; exact False.elim (hnot (hx x'))
      | inr v => cases v <;> trivial
    | inr v => cases v with
      | inl y => exact False.elim (hy y ha)
      | inr z => obtain ⟨y,he⟩ := hz z ha; rw [he]; trivial
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro x
      by_contra hx
      let b : {v : ClassVertices X Y Z // v ∉ p.1} := ⟨Sum.inl x,hx⟩
      have hh := h (p.2.symm b)
      rw [Equiv.apply_symm_apply] at hh
      change CrossDirection X Y Z (p.2.symm b).val (Sum.inl x) at hh
      cases he : (p.2.symm b).val with
      | inl _ => rw [he] at hh; exact hh
      | inr v => rw [he] at hh; cases v <;> exact hh
    · intro y hy
      have hh := h ⟨Sum.inr (Sum.inl y),hy⟩
      cases (p.2 ⟨Sum.inr (Sum.inl y),hy⟩).val <;> exact hh
    · intro z hz
      have hh := h ⟨Sum.inr (Sum.inr z),hz⟩
      cases he : (p.2 ⟨Sum.inr (Sum.inr z),hz⟩).val with
      | inl x => rw [he] at hh; exact False.elim hh
      | inr v => cases v with
        | inl y => exact ⟨y,rfl⟩
        | inr z' => rw [he] at hh; exact False.elim hh
noncomputable def classPairingEventEquiv : ClassPairing X Y Z ≃
    {p : Matchings.PairingOn (ClassVertices X Y Z) // DirectedCrossEvent X Y Z p} where
  toFun p := ⟨⟨p.1.val,p.2.val⟩,p.1.property.1,p.1.property.2,p.2.property⟩
  invFun p := ⟨⟨p.val.1,p.property.1,p.property.2.1⟩,p.val.2,p.property.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
end ClassSets
theorem card_directedCrossEvent (α β γ : ℕ) :
    Fintype.card {p : Matchings.PairingOn (ClassVertices (Fin (α+β)) (Fin (α+γ)) (Fin (β+γ))) //
      DirectedCrossEvent (Fin (α+β)) (Fin (α+γ)) (Fin (β+γ)) p} =
      Arithmetic.M ((α+β+γ : ℕ) : ℤ) ((α+β : ℕ) : ℤ) ((α+γ : ℕ) : ℤ) ((β+γ : ℕ) : ℤ) := by
  rw [← Fintype.card_congr (classPairingEventEquiv (Fin (α+β)) (Fin (α+γ)) (Fin (β+γ))),
    Fintype.card_congr (classPairingEquiv (Fin (α+β)) (Fin (α+γ)) (Fin (β+γ)))]
  let F := fun t : Finset (Fin (β+γ)) =>
    RestrictedEquiv (Fin (α+β)) {z : Fin (β+γ) // z ∈ t} (Fin (α+γ)) {z : Fin (β+γ) // z ∉ t}
  have hforced (t : Finset (Fin (β+γ))) (e : F t) : t.card = γ := by
    have h := Fintype.card_congr e.val
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin, Fintype.card_subtype_compl] at h
    have ht : t.card ≤ β+γ := by simpa using Finset.card_le_univ t
    omega
  let eqv := Equiv.sigmaSubtypeEquivOfSubset F (fun t => t.card = γ) hforced
  rw [← Fintype.card_congr eqv]
  exact card_crossPairing α β γ

noncomputable def crossCount (x y z : ℕ) : ℕ :=
  Fintype.card {p : Matchings.PairingOn (ClassVertices (Fin x) (Fin y) (Fin z)) //
    DirectedCrossEvent (Fin x) (Fin y) (Fin z) p}

theorem directedCross_size_constraints (k x y z : ℕ) (hsum : x+y+z = 2*k)
    (p : {p : Matchings.PairingOn (ClassVertices (Fin x) (Fin y) (Fin z)) //
      DirectedCrossEvent (Fin x) (Fin y) (Fin z) p}) : x ≤ k ∧ y ≤ k ∧ z ≤ k := by
  let q := classPairingEquiv (Fin x) (Fin y) (Fin z)
    ((classPairingEventEquiv (Fin x) (Fin y) (Fin z)).symm p)
  let f : RestrictedEmbedding (Fin x) {v : Fin z // v ∈ q.1} (Fin y) {v : Fin z // v ∉ q.1} :=
    ⟨q.2.val.toEmbedding,q.2.property⟩
  have hle := Fintype.card_le_of_embedding
    (extractEmbedding (Fin x) {v : Fin z // v ∈ q.1} (Fin y) {v : Fin z // v ∉ q.1} f)
  have hbal := Fintype.card_congr q.2.val
  simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
    Fintype.card_subtype_compl] at hle hbal
  have ht : q.1.card ≤ z := by simpa using Finset.card_le_univ q.1
  omega

theorem crossCount_eq_M (k x y z : ℕ) (hsum : x+y+z = 2*k) :
    crossCount x y z = Arithmetic.M (k : ℤ) (x : ℤ) (y : ℤ) (z : ℤ) := by
  by_cases hvalid : x ≤ k ∧ y ≤ k ∧ z ≤ k
  · have hx : x = (k-z)+(k-y) := by omega
    have hy : y = (k-z)+(k-x) := by omega
    have hz : z = (k-y)+(k-x) := by omega
    have hh : crossCount ((k-z)+(k-y)) ((k-z)+(k-x)) ((k-y)+(k-x)) =
        Arithmetic.M (((k-z)+(k-y)+(k-x) : ℕ) : ℤ)
          (((k-z)+(k-y) : ℕ) : ℤ) (((k-z)+(k-x) : ℕ) : ℤ) (((k-y)+(k-x) : ℕ) : ℤ) :=
      card_directedCrossEvent (k-z) (k-y) (k-x)
    have hk : (k-z)+(k-y)+(k-x) = k := by omega
    rw [hk] at hh
    simpa only [← hx, ← hy, ← hz] using hh
  · have hempty : IsEmpty {p : Matchings.PairingOn (ClassVertices (Fin x) (Fin y) (Fin z)) //
        DirectedCrossEvent (Fin x) (Fin y) (Fin z) p} :=
      ⟨fun p => hvalid (directedCross_size_constraints k x y z hsum p)⟩
    have hc : crossCount x y z = 0 := by
      let := hempty
      exact Fintype.card_eq_zero
    rw [hc]
    unfold Arithmetic.M
    split_ifs with h
    · exfalso; apply hvalid; omega
    · rfl

section ClassTransport


variable {X Y Z X' Y' Z' : Type*}

def classRelabel (ex : X ≃ X') (ey : Y ≃ Y') (ez : Z ≃ Z') :
    ClassVertices X Y Z ≃ ClassVertices X' Y' Z' :=
  Equiv.sumCongr ex (Equiv.sumCongr ey ez)

theorem crossDirection_classRelabel (ex : X ≃ X') (ey : Y ≃ Y') (ez : Z ≃ Z')
    (a b : ClassVertices X Y Z) :
    CrossDirection X' Y' Z' (classRelabel ex ey ez a) (classRelabel ex ey ez b) ↔
      CrossDirection X Y Z a b := by
  cases a with
  | inl x => cases b with
    | inl x' => rfl
    | inr b => cases b <;> rfl
  | inr a => cases a <;> cases b with
    | inl x' => rfl
    | inr b => cases b <;> rfl

theorem directedCrossEvent_respects (p : Matchings.PairingOn (ClassVertices X Y Z)) :
    DirectedCrossEvent X Y Z p ↔ Matchings.Respects p (CrossDirection X Y Z) := by
  rw [directedCrossEvent_iff]
  constructor
  · intro h a b hp
    have hh := h ⟨a,hp.1⟩
    rw [hp.2.2 hp.1 hp.2.1] at hh
    exact hh
  · intro h a
    exact h a.val (p.2 a).val ⟨a.property,(p.2 a).property,fun _ _ => rfl⟩

theorem directedCrossEvent_relabel (ex : X ≃ X') (ey : Y ≃ Y') (ez : Z ≃ Z')
    (p : Matchings.PairingOn (ClassVertices X Y Z)) :
    DirectedCrossEvent X' Y' Z' (Matchings.relabel (classRelabel ex ey ez) p) ↔
      DirectedCrossEvent X Y Z p := by
  rw [directedCrossEvent_respects,Matchings.respects_relabel,directedCrossEvent_respects]
  simp only [Matchings.Respects,crossDirection_classRelabel]

theorem card_directedCrossEvent_finite [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z = 2*k) :
    Fintype.card {p : Matchings.PairingOn (ClassVertices X Y Z) // DirectedCrossEvent X Y Z p} =
      Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) (Fintype.card Y : ℤ) (Fintype.card Z : ℤ) := by
  let ex := Fintype.equivFin X
  let ey := Fintype.equivFin Y
  let ez := Fintype.equivFin Z
  let e : {p : Matchings.PairingOn (ClassVertices X Y Z) // DirectedCrossEvent X Y Z p} ≃
      {p : Matchings.PairingOn (ClassVertices (Fin (Fintype.card X)) (Fin (Fintype.card Y)) (Fin (Fintype.card Z))) //
        DirectedCrossEvent (Fin (Fintype.card X)) (Fin (Fintype.card Y)) (Fin (Fintype.card Z)) p} :=
    Equiv.subtypeEquiv (Matchings.relabel (classRelabel ex ey ez))
      (fun p => (directedCrossEvent_relabel ex ey ez p).symm)
  rw [Fintype.card_congr e]
  exact crossCount_eq_M k (Fintype.card X) (Fintype.card Y) (Fintype.card Z) hsum

theorem natCard_directedCrossEvent_finite [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z = 2*k) :
    Nat.card {p : Matchings.PairingOn (ClassVertices X Y Z) // DirectedCrossEvent X Y Z p} =
      Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) (Fintype.card Y : ℤ) (Fintype.card Z : ℤ) := by
  rw [Nat.card_eq_fintype_card]
  exact card_directedCrossEvent_finite k hsum
end ClassTransport


end Crown.MatchingCounts

/-!
# Exceptional pairs in the directed comparison count

The counts in this module concern actual subsets of the oriented-unordered
pairing sample space. A specified exceptional edge is deleted by the
equivalence in `Matchings`; the remaining edge relation is transported to
the three-class event counted in `MatchingCounts`.
-/

namespace Crown.ExceptionalCounts


open Crown.Matchings Crown.MatchingCounts
open scoped BigOperators

variable (X Y Z : Type*)

abbrev yVertex (y : Y) : ClassVertices X Y Z := Sum.inr (Sum.inl y)

def deleteYEquiv (a b : Y) :
    ClassVertices X (ResidualVertices a b) Z ≃
      ResidualVertices (yVertex X Y Z a) (yVertex X Y Z b) where
  toFun v := match v with
    | Sum.inl x => ⟨Sum.inl x, by simp [yVertex]⟩
    | Sum.inr (Sum.inl y) => ⟨yVertex X Y Z y.val, by
        constructor
        · intro h; exact y.property.1 (Sum.inl_injective (Sum.inr_injective h))
        · intro h; exact y.property.2 (Sum.inl_injective (Sum.inr_injective h))⟩
    | Sum.inr (Sum.inr z) => ⟨Sum.inr (Sum.inr z), by simp [yVertex]⟩
  invFun v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inl x => exact Sum.inl x
    | inr v => cases v with
      | inl y => exact Sum.inr (Sum.inl ⟨y,by
          constructor
          · intro h; exact hv.1 (congrArg (yVertex X Y Z) h)
          · intro h; exact hv.2 (congrArg (yVertex X Y Z) h)⟩)
      | inr z => exact Sum.inr (Sum.inr z)
  left_inv v := by
    cases v with
    | inl x => rfl
    | inr v => cases v <;> rfl
  right_inv v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | inl x => rfl
    | inr v => cases v <;> rfl

theorem crossDirection_deleteY (a b : Y)
    (v w : ClassVertices X (ResidualVertices a b) Z) :
    CrossDirection X Y Z (deleteYEquiv X Y Z a b v).val (deleteYEquiv X Y Z a b w).val ↔
      CrossDirection X (ResidualVertices a b) Z v w := by
  cases v with
  | inl x => cases w with
    | inl x' => rfl
    | inr w => cases w <;> rfl
  | inr v => cases v <;> cases w with
    | inl x' => rfl
    | inr w => cases w <;> rfl

noncomputable def residualYEventEquiv [Fintype X] [Fintype Y] [Fintype Z] (a b : Y) :
    {p : PairingOn (ClassVertices X (ResidualVertices a b) Z) //
      DirectedCrossEvent X (ResidualVertices a b) Z p} ≃
    {q : PairingOn (ResidualVertices (yVertex X Y Z a) (yVertex X Y Z b)) //
      Respects q (fun v w => CrossDirection X Y Z v.val w.val)} :=
  Equiv.subtypeEquiv (relabel (deleteYEquiv X Y Z a b)) (by
    intro p
    have h := respects_relabel (deleteYEquiv X Y Z a b) p
      (fun v w => CrossDirection X Y Z v.val w.val)
    rw [directedCrossEvent_respects]
    simp only [Respects,crossDirection_deleteY] at h
    exact h.symm)

/-- Each specified directed YY pair contributes the residual M count.
The subtraction in the final M argument is integer subtraction. -/
theorem card_YY_exception [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z = 2*(k+1))
    (a b : Y) (hab : a ≠ b) :
    Nat.card {p : PairingOn (ClassVertices X Y Z) //
      ExceptPairEvent p (yVertex X Y Z a) (yVertex X Y Z b) (CrossDirection X Y Z)} =
      Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-2) (Fintype.card Z : ℤ) := by
  have hab' : yVertex X Y Z a ≠ yVertex X Y Z b := by
    intro h; exact hab (Sum.inl_injective (Sum.inr_injective h))
  have hres := card_residualVertices a b hab
  have hsum' : Fintype.card X + Fintype.card (ResidualVertices a b) + Fintype.card Z = 2*k := by omega
  rw [natCard_exceptPairEvent _ _ hab', ← Nat.card_congr (residualYEventEquiv X Y Z a b)]
  rw [natCard_directedCrossEvent_finite k hsum']
  congr 1
  omega

abbrev yyPairEmbedding : Y × Y ↪ ClassVertices X Y Z × ClassVertices X Y Z where
  toFun q := (yVertex X Y Z q.1,yVertex X Y Z q.2)
  inj' := by
    intro q r h
    apply Prod.ext
    · exact Sum.inl_injective (Sum.inr_injective (congrArg Prod.fst h))
    · exact Sum.inl_injective (Sum.inr_injective (congrArg Prod.snd h))

noncomputable def yyPairs [Fintype Y] : Finset (ClassVertices X Y Z × ClassVertices X Y Z) :=
  (Finset.univ.filter (fun q : Y × Y => q.1 ≠ q.2)).map (yyPairEmbedding X Y Z)

theorem yyPairs_not_ordinary [Fintype Y] :
    ∀ e ∈ yyPairs X Y Z, ¬ CrossDirection X Y Z e.1 e.2 := by
  intro e he
  obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_map.mp he
  exact id

theorem card_orderedDistinct [Fintype Y] :
    Fintype.card {q : Y × Y // q.1 ≠ q.2} = Fintype.card Y * (Fintype.card Y-1) := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun a b : Y => a ≠ b)),
    Fintype.card_sigma]
  simp only [Fintype.card_subtype_compl, Fintype.card_subtype_eq', Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.cast_id]

theorem card_yyPairs [Fintype Y] : (yyPairs X Y Z).card =
    Fintype.card Y * (Fintype.card Y-1) := by
  rw [yyPairs, Finset.card_map, ← Fintype.card_subtype, card_orderedDistinct]

theorem card_one_YY [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z = 2*(k+1)) :
    Nat.card {p : PairingOn (ClassVertices X Y Z) //
      OneExceptional p (CrossDirection X Y Z) (yyPairs X Y Z)} =
      Fintype.card Y * (Fintype.card Y-1) *
        Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-2) (Fintype.card Z : ℤ) := by
  rw [natCard_oneExceptional _ _ (yyPairs_not_ordinary X Y Z)]
  have hterm (e : {e // e ∈ yyPairs X Y Z}) :
      Nat.card {p : PairingOn (ClassVertices X Y Z) //
        ExceptPairEvent p e.val.1 e.val.2 (CrossDirection X Y Z)} =
        Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-2) (Fintype.card Z : ℤ) := by
    rcases e with ⟨e,he⟩
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_map.mp he
    exact card_YY_exception X Y Z k hsum a b (Finset.mem_filter.mp hab).2
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, card_yyPairs, Nat.cast_id]

theorem card_ordinary_or_YY [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z = 2*(k+1)) :
    Nat.card {p : PairingOn (ClassVertices X Y Z) //
      Respects p (CrossDirection X Y Z) ∨ OneExceptional p (CrossDirection X Y Z) (yyPairs X Y Z)} =
      Arithmetic.M ((k+1 : ℕ) : ℤ) (Fintype.card X : ℤ) (Fintype.card Y : ℤ) (Fintype.card Z : ℤ) +
      Fintype.card Y * (Fintype.card Y-1) *
        Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-2) (Fintype.card Z : ℤ) := by
  rw [Nat.card_congr (subtypeOrEquiv _ _ (show Disjoint (fun p : PairingOn (ClassVertices X Y Z) => Respects p (CrossDirection X Y Z))
      (fun p => OneExceptional p (CrossDirection X Y Z) (yyPairs X Y Z)) from by
    intro q hR hE p hp
    obtain ⟨e,he⟩ := hE p hp
    exact yyPairs_not_ordinary X Y Z e.val e.property (hR p hp e.val.1 e.val.2 he.1))), Nat.card_sum]
  · rw [card_one_YY X Y Z k hsum]
    congr 1
    let e : {p : PairingOn (ClassVertices X Y Z) // Respects p (CrossDirection X Y Z)} ≃
        {p : PairingOn (ClassVertices X Y Z) // DirectedCrossEvent X Y Z p} :=
      Equiv.subtypeEquivProp (by funext p; exact propext (directedCrossEvent_respects p).symm)
    rw [Nat.card_congr e, natCard_directedCrossEvent_finite (k+1) hsum]

def deleteOneYEquiv (a : Y) :
    ClassVertices X {y : Y // y ≠ a} Z ≃ {v : ClassVertices X Y Z // v ≠ yVertex X Y Z a} :=
  let ey : {y : Y // y ≠ a} ≃ ResidualVertices a a :=
    Equiv.subtypeEquivProp (by funext y; exact (and_self _).symm)
  let ev : ResidualVertices (yVertex X Y Z a) (yVertex X Y Z a) ≃
      {v : ClassVertices X Y Z // v ≠ yVertex X Y Z a} :=
    Equiv.subtypeEquivProp (by funext v; exact (and_self _))
  (classRelabel (Equiv.refl X) ey (Equiv.refl Z)).trans ((deleteYEquiv X Y Z a a).trans ev)

def deleteNoneEquiv {V : Type*} (a : V) :
    {v : V // v ≠ a} ≃ ResidualVertices (none : Option V) (some a) where
  toFun v := ⟨some v.val, by simp [v.property]⟩
  invFun v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | none => exact False.elim (hv.1 rfl)
    | some v => exact ⟨v,fun h => hv.2 (congrArg some h)⟩
  left_inv _ := rfl
  right_inv v := by
    rcases v with ⟨v,hv⟩
    cases v with
    | none => exact False.elim (hv.1 rfl)
    | some v => rfl

def deleteTYEquiv (a : Y) :
    ClassVertices X {y : Y // y ≠ a} Z ≃
      ResidualVertices (none : Option (ClassVertices X Y Z)) (some (yVertex X Y Z a)) :=
  (deleteOneYEquiv X Y Z a).trans (deleteNoneEquiv (yVertex X Y Z a))

def TDirection : Option (ClassVertices X Y Z) → Option (ClassVertices X Y Z) → Prop
  | some a, some b => CrossDirection X Y Z a b
  | _, _ => False

theorem crossDirection_deleteTY (a : Y)
    (v w : ClassVertices X {y : Y // y ≠ a} Z) :
    TDirection X Y Z (deleteTYEquiv X Y Z a v).val (deleteTYEquiv X Y Z a w).val ↔
      CrossDirection X {y : Y // y ≠ a} Z v w := by
  cases v with
  | inl x => cases w with
    | inl x' => rfl
    | inr w => cases w <;> rfl
  | inr v => cases v <;> cases w with
    | inl x' => rfl
    | inr w => cases w <;> rfl

noncomputable def residualTYEventEquiv [Fintype X] [Fintype Y] [Fintype Z] (a : Y) :
    {p : PairingOn (ClassVertices X {y : Y // y ≠ a} Z) //
      DirectedCrossEvent X {y : Y // y ≠ a} Z p} ≃
    {q : PairingOn (ResidualVertices (none : Option (ClassVertices X Y Z)) (some (yVertex X Y Z a))) //
      Respects q (fun v w => TDirection X Y Z v.val w.val)} :=
  Equiv.subtypeEquiv (relabel (deleteTYEquiv X Y Z a)) (by
    intro p
    have h := respects_relabel (deleteTYEquiv X Y Z a) p
      (fun v w => TDirection X Y Z v.val w.val)
    rw [directedCrossEvent_respects]
    simp only [Respects,crossDirection_deleteTY] at h
    exact h.symm)

theorem card_TY_exception [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z + 1 = 2*(k+1)) (a : Y) :
    Nat.card {p : PairingOn (Option (ClassVertices X Y Z)) //
      ExceptPairEvent p none (some (yVertex X Y Z a)) (TDirection X Y Z)} =
      Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-1) (Fintype.card Z : ℤ) := by
  have hres : Fintype.card {y : Y // y ≠ a} + 1 = Fintype.card Y := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos := Fintype.card_pos_iff.mpr (Nonempty.intro a)
    omega
  have hsum' : Fintype.card X + Fintype.card {y : Y // y ≠ a} + Fintype.card Z = 2*k := by omega
  rw [natCard_exceptPairEvent _ _ (by simp), ← Nat.card_congr (residualTYEventEquiv X Y Z a)]
  rw [natCard_directedCrossEvent_finite k hsum']
  congr 1
  omega

theorem card_YT_exception [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z + 1 = 2*(k+1)) (a : Y) :
    Nat.card {p : PairingOn (Option (ClassVertices X Y Z)) //
      ExceptPairEvent p (some (yVertex X Y Z a)) none (TDirection X Y Z)} =
      Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-1) (Fintype.card Z : ℤ) := by
  rw [← natCard_exceptPair_reverse none (some (yVertex X Y Z a)) (by simp)]
  exact card_TY_exception X Y Z k hsum a

def tyPairEmbedding : Bool × Y ↪ Option (ClassVertices X Y Z) × Option (ClassVertices X Y Z) where
  toFun q := if q.1 then (some (yVertex X Y Z q.2),none) else (none,some (yVertex X Y Z q.2))
  inj' := by
    rintro ⟨s,a⟩ ⟨t,b⟩ h
    cases s <;> cases t <;> simp_all [yVertex]

noncomputable def tyPairs [Fintype Y] : Finset (Option (ClassVertices X Y Z) × Option (ClassVertices X Y Z)) :=
  Finset.univ.map (tyPairEmbedding X Y Z)

theorem tyPairs_not_ordinary [Fintype Y] :
    ∀ e ∈ tyPairs X Y Z, ¬ TDirection X Y Z e.1 e.2 := by
  intro e he
  obtain ⟨⟨s,a⟩,_,rfl⟩ := Finset.mem_map.mp he
  cases s <;> exact id

theorem card_tyPairs [Fintype Y] : (tyPairs X Y Z).card = 2 * Fintype.card Y := by
  simp [tyPairs,Fintype.card_prod]

theorem card_one_TY_or_YT [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z + 1 = 2*(k+1)) :
    Nat.card {p : PairingOn (Option (ClassVertices X Y Z)) //
      OneExceptional p (TDirection X Y Z) (tyPairs X Y Z)} =
      2 * Fintype.card Y *
        Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-1) (Fintype.card Z : ℤ) := by
  rw [natCard_oneExceptional _ _ (tyPairs_not_ordinary X Y Z)]
  have hterm (e : {e // e ∈ tyPairs X Y Z}) :
      Nat.card {p : PairingOn (Option (ClassVertices X Y Z)) //
        ExceptPairEvent p e.val.1 e.val.2 (TDirection X Y Z)} =
        Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-1) (Fintype.card Z : ℤ) := by
    rcases e with ⟨e,he⟩
    obtain ⟨⟨s,a⟩,_,rfl⟩ := Finset.mem_map.mp he
    cases s with
    | false => exact card_TY_exception X Y Z k hsum a
    | true => exact card_YT_exception X Y Z k hsum a
  simp_rw [hterm]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, card_tyPairs, Nat.cast_id]


end Crown.ExceptionalCounts

/-!
# The six directed pair types in the comparison count

The four colours describe incidence to the smaller and larger rows, in that
order. Endpoint pairs are ordered. Prescribed ranks use the rank convention
of `Crown.Ranks`, and an unprescribed entry is completed by zero.
-/
namespace Crown.PairTypes
open Crown.Ranks Crown.Orientations

inductive Colour where
  | X | Y | Z | T
  deriving DecidableEq

open Colour

instance : Fintype Colour where
  elems := {X, Y, Z, T}
  complete := by intro a; cases a <;> simp

def bits : Colour → Bool × Bool
  | X => (true, false)
  | Y => (false, true)
  | Z => (true, true)
  | T => (false, false)

def colourOfBits : Bool × Bool → Colour
  | (true, false) => X
  | (false, true) => Y
  | (true, true) => Z
  | (false, false) => T

theorem bits_colourOfBits : ∀ b : Bool × Bool, bits (colourOfBits b) = b := by
  decide +kernel

theorem colourOfBits_bits : ∀ a : Colour, colourOfBits (bits a) = a := by
  decide +kernel

def colourEquiv : Colour ≃ Bool × Bool where
  toFun := bits
  invFun := colourOfBits
  left_inv := colourOfBits_bits
  right_inv := bits_colourOfBits

def smallerEntry (a b : Colour) : Option (Fin 3) :=
  entry ((bits a).1, (bits b).1) false

def largerEntry (a b : Colour) : Option (Fin 3) :=
  entry ((bits a).2, (bits b).2) false

def Ordinary (a b : Colour) : Prop :=
  (a = X ∧ b = Y) ∨ (a = X ∧ b = Z) ∨ (a = Z ∧ b = Y)

def Exceptional (a b : Colour) : Prop :=
  (a = Y ∧ b = Y) ∨ (a = T ∧ b = Y) ∨ (a = Y ∧ b = T)

def Allowed (a b : Colour) : Prop := Ordinary a b ∨ Exceptional a b

instance (a b : Colour) : Decidable (Ordinary a b) := by unfold Ordinary; infer_instance
instance (a b : Colour) : Decidable (Exceptional a b) := by unfold Exceptional; infer_instance
instance (a b : Colour) : Decidable (Allowed a b) := by unfold Allowed; infer_instance

/-- Precisely XY, XZ, ZY, YY, TY and YT give a strict directed comparison. -/
theorem local_strict_iff : ∀ a b : Colour,
    completeEntry (smallerEntry a b) false < completeEntry (largerEntry a b) false ↔
      Allowed a b := by decide +kernel

theorem local_exceptional_iff : ∀ a b : Colour, Allowed a b →
    (smallerEntry a b = none ↔ Exceptional a b) := by decide +kernel

theorem local_larger_fixed : ∀ a b : Colour, Allowed a b → largerEntry a b ≠ none := by
  decide +kernel

theorem local_fixed_iff : ∀ a b : Colour,
    (smallerEntry a b ≠ none ∧ largerEntry a b ≠ none ∧
      completeEntry (smallerEntry a b) false < completeEntry (largerEntry a b) false) ↔
      Ordinary a b := by decide +kernel

theorem ordinary_no_T : ∀ a b : Colour, Ordinary a b → a ≠ T ∧ b ≠ T := by
  decide +kernel

theorem allowed_T_exceptional : ∀ a b : Colour,
    Allowed a b → (a = T ∨ b = T) → Exceptional a b := by decide +kernel

theorem allowed_not_TT : ∀ a b : Colour, Allowed a b → ¬ (a = T ∧ b = T) := by
  decide +kernel

def smaller {I : Type*} (p : I → Colour × Colour) : NeighbourRow I :=
  fun i => ((bits (p i).1).1, (bits (p i).2).1)

def larger {I : Type*} (p : I → Colour × Colour) : NeighbourRow I :=
  fun i => ((bits (p i).1).2, (bits (p i).2).2)

def AtMostOneExceptional {I : Type*} (p : I → Colour × Colour) : Prop :=
  ∀ i j, Exceptional (p i).1 (p i).2 → Exceptional (p j).1 (p j).2 → i = j

theorem strict_iff_allowed {I : Type*} (p : I → Colour × Colour) :
    StrictBelow (zeroRow (smaller p) (fun _ => false))
      (zeroRow (larger p) (fun _ => false)) ↔ ∀ i, Allowed (p i).1 (p i).2 := by
  exact forall_congr' (fun i => local_strict_iff (p i).1 (p i).2)

theorem exceptional_iff_zero_bits : ∀ a b : Colour, Allowed a b →
    (Exceptional a b ↔ ((bits a).1, (bits b).1) = (false, false)) := by
  decide +kernel

/-- Multiple unprescribed entries are excluded explicitly, as in the counting rule. -/
theorem global_directed_iff {I : Type*} (p : I → Colour × Colour) :
    (¬ DoubleStar (smaller p) ∧ ¬ DoubleStar (larger p) ∧
      StrictBelow (zeroRow (smaller p) (fun _ => false))
        (zeroRow (larger p) (fun _ => false))) ↔
      ((∀ i, Allowed (p i).1 (p i).2) ∧ AtMostOneExceptional p) := by
  constructor
  · rintro ⟨hN, _, hs⟩
    have ha := (strict_iff_allowed p).mp hs
    refine ⟨ha, ?_⟩
    intro i j hi hj
    by_contra hij
    exact hN ⟨i, j, hij,
      (exceptional_iff_zero_bits _ _ (ha i)).mp hi,
      (exceptional_iff_zero_bits _ _ (ha j)).mp hj⟩
  · rintro ⟨ha, huniq⟩
    refine ⟨?_, ?_, (strict_iff_allowed p).mpr ha⟩
    · rintro ⟨i, j, hij, hi, hj⟩
      exact hij (huniq i j ((exceptional_iff_zero_bits _ _ (ha i)).mpr hi)
        ((exceptional_iff_zero_bits _ _ (ha j)).mpr hj))
    · rintro ⟨i, _, _, hi, _⟩
      apply local_larger_fixed (p i).1 (p i).2 (ha i)
      exact (entry_none_iff _ false).mpr hi

/-- The fixed/fixed case consists exactly of the three ordinary types. -/
theorem global_fixed_iff {I : Type*} (p : I → Colour × Colour) :
    (Fixed (row (smaller p) (fun _ => false)) ∧
      Fixed (row (larger p) (fun _ => false)) ∧
      StrictBelow (zeroRow (smaller p) (fun _ => false))
        (zeroRow (larger p) (fun _ => false))) ↔
      ∀ i, Ordinary (p i).1 (p i).2 := by
  constructor
  · rintro ⟨hN, hM, hs⟩ i
    exact (local_fixed_iff _ _).mp ⟨hN i, hM i, hs i⟩
  · intro h
    refine ⟨fun i => ((local_fixed_iff _ _).mpr (h i)).1,
      fun i => ((local_fixed_iff _ _).mpr (h i)).2.1,
      fun i => ((local_fixed_iff _ _).mpr (h i)).2.2⟩

/-- Read the colour of an endpoint in a coordinate presentation. -/
def endpoint {I : Type*} (p : I → Colour × Colour) (v : I × Bool) : Colour :=
  if v.2 then (p v.1).2 else (p v.1).1

theorem T_endpoint_exceptional {I : Type*} (p : I → Colour × Colour)
    (ha : ∀ i, Allowed (p i).1 (p i).2) (v : I × Bool)
    (hv : endpoint p v = T) : Exceptional (p v.1).1 (p v.1).2 := by
  apply allowed_T_exceptional _ _ (ha v.1)
  cases hb : v.2
  · exact Or.inl (by simpa [endpoint, hb] using hv)
  · exact Or.inr (by simpa [endpoint, hb] using hv)

theorem T_endpoint_unique {I : Type*} (p : I → Colour × Colour)
    (ha : ∀ i, Allowed (p i).1 (p i).2) (hu : AtMostOneExceptional p)
    (v w : I × Bool) (hv : endpoint p v = T) (hw : endpoint p w = T) : v = w := by
  have hi : v.1 = w.1 := hu v.1 w.1 (T_endpoint_exceptional p ha v hv)
    (T_endpoint_exceptional p ha w hw)
  rcases v with ⟨i, a⟩
  rcases w with ⟨j, b⟩
  dsimp at hi
  subst j
  congr 1
  cases a <;> cases b <;> simp_all [endpoint]
  all_goals exact False.elim (allowed_not_TT _ _ (ha i) ⟨by assumption, by assumption⟩)

/-- P06: two T vertices are impossible in a comparable pair of retained rows. -/
theorem T_endpoint_card_le_one {k : Nat} (p : Fin k → Colour × Colour)
    (h : ¬ DoubleStar (smaller p) ∧ ¬ DoubleStar (larger p) ∧
      StrictBelow (zeroRow (smaller p) (fun _ => false))
        (zeroRow (larger p) (fun _ => false))) :
    (Finset.univ.filter (fun v : Fin k × Bool => endpoint p v = T)).card ≤ 1 := by
  obtain ⟨ha, hu⟩ := (global_directed_iff p).mp h
  apply Finset.card_le_one.mpr
  intro v hv w hw
  exact T_endpoint_unique p ha hu v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

end Crown.PairTypes

/-! The comparison event on the full oriented-unordered pairing space.
Colours are arbitrary incidence labels. The predicates below refer to
actual directed pairs; their equivalence with rank comparisons is separate
from the cardinality calculation. -/

namespace Crown.MatchingProbabilities

open Crown.Matchings Crown.MatchingCounts Crown.ExceptionalCounts Crown.PairTypes


variable {V : Type*} [DecidableEq V]

theorem directedPair_ne (p : PairingOn V) (a b : V) (h : DirectedPair p a b) : a ≠ b :=
  fun he => h.2.1 (he ▸ h.1)

theorem vertex_incident (p : PairingOn V) (v : V) :
    ∃ a b, DirectedPair p a b ∧ (v = a ∨ v = b) := by
  by_cases hv : v ∈ p.1
  · let b := p.2 ⟨v,hv⟩
    exact ⟨v,b.val,⟨hv,b.property,fun _ _ => rfl⟩,Or.inl rfl⟩
  · let a := p.2.symm ⟨v,hv⟩
    exact ⟨a.val,v,⟨a.property,hv,fun _ _ => p.2.apply_symm_apply ⟨v,hv⟩⟩,Or.inr rfl⟩

theorem ordinary_exceptional_disjoint :
    ∀ a b : Colour, Ordinary a b → ¬ Exceptional a b := by decide +kernel

def Comparison (col : V → Colour) (p : PairingOn V) : Prop :=
  (∀ a b, DirectedPair p a b → Allowed (col a) (col b)) ∧
    ∀ a b c d, DirectedPair p a b → DirectedPair p c d →
      Exceptional (col a) (col b) → Exceptional (col c) (col d) → a = c

def ordinaryRelation (col : V → Colour) : V → V → Prop :=
  fun a b => Ordinary (col a) (col b)

noncomputable def exceptionPairs [Fintype V] (col : V → Colour) : Finset (V × V) :=
  Finset.univ.filter (fun q => q.1 ≠ q.2 ∧ Exceptional (col q.1) (col q.2))

theorem comparison_iff_event [Fintype V] (col : V → Colour) (p : PairingOn V) :
    Comparison col p ↔
      Respects p (ordinaryRelation col) ∨ OneExceptional p (ordinaryRelation col) (exceptionPairs col) := by
  constructor
  · rintro ⟨hall,huniq⟩
    by_cases hex : ∃ a b, DirectedPair p a b ∧ Exceptional (col a) (col b)
    · obtain ⟨a,b,hab,hex⟩ := hex
      right
      refine ⟨⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,directedPair_ne p a b hab,hex⟩⟩,hab,?_⟩
      intro c d hcd
      rcases hall c d hcd with ho | he
      · exact Or.inr ho
      · exact Or.inl (huniq c d a b hcd hab he hex)
    · left
      intro a b hab
      exact (hall a b hab).resolve_right (fun he => hex ⟨a,b,hab,he⟩)
  · rintro (hR | ⟨e,he⟩)
    · refine ⟨fun a b hab => Or.inl (hR a b hab),?_⟩
      intro a b c d hab _ hex _
      exact False.elim (ordinary_exceptional_disjoint _ _ (hR a b hab) hex)
    · have hex := (Finset.mem_filter.mp e.property).2.2
      refine ⟨?_,?_⟩
      · intro a b hab
        rcases he.2 a b hab with ha | ho
        · have hab' : DirectedPair p e.val.1 b := ha ▸ hab
          have hb := directedPair_same_first p e.val.1 b e.val.2 hab' he.1
          exact Or.inr (by simpa [ha,hb] using hex)
        · exact Or.inl ho
      · intro a b c d hab hcd heab hecd
        have ha := (he.2 a b hab).resolve_right (fun ho => ordinary_exceptional_disjoint _ _ ho heab)
        have hc := (he.2 c d hcd).resolve_right (fun ho => ordinary_exceptional_disjoint _ _ ho hecd)
        exact ha.trans hc.symm

theorem comparison_T_unique (col : V → Colour) (p : PairingOn V) (h : Comparison col p)
    (v w : V) (hv : col v = Colour.T) (hw : col w = Colour.T) : v = w := by
  obtain ⟨a,b,hab,hvab⟩ := vertex_incident p v
  obtain ⟨c,d,hcd,hwcd⟩ := vertex_incident p w
  have hea : Exceptional (col a) (col b) := allowed_T_exceptional _ _ (h.1 a b hab) (by
    rcases hvab with rfl | rfl
    · exact Or.inl hv
    · exact Or.inr hv)
  have hec : Exceptional (col c) (col d) := allowed_T_exceptional _ _ (h.1 c d hcd) (by
    rcases hwcd with rfl | rfl
    · exact Or.inl hw
    · exact Or.inr hw)
  have hac := h.2 a b c d hab hcd hea hec
  subst c
  have hbd := directedPair_same_first p a b d hab hcd
  subst d
  have hn := allowed_not_TT _ _ (h.1 a b hab)
  rcases hvab with rfl | rfl <;> rcases hwcd with rfl | rfl
  · rfl
  · exact False.elim (hn ⟨hv,hw⟩)
  · exact False.elim (hn ⟨hw,hv⟩)
  · rfl

theorem comparison_T_card_le_one [Fintype V] (col : V → Colour) (p : PairingOn V)
    (h : Comparison col p) : (Finset.univ.filter (fun v => col v = Colour.T)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro v hv w hw
  exact comparison_T_unique col p h v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

theorem comparison_relabel {W : Type*} [DecidableEq W] (e : V ≃ W)
    (col : W → Colour) (p : PairingOn V) :
    Comparison col (relabel e p) ↔ Comparison (fun v => col (e v)) p := by
  constructor
  · rintro ⟨hall,huniq⟩
    refine ⟨fun a b hab => hall (e a) (e b) ((directedPair_relabel e p a b).mpr hab),?_⟩
    intro a b c d hab hcd heab hecd
    apply e.injective
    exact huniq (e a) (e b) (e c) (e d) ((directedPair_relabel e p a b).mpr hab)
      ((directedPair_relabel e p c d).mpr hcd) heab hecd
  · rintro ⟨hall,huniq⟩
    constructor
    · intro a b hab
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      exact hall a b ((directedPair_relabel e p a b).mp hab)
    · intro a b c d hab hcd heab hecd
      obtain ⟨a,rfl⟩ := e.surjective a
      obtain ⟨b,rfl⟩ := e.surjective b
      obtain ⟨c,rfl⟩ := e.surjective c
      obtain ⟨d,rfl⟩ := e.surjective d
      exact congrArg e (huniq a b c d ((directedPair_relabel e p a b).mp hab)
        ((directedPair_relabel e p c d).mp hcd) heab hecd)

section TaggedClasses

variable (X Y Z : Type*)

def classColour : ClassVertices X Y Z → Colour
  | Sum.inl _ => Colour.X
  | Sum.inr (Sum.inl _) => Colour.Y
  | Sum.inr (Sum.inr _) => Colour.Z

def optionColour : Option (ClassVertices X Y Z) → Colour
  | none => Colour.T
  | some v => classColour X Y Z v

theorem ordinary_classColour (v w : ClassVertices X Y Z) :
    Ordinary (classColour X Y Z v) (classColour X Y Z w) ↔ CrossDirection X Y Z v w := by
  rcases v with x | y | z <;> rcases w with x' | y' | z' <;>
    simp [classColour,Ordinary,CrossDirection]

theorem ordinaryRelation_classColour : ordinaryRelation (classColour X Y Z) = CrossDirection X Y Z := by
  funext v w
  exact propext (ordinary_classColour X Y Z v w)

theorem exceptionPairs_classColour [Fintype X] [Fintype Y] [Fintype Z] :
    exceptionPairs (classColour X Y Z) = yyPairs X Y Z := by
  ext ⟨v, w⟩
  simp only [exceptionPairs, Finset.mem_filter, Finset.mem_univ, true_and,
    yyPairs, Finset.mem_map, Prod.exists]
  constructor
  · rintro ⟨hne, hex⟩
    rcases v with x | (y | z) <;> rcases w with x' | (y' | z') <;>
      simp [classColour, Exceptional] at hex
    exact ⟨y, y', fun he => hne (by rw [he]), rfl⟩
  · rintro ⟨y, y', hne, heq⟩
    have hv : v = Sum.inr (Sum.inl y) := (congrArg Prod.fst heq).symm
    have hw : w = Sum.inr (Sum.inl y') := (congrArg Prod.snd heq).symm
    subst hv; subst hw
    refine ⟨fun h => hne (Sum.inl_injective (Sum.inr_injective h)), ?_⟩
    simp [classColour, Exceptional]

theorem comparison_classColour [Fintype X] [Fintype Y] [Fintype Z]
    (p : PairingOn (ClassVertices X Y Z)) :
    Comparison (classColour X Y Z) p ↔
      Respects p (CrossDirection X Y Z) ∨ OneExceptional p (CrossDirection X Y Z) (yyPairs X Y Z) := by
  rw [comparison_iff_event,ordinaryRelation_classColour,exceptionPairs_classColour]

theorem card_comparison_classColour [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z = 2*(k+1)) :
    Nat.card {p : PairingOn (ClassVertices X Y Z) // Comparison (classColour X Y Z) p} =
      Arithmetic.M ((k+1 : ℕ) : ℤ) (Fintype.card X : ℤ) (Fintype.card Y : ℤ) (Fintype.card Z : ℤ) +
      Fintype.card Y * (Fintype.card Y-1) *
        Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-2) (Fintype.card Z : ℤ) := by
  let e := Equiv.subtypeEquivProp (show
      (fun p : PairingOn (ClassVertices X Y Z) => Comparison (classColour X Y Z) p) =
      (fun p => Respects p (CrossDirection X Y Z) ∨ OneExceptional p (CrossDirection X Y Z) (yyPairs X Y Z)) from by
    funext p
    exact propext (comparison_classColour X Y Z p))
  rw [Nat.card_congr e,card_ordinary_or_YY X Y Z k hsum]

theorem ordinaryRelation_optionColour :
    ordinaryRelation (optionColour X Y Z) = TDirection X Y Z := by
  funext v w
  apply propext
  cases v with
  | none => cases w <;> simp [ordinaryRelation,optionColour,Ordinary,TDirection]
  | some v => cases w with
    | none => simp [ordinaryRelation,optionColour,Ordinary,TDirection]
    | some w => exact ordinary_classColour X Y Z v w

theorem allowed_none_left (v : Option (ClassVertices X Y Z)) :
    Allowed Colour.T (optionColour X Y Z v) ↔ ∃ y, v = some (yVertex X Y Z y) := by
  cases v with
  | none => simp [optionColour,Allowed,Ordinary,Exceptional]
  | some v => rcases v with x | y | z <;>
      simp [optionColour,classColour,Allowed,Ordinary,Exceptional,yVertex]

theorem allowed_none_right (v : Option (ClassVertices X Y Z)) :
    Allowed (optionColour X Y Z v) Colour.T ↔ ∃ y, v = some (yVertex X Y Z y) := by
  cases v with
  | none => simp [optionColour,Allowed,Ordinary,Exceptional]
  | some v => rcases v with x | y | z <;>
      simp [optionColour,classColour,Allowed,Ordinary,Exceptional,yVertex]

theorem mem_tyPairs_iff [Fintype Y] (a b : Option (ClassVertices X Y Z)) :
    (a,b) ∈ tyPairs X Y Z ↔
      (∃ y, a = none ∧ b = some (yVertex X Y Z y)) ∨
      (∃ y, a = some (yVertex X Y Z y) ∧ b = none) := by
  constructor
  · intro h
    obtain ⟨⟨s,y⟩,_,he⟩ := Finset.mem_map.mp h
    cases s
    · exact Or.inl ⟨y,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
    · exact Or.inr ⟨y,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm⟩
  · rintro (⟨y,rfl,rfl⟩ | ⟨y,rfl,rfl⟩)
    · exact Finset.mem_map.mpr ⟨(false,y),Finset.mem_univ _,rfl⟩
    · exact Finset.mem_map.mpr ⟨(true,y),Finset.mem_univ _,rfl⟩

theorem comparison_optionColour [Fintype X] [Fintype Y] [Fintype Z]
    (p : PairingOn (Option (ClassVertices X Y Z))) :
    Comparison (optionColour X Y Z) p ↔
      OneExceptional p (TDirection X Y Z) (tyPairs X Y Z) := by
  constructor
  · intro h
    obtain ⟨a,b,hab,ht⟩ := vertex_incident p none
    have he : (a,b) ∈ tyPairs X Y Z := by
      apply (mem_tyPairs_iff X Y Z a b).mpr
      rcases ht with ht | ht
      · subst a
        obtain ⟨y,rfl⟩ := (allowed_none_left X Y Z b).mp (h.1 none b hab)
        exact Or.inl ⟨y,rfl,rfl⟩
      · subst b
        obtain ⟨y,rfl⟩ := (allowed_none_right X Y Z a).mp (h.1 a none hab)
        exact Or.inr ⟨y,rfl,rfl⟩
    have hex : Exceptional (optionColour X Y Z a) (optionColour X Y Z b) :=
      allowed_T_exceptional _ _ (h.1 a b hab) (by
        rcases ht with ht | ht
        · exact Or.inl (by rw [← ht]; rfl)
        · exact Or.inr (by rw [← ht]; rfl))
    refine ⟨⟨(a,b),he⟩,hab,?_⟩
    intro c d hcd
    rcases h.1 c d hcd with ho | he'
    · right
      exact Eq.mp (congrFun (congrFun (ordinaryRelation_optionColour X Y Z) c) d) ho
    · exact Or.inl (h.2 c d a b hcd hab he' hex)
  · rintro ⟨e,he⟩
    apply (comparison_iff_event (optionColour X Y Z) p).mpr
    right
    have hem : e.val ∈ exceptionPairs (optionColour X Y Z) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,directedPair_ne p _ _ he.1,?_⟩
      rcases (mem_tyPairs_iff X Y Z e.val.1 e.val.2).mp e.property with
        ⟨y,ha,hb⟩ | ⟨y,ha,hb⟩ <;>
        simp [ha,hb,optionColour,classColour,yVertex,Exceptional]
    refine ⟨⟨e.val,hem⟩,he.1,?_⟩
    intro a b hab
    rcases he.2 a b hab with ha | ho
    · exact Or.inl ha
    · right
      exact Eq.mp (congrFun (congrFun (ordinaryRelation_optionColour X Y Z).symm a) b) ho

theorem card_comparison_optionColour [Fintype X] [Fintype Y] [Fintype Z]
    (k : ℕ) (hsum : Fintype.card X + Fintype.card Y + Fintype.card Z + 1 = 2*(k+1)) :
    Nat.card {p : PairingOn (Option (ClassVertices X Y Z)) // Comparison (optionColour X Y Z) p} =
      2 * Fintype.card Y *
        Arithmetic.M (k : ℤ) (Fintype.card X : ℤ) ((Fintype.card Y : ℤ)-1) (Fintype.card Z : ℤ) := by
  let e := Equiv.subtypeEquivProp (show
      (fun p : PairingOn (Option (ClassVertices X Y Z)) => Comparison (optionColour X Y Z) p) =
      (fun p => OneExceptional p (TDirection X Y Z) (tyPairs X Y Z)) from by
    funext p
    exact propext (comparison_optionColour X Y Z p))
  rw [Nat.card_congr e,card_one_TY_or_YT X Y Z k hsum]

end TaggedClasses

abbrev ColourClass (col : V → Colour) (c : Colour) := {v : V // col v = c}

noncomputable def noTEquiv (col : V → Colour) (ht : ∀ v, col v ≠ Colour.T) :
    ClassVertices (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z) ≃ V where
  toFun
    | Sum.inl v => v.val
    | Sum.inr (Sum.inl v) => v.val
    | Sum.inr (Sum.inr v) => v.val
  invFun v := if hx : col v = Colour.X then Sum.inl ⟨v,hx⟩
    else if hy : col v = Colour.Y then Sum.inr (Sum.inl ⟨v,hy⟩)
    else Sum.inr (Sum.inr ⟨v,by cases h : col v <;> simp_all⟩)
  left_inv v := by
    rcases v with x | y | z
    · simp [x.property]
    · simp [y.property]
    · simp [z.property]
  right_inv v := by dsimp; split_ifs <;> rfl

theorem noTEquiv_colour (col : V → Colour) (ht : ∀ v, col v ≠ Colour.T)
    (v : ClassVertices (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z)) :
    col (noTEquiv col ht v) =
      classColour (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z) v := by
  rcases v with x | y | z
  · exact x.property
  · exact y.property
  · exact z.property

noncomputable def oneTEquiv (col : V → Colour) (t : V) (ht : col t = Colour.T)
    (hunique : ∀ v, col v = Colour.T → v = t) :
    Option (ClassVertices (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z)) ≃ V where
  toFun
    | none => t
    | some (Sum.inl v) => v.val
    | some (Sum.inr (Sum.inl v)) => v.val
    | some (Sum.inr (Sum.inr v)) => v.val
  invFun v := if hx : col v = Colour.X then some (Sum.inl ⟨v,hx⟩)
    else if hy : col v = Colour.Y then some (Sum.inr (Sum.inl ⟨v,hy⟩))
    else if hz : col v = Colour.Z then some (Sum.inr (Sum.inr ⟨v,hz⟩))
    else none
  left_inv v := by
    cases v with
    | none => simp [ht]
    | some v =>
        rcases v with x | y | z
        · simp [x.property]
        · simp [y.property]
        · simp [z.property]
  right_inv v := by
    dsimp
    split_ifs with hx hy hz
    · rfl
    · rfl
    · rfl
    · apply (hunique v _).symm
      cases h : col v <;> simp_all

theorem oneTEquiv_colour (col : V → Colour) (t : V) (ht : col t = Colour.T)
    (hunique : ∀ v, col v = Colour.T → v = t)
    (v : Option (ClassVertices (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z))) :
    col (oneTEquiv col t ht hunique v) =
      optionColour (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z) v := by
  cases v with
  | none => exact ht
  | some v =>
      rcases v with x | y | z
      · exact x.property
      · exact y.property
      · exact z.property

noncomputable def comparisonNoTEquiv [Fintype V] (col : V → Colour) (ht : ∀ v, col v ≠ Colour.T) :
    {p : PairingOn (ClassVertices (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z)) //
      Comparison (classColour (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z)) p} ≃
    {p : PairingOn V // Comparison col p} :=
  Equiv.subtypeEquiv (relabel (noTEquiv col ht)) (by
    intro p
    have h := comparison_relabel (noTEquiv col ht) col p
    simp only [noTEquiv_colour] at h
    exact h.symm)

noncomputable def comparisonOneTEquiv [Fintype V] (col : V → Colour) (t : V) (ht : col t = Colour.T)
    (hunique : ∀ v, col v = Colour.T → v = t) :
    {p : PairingOn (Option (ClassVertices (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z))) //
      Comparison (optionColour (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z)) p} ≃
    {p : PairingOn V // Comparison col p} :=
  Equiv.subtypeEquiv (relabel (oneTEquiv col t ht hunique)) (by
    intro p
    have h := comparison_relabel (oneTEquiv col t ht hunique) col p
    simp only [oneTEquiv_colour] at h
    exact h.symm)

theorem card_comparison_noT [Fintype V] (col : V → Colour) (ht : ∀ v, col v ≠ Colour.T)
    (k : ℕ) (hcard : Fintype.card V = 2*(k+1)) :
    Nat.card {p : PairingOn V // Comparison col p} =
      Arithmetic.M ((k+1 : ℕ) : ℤ) (Fintype.card (ColourClass col Colour.X) : ℤ)
        (Fintype.card (ColourClass col Colour.Y) : ℤ) (Fintype.card (ColourClass col Colour.Z) : ℤ) +
      Fintype.card (ColourClass col Colour.Y) * (Fintype.card (ColourClass col Colour.Y)-1) *
        Arithmetic.M (k : ℤ) (Fintype.card (ColourClass col Colour.X) : ℤ)
          ((Fintype.card (ColourClass col Colour.Y) : ℤ)-2) (Fintype.card (ColourClass col Colour.Z) : ℤ) := by
  have hsum := (Fintype.card_congr (noTEquiv col ht)).trans hcard
  simp only [ClassVertices,Fintype.card_sum] at hsum
  rw [← Nat.card_congr (comparisonNoTEquiv col ht)]
  exact card_comparison_classColour _ _ _ k (by omega)

theorem card_comparison_oneT [Fintype V] (col : V → Colour) (t : V) (ht : col t = Colour.T)
    (hunique : ∀ v, col v = Colour.T → v = t)
    (k : ℕ) (hcard : Fintype.card V = 2*(k+1)) :
    Nat.card {p : PairingOn V // Comparison col p} =
      2 * Fintype.card (ColourClass col Colour.Y) *
        Arithmetic.M (k : ℤ) (Fintype.card (ColourClass col Colour.X) : ℤ)
          ((Fintype.card (ColourClass col Colour.Y) : ℤ)-1) (Fintype.card (ColourClass col Colour.Z) : ℤ) := by
  have hsum := (Fintype.card_congr (oneTEquiv col t ht hunique)).trans hcard
  simp only [ClassVertices,Fintype.card_sum,Fintype.card_option] at hsum
  rw [← Nat.card_congr (comparisonOneTEquiv col t ht hunique)]
  exact card_comparison_optionColour _ _ _ k (by omega)

theorem card_comparison_multipleT [Fintype V] (col : V → Colour)
    (v w : V) (hv : col v = Colour.T) (hw : col w = Colour.T) (hne : v ≠ w) :
    Nat.card {p : PairingOn V // Comparison col p} = 0 := by
  have : IsEmpty {p : PairingOn V // Comparison col p} :=
    ⟨fun p => hne (comparison_T_unique col p.val p.property v w hv hw)⟩
  exact Nat.card_of_isEmpty


end Crown.MatchingProbabilities

namespace Crown.MatchingRanks

open Crown.Matchings Crown.MatchingProbabilities Crown.PairTypes Crown.Orientations Crown.Ranks

theorem coordinates_directedPair {k : ℕ} (p : OrientedPairing k) (i : Fin k) :
    DirectedPair (constrainedEquiv k p) (coordinates p (i,false)) (coordinates p (i,true)) := by
  refine ⟨coordinates_first_mem p i,coordinates_second_not_mem p i,?_⟩
  intro ha hb
  apply Subtype.ext
  rfl

theorem directedPair_coordinates {k : ℕ} (p : OrientedPairing k) (a b : Fin (2*k))
    (h : DirectedPair (constrainedEquiv k p) a b) :
    ∃ i : Fin k, coordinates p (i,false) = a ∧ coordinates p (i,true) = b := by
  obtain ⟨i,hi⟩ := (firstCoordinates p.1).surjective ⟨a,h.1⟩
  refine ⟨i,congrArg Subtype.val hi,?_⟩
  change (p.2 (firstCoordinates p.1 i)).val = b
  rw [hi]
  exact congrArg Subtype.val (h.2.2 h.1 h.2.1)

noncomputable def pairColours {k : ℕ} (col : Fin (2*k) → Colour)
    (p : OrientedPairing k) : Fin k → Colour × Colour :=
  fun i => (col (coordinates p (i,false)),col (coordinates p (i,true)))

theorem comparison_coordinates {k : ℕ} (col : Fin (2*k) → Colour) (p : OrientedPairing k) :
    Comparison col (constrainedEquiv k p) ↔
      (∀ i, Allowed (pairColours col p i).1 (pairColours col p i).2) ∧
      AtMostOneExceptional (pairColours col p) := by
  constructor
  · intro h
    refine ⟨fun i => h.1 _ _ (coordinates_directedPair p i),?_⟩
    intro i j hi hj
    have he := h.2 _ _ _ _ (coordinates_directedPair p i) (coordinates_directedPair p j) hi hj
    exact congrArg Prod.fst ((coordinates p).injective he)
  · rintro ⟨hall,huniq⟩
    constructor
    · intro a b hab
      obtain ⟨i,rfl,rfl⟩ := directedPair_coordinates p a b hab
      exact hall i
    · intro a b c d hab hcd heab hecd
      obtain ⟨i,rfl,rfl⟩ := directedPair_coordinates p a b hab
      obtain ⟨j,rfl,rfl⟩ := directedPair_coordinates p c d hcd
      exact congrArg (fun i => coordinates p (i,false)) (huniq i j heab hecd)

theorem comparison_iff_rank {k : ℕ} (col : Fin (2*k) → Colour) (p : OrientedPairing k) :
    Comparison col (constrainedEquiv k p) ↔
      ¬ DoubleStar (smaller (pairColours col p)) ∧
      ¬ DoubleStar (larger (pairColours col p)) ∧
      StrictBelow (zeroRow (smaller (pairColours col p)) (fun _ => false))
        (zeroRow (larger (pairColours col p)) (fun _ => false)) := by
  rw [comparison_coordinates]
  exact (global_directed_iff (pairColours col p)).symm

noncomputable def neighbourRow {k : ℕ} (N : Fin (2*k) → Bool) (p : OrientedPairing k) :
    NeighbourRow (Fin k) :=
  fun i => (N (coordinates p (i,false)),N (coordinates p (i,true)))

def incidenceColour {k : ℕ} (N M : Fin (2*k) → Bool) : Fin (2*k) → Colour :=
  fun v => colourOfBits (N v,M v)

theorem smaller_incidence {k : ℕ} (N M : Fin (2*k) → Bool) (p : OrientedPairing k) :
    smaller (pairColours (incidenceColour N M) p) = neighbourRow N p := by
  funext i
  simp [smaller,pairColours,incidenceColour,neighbourRow,bits_colourOfBits]

theorem larger_incidence {k : ℕ} (N M : Fin (2*k) → Bool) (p : OrientedPairing k) :
    larger (pairColours (incidenceColour N M) p) = neighbourRow M p := by
  funext i
  simp [larger,pairColours,incidenceColour,neighbourRow,bits_colourOfBits]

theorem incidence_comparison_iff_rank {k : ℕ} (N M : Fin (2*k) → Bool) (p : OrientedPairing k) :
    Comparison (incidenceColour N M) (constrainedEquiv k p) ↔
      ¬ DoubleStar (neighbourRow N p) ∧ ¬ DoubleStar (neighbourRow M p) ∧
      StrictBelow (zeroRow (neighbourRow N p) (fun _ => false))
        (zeroRow (neighbourRow M p) (fun _ => false)) := by
  rw [comparison_iff_rank,smaller_incidence,larger_incidence]

theorem pairBad_iff_comparison {k : ℕ} (N M : Fin (2*k) → Bool) (p : OrientedPairing k) :
    PairBad (neighbourRow N p) (neighbourRow M p) (fun _ => false) ↔
      Comparison (incidenceColour N M) (constrainedEquiv k p) ∨
      Comparison (incidenceColour M N) (constrainedEquiv k p) := by
  rw [incidence_comparison_iff_rank,incidence_comparison_iff_rank]
  unfold PairBad
  tauto

theorem opposite_comparisons_disjoint {k : ℕ} (hk : 0 < k)
    (N M : Fin (2*k) → Bool) (p : OrientedPairing k) :
    ¬ (Comparison (incidenceColour N M) (constrainedEquiv k p) ∧
      Comparison (incidenceColour M N) (constrainedEquiv k p)) := by
  rintro ⟨h,h'⟩
  have hab := ((incidence_comparison_iff_rank N M p).mp h).2.2 ⟨0,hk⟩
  have hba := ((incidence_comparison_iff_rank M N p).mp h').2.2 ⟨0,hk⟩
  exact (lt_asymm hab hba)


end Crown.MatchingRanks

/-! Counts for the union of the two strict comparison directions. -/

namespace Crown.MatchingBadCounts

open Crown.Matchings Crown.MatchingProbabilities Crown.PairTypes
open scoped BigOperators


variable {V : Type*} [DecidableEq V]

theorem colour_classes_card [Fintype V] (col : V → Colour) :
    Fintype.card (ColourClass col Colour.X) + Fintype.card (ColourClass col Colour.Y) +
      Fintype.card (ColourClass col Colour.Z) + Fintype.card (ColourClass col Colour.T) =
      Fintype.card V := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv col)
  rw [Fintype.card_sigma] at h
  change (∑ c ∈ ({Colour.X,Colour.Y,Colour.Z,Colour.T} : Finset Colour),
    Fintype.card (ColourClass col c)) = Fintype.card V at h
  simpa [Nat.add_assoc] using h

abbrev swapColour : Colour → Colour
  | .X => .Y
  | .Y => .X
  | .Z => .Z
  | .T => .T

theorem swapColour_involutive : ∀ c, swapColour (swapColour c) = c := by decide +kernel

theorem swapColour_eq_iff : ∀ a b, swapColour a = b ↔ a = swapColour b := by decide +kernel

theorem allowed_swap_disjoint : ∀ a b, Allowed a b → ¬ Allowed (swapColour a) (swapColour b) := by
  decide +kernel

noncomputable def colourClassSwapEquiv (col : V → Colour) (c : Colour) :
    ColourClass (fun v => swapColour (col v)) c ≃ ColourClass col (swapColour c) :=
  Equiv.subtypeEquivProp (by funext v; exact propext (swapColour_eq_iff (col v) c))

@[simp] theorem card_colourClass_swap [Fintype V] (col : V → Colour) (c : Colour) :
    Fintype.card (ColourClass (fun v => swapColour (col v)) c) =
      Fintype.card (ColourClass col (swapColour c)) :=
  Fintype.card_congr (colourClassSwapEquiv col c)

def BadComparison (col : V → Colour) (p : PairingOn V) : Prop :=
  Comparison col p ∨ Comparison (fun v => swapColour (col v)) p

theorem comparison_swap_disjoint [Nonempty V] (col : V → Colour) (p : PairingOn V) :
    ¬ (Comparison col p ∧ Comparison (fun v => swapColour (col v)) p) := by
  rintro ⟨h,h'⟩
  obtain ⟨a,b,hab,_⟩ := vertex_incident p (Classical.choice (inferInstance : Nonempty V))
  exact allowed_swap_disjoint _ _ (h.1 a b hab) (h'.1 a b hab)

theorem card_badComparison [Fintype V] [Nonempty V] (col : V → Colour) :
    Nat.card {p : PairingOn V // BadComparison col p} =
      Nat.card {p : PairingOn V // Comparison col p} +
      Nat.card {p : PairingOn V // Comparison (fun v => swapColour (col v)) p} := by
  unfold BadComparison
  rw [Nat.card_congr (subtypeOrEquiv _ _ (show Disjoint (fun p : PairingOn V => Comparison col p)
      (fun p => Comparison (fun v => swapColour (col v)) p) from by
    intro q h h' p hp
    exact comparison_swap_disjoint col p ⟨h p hp,h' p hp⟩)), Nat.card_sum]

theorem card_badComparison_noT [Fintype V] (col : V → Colour) (ht : ∀ v, col v ≠ Colour.T)
    (k : ℕ) (hcard : Fintype.card V = 2*(k+1)) :
    Nat.card {p : PairingOn V // BadComparison col p} =
      Arithmetic.P (k+1) (Fintype.card (ColourClass col Colour.X))
        (Fintype.card (ColourClass col Colour.Y)) (Fintype.card (ColourClass col Colour.Z)) 0 := by
  haveI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have ht' : ∀ v, swapColour (col v) ≠ Colour.T := by
    intro v hv
    exact ht v ((swapColour_eq_iff _ _).mp hv)
  rw [card_badComparison,card_comparison_noT col ht k hcard,
    card_comparison_noT (fun v => swapColour (col v)) ht' k hcard]
  simp only [card_colourClass_swap]
  simp only [swapColour]
  rw [Arithmetic.M_swap_xy ((k+1 : ℕ) : ℤ)
    (Fintype.card (ColourClass col Colour.Y) : ℤ) (Fintype.card (ColourClass col Colour.X) : ℤ)
    (Fintype.card (ColourClass col Colour.Z) : ℤ)]
  rw [Arithmetic.M_swap_xy (k : ℤ) (Fintype.card (ColourClass col Colour.Y) : ℤ)
    ((Fintype.card (ColourClass col Colour.X) : ℤ)-2) (Fintype.card (ColourClass col Colour.Z) : ℤ)]
  simp only [Arithmetic.P,if_true,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
  omega

theorem card_badComparison_oneT [Fintype V] (col : V → Colour) (t : V) (ht : col t = Colour.T)
    (hunique : ∀ v, col v = Colour.T → v = t)
    (k : ℕ) (hcard : Fintype.card V = 2*(k+1)) :
    Nat.card {p : PairingOn V // BadComparison col p} =
      Arithmetic.P (k+1) (Fintype.card (ColourClass col Colour.X))
        (Fintype.card (ColourClass col Colour.Y)) (Fintype.card (ColourClass col Colour.Z)) 1 := by
  haveI : Nonempty V := ⟨t⟩
  have ht' : swapColour (col t) = Colour.T := by simp [ht,swapColour]
  have hu' : ∀ v, swapColour (col v) = Colour.T → v = t := by
    intro v hv
    exact hunique v ((swapColour_eq_iff _ _).mp hv)
  rw [card_badComparison,card_comparison_oneT col t ht hunique k hcard,
    card_comparison_oneT (fun v => swapColour (col v)) t ht' hu' k hcard]
  simp only [card_colourClass_swap]
  simp only [swapColour]
  rw [Arithmetic.M_swap_xy (k : ℤ) (Fintype.card (ColourClass col Colour.Y) : ℤ)
    ((Fintype.card (ColourClass col Colour.X) : ℤ)-1) (Fintype.card (ColourClass col Colour.Z) : ℤ)]
  simp [Arithmetic.P,Nat.cast_add]

theorem card_badComparison_multipleT [Fintype V] (col : V → Colour)
    (v w : V) (hv : col v = Colour.T) (hw : col w = Colour.T) (hne : v ≠ w) :
    Nat.card {p : PairingOn V // BadComparison col p} = 0 := by
  haveI : Nonempty V := ⟨v⟩
  rw [card_badComparison,card_comparison_multipleT col v w hv hw hne,
    card_comparison_multipleT (fun v => swapColour (col v)) v w (by simp [hv,swapColour])
      (by simp [hw,swapColour]) hne]

theorem card_badComparison_eq_P [Fintype V] (col : V → Colour)
    (k : ℕ) (hcard : Fintype.card V = 2*(k+1)) :
    Nat.card {p : PairingOn V // BadComparison col p} =
      Arithmetic.P (k+1) (Fintype.card (ColourClass col Colour.X))
        (Fintype.card (ColourClass col Colour.Y)) (Fintype.card (ColourClass col Colour.Z))
        (Fintype.card (ColourClass col Colour.T)) := by
  by_cases h0 : Fintype.card (ColourClass col Colour.T) = 0
  · have ht : ∀ v, col v ≠ Colour.T := by
      intro v hv
      have hp := Fintype.card_pos_iff.mpr (Nonempty.intro (⟨v,hv⟩ : ColourClass col Colour.T))
      change 0 < Fintype.card (ColourClass col Colour.T) at hp
      omega
    rw [h0]
    exact card_badComparison_noT col ht k hcard
  · by_cases h1 : Fintype.card (ColourClass col Colour.T) = 1
    · obtain ⟨t,ht⟩ := Fintype.card_eq_one_iff.mp h1
      rw [h1]
      exact card_badComparison_oneT col t.val t.property
        (fun v hv => congrArg Subtype.val (ht ⟨v,hv⟩)) k hcard
    · obtain ⟨v,hv⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (ColourClass col Colour.T))
      have hw : ∃ w : ColourClass col Colour.T, w ≠ ⟨v,hv⟩ := by
        by_contra h
        have he : ∀ w : ColourClass col Colour.T, w = ⟨v,hv⟩ := by simpa using h
        exact h1 (Fintype.card_eq_one_iff.mpr ⟨⟨v,hv⟩,he⟩)
      obtain ⟨w,hw⟩ := hw
      rw [card_badComparison_multipleT col w.val v w.property hv
        (fun he => hw (Subtype.ext he)),Arithmetic.P_eq_zero_of_two_le_t (by omega)]

theorem swap_colourOfBits : ∀ a b : Bool, swapColour (colourOfBits (a,b)) = colourOfBits (b,a) := by
  decide +kernel

theorem swap_incidenceColour {k : ℕ} (N M : Fin (2*k) → Bool) :
    (fun v => swapColour (MatchingRanks.incidenceColour N M v)) =
      MatchingRanks.incidenceColour M N := by
  funext v
  exact swap_colourOfBits (N v) (M v)

theorem pairBad_iff_badComparison {k : ℕ} (N M : Fin (2*k) → Bool) (p : OrientedPairing k) :
    Crown.Orientations.PairBad (MatchingRanks.neighbourRow N p) (MatchingRanks.neighbourRow M p)
      (fun _ => false) ↔ BadComparison (MatchingRanks.incidenceColour N M) (constrainedEquiv k p) := by
  rw [MatchingRanks.pairBad_iff_comparison,BadComparison,swap_incidenceColour]

noncomputable def badMatchingEventEquiv {k : ℕ} (N M : Fin (2*k) → Bool) :
    {p : OrientedPairing k // Crown.Orientations.PairBad (MatchingRanks.neighbourRow N p)
      (MatchingRanks.neighbourRow M p) (fun _ => false)} ≃
    {p : PairingOn (Fin (2*k)) // BadComparison (MatchingRanks.incidenceColour N M) p} :=
  Equiv.subtypeEquiv (constrainedEquiv k) (by intro p; exact pairBad_iff_badComparison N M p)

theorem card_badMatchingEvent (k : ℕ) (N M : Fin (2*(k+1)) → Bool) :
    Nat.card {p : OrientedPairing (k+1) // Crown.Orientations.PairBad (MatchingRanks.neighbourRow N p)
      (MatchingRanks.neighbourRow M p) (fun _ => false)} =
      Arithmetic.P (k+1) (Fintype.card (ColourClass (MatchingRanks.incidenceColour N M) Colour.X))
        (Fintype.card (ColourClass (MatchingRanks.incidenceColour N M) Colour.Y))
        (Fintype.card (ColourClass (MatchingRanks.incidenceColour N M) Colour.Z))
        (Fintype.card (ColourClass (MatchingRanks.incidenceColour N M) Colour.T)) := by
  rw [Nat.card_congr (badMatchingEventEquiv N M)]
  exact card_badComparison_eq_P _ k (Fintype.card_fin _)


end Crown.MatchingBadCounts

/-! Exact fixed/fixed comparison count, including colour classes with T vertices. -/

namespace Crown.MatchingFixedCounts

open Crown.Matchings Crown.MatchingCounts Crown.MatchingProbabilities Crown.MatchingBadCounts
open Crown.MatchingRanks Crown.PairTypes Crown.Orientations Crown.Ranks


variable {V : Type*} [DecidableEq V]

theorem respects_no_T (col : V → Colour) (p : PairingOn V)
    (h : Respects p (ordinaryRelation col)) : ∀ v, col v ≠ Colour.T := by
  intro v hv
  obtain ⟨a,b,hab,ha | hb⟩ := vertex_incident p v
  · exact (ordinary_no_T _ _ (h a b hab)).1 (ha ▸ hv)
  · exact (ordinary_no_T _ _ (h a b hab)).2 (hb ▸ hv)

noncomputable def ordinaryNoTEquiv [Fintype V] (col : V → Colour) (ht : ∀ v, col v ≠ Colour.T) :
    {p : PairingOn (ClassVertices (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z)) //
      DirectedCrossEvent (ColourClass col Colour.X) (ColourClass col Colour.Y) (ColourClass col Colour.Z) p} ≃
    {p : PairingOn V // Respects p (ordinaryRelation col)} :=
  Equiv.subtypeEquiv (relabel (noTEquiv col ht)) (by
    intro p
    rw [respects_relabel,directedCrossEvent_respects]
    simp only [Respects,ordinaryRelation,noTEquiv_colour,ordinary_classColour]
    rfl)

theorem card_ordinary_noT [Fintype V] (col : V → Colour) (ht : ∀ v, col v ≠ Colour.T)
    (k : ℕ) (hcard : Fintype.card V = 2*k) :
    Nat.card {p : PairingOn V // Respects p (ordinaryRelation col)} =
      Arithmetic.M k (Fintype.card (ColourClass col Colour.X)) (Fintype.card (ColourClass col Colour.Y))
        (Fintype.card (ColourClass col Colour.Z)) := by
  rw [← Nat.card_congr (ordinaryNoTEquiv col ht)]
  apply natCard_directedCrossEvent_finite
  have h := (Fintype.card_congr (noTEquiv col ht)).trans hcard
  simpa only [ClassVertices,Fintype.card_sum,Nat.add_assoc] using h

theorem card_ordinary [Fintype V] (col : V → Colour)
    (k : ℕ) (hcard : Fintype.card V = 2*k) :
    Nat.card {p : PairingOn V // Respects p (ordinaryRelation col)} =
      Arithmetic.M k (Fintype.card (ColourClass col Colour.X)) (Fintype.card (ColourClass col Colour.Y))
        (Fintype.card (ColourClass col Colour.Z)) := by
  by_cases ht : ∀ v, col v ≠ Colour.T
  · exact card_ordinary_noT col ht k hcard
  · push Not at ht
    obtain ⟨v,hv⟩ := ht
    haveI : IsEmpty {p : PairingOn V // Respects p (ordinaryRelation col)} :=
      ⟨fun p => respects_no_T col p.val p.property v hv⟩
    rw [Nat.card_of_isEmpty]
    have hp := Fintype.card_pos_iff.mpr (Nonempty.intro (⟨v,hv⟩ : ColourClass col Colour.T))
    change 0 < Fintype.card (ColourClass col Colour.T) at hp
    have hs := colour_classes_card col
    unfold Arithmetic.M
    split_ifs with h
    · omega
    · rfl

def FixedComparison (col : V → Colour) (p : PairingOn V) : Prop :=
  Respects p (ordinaryRelation col) ∨ Respects p (ordinaryRelation (fun v => swapColour (col v)))

theorem card_fixedComparison [Fintype V] [Nonempty V] (col : V → Colour)
    (k : ℕ) (hcard : Fintype.card V = 2*k) :
    Nat.card {p : PairingOn V // FixedComparison col p} =
      2 * Arithmetic.M k (Fintype.card (ColourClass col Colour.X)) (Fintype.card (ColourClass col Colour.Y))
        (Fintype.card (ColourClass col Colour.Z)) := by
  unfold FixedComparison
  rw [Nat.card_congr (subtypeOrEquiv _ _ (show Disjoint (fun p : PairingOn V => Respects p (ordinaryRelation col))
      (fun p => Respects p (ordinaryRelation (fun v => swapColour (col v)))) from by
    intro q h h' p hp
    obtain ⟨a,b,hab,_⟩ := vertex_incident p (Classical.choice (inferInstance : Nonempty V))
    exact allowed_swap_disjoint _ _ (Or.inl (h p hp a b hab)) (Or.inl (h' p hp a b hab)))),Nat.card_sum]
  rw [card_ordinary col k hcard,card_ordinary (fun v => swapColour (col v)) k hcard]
  simp only [card_colourClass_swap]
  simp only [swapColour]
  rw [Arithmetic.M_swap_xy (k : ℤ) (Fintype.card (ColourClass col Colour.Y) : ℤ)
    (Fintype.card (ColourClass col Colour.X) : ℤ) (Fintype.card (ColourClass col Colour.Z) : ℤ)]
  omega

theorem ordinary_iff_fixed_rank {k : ℕ} (col : Fin (2*k) → Colour) (p : OrientedPairing k) :
    Respects (constrainedEquiv k p) (ordinaryRelation col) ↔
      Fixed (row (smaller (pairColours col p)) (fun _ => false)) ∧
      Fixed (row (larger (pairColours col p)) (fun _ => false)) ∧
      StrictBelow (zeroRow (smaller (pairColours col p)) (fun _ => false))
        (zeroRow (larger (pairColours col p)) (fun _ => false)) := by
  rw [global_fixed_iff]
  constructor
  · intro h i
    exact h _ _ (coordinates_directedPair p i)
  · intro h a b hab
    obtain ⟨i,rfl,rfl⟩ := directedPair_coordinates p a b hab
    exact h i

def FixedPairBad {I : Type*} (N M : NeighbourRow I) : Prop :=
  Fixed (row N (fun _ => false)) ∧ Fixed (row M (fun _ => false)) ∧
    (StrictBelow (zeroRow N (fun _ => false)) (zeroRow M (fun _ => false)) ∨
      StrictBelow (zeroRow M (fun _ => false)) (zeroRow N (fun _ => false)))

theorem fixedPairBad_iff_fixedComparison {k : ℕ} (N M : Fin (2*k) → Bool) (p : OrientedPairing k) :
    FixedPairBad (neighbourRow N p) (neighbourRow M p) ↔
      FixedComparison (incidenceColour N M) (constrainedEquiv k p) := by
  unfold FixedComparison
  rw [swap_incidenceColour,ordinary_iff_fixed_rank,ordinary_iff_fixed_rank,
    smaller_incidence,larger_incidence,smaller_incidence,larger_incidence]
  unfold FixedPairBad
  tauto

noncomputable def fixedMatchingEventEquiv {k : ℕ} (N M : Fin (2*k) → Bool) :
    {p : OrientedPairing k // FixedPairBad (neighbourRow N p) (neighbourRow M p)} ≃
    {p : PairingOn (Fin (2*k)) // FixedComparison (incidenceColour N M) p} :=
  Equiv.subtypeEquiv (constrainedEquiv k) (by intro p; exact fixedPairBad_iff_fixedComparison N M p)

theorem card_fixedMatchingEvent (k : ℕ) (hk : 0 < k) (N M : Fin (2*k) → Bool) :
    Nat.card {p : OrientedPairing k // FixedPairBad (neighbourRow N p) (neighbourRow M p)} =
      2 * Arithmetic.M k (Fintype.card (ColourClass (incidenceColour N M) Colour.X))
        (Fintype.card (ColourClass (incidenceColour N M) Colour.Y))
        (Fintype.card (ColourClass (incidenceColour N M) Colour.Z)) := by
  haveI : Nonempty (Fin (2*k)) := ⟨⟨0,by omega⟩⟩
  rw [Nat.card_congr (fixedMatchingEventEquiv N M)]
  exact card_fixedComparison _ k (Fintype.card_fin _)

theorem fixedMatchingEvent5_le (N M : Fin 10 → Bool) :
    Nat.card {p : OrientedPairing 5 // FixedPairBad (neighbourRow N p) (neighbourRow M p)} ≤ 432 := by
  rw [card_fixedMatchingEvent 5 (by decide)]
  have h := Arithmetic.M5_le (Fintype.card (ColourClass (incidenceColour (k := 5) N M) Colour.X))
    (Fintype.card (ColourClass (incidenceColour (k := 5) N M) Colour.Y))
    (Fintype.card (ColourClass (incidenceColour (k := 5) N M) Colour.Z))
  norm_num only at ⊢
  omega


end Crown.MatchingFixedCounts

namespace Crown.MatchingFirstSetCounts
open Crown.Matchings


noncomputable def firstSetPairEquiv {k : ℕ} (s : FirstSets k) (a : First s) (b : Second s) :
    {p : OrientedPairing k // p.1 = s ∧ DirectedPair (constrainedEquiv k p) a.val b.val} ≃
    {e : First s ≃ Second s // e a = b} where
  toFun p := by
    rcases p with ⟨⟨t,e⟩,ht,hpair⟩
    cases ht
    exact ⟨e,hpair.2.2 a.property b.property⟩
  invFun e := ⟨⟨s,e.val⟩,rfl,a.property,b.property,fun _ _ => e.property⟩
  left_inv p := by
    rcases p with ⟨⟨t,e⟩,ht,hpair⟩
    cases ht
    rfl
  right_inv _ := rfl

theorem card_firstSetPair {k : ℕ} (s : FirstSets k) (a : First s) (b : Second s) :
    Nat.card {p : OrientedPairing k // p.1 = s ∧ DirectedPair (constrainedEquiv k p) a.val b.val} =
      (k-1).factorial := by
  rw [Nat.card_congr (firstSetPairEquiv s a b),Nat.card_eq_fintype_card,
    card_fixedFirstSet_prescribedPair]

theorem card_firstSetPair_le {k : ℕ} (S : Finset (Fin (2*k))) (a b : Fin (2*k)) :
    Nat.card {p : OrientedPairing k // p.1.val = S ∧ DirectedPair (constrainedEquiv k p) a b} ≤
      (k-1).factorial := by
  by_cases he : Nonempty {p : OrientedPairing k // p.1.val = S ∧ DirectedPair (constrainedEquiv k p) a b}
  · obtain ⟨p⟩ := he
    let s := p.val.1
    have hS : s.val = S := p.property.1
    have ha : a ∈ s.val := p.property.2.1
    have hb : b ∉ s.val := p.property.2.2.1
    let e : {p : OrientedPairing k // p.1.val = S ∧ DirectedPair (constrainedEquiv k p) a b} ≃
        {p : OrientedPairing k // p.1 = s ∧ DirectedPair (constrainedEquiv k p) a b} :=
      Equiv.subtypeEquivProp (by
        funext q
        apply propext
        constructor
        · intro h
          exact ⟨Subtype.ext (h.1.trans hS.symm),h.2⟩
        · intro h
          exact ⟨(congrArg Subtype.val h.1).trans hS,h.2⟩)
    rw [Nat.card_congr e]
    exact (card_firstSetPair s ⟨a,ha⟩ ⟨b,hb⟩).le
  · haveI : IsEmpty {p : OrientedPairing k // p.1.val = S ∧ DirectedPair (constrainedEquiv k p) a b} :=
      not_nonempty_iff.mp he
    simp


end Crown.MatchingFirstSetCounts

/-! The first-endpoint restriction for a central triple.
All incidence functions are arbitrary Boolean neighbourhoods on the full
vertex set. The matching coordinate choice only enumerates its pairs. -/

namespace Crown.TripleFirstSets
open Crown.Matchings Crown.MatchingRanks Crown.Orientations Crown.Ranks

noncomputable def rankRow {k : Nat} (N : Fin (2*k) → Bool) (p : OrientedPairing k) :
    InitialRow (Fin k) := row (neighbourRow N p) (fun _ => false)

def TriplePattern {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k) : Prop :=
  Fixed (rankRow l p) ∧ OneStar (rankRow c p) ∧ Fixed (rankRow u p) ∧
    PotentialBelow (rankRow l p) (rankRow c p) ∧
    PotentialBelow (rankRow c p) (rankRow u p)

theorem entry_zero_iff (b : Bool × Bool) :
    entry b false = some 0 ↔ b = (true,false) := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem entry_one_iff (b : Bool × Bool) :
    entry b false = some 1 ↔ b = (true,true) := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem entry_two_iff (b : Bool × Bool) :
    entry b false = some 2 ↔ b = (false,true) := by
  rcases b with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem outside_bits {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (j : Fin k) (hj : rankRow c p j = none)
    (i : Fin k) (hij : i ≠ j) :
    neighbourRow l p i = (true,false) ∧ neighbourRow c p i = (true,true) ∧
      neighbourRow u p i = (false,true) := by
  have hv := central_triple_values (rankRow l p) (rankRow c p) (rankRow u p)
    j h.1 h.2.1 h.2.2.1 hj h.2.2.2.1 h.2.2.2.2 i hij
  exact ⟨(entry_zero_iff _).mp hv.1, (entry_one_iff _).mp hv.2.1,
    (entry_two_iff _).mp hv.2.2⟩

theorem outside_neighbours {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (j : Fin k) (hj : rankRow c p j = none)
    (i : Fin k) (hij : i ≠ j) (b : Bool) :
    l (coordinates p (i,b)) = !b ∧ c (coordinates p (i,b)) = true ∧
      u (coordinates p (i,b)) = b := by
  have hv := outside_bits l c u p h j hj i hij
  cases b with
  | false => exact ⟨congrArg Prod.fst hv.1, congrArg Prod.fst hv.2.1,
      congrArg Prod.fst hv.2.2⟩
  | true => exact ⟨congrArg Prod.snd hv.1, congrArg Prod.snd hv.2.1,
      congrArg Prod.snd hv.2.2⟩

theorem star_neighbours {k : Nat} (c : Fin (2*k) → Bool) (p : OrientedPairing k)
    (j : Fin k) (hj : rankRow c p j = none) (b : Bool) :
    c (coordinates p (j,b)) = false := by
  have hv := (entry_none_iff (neighbourRow c p j) false).mp hj
  cases b with
  | false => exact congrArg Prod.fst hv
  | true => exact congrArg Prod.snd hv

theorem centre_nonneighbours {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (j : Fin k) (hj : rankRow c p j = none)
    (v : Fin (2*k)) :
    c v = false ↔ v = coordinates p (j,false) ∨ v = coordinates p (j,true) := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (coordinates p).surjective v
  by_cases hij : i = j
  · subst i
    constructor
    · intro _
      cases b with
      | false => exact Or.inl rfl
      | true => exact Or.inr rfl
    · intro _
      exact star_neighbours c p j hj b
  · have hv := (outside_neighbours l c u p h j hj i hij b).2.1
    constructor
    · intro hf
      rw [hv] at hf
      contradiction
    · rintro (he | he)
      · exact False.elim (hij (congrArg Prod.fst ((coordinates p).injective he)))
      · exact False.elim (hij (congrArg Prod.fst ((coordinates p).injective he)))

theorem coordinate_ne_star {k : Nat} (p : OrientedPairing k) (j i : Fin k) (b : Bool)
    (ha : coordinates p (i,b) ≠ coordinates p (j,false))
    (hb : coordinates p (i,b) ≠ coordinates p (j,true)) : i ≠ j := by
  intro he
  subst i
  cases b with
  | false => exact ha rfl
  | true => exact hb rfl

theorem residual_first_set {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (j : Fin k) (hj : rankRow c p j = none)
    (v : Fin (2*k)) (ha : v ≠ coordinates p (j,false))
    (hb : v ≠ coordinates p (j,true)) : v ∈ p.1.val ↔ l v = true := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (coordinates p).surjective v
  have hij := coordinate_ne_star p j i b ha hb
  have hv := (outside_neighbours l c u p h j hj i hij b).1
  cases b with
  | false => exact iff_of_true (coordinates_first_mem p i) hv
  | true => exact iff_of_false (coordinates_second_not_mem p i) (by
      rw [hv]
      decide)

theorem residual_neighbour_complements {k : Nat} (l c u : Fin (2*k) → Bool)
    (p : OrientedPairing k) (h : TriplePattern l c u p)
    (j : Fin k) (hj : rankRow c p j = none)
    (v : Fin (2*k)) (ha : v ≠ coordinates p (j,false))
    (hb : v ≠ coordinates p (j,true)) : u v = true ↔ l v = false := by
  obtain ⟨⟨i,b⟩,rfl⟩ := (coordinates p).surjective v
  have hij := coordinate_ne_star p j i b ha hb
  have hv := outside_neighbours l c u p h j hj i hij b
  rw [hv.1, hv.2.2]
  cases b <;> decide

theorem centre_degree {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (j : Fin k) (hj : rankRow c p j = none) :
    (Finset.univ.filter (fun v => c v = true)).card = 2*k-2 := by
  have hz : Finset.univ.filter (fun v => c v = false) =
      {coordinates p (j,false), coordinates p (j,true)} := by
    ext v
    simp [centre_nonneighbours l c u p h j hj v]
  have hzcard : (Finset.univ.filter (fun v => c v = false)).card = 2 := by
    rw [hz]
    simp [coordinates_pair_distinct p j]
  have hp : ∀ v, (¬ c v = true) ↔ c v = false := by
    intro v
    cases c v <;> decide
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (2*k)))) (fun v => c v = true)
  simp only [hp, hzcard, Finset.card_univ, Fintype.card_fin] at hsum
  omega

end Crown.TripleFirstSets

namespace Crown.TripleFirstSets
open Crown.Matchings Crown.MatchingRanks Crown.Orientations Crown.Ranks

/-- Replacing one distinguished first endpoint by one or both endpoints
changes the neighbourhood size by at most one. -/
theorem degree_of_residual_first_set {V : Type*} [Fintype V] [DecidableEq V]
    (N : V → Bool) (S : Finset V) (k : Nat) (hcard : S.card = k)
    (a b : V) (haS : a ∈ S) (hbS : b ∉ S)
    (hres : ∀ v, v ≠ a → v ≠ b → (v ∈ S ↔ N v = true))
    (hstar : N a = true ∨ N b = true) :
    (Finset.univ.filter (fun v => N v = true)).card = k ∨
      (Finset.univ.filter (fun v => N v = true)).card = k+1 := by
  have hab : a ≠ b := by
    rintro rfl
    exact hbS haS
  have hk : 0 < k := by
    rw [← hcard]
    exact Finset.card_pos.mpr ⟨a,haS⟩
  cases ha : N a <;> cases hb : N b
  · simp [ha,hb] at hstar
  · have he : Finset.univ.filter (fun v => N v = true) = insert b (S.erase a) := by
      ext v
      by_cases hva : v = a
      · subst v
        simp [ha,hb,hab,hab.symm,haS,hbS]
      by_cases hvb : v = b
      · subst v
        simp [ha,hb,hab,hab.symm,haS,hbS]
      simp [hva,hvb,← hres v hva hvb]
    left
    rw [he, Finset.card_insert_of_notMem (by simp [hbS]), Finset.card_erase_of_mem haS, hcard]
    omega
  · have he : Finset.univ.filter (fun v => N v = true) = S := by
      ext v
      by_cases hva : v = a
      · subst v
        simp [ha,haS]
      by_cases hvb : v = b
      · subst v
        simp [hb,hbS]
      simp [← hres v hva hvb]
    exact Or.inl ((congrArg Finset.card he).trans hcard)
  · have he : Finset.univ.filter (fun v => N v = true) = insert b S := by
      ext v
      by_cases hva : v = a
      · subst v
        simp [ha,haS]
      by_cases hvb : v = b
      · subst v
        simp [hb]
      simp [hvb,← hres v hva hvb]
    right
    rw [he, Finset.card_insert_of_notMem hbS, hcard]

theorem fixed_star_has_neighbour {k : Nat} (N : Fin (2*k) → Bool)
    (p : OrientedPairing k) (h : Fixed (rankRow N p)) (j : Fin k) :
    N (coordinates p (j,false)) = true ∨ N (coordinates p (j,true)) = true := by
  have hn := h j
  by_cases ha : N (coordinates p (j,false)) = true
  · exact Or.inl ha
  right
  by_contra hb
  apply hn
  apply (entry_none_iff (neighbourRow N p j) false).mpr
  change (N (coordinates p (j,false)),N (coordinates p (j,true))) = (false,false)
  have hfa : N (coordinates p (j,false)) = false := Bool.eq_false_iff.mpr ha
  have hfb : N (coordinates p (j,true)) = false := Bool.eq_false_iff.mpr hb
  rw [hfa,hfb]

theorem lower_degree {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (j : Fin k) (hj : rankRow c p j = none) :
    (Finset.univ.filter (fun v => l v = true)).card = k ∨
      (Finset.univ.filter (fun v => l v = true)).card = k+1 :=
  degree_of_residual_first_set l p.1.val k p.1.property
    (coordinates p (j,false)) (coordinates p (j,true))
    (coordinates_first_mem p j) (coordinates_second_not_mem p j)
    (residual_first_set l c u p h j hj) (fixed_star_has_neighbour l p h.1 j)

theorem upper_degree {k : Nat} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (j : Fin k) (hj : rankRow c p j = none) :
    (Finset.univ.filter (fun v => u v = true)).card = k ∨
      (Finset.univ.filter (fun v => u v = true)).card = k+1 := by
  have hs : (p.1.valᶜ).card = k := by
    rw [Finset.card_compl]
    simp only [Fintype.card_fin, p.1.property]
    omega
  apply degree_of_residual_first_set u p.1.valᶜ k hs
    (coordinates p (j,true)) (coordinates p (j,false))
  · simpa using coordinates_second_not_mem p j
  · simpa using coordinates_first_mem p j
  · intro v hvb hva
    have hfirst := residual_first_set l c u p h j hj v hva hvb
    have hcomp := residual_neighbour_complements l c u p h j hj v hva hvb
    rw [Finset.mem_compl, hfirst, hcomp]
    cases l v <;> decide
  · exact (fixed_star_has_neighbour u p h.2.2.1 j).symm

end Crown.TripleFirstSets

/-! The central-triple count. A fixed central pair and a specified ordering
of the two outer rows determine the entire remaining first-endpoint set. -/

namespace Crown.MatchingTripleCounts
open Crown.Matchings Crown.MatchingFirstSetCounts Crown.MatchingRanks Crown.TripleFirstSets


noncomputable def candidateSet {k : ℕ} (N : Fin (2*k) → Bool) (a b : Fin (2*k)) : Finset (Fin (2*k)) :=
  insert a (Finset.univ.filter (fun v => v ≠ a ∧ v ≠ b ∧ N v = true))

theorem firstSet_eq_candidate {k : ℕ} (N : Fin (2*k) → Bool) (p : OrientedPairing k)
    (a b : Fin (2*k)) (ha : a ∈ p.1.val) (hb : b ∉ p.1.val)
    (hres : ∀ v, v ≠ a → v ≠ b → (v ∈ p.1.val ↔ N v = true)) :
    p.1.val = candidateSet N a b := by
  have hab : a ≠ b := fun he => hb (he ▸ ha)
  ext v
  by_cases hva : v = a
  · subst v
    simp [candidateSet,ha]
  by_cases hvb : v = b
  · subst v
    simp [candidateSet,hb,hab.symm]
  simp [candidateSet,hva,hvb,hres v hva hvb]

theorem triple_firstSet_pair {k : ℕ} (l c u : Fin (2*k) → Bool) (p : OrientedPairing k)
    (h : TriplePattern l c u p) (a b : Fin (2*k)) (hab : a ≠ b)
    (hshape : ∀ v, c v = false ↔ v = a ∨ v = b) :
    (p.1.val = candidateSet l a b ∧ DirectedPair (constrainedEquiv k p) a b) ∨
      (p.1.val = candidateSet l b a ∧ DirectedPair (constrainedEquiv k p) b a) := by
  obtain ⟨j,hj,_⟩ := h.2.1
  have ha := (centre_nonneighbours l c u p h j hj a).mp ((hshape a).mpr (Or.inl rfl))
  have hb := (centre_nonneighbours l c u p h j hj b).mp ((hshape b).mpr (Or.inr rfl))
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (hab (ha.trans hb.symm))
  · left
    have hpair : DirectedPair (constrainedEquiv k p) a b := by
      rw [ha,hb]
      exact coordinates_directedPair p j
    refine ⟨firstSet_eq_candidate l p a b hpair.1 hpair.2.1 ?_,hpair⟩
    intro v hva hvb
    exact residual_first_set l c u p h j hj v (ha ▸ hva) (hb ▸ hvb)
  · right
    have hpair : DirectedPair (constrainedEquiv k p) b a := by
      rw [ha,hb]
      exact coordinates_directedPair p j
    refine ⟨firstSet_eq_candidate l p b a hpair.1 hpair.2.1 ?_,hpair⟩
    intro v hvb hva
    exact residual_first_set l c u p h j hj v (hb ▸ hvb) (ha ▸ hva)
  · exact False.elim (hab (ha.trans hb.symm))

noncomputable def firstSetPairEvent {k : ℕ} (S : Finset (Fin (2*k))) (a b : Fin (2*k)) :
    Finset (OrientedPairing k) :=
  Finset.univ.filter (fun p => p.1.val = S ∧ DirectedPair (constrainedEquiv k p) a b)

theorem firstSetPairEvent_card_le {k : ℕ} (S : Finset (Fin (2*k))) (a b : Fin (2*k)) :
    (firstSetPairEvent S a b).card ≤ (k-1).factorial := by
  simpa only [firstSetPairEvent,Nat.card_eq_fintype_card,Fintype.card_subtype] using
    card_firstSetPair_le S a b

noncomputable def orderedTripleEvent {k : ℕ} (l c u : Fin (2*k) → Bool) : Finset (OrientedPairing k) :=
  Finset.univ.filter (TriplePattern l c u)

theorem orderedTripleEvent_card_le {k : ℕ} (l c u : Fin (2*k) → Bool)
    (a b : Fin (2*k)) (hab : a ≠ b) (hshape : ∀ v, c v = false ↔ v = a ∨ v = b) :
    (orderedTripleEvent l c u).card ≤ 2 * (k-1).factorial := by
  have hsub : orderedTripleEvent l c u ⊆
      firstSetPairEvent (candidateSet l a b) a b ∪ firstSetPairEvent (candidateSet l b a) b a := by
    intro p hp
    have h := triple_firstSet_pair l c u p (Finset.mem_filter.mp hp).2 a b hab hshape
    simpa only [firstSetPairEvent,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] using h
  calc
    _ ≤ (firstSetPairEvent (candidateSet l a b) a b ∪ firstSetPairEvent (candidateSet l b a) b a).card :=
      Finset.card_le_card hsub
    _ ≤ (firstSetPairEvent (candidateSet l a b) a b).card +
        (firstSetPairEvent (candidateSet l b a) b a).card := Finset.card_union_le ..
    _ ≤ 2 * (k-1).factorial := by
      have h1 := firstSetPairEvent_card_le (candidateSet l a b) a b
      have h2 := firstSetPairEvent_card_le (candidateSet l b a) b a
      omega

noncomputable def tripleEvent {k : ℕ} (l c u : Fin (2*k) → Bool) : Finset (OrientedPairing k) :=
  orderedTripleEvent l c u ∪ orderedTripleEvent u c l

theorem tripleEvent_card_le {k : ℕ} (l c u : Fin (2*k) → Bool) :
    (tripleEvent l c u).card ≤ 4 * (k-1).factorial := by
  by_cases he : (tripleEvent l c u).Nonempty
  · obtain ⟨p,hp⟩ := he
    have hshape : ∃ a b : Fin (2*k), a ≠ b ∧ ∀ v, c v = false ↔ v = a ∨ v = b := by
      rcases Finset.mem_union.mp hp with hp | hp
      · have h := (Finset.mem_filter.mp hp).2
        obtain ⟨j,hj,_⟩ := h.2.1
        exact ⟨coordinates p (j,false),coordinates p (j,true),coordinates_pair_distinct p j,
          centre_nonneighbours l c u p h j hj⟩
      · have h := (Finset.mem_filter.mp hp).2
        obtain ⟨j,hj,_⟩ := h.2.1
        exact ⟨coordinates p (j,false),coordinates p (j,true),coordinates_pair_distinct p j,
          centre_nonneighbours u c l p h j hj⟩
    obtain ⟨a,b,hab,hshape⟩ := hshape
    have h1 := orderedTripleEvent_card_le l c u a b hab hshape
    have h2 := orderedTripleEvent_card_le u c l a b hab hshape
    have hcard := Finset.card_union_le (orderedTripleEvent l c u) (orderedTripleEvent u c l)
    change (orderedTripleEvent l c u ∪ orderedTripleEvent u c l).card ≤ 4 * (k-1).factorial
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp he]
    simp

theorem tripleEvent5_card_le (l c u : Fin 10 → Bool) :
    (tripleEvent (k := 5) l c u).card ≤ 96 := by
  simpa [Nat.factorial] using tripleEvent_card_le (k := 5) l c u

theorem triple_bound_ratio (k : ℕ) :
    (4 * k.factorial : ℚ) / Arithmetic.Q (k+1) = Arithmetic.theta (k+1) := by
  have h1 : 2*(k+1)-1 = 2*k+1 := by omega
  have h2 : 2*(k+1)-2 = 2*k := by omega
  have h3 : k+1-1 = k := by omega
  rw [Arithmetic.theta,h1,h2,h3,Q_succ,← choose_mul_factorial_eq_Q]
  have hf : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hc : (Nat.choose (2*k) k : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : k ≤ 2*k)).ne'
  push_cast
  field_simp
  norm_num

theorem triple_probability_le {k : ℕ} (hk : 1 ≤ k) (l c u : Fin (2*k) → Bool) :
    ((tripleEvent l c u).card : ℚ) / Arithmetic.Q k ≤ Arithmetic.theta k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hn : ((tripleEvent l c u).card : ℚ) ≤ 4 * (m.factorial : ℚ) := by
    exact_mod_cast tripleEvent_card_le l c u
  calc
    _ ≤ (4 * m.factorial : ℚ) / Arithmetic.Q (m+1) :=
      div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)
    _ = Arithmetic.theta (m+1) := triple_bound_ratio m


end Crown.MatchingTripleCounts

/-! The balanced ten-by-ten case from fixed-pair and central-triple events. -/

namespace Crown.MatchingFive

open Crown.Matchings Crown.MatchingRanks Crown.MatchingFixedCounts Crown.MatchingTripleCounts
open Crown.TripleFirstSets Crown.Orientations Crown.Ranks
open scoped BigOperators


noncomputable def fixedEvent (N M : Fin 10 → Bool) : Finset (OrientedPairing 5) :=
  Finset.univ.filter (fun p => FixedPairBad (neighbourRow N p) (neighbourRow M p))

theorem fixedEvent_card_le (N M : Fin 10 → Bool) : (fixedEvent N M).card ≤ 432 := by
  simpa only [fixedEvent,Nat.card_eq_fintype_card,Fintype.card_subtype] using fixedMatchingEvent5_le N M

theorem fixedPairBad_swap {I : Type*} (N M : NeighbourRow I) : FixedPairBad N M ↔ FixedPairBad M N := by
  unfold FixedPairBad
  tauto

noncomputable def pairFamily (N : Fin 10 → Fin 10 → Bool) (pair : Finset (Fin 10)) :
    Finset (OrientedPairing 5) :=
  Finset.univ.filter (fun p => ∃ l ∈ pair, ∃ u ∈ pair, l ≠ u ∧
    FixedPairBad (neighbourRow (N l) p) (neighbourRow (N u) p))

theorem pairFamily_pair (N : Fin 10 → Fin 10 → Bool) (l u : Fin 10) (hne : l ≠ u) :
    pairFamily N {l,u} = fixedEvent (N l) (N u) := by
  ext p
  simp only [pairFamily,fixedEvent,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,b,hb,hab,h⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact h
    · exact (fixedPairBad_swap _ _).mp h
    · exact False.elim (hab rfl)
  · intro h
    exact ⟨l,by simp,u,by simp,hne,h⟩

noncomputable def centres (N : Fin 10 → Fin 10 → Bool) : Finset (Fin 10) :=
  Finset.univ.filter (fun c => (Finset.univ.filter (fun a => N c a = true)).card = 8)

noncomputable def candidateTriples (N : Fin 10 → Fin 10 → Bool) : Finset (Fin 10 × Finset (Fin 10)) :=
  centres N ×ˢ (centres N)ᶜ.powersetCard 2

theorem candidateTriples_card_le (N : Fin 10 → Fin 10 → Bool) : (candidateTriples N).card ≤ 63 := by
  have hd : (centres N).card ≤ 10 := by simpa using (Finset.card_le_univ (centres N))
  simpa only [candidateTriples,Finset.card_product,Finset.card_powersetCard,Finset.card_compl,Fintype.card_fin]
    using Arithmetic.triple_candidates_five (centres N).card hd

noncomputable def tripleFamily (N : Fin 10 → Fin 10 → Bool) (tr : Fin 10 × Finset (Fin 10)) :
    Finset (OrientedPairing 5) :=
  Finset.univ.filter (fun p => ∃ l ∈ tr.2, ∃ u ∈ tr.2, l ≠ u ∧ TriplePattern (N l) (N tr.1) (N u) p)

theorem tripleFamily_pair (N : Fin 10 → Fin 10 → Bool) (c l u : Fin 10) (hne : l ≠ u) :
    tripleFamily N (c,{l,u}) = tripleEvent (k := 5) (N l) (N c) (N u) := by
  ext p
  simp only [tripleFamily,tripleEvent,orderedTripleEvent,Finset.mem_filter,Finset.mem_union,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,b,hb,hab,h⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (hab rfl)
  · rintro (h | h)
    · exact ⟨l,by simp,u,by simp,hne,h⟩
    · exact ⟨u,by simp,l,by simp,hne.symm,h⟩

theorem tripleFamily_card_le (N : Fin 10 → Fin 10 → Bool)
    (tr : Fin 10 × Finset (Fin 10)) (htr : tr ∈ candidateTriples N) :
    (tripleFamily N tr).card ≤ 96 := by
  have hp := (Finset.mem_product.mp htr).2
  obtain ⟨l,u,hne,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
  rcases tr with ⟨c,pair⟩
  simp only at he
  subst pair
  rw [tripleFamily_pair N c l u hne]
  exact tripleEvent5_card_le (N l) (N c) (N u)

theorem candidate_of_triple (N : Fin 10 → Fin 10 → Bool) (p : OrientedPairing 5)
    (l c u : Fin 10) (h : TriplePattern (N l) (N c) (N u) p) :
    l ≠ u ∧ (c,{l,u}) ∈ candidateTriples N := by
  obtain ⟨j,hj,_⟩ := h.2.1
  have hc := centre_degree (N l) (N c) (N u) p h j hj
  have hl := lower_degree (N l) (N c) (N u) p h j hj
  have hu := upper_degree (N l) (N c) (N u) p h j hj
  have hne : l ≠ u := by
    intro he
    subst u
    obtain ⟨i,hij,_,_⟩ := coordinate_avoiding_three (by decide : 4 ≤ 5) j j j
    have hh := outside_bits (N l) (N c) (N l) p h j hj i hij
    have heq := hh.1.symm.trans hh.2.2
    cases heq
  refine ⟨hne,Finset.mem_product.mpr ⟨?_,?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩
  · apply Finset.mem_powersetCard.mpr
    refine ⟨?_,by simp [hne]⟩
    intro b hb
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb
    apply Finset.mem_compl.mpr
    intro hmem
    change b ∈ Finset.univ.filter (fun c => (Finset.univ.filter (fun a => N c a = true)).card = 8) at hmem
    have hdeg := (Finset.mem_filter.mp hmem).2
    rcases hb with hb | hb
    · subst b
      rcases hl with hl | hl
      · exact (by decide : (8 : ℕ) ≠ 5) (hdeg.symm.trans hl)
      · exact (by decide : (8 : ℕ) ≠ 6) (hdeg.symm.trans hl)
    · subst b
      rcases hu with hu | hu
      · exact (by decide : (8 : ℕ) ≠ 5) (hdeg.symm.trans hu)
      · exact (by decide : (8 : ℕ) ≠ 6) (hdeg.symm.trans hu)

theorem feasible_of_avoiding (N : Fin 10 → Fin 10 → Bool) (p : OrientedPairing 5)
    (hp : ∀ pair ∈ (Finset.univ : Finset (Fin 10)).powersetCard 2, p ∉ pairFamily N pair)
    (ht : ∀ tr ∈ candidateTriples N, p ∉ tripleFamily N tr) :
    Feasible (fun b => rankRow (N b) p) := by
  apply (feasible_iff_no_obstructions (by decide : 4 ≤ 5) _).mpr
  constructor
  · intro l u hl hu hpot
    have hs := (fixed_fixed_comparison hl hu false false).mpr hpot
    by_cases hne : l = u
    · subst u
      exact Nat.lt_irrefl _ (hs 0)
    · have hmem : ({l,u} : Finset (Fin 10)) ∈ Finset.univ.powersetCard 2 :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by simp [hne]⟩
      apply hp {l,u} hmem
      rw [pairFamily_pair N l u hne]
      simp only [fixedEvent,Finset.mem_filter,Finset.mem_univ,true_and]
      exact ⟨hl,hu,Or.inl hs⟩
  · rintro ⟨c,⟨hc,u,hu,hcu⟩,⟨_,l,hl,hlc⟩⟩
    have htr : TriplePattern (N l) (N c) (N u) p := ⟨hl,hc,hu,hlc,hcu⟩
    obtain ⟨hne,hmem⟩ := candidate_of_triple N p l c u htr
    apply ht (c,{l,u}) hmem
    simp only [tripleFamily,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨l,by simp,u,by simp,hne,htr⟩

theorem exists_feasible_matching (N : Fin 10 → Fin 10 → Bool) :
    ∃ p : OrientedPairing 5, Feasible (fun b => rankRow (N b) p) := by
  have hpbound : ∀ pair ∈ (Finset.univ : Finset (Fin 10)).powersetCard 2,
      (pairFamily N pair).card ≤ 432 := by
    intro pair hmem
    obtain ⟨l,u,hne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hmem).2
    rw [pairFamily_pair N l u hne]
    exact fixedEvent_card_le (N l) (N u)
  have hp : (∑ pair ∈ (Finset.univ : Finset (Fin 10)).powersetCard 2, (pairFamily N pair).card) ≤ 45*432 := by
    calc
      _ ≤ ∑ pair ∈ (Finset.univ : Finset (Fin 10)).powersetCard 2, 432 := Finset.sum_le_sum hpbound
      _ = 45*432 := by norm_num [Finset.card_powersetCard,Nat.choose]
  have ht : (∑ tr ∈ candidateTriples N, (tripleFamily N tr).card) ≤ 63*96 := by
    calc
      _ ≤ ∑ tr ∈ candidateTriples N, 96 := Finset.sum_le_sum (tripleFamily_card_le N)
      _ = (candidateTriples N).card * 96 := by simp
      _ ≤ 63*96 := Nat.mul_le_mul_right 96 (candidateTriples_card_le N)
  have hsmall : (∑ pair ∈ (Finset.univ : Finset (Fin 10)).powersetCard 2, (pairFamily N pair).card) +
      (∑ tr ∈ candidateTriples N, (tripleFamily N tr).card) <
      (Finset.univ : Finset (OrientedPairing 5)).card := by
    rw [Finset.card_univ,card_orientedPairing,Arithmetic.Q5]
    omega
  obtain ⟨p,_,hpair,htr⟩ := Counting.exists_avoiding_two_families
    ((Finset.univ : Finset (Fin 10)).powersetCard 2) (candidateTriples N)
    (Finset.univ : Finset (OrientedPairing 5)) (pairFamily N) (tripleFamily N) hsmall
  exact ⟨p,feasible_of_avoiding N p hpair htr⟩

theorem matrix_representable (M : Fin 10 → Fin 10 → Bool) :
    Crown.KRepresentable (Crown.BalancedLarge.matrixGraph M) 5 := by
  obtain ⟨p,hp⟩ := exists_feasible_matching (fun b a => M a b)
  exact Crown.PairingWords.of_feasible (by decide) (coordinates p) M hp


end Crown.MatchingFive

/-! Finite matching union bounds for the balanced cases k = 6 and k = 7. -/

namespace Crown.MatchingExistence

open Crown.Matchings Crown.MatchingProbabilities Crown.MatchingRanks Crown.MatchingBadCounts
open Crown.Orientations Crown.Ranks
open scoped BigOperators

noncomputable def badMatchings {k : ℕ} (N M : Fin (2*k) → Bool) : Finset (OrientedPairing k) :=
  Finset.univ.filter (fun p => PairBad (neighbourRow N p) (neighbourRow M p) (fun _ => false))

theorem card_badMatchings (k : ℕ) (N M : Fin (2*(k+1)) → Bool) :
    (badMatchings N M).card =
      Arithmetic.P (k+1) (Fintype.card (ColourClass (incidenceColour N M) Crown.PairTypes.Colour.X))
        (Fintype.card (ColourClass (incidenceColour N M) Crown.PairTypes.Colour.Y))
        (Fintype.card (ColourClass (incidenceColour N M) Crown.PairTypes.Colour.Z))
        (Fintype.card (ColourClass (incidenceColour N M) Crown.PairTypes.Colour.T)) := by
  simpa only [badMatchings,Nat.card_eq_fintype_card,Fintype.card_subtype] using
    card_badMatchingEvent k N M

theorem badMatchings6_card_le (N M : Fin 12 → Bool) : (badMatchings (k := 6) N M).card ≤ 8640 := by
  rw [card_badMatchings 5]
  apply Arithmetic.P6_le
  simpa only [Fintype.card_fin] using colour_classes_card (incidenceColour (k := 6) N M)

theorem badMatchings7_card_le (N M : Fin 14 → Bool) : (badMatchings (k := 7) N M).card ≤ 86400 := by
  rw [card_badMatchings 6]
  apply Arithmetic.P7_le
  simpa only [Fintype.card_fin] using colour_classes_card (incidenceColour (k := 7) N M)

noncomputable def badPairFamily {k : ℕ} (N : Fin (2*k) → Fin (2*k) → Bool)
    (pair : Finset (Fin (2*k))) : Finset (OrientedPairing k) :=
  Finset.univ.filter (fun p =>
    ∃ b ∈ pair, ∃ c ∈ pair, b ≠ c ∧ PairBad (neighbourRow (N b) p) (neighbourRow (N c) p) (fun _ => false))

theorem badPairFamily_pair {k : ℕ} (N : Fin (2*k) → Fin (2*k) → Bool)
    (b c : Fin (2*k)) (hbc : b ≠ c) : badPairFamily N {b,c} = badMatchings (N b) (N c) := by
  ext p
  simp only [badPairFamily,badMatchings,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨u,hu,v,hv,huv,hbad⟩
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact False.elim (huv rfl)
    · exact hbad
    · exact (pairBad_swap _ _ _).mp hbad
    · exact False.elim (huv rfl)
  · intro hbad
    exact ⟨b,by simp,c,by simp,hbc,hbad⟩

theorem exists_feasible_matching_of_bound (k : ℕ) (hk : 0 < k) (bound : ℕ)
    (N : Fin (2*k) → Fin (2*k) → Bool)
    (hbound : ∀ b c, (badMatchings (N b) (N c)).card ≤ bound)
    (hsmall : Nat.choose (2*k) 2 * bound < Arithmetic.Q k) :
    ∃ p : OrientedPairing k, Feasible (fun b => row (neighbourRow (N b) p) (fun _ => false)) := by
  haveI : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  have hpair : ∀ pair ∈ (Finset.univ : Finset (Fin (2*k))).powersetCard 2,
      (badPairFamily N pair).card ≤ bound := by
    intro pair hp
    obtain ⟨b,c,hbc,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    rw [badPairFamily_pair N b c hbc]
    exact hbound b c
  have htotal : ((Finset.univ : Finset (Fin (2*k))).powersetCard 2).card * bound <
      (Finset.univ : Finset (OrientedPairing k)).card := by
    simpa only [Counting.card_vertex_pairs,Finset.card_univ,card_orientedPairing] using hsmall
  obtain ⟨p,_,hp⟩ := Counting.exists_avoiding_of_uniform_bound
    ((Finset.univ : Finset (Fin (2*k))).powersetCard 2)
    (Finset.univ : Finset (OrientedPairing k)) (badPairFamily N) bound hpair htotal
  refine ⟨p,feasible_of_no_pairBad (fun b => neighbourRow (N b) p) (fun _ => false) ?_⟩
  intro b c hbc hbad
  have hmem : ({b,c} : Finset (Fin (2*k))) ∈
      (Finset.univ : Finset (Fin (2*k))).powersetCard 2 := by
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _,by simp [hbc]⟩
  apply hp {b,c} hmem
  rw [badPairFamily_pair N b c hbc]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbad⟩

theorem exists_feasible_matching6 (N : Fin 12 → Fin 12 → Bool) :
    ∃ p : OrientedPairing 6, Feasible (fun b => row (neighbourRow (N b) p) (fun _ => false)) := by
  apply exists_feasible_matching_of_bound 6 (by decide) 8640 N
  · intro b c
    exact badMatchings6_card_le (N b) (N c)
  · norm_num [Arithmetic.Q6,Nat.choose]

theorem exists_feasible_matching7 (N : Fin 14 → Fin 14 → Bool) :
    ∃ p : OrientedPairing 7, Feasible (fun b => row (neighbourRow (N b) p) (fun _ => false)) := by
  apply exists_feasible_matching_of_bound 7 (by decide) 86400 N
  · intro b c
    exact badMatchings7_card_le (N b) (N c)
  · norm_num [Arithmetic.Q7,Nat.choose]

theorem matrix_representable6 (M : Fin 12 → Fin 12 → Bool) :
    Crown.KRepresentable (Crown.BalancedLarge.matrixGraph M) 6 := by
  obtain ⟨p,hp⟩ := exists_feasible_matching6 (fun b a => M a b)
  exact Crown.PairingWords.of_feasible (by decide) (coordinates p) M hp

theorem matrix_representable7 (M : Fin 14 → Fin 14 → Bool) :
    Crown.KRepresentable (Crown.BalancedLarge.matrixGraph M) 7 := by
  obtain ⟨p,hp⟩ := exists_feasible_matching7 (fun b a => M a b)
  exact Crown.PairingWords.of_feasible (by decide) (coordinates p) M hp


end Crown.MatchingExistence

end MatchingSection

section Bridge

private theorem crown_to_oma {A B : Type} [DecidableEq A] [DecidableEq B] {k : ℕ}
    {M : A → B → Bool} (h : Crown.KRepresentable (Crown.BalancedLarge.matrixGraph M) k) :
    ∃ w, OMA.S_wp_bipartite_graph.IsRepresentedBy
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true) k w := by
  obtain ⟨w, _, hunif, halt⟩ := h
  refine ⟨w, hunif, fun a b hab => ?_⟩
  have hadj :
      (SimpleGraph.fromRel fun x y => ∃ i j, x = Sum.inl i ∧ y = Sum.inr j ∧ M i j = true).Adj a b ↔
        (Crown.BalancedLarge.matrixGraph M).Adj a b := by
    cases a <;> cases b <;> simp [SimpleGraph.fromRel_adj, Crown.BalancedLarge.matrixGraph]
  have hfilt :
      Crown.Alternates w a b ↔ OMA.S_wp_bipartite_graph.Alternate w a b := Iff.rfl
  exact hadj.trans ((halt a b hab).trans hfilt)

end Bridge

theorem OMA.solution : OMA.R_wp_bipartite_graph_R1_H3_R1.H4 := by
  intro k hk M
  by_cases hlarge : 8 ≤ k
  · exact crown_to_oma (Crown.BalancedLarge.matrix_representable k hlarge M)
  · interval_cases k
    · exact crown_to_oma (Crown.MatchingFive.matrix_representable M)
    · exact crown_to_oma (Crown.MatchingExistence.matrix_representable6 M)
    · exact crown_to_oma (Crown.MatchingExistence.matrix_representable7 M)
