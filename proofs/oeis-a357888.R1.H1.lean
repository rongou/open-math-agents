import OMAReductions.R_oeis_a357888_R1

/-!
# Proof of `oeis-a357888.R1.H1` (Simpson 1990, Theorems 2 and 9)

For every even `n = 2m ≥ 8`, we construct a minimum-area strictly convex lattice `n`-gon `p`
that is centrally symmetric and whose half-set of edge directions lies in the Stern–Brocot / Farey
tree rooted at `(0, 1)` and `(1, 1)` and is closed under Farey parents:

1. **Existence & positivity**: every strictly convex lattice `n`-gon has positive doubled area
   `area2 n q > 0`, and explicit centrally symmetric `2m`-gons exist.
2. **Central symmetrization (Simpson Theorem 2)**: a 4-line Plücker no-local-minimum lemma shows
   that the signed height along any edge of a strictly convex polygon is unimodal; hence a cyclic
   sign change of `cross (e r) (e (r + m))` splits the `2m` edges into two strictly CCW open
   half-plane fans `A, B` of size `m` whose symmetric `2m`-gons satisfy
   `area2 Q_A + area2 Q_B = 2 * area2 q`.
3. **Unimodular adjacency (Simpson Theorem 9a)**: in a minimum-area symmetric `2m`-gon with half-fan
   `v₀, …, v_{m-1}`, every `v_i` is primitive and every consecutive pair `(v_k, v_{k+1})` (including
   `(v_{m-1}, -v₀)`) has `cross = 1`, via Bézout + convex replacement of the heavier endpoint.
4. **SL₂(ℤ) normalization & Stern–Brocot parent-closure (Simpson Theorem 9b)**: an orientation-
   preserving unimodular map sends `(v₀, v_{m-1})` to `((1, 1), (0, 1))`; strong induction removing
   the interior vector of maximal coordinate sum proves the unimodular chain is a prefix-closed
   Stern–Brocot subtree `S` of cardinality `m - 2 ≥ 2`.
-/

namespace Simpson1990Proof

open OMA.S_oeis_a357888 Finset

private abbrev V := ℤ × ℤ

/-! ## Section 1: Cross product algebra and polygon invariances -/

private lemma cross_self (u : V) : cross u u = 0 := by
  simp [cross]; ring

private lemma cross_antisymm (u v : V) : cross u v = -cross v u := by
  simp [cross]; ring

private lemma cross_add_left (u v w : V) : cross (u + v) w = cross u w + cross v w := by
  simp [cross]; ring

private lemma cross_add_right (u v w : V) : cross u (v + w) = cross u v + cross u w := by
  simp [cross]; ring

private lemma cross_sub_left (u v w : V) : cross (u - v) w = cross u w - cross v w := by
  simp [cross]; ring

private lemma cross_sub_right (u v w : V) : cross u (v - w) = cross u v - cross u w := by
  simp [cross]; ring

private lemma cross_neg_left (u v : V) : cross (-u) v = -cross u v := by
  simp [cross]; ring

private lemma cross_neg_right (u v : V) : cross u (-v) = -cross u v := by
  simp [cross]; ring

private lemma cross_smul_left (c : ℤ) (u v : V) : cross (c * u.1, c * u.2) v = c * cross u v := by
  simp [cross]; ring

private lemma cross_smul_right (c : ℤ) (u v : V) : cross u (c * v.1, c * v.2) = c * cross u v := by
  simp [cross]; ring

private lemma cross_sum_right {ι : Type*} (s : Finset ι) (u : V) (f : ι → V) :
    cross u (∑ i ∈ s, f i) = ∑ i ∈ s, cross u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cross]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cross_add_right, ih]

private lemma cross_sum_left {ι : Type*} (s : Finset ι) (f : ι → V) (v : V) :
    cross (∑ i ∈ s, f i) v = ∑ i ∈ s, cross (f i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cross]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cross_add_left, ih]

private lemma plucker_cross (u x y z : V) :
    cross u y * cross x z = cross u x * cross y z + cross u z * cross x y := by
  simp [cross]; ring

private lemma cross_sub_sub (a b c : V) :
    cross (b - a) (c - a) = cross b c + cross a b - cross a c := by
  simp [cross]; ring

private lemma periodic_add_nat {n : ℕ} {p : ℕ → V} (hp : Function.Periodic p n) (k : ℕ) :
    p (k + n) = p k := hp k

private lemma periodic_mod {n : ℕ} {p : ℕ → V} (hp : Function.Periodic p n) (k : ℕ) :
    p (k % n) = p k := by
  have := hp.map_mod_nat k
  exact this

private lemma edge_sum_telescope (p : ℕ → V) (k : ℕ) :
    ∑ i ∈ range k, (p (i + 1) - p i) = p k - p 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    ext <;> dsimp <;> ring

private lemma edge_sum_zero {n : ℕ} {p : ℕ → V} (hp : Function.Periodic p n) :
    ∑ i ∈ range n, (p (i + 1) - p i) = 0 := by
  rw [edge_sum_telescope, show p n = p 0 by simpa using hp 0, sub_self]

private lemma area2_eq_sum_edges {n : ℕ} {p : ℕ → V} (hp : Function.Periodic p n) :
    area2 n p = ∑ j ∈ range n, ∑ i ∈ range j, cross (p (i + 1) - p i) (p (j + 1) - p j) := by
  unfold area2
  have h1 : ∀ j ∈ range n,
      cross (p j) (p (j + 1)) =
        cross (p 0) (p (j + 1) - p j) +
        ∑ i ∈ range j, cross (p (i + 1) - p i) (p (j + 1) - p j) := by
    intro j _
    have htel := edge_sum_telescope p j
    have hpj : p j = p 0 + ∑ i ∈ range j, (p (i + 1) - p i) := by
      rw [htel]; ext <;> dsimp <;> ring
    have hpj1 : p (j + 1) = p j + (p (j + 1) - p j) := by ext <;> dsimp <;> ring
    calc cross (p j) (p (j + 1))
        = cross (p j) (p j + (p (j + 1) - p j)) := by conv_lhs => rw [hpj1]
      _ = cross (p j) (p (j + 1) - p j) := by rw [cross_add_right, cross_self, zero_add]
      _ = cross (p 0 + ∑ i ∈ range j, (p (i + 1) - p i)) (p (j + 1) - p j) := by
        rw [← hpj]
      _ = cross (p 0) (p (j + 1) - p j) +
          ∑ i ∈ range j, cross (p (i + 1) - p i) (p (j + 1) - p j) := by
        rw [cross_add_left, cross_sum_left]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  have hzero : ∑ j ∈ range n, cross (p 0) (p (j + 1) - p j) = 0 := by
    rw [← cross_sum_right, edge_sum_zero hp]
    simp [cross]
  rw [hzero, zero_add]

private lemma isConvexGon_shift {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p) (r : ℕ) :
    IsConvexGon n (fun k => p (k + r)) ∧ area2 n (fun k => p (k + r)) = area2 n p := by
  obtain ⟨hn3, hper, hconv⟩ := hp
  have hn0 : 0 < n := by omega
  have hper' : Function.Periodic (fun k => p (k + r)) n := fun k => by
    dsimp only; rw [show k + n + r = (k + r) + n by omega]; exact hper (k + r)
  have hmod_add : ∀ k : ℕ, p (k + r) = p ((k + r) % n) := fun k => (periodic_mod hper (k + r)).symm
  refine ⟨⟨hn3, hper', ?_⟩, ?_⟩
  · intro i j hi hj hji hj1
    let i' := (i + r) % n
    let j' := (j + r) % n
    have hi' : i' < n := Nat.mod_lt _ hn0
    have hj' : j' < n := Nat.mod_lt _ hn0
    have hji' : j' ≠ i' := by
      intro heq
      have h1 : j + r ≡ i + r [MOD n] := heq
      exact hji ((Nat.ModEq.add_right_cancel' r h1).eq_of_lt_of_lt hj hi)
    have hj1' : j' ≠ (i' + 1) % n := by
      intro heq
      have h1 : (j + r) % n = (i + 1 + r) % n := by
        have : (i' + 1) % n = (i + 1 + r) % n := by
          dsimp only [i']
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + r + 1 = i + 1 + r by omega]
        exact heq.trans this
      have h2 : j ≡ i + 1 [MOD n] := Nat.ModEq.add_right_cancel' r h1
      have h3 : j = (i + 1) % n := by
        change j % n = (i + 1) % n at h2
        rw [Nat.mod_eq_of_lt hj] at h2
        exact h2
      exact hj1 h3
    have hstep : p (i + 1 + r) = p (i' + 1) := by
      rw [hmod_add (i + 1), ← periodic_mod hper (i' + 1)]
      congr 1
      symm
      dsimp only [i']
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + r + 1 = i + 1 + r by omega]
    dsimp only
    rw [hstep, hmod_add i, hmod_add j]
    exact hconv i' j' hi' hj' hji' hj1'
  · unfold area2
    let f : ℕ → ℤ := fun k => cross (p k) (p (k + 1))
    have hf : Function.Periodic f n := fun k => by
      dsimp only [f]
      rw [hper k, show k + n + 1 = (k + 1) + n by omega, hper (k + 1)]
    have hshift : ∀ r : ℕ, ∑ i ∈ range n, f (i + r) = ∑ i ∈ range n, f i := by
      intro r
      induction r with
      | zero => simp
      | succ r ih =>
        rw [← ih]
        have hsplit : ∑ i ∈ range n, f (i + (r + 1)) + f r =
            f (n + r) + ∑ i ∈ range n, f (i + r) := by
          have hs1 : ∑ i ∈ range (n + 1), f (i + r) =
              (∑ i ∈ range n, f (i + r)) + f (n + r) := Finset.sum_range_succ _ n
          have hs2 : ∑ i ∈ range (n + 1), f (i + r) =
              f r + ∑ i ∈ range n, f (i + (r + 1)) := by
            rw [Finset.sum_range_succ', zero_add, add_comm]
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; omega
          omega
        have hfn : f (n + r) = f r := by
          rw [show n + r = r + n by omega]; exact hf r
        omega
    simpa [f, show ∀ i, i + 1 + r = i + r + 1 by intro i; omega] using hshift r

private lemma area2_pos {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p) : 0 < area2 n p := by
  obtain ⟨hn3, hper, hconv⟩ := hp
  have htr : area2 n p = ∑ i ∈ range n, cross (p i - p 0) (p (i + 1) - p 0) := by
    unfold area2
    have h1 : ∀ i ∈ range n,
        cross (p i) (p (i + 1)) =
          cross (p i - p 0) (p (i + 1) - p 0) +
          cross (p 0) (p (i + 1) - p i) := by
      intro i _; simp [cross]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    have hz : ∑ i ∈ range n, cross (p 0) (p (i + 1) - p i) = 0 := by
      rw [← cross_sum_right, edge_sum_zero hper]; simp [cross]
    omega
  rw [htr]
  have hterm : ∀ i ∈ range n, 0 ≤ cross (p i - p 0) (p (i + 1) - p 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0; simp [cross]
    · by_cases hin : i + 1 = n
      · have hpn : p (i + 1) = p 0 := by rw [hin]; simpa using hper 0
        rw [hpn, sub_self]; simp [cross]
      · have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
        have hpos := hconv i 0 hi (by omega) (by omega) (by rw [hmod]; omega)
        have heq : cross (p i - p 0) (p (i + 1) - p 0) =
            cross (p (i + 1) - p i) (p 0 - p i) := by simp [cross]; ring
        rw [heq]; omega
  have h1pos : 0 < cross (p 1 - p 0) (p 2 - p 0) := by
    have hmod : (1 + 1) % n = 2 := Nat.mod_eq_of_lt (by omega)
    have hpos := hconv 1 0 (by omega) (by omega) (by omega) (by rw [hmod]; omega)
    have heq : cross (p 1 - p 0) (p 2 - p 0) = cross (p 2 - p 1) (p 0 - p 1) := by
      simp [cross]; ring
    rw [heq]; exact hpos
  have hmem1 : (1 : ℕ) ∈ range n := Finset.mem_range.mpr (by omega)
  have hle : cross (p 1 - p 0) (p 2 - p 0) ≤
      ∑ i ∈ range n, cross (p i - p 0) (p (i + 1) - p 0) :=
    Finset.single_le_sum hterm hmem1
  omega

/-- Orientation-preserving unimodular linear map on `ℤ × ℤ`. -/
private def sl2Apply (a b c d : ℤ) (v : V) : V :=
  (a * v.1 + b * v.2, c * v.1 + d * v.2)

private lemma sl2Apply_sub (a b c d : ℤ) (u v : V) :
    sl2Apply a b c d u - sl2Apply a b c d v = sl2Apply a b c d (u - v) := by
  ext <;> simp [sl2Apply] <;> ring

private lemma sl2Apply_neg (a b c d : ℤ) (u : V) :
    sl2Apply a b c d (-u) = -(sl2Apply a b c d u) := by
  ext <;> simp [sl2Apply] <;> ring

private lemma cross_sl2Apply {a b c d : ℤ} (hdet : a * d - b * c = 1) (u v : V) :
    cross (sl2Apply a b c d u) (sl2Apply a b c d v) = cross u v := by
  have h : cross (sl2Apply a b c d u) (sl2Apply a b c d v) =
      (a * d - b * c) * cross u v := by
    simp [cross, sl2Apply]; ring
  rw [h, hdet, one_mul]

private lemma isConvexGon_sl2 {a b c d : ℤ} (hdet : a * d - b * c = 1) {n : ℕ} {p : ℕ → V}
    (hp : IsConvexGon n p) :
    IsConvexGon n (fun k => sl2Apply a b c d (p k)) ∧
    area2 n (fun k => sl2Apply a b c d (p k)) = area2 n p := by
  obtain ⟨hn3, hper, hconv⟩ := hp
  refine ⟨⟨hn3, fun k => by dsimp only; rw [hper k], ?_⟩, ?_⟩
  · intro i j hi hj hji hj1
    rw [sl2Apply_sub, sl2Apply_sub, cross_sl2Apply hdet]
    exact hconv i j hi hj hji hj1
  · unfold area2
    refine Finset.sum_congr rfl fun i _ => cross_sl2Apply hdet (p i) (p (i + 1))

/-! ## Section 2: Half-plane edge fans and centrally symmetric polygons -/

/-- A sequence of `m` vectors in an open half-plane in strict counterclockwise order. -/
private def IsHalfFan (m : ℕ) (v : Fin m → V) : Prop :=
  ∀ i j : Fin m, i < j → 0 < cross (v i) (v j)

/-- Half-fan area sum `∑_{i < j} cross (v i) (v j)`. -/
private def fanArea (m : ℕ) (v : Fin m → V) : ℤ :=
  ∑ j : Fin m, ∑ i ∈ Finset.univ.filter (· < j), cross (v i) (v j)

/-- The `2m`-periodic edge sequence `v₀, …, v_{m-1}, -v₀, …, -v_{m-1}`. -/
private def symEdge {m : ℕ} (hm : 0 < m) (v : Fin m → V) (k : ℕ) : V :=
  let u := v ⟨k % m, Nat.mod_lt k hm⟩
  if (k / m) % 2 = 0 then u else -u

private lemma symEdge_periodic {m : ℕ} (hm : 0 < m) (v : Fin m → V) :
    Function.Periodic (symEdge hm v) (2 * m) := by
  intro k
  unfold symEdge
  have hmod : (k + 2 * m) % m = k % m := by
    rw [show k + 2 * m = k + m * 2 by ring, Nat.add_mul_mod_self_left]
  have hdiv : (k + 2 * m) / m = k / m + 2 := by
    rw [show k + 2 * m = k + m * 2 by ring, Nat.add_mul_div_left _ _ hm]
  simp only [hmod, hdiv, Nat.add_mod_right]

private lemma symEdge_add_m {m : ℕ} (hm : 0 < m) (v : Fin m → V) (k : ℕ) :
    symEdge hm v (k + m) = -(symEdge hm v k) := by
  unfold symEdge
  have hmod : (k + m) % m = k % m := Nat.add_mod_right k m
  have hdiv : (k + m) / m = k / m + 1 := Nat.add_div_right k hm
  simp only [hmod, hdiv]
  rcases Nat.mod_two_eq_zero_or_one (k / m) with h | h
  · have h1 : (k / m + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (k / m + 1) % 2 = 0 := by omega
    simp [h, h1]

private lemma symEdge_lt_m {m : ℕ} (hm : 0 < m) (v : Fin m → V) {k : ℕ} (hk : k < m) :
    symEdge hm v k = v ⟨k, hk⟩ := by
  unfold symEdge
  have hmod : k % m = k := Nat.mod_eq_of_lt hk
  have hdiv : k / m = 0 := Nat.div_eq_of_lt hk
  simp [hmod, hdiv]

private lemma symEdge_ge_m {m : ℕ} (hm : 0 < m) (v : Fin m → V) {k : ℕ}
    (hk1 : m ≤ k) (hk2 : k < 2 * m) :
    symEdge hm v k = -(v ⟨k - m, by omega⟩) := by
  have heq : k = (k - m) + m := by omega
  conv_lhs => rw [heq]
  rw [symEdge_add_m, symEdge_lt_m hm v (by omega)]

private lemma symEdge_sum_zero {m : ℕ} (hm : 0 < m) (v : Fin m → V) :
    ∑ k ∈ range (2 * m), symEdge hm v k = 0 := by
  rw [show 2 * m = m + m by omega, Finset.sum_range_add]
  have h2 : ∑ x ∈ range m, symEdge hm v (m + x) = -∑ x ∈ range m, symEdge hm v x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [add_comm, symEdge_add_m]
  rw [h2, add_neg_cancel]

private lemma symEdge_cross_pos {m : ℕ} (hm : 0 < m) {v : Fin m → V} (hv : IsHalfFan m v)
    (i d : ℕ) (hd0 : 0 < d) (hdm : d < m) :
    0 < cross (symEdge hm v i) (symEdge hm v (i + d)) := by
  have hper := symEdge_periodic hm v
  have hred : ∀ k : ℕ, symEdge hm v k = symEdge hm v (k % (2 * m)) := fun k =>
    (periodic_mod hper k).symm
  rw [hred i, hred (i + d)]
  set i0 := i % (2 * m)
  have hi0 : i0 < 2 * m := Nat.mod_lt i (by omega)
  have hadd : (i + d) % (2 * m) = (i0 + d) % (2 * m) := by
    symm
    dsimp only [i0]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [hadd]
  -- Reduce to i0 < m using negation symmetry
  have hcase : ∀ a : ℕ, a < m → 0 < cross (symEdge hm v a) (symEdge hm v ((a + d) % (2 * m))) := by
    intro a ha
    rw [symEdge_lt_m hm v ha]
    by_cases had : a + d < m
    · rw [Nat.mod_eq_of_lt (by omega), symEdge_lt_m hm v had]
      exact hv ⟨a, ha⟩ ⟨a + d, had⟩ (by simp [Fin.lt_def]; omega)
    · rw [Nat.mod_eq_of_lt (by omega), symEdge_ge_m hm v (by omega) (by omega), cross_neg_right]
      have hlt : a + d - m < a := by omega
      have hc := hv ⟨a + d - m, by omega⟩ ⟨a, ha⟩ (by simp [Fin.lt_def]; omega)
      rw [cross_antisymm] at hc
      omega
  by_cases hi_lt : i0 < m
  · exact hcase i0 hi_lt
  · have h1 : i0 = (i0 - m) + m := by omega
    have h1' : symEdge hm v i0 = -symEdge hm v (i0 - m) := by
      conv_lhs => rw [h1]
      exact symEdge_add_m hm v (i0 - m)
    have h2 : (i0 + d) % (2 * m) = (((i0 - m) + d) % (2 * m) + m) % (2 * m) := by
      symm
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [h1', h2, periodic_mod hper, symEdge_add_m, cross_neg_left,
      cross_neg_right, neg_neg]
    exact hcase (i0 - m) (by omega)

/-- The centrally symmetric `2m`-gon generated by a half-fan `v`. -/
private def symPoly {m : ℕ} (hm : 0 < m) (v : Fin m → V) (k : ℕ) : V :=
  ∑ i ∈ range (k % (2 * m)), symEdge hm v i

private lemma symPoly_periodic {m : ℕ} (hm : 0 < m) (v : Fin m → V) :
    Function.Periodic (symPoly hm v) (2 * m) := by
  intro k
  unfold symPoly
  rw [Nat.add_mod_right]

private lemma symPoly_edge {m : ℕ} (hm : 0 < m) (v : Fin m → V) (k : ℕ) :
    symPoly hm v (k + 1) - symPoly hm v k = symEdge hm v k := by
  have hper := symEdge_periodic hm v
  have hk_lt : k % (2 * m) < 2 * m := Nat.mod_lt k (by omega)
  unfold symPoly
  by_cases hlast : k % (2 * m) + 1 = 2 * m
  · have hnext : (k + 1) % (2 * m) = 0 := by
      rw [Nat.add_mod, show (1 : ℕ) % (2 * m) = 1 by exact Nat.mod_eq_of_lt (by omega)]
      rw [hlast, Nat.mod_self]
    rw [hnext, Finset.range_zero, Finset.sum_empty, zero_sub]
    have hsum := symEdge_sum_zero hm v
    rw [← hlast, Finset.sum_range_succ] at hsum
    have heq : symEdge hm v (k % (2 * m)) = symEdge hm v k := periodic_mod hper k
    rw [heq] at hsum
    exact (eq_neg_of_add_eq_zero_right hsum).symm
  · have hnext : (k + 1) % (2 * m) = k % (2 * m) + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < 2 * m by omega)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hnext, Finset.sum_range_succ, add_sub_cancel_left]
    exact periodic_mod hper k

private lemma symPoly_isConvexGon {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : IsHalfFan m v) :
    IsConvexGon (2 * m) (symPoly (by omega) v) := by
  have hm0 : 0 < m := by omega
  refine ⟨by omega, symPoly_periodic hm0 v, ?_⟩
  intro i j hi hj hji hj1
  rw [symPoly_edge]
  -- Write j - i cyclically as d ∈ {2, …, 2m - 1}
  set d := (j + 2 * m - i) % (2 * m)
  have hd_lt : d < 2 * m := Nat.mod_lt _ (by omega)
  have hd_eq : d = if i < j then j - i else j + 2 * m - i := by
    dsimp only [d]
    split_ifs with hij
    · rw [show j + 2 * m - i = (j - i) + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hd_ge2 : 2 ≤ d := by
    split_ifs at hd_eq with hij
    · have hmod1 : (i + 1) % (2 * m) = i + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod1] at hj1
      omega
    · by_cases hlast : i + 1 = 2 * m
      · have hmod1 : (i + 1) % (2 * m) = 0 := by rw [hlast, Nat.mod_self]
        rw [hmod1] at hj1
        omega
      · omega
  have hdiff : symPoly hm0 v j - symPoly hm0 v i =
      ∑ t ∈ range d, symEdge hm0 v (i + t) := by
    have hstep : ∀ k : ℕ,
        symPoly hm0 v (i + k) - symPoly hm0 v i = ∑ t ∈ range k, symEdge hm0 v (i + t) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ← ih, ← symPoly_edge hm0 v (i + k)]
        ext <;> dsimp <;> ring
    have hmod : (i + d) % (2 * m) = j := by
      have : (i + d) % (2 * m) = j % (2 * m) := by
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have heq : i + (j + 2 * m - i) = j + 2 * m := by omega
        rw [heq, Nat.add_mod_right]
      rwa [Nat.mod_eq_of_lt hj] at this
    have hpj : symPoly hm0 v (i + d) = symPoly hm0 v j := by
      rw [← periodic_mod (symPoly_periodic hm0 v) (i + d), hmod]
    rw [← hpj, hstep d]
  by_cases hdm : d ≤ m
  · -- Sum over t = 0 .. d - 1: t = 0 gives 0, t = 1 .. d - 1 give > 0 (and t = m never reached since t < d ≤ m)
    rw [hdiff, cross_sum_right]
    have hnn : ∀ t ∈ range d, 0 ≤ cross (symEdge hm0 v i) (symEdge hm0 v (i + t)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      by_cases ht0 : t = 0
      · subst ht0; simp [cross_self]
      · exact (symEdge_cross_pos hm0 hv i t (by omega) (by omega)).le
    have h1pos : 0 < cross (symEdge hm0 v i) (symEdge hm0 v (i + 1)) :=
      symEdge_cross_pos hm0 hv i 1 (by omega) (by omega)
    have hle := Finset.single_le_sum hnn (Finset.mem_range.mpr (show 1 < d by omega))
    omega
  · -- Complementary sum: d > m, so use the remaining 2m - d edges negated!
    have hcomp : symPoly hm0 v j - symPoly hm0 v i =
        -(∑ t ∈ range (2 * m - d), symEdge hm0 v (i + d + t)) := by
      have htot : ∑ t ∈ range (2 * m), symEdge hm0 v (i + t) = 0 := by
        have hper := symEdge_periodic hm0 v
        have hshift : ∀ r : ℕ, ∑ t ∈ range (2 * m), symEdge hm0 v (r + t) =
            ∑ t ∈ range (2 * m), symEdge hm0 v t := by
          intro r
          induction r with
          | zero => simp
          | succ r ih =>
            rw [← ih]
            have hs1 := Finset.sum_range_succ (fun t => symEdge hm0 v (r + t)) (2 * m)
            have hs2 := Finset.sum_range_succ' (fun t => symEdge hm0 v (r + t)) (2 * m)
            have hlast : symEdge hm0 v (r + 2 * m) = symEdge hm0 v r := hper r
            have hconv : ∑ t ∈ range (2 * m), symEdge hm0 v (r + (t + 1)) =
                ∑ t ∈ range (2 * m), symEdge hm0 v (r + 1 + t) :=
              Finset.sum_congr rfl fun t _ => by congr 1; omega
            rw [hlast] at hs1
            rw [hconv, add_zero] at hs2
            have heq : (∑ t ∈ range (2 * m), symEdge hm0 v (r + t)) + symEdge hm0 v r =
                (∑ t ∈ range (2 * m), symEdge hm0 v (r + 1 + t)) + symEdge hm0 v r :=
              hs1.symm.trans hs2
            exact (add_right_cancel heq).symm
        rw [hshift i, symEdge_sum_zero hm0 v]
      rw [show 2 * m = d + (2 * m - d) by omega, Finset.sum_range_add] at htot
      rw [hdiff]
      have hconv : ∑ x ∈ range (2 * m - d), symEdge hm0 v (i + (d + x)) =
          ∑ t ∈ range (2 * m - d), symEdge hm0 v (i + d + t) :=
        Finset.sum_congr rfl fun t _ => by congr 1; omega
      rw [hconv] at htot
      exact eq_neg_of_add_eq_zero_left htot
    rw [hcomp, cross_neg_right, cross_sum_right, ← Finset.sum_neg_distrib]
    have hnn : ∀ t ∈ range (2 * m - d),
        0 ≤ -cross (symEdge hm0 v i) (symEdge hm0 v (i + d + t)) := by
      intro t ht
      rw [Finset.mem_range] at ht
      have hper := symEdge_periodic hm0 v
      have hshift : i + d + t = (i + (d + t - m)) + m := by omega
      rw [hshift, symEdge_add_m, cross_neg_right, neg_neg]
      exact (symEdge_cross_pos hm0 hv i (d + t - m) (by omega) (by omega)).le
    have h0pos : 0 < -cross (symEdge hm0 v i) (symEdge hm0 v (i + d + 0)) := by
      have hshift : i + d + 0 = (i + (d - m)) + m := by omega
      rw [hshift, symEdge_add_m, cross_neg_right, neg_neg]
      exact symEdge_cross_pos hm0 hv i (d - m) (by omega) (by omega)
    have hle := Finset.single_le_sum hnn (Finset.mem_range.mpr (by omega : 0 < 2 * m - d))
    omega

private lemma symPoly_area2 {m : ℕ} (hm : 0 < m) (v : Fin m → V) :
    area2 (2 * m) (symPoly hm v) = 2 * fanArea m v := by
  rw [area2_eq_sum_edges (symPoly_periodic hm v)]
  have hedge : ∀ k, symPoly hm v (k + 1) - symPoly hm v k = symEdge hm v k := symPoly_edge hm v
  simp_rw [hedge]
  rw [show 2 * m = m + m by omega, Finset.sum_range_add]
  -- First block: j < m
  have hB1 : ∑ j ∈ range m, ∑ i ∈ range j, cross (symEdge hm v i) (symEdge hm v j) =
      fanArea m v := by
    unfold fanArea
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [symEdge_lt_m hm v j.isLt]
    have hmap : (Finset.univ.filter (· < j)).image Fin.val = range j.val := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; exact ⟨⟨x, hx.trans j.isLt⟩, hx, rfl⟩
    rw [← hmap, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [symEdge_lt_m hm v i.isLt]
  -- Second block: j' = m + j (j < m)
  have hB2 : ∑ j ∈ range m, ∑ i ∈ range (m + j), cross (symEdge hm v i) (symEdge hm v (m + j)) =
      fanArea m v := by
    have hinner : ∀ j ∈ range m,
        ∑ i ∈ range (m + j), cross (symEdge hm v i) (symEdge hm v (m + j)) =
          (∑ i ∈ range j, cross (symEdge hm v i) (symEdge hm v j)) -
          (∑ i ∈ range m, cross (symEdge hm v i) (symEdge hm v j)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.sum_range_add]
      have hneg : symEdge hm v (m + j) = -(symEdge hm v j) := by
        rw [add_comm, symEdge_add_m]
      rw [hneg]
      have ha : ∑ i ∈ range m, cross (symEdge hm v i) (-symEdge hm v j) =
          -(∑ i ∈ range m, cross (symEdge hm v i) (symEdge hm v j)) := by
        simp_rw [cross_neg_right, Finset.sum_neg_distrib]
      have hb : ∑ x ∈ range j, cross (symEdge hm v (m + x)) (-symEdge hm v j) =
          ∑ x ∈ range j, cross (symEdge hm v x) (symEdge hm v j) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [add_comm m x, symEdge_add_m, cross_neg_left, cross_neg_right, neg_neg]
      rw [ha, hb]; ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, hB1]
    have hantisym : ∑ j ∈ range m, ∑ i ∈ range m, cross (symEdge hm v i) (symEdge hm v j) = 0 := by
      have hsw : ∑ j ∈ range m, ∑ i ∈ range m, cross (symEdge hm v i) (symEdge hm v j) =
          -(∑ j ∈ range m, ∑ i ∈ range m, cross (symEdge hm v i) (symEdge hm v j)) := by
        conv_lhs => rw [Finset.sum_comm]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => cross_antisymm _ _
      omega
    omega
  rw [hB1, hB2]; ring

private lemma symPoly_edges {m : ℕ} (hm : 0 < m) (v : Fin m → V) :
    (range (2 * m)).image (fun i => symPoly hm v (i + 1) - symPoly hm v i) =
      Finset.univ.image v ∪ (Finset.univ.image v).image Neg.neg := by
  ext e
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_union, Finset.mem_univ, true_and,
    symPoly_edge]
  constructor
  · rintro ⟨k, hk, rfl⟩
    by_cases hkm : k < m
    · left; exact ⟨⟨k, hkm⟩, (symEdge_lt_m hm v hkm).symm⟩
    · right; refine ⟨v ⟨k - m, by omega⟩, ⟨⟨k - m, by omega⟩, rfl⟩, (symEdge_ge_m hm v (by omega) hk).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨u, ⟨i, rfl⟩, rfl⟩)
    · exact ⟨i.val, by omega, symEdge_lt_m hm v i.isLt⟩
    · refine ⟨i.val + m, by omega, ?_⟩
      rw [symEdge_add_m, symEdge_lt_m hm v i.isLt]

private lemma exists_halfFan (m : ℕ) (_hm : 2 ≤ m) : ∃ v : Fin m → V, IsHalfFan m v := by
  refine ⟨fun i => if i.val + 1 = m then (0, 1) else (1, (i.val : ℤ) + 1), ?_⟩
  intro i j hij
  have hij' : i.val < j.val := hij
  have hi : i.val + 1 ≠ m := by omega
  simp only [hi, ↓reduceIte]
  by_cases hj : j.val + 1 = m
  · simp [hj, cross]
  · simp only [hj, ↓reduceIte, cross]
    have : (i.val : ℤ) < j.val := by exact_mod_cast hij'
    linarith

/-! ## Section 3: Convex edge-fan unimodality and central symmetrization (Simpson Theorem 2) -/

private lemma chord_cross_pos {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p) :
    ∀ i j : ℕ, 1 ≤ i → i < j → j < n → 0 < cross (p i - p 0) (p j - p 0) := by
  obtain ⟨hn3, hper, hconv⟩ := hp
  have h1 : ∀ k : ℕ, 2 ≤ k → k < n → 0 < cross (p 1 - p 0) (p k - p 0) := by
    intro k hk1 hkn
    have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    exact hconv 0 k (by omega) hkn (by omega) (by rw [hmod]; omega)
  have hstep : ∀ k : ℕ, 1 ≤ k → k + 1 < n → 0 < cross (p k - p 0) (p (k + 1) - p 0) := by
    intro k hk1 hk2
    have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt hk2
    have hc := hconv k 0 (by omega) (by omega) (by omega) (by rw [hmod]; omega)
    have heq : cross (p k - p 0) (p (k + 1) - p 0) = cross (p (k + 1) - p k) (p 0 - p k) := by
      simp [cross]; ring
    rw [heq]; exact hc
  intro i j hi hij hj
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by omega⟩
  induction d with
  | zero => exact hstep i hi (by omega)
  | succ d ih =>
    have ih' := ih (by omega) (by omega)
    have hnext := hstep (i + d + 1) (by omega) (by omega)
    by_cases hi1 : i = 1
    · subst hi1; exact h1 (1 + (d + 1) + 1) (by omega) hj
    · have hu_i := h1 i (by omega) (by omega)
      have hu_m := h1 (i + d + 1) (by omega) (by omega)
      have hu_j := h1 (i + (d + 1) + 1) (by omega) hj
      have hpl := plucker_cross (p 1 - p 0) (p i - p 0) (p (i + d + 1) - p 0)
        (p (i + (d + 1) + 1) - p 0)
      have heq_idx : i + d + 1 + 1 = i + (d + 1) + 1 := by omega
      rw [heq_idx] at hnext
      nlinarith

private lemma no_local_min_height {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p)
    {k : ℕ} (hk2 : 2 ≤ k) (hkn : k + 1 < n) :
    let Y := fun t => cross (p 1 - p 0) (p t - p 0)
    ¬ (Y k ≤ Y (k - 1) ∧ Y k ≤ Y (k + 1)) := by
  intro Y ⟨hle1, hle2⟩
  have hAB : 0 < cross (p (k - 1) - p 0) (p k - p 0) :=
    chord_cross_pos hp (k - 1) k (by omega) (by omega) (by omega)
  have hBC : 0 < cross (p k - p 0) (p (k + 1) - p 0) :=
    chord_cross_pos hp k (k + 1) (by omega) (by omega) hkn
  have hYB : 0 < Y k := by
    have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
    exact hp.2.2 0 k (by omega) (by omega) (by omega) (by rw [hmod]; omega)
  have hturn : 0 < cross (p k - p (k - 1)) (p (k + 1) - p (k - 1)) := by
    have hmod : (k - 1 + 1) % n = k := by
      rw [show k - 1 + 1 = k by omega]; exact Nat.mod_eq_of_lt (by omega)
    have hc := hp.2.2 (k - 1) (k + 1) (by omega) hkn (by omega) (by rw [hmod]; omega)
    rwa [show k - 1 + 1 = k by omega] at hc
  have hpl := plucker_cross (p 1 - p 0) (p (k - 1) - p 0) (p k - p 0) (p (k + 1) - p 0)
  have hsub : cross (p k - p (k - 1)) (p (k + 1) - p (k - 1)) =
      cross (p k - p 0) (p (k + 1) - p 0) + cross (p (k - 1) - p 0) (p k - p 0) -
      cross (p (k - 1) - p 0) (p (k + 1) - p 0) := by
    have h1 : p k - p (k - 1) = (p k - p 0) - (p (k - 1) - p 0) := by ext <;> dsimp <;> ring
    have h2 : p (k + 1) - p (k - 1) = (p (k + 1) - p 0) - (p (k - 1) - p 0) := by
      ext <;> dsimp <;> ring
    rw [h1, h2, cross_sub_sub]
  dsimp only [Y] at hle1 hle2 hYB
  nlinarith

private lemma edge_height_neg_after {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p)
    {a b : ℕ} (ha1 : 1 ≤ a) (hab : a < b) (hbn : b < n)
    (hle : cross (p 1 - p 0) (p (a + 1) - p a) ≤ 0) :
    cross (p 1 - p 0) (p (b + 1) - p b) < 0 := by
  let Y := fun t => cross (p 1 - p 0) (p t - p 0)
  have hstep : ∀ t, cross (p 1 - p 0) (p (t + 1) - p t) = Y (t + 1) - Y t := fun t => by
    dsimp only [Y]
    rw [show p (t + 1) - p t = (p (t + 1) - p 0) - (p t - p 0) by ext <;> dsimp <;> ring,
      cross_sub_right]
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have haeq : a = 1 := by omega
    subst haeq
    rw [hstep] at hle
    have hY1 : Y 1 = 0 := cross_self _
    have hY2 : 0 < Y (1 + 1) := by
      have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
      exact hp.2.2 0 2 (by omega) (by omega) (by omega) (by rw [hmod]; omega)
    omega
  rw [hstep] at hle ⊢
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  induction d with
  | zero =>
    simp only [add_zero] at hbn ⊢
    by_cases hlast : a + 1 + 1 = n
    · have hYn : Y (a + 1 + 1) = 0 := by
        dsimp only [Y]; rw [hlast, show p n = p 0 by simpa using hp.2.1 0, sub_self]; simp [cross]
      have hYa1 : 0 < Y (a + 1) := by
        have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        exact hp.2.2 0 (a + 1) (by omega) (by omega) (by omega) (by rw [hmod]; omega)
      omega
    · have hnlm := no_local_min_height hp (k := a + 1) (by omega) (by omega)
      dsimp only at hnlm
      simp only [show a + 1 - 1 = a by omega] at hnlm
      dsimp only [Y] at hle ⊢
      omega
  | succ d ih =>
    have hprev := ih (by omega) (by omega)
    have hidx : a + (d + 1) + 1 = a + d + 1 + 1 := by omega
    by_cases hlast : a + (d + 1) + 1 + 1 = n
    · have hYn : Y (a + (d + 1) + 1 + 1) = 0 := by
        dsimp only [Y]; rw [hlast, show p n = p 0 by simpa using hp.2.1 0, sub_self]; simp [cross]
      have hYp : 0 < Y (a + (d + 1) + 1) := by
        have hmod : (0 + 1) % n = 1 := Nat.mod_eq_of_lt (by omega)
        exact hp.2.2 0 (a + (d + 1) + 1) (by omega) (by omega) (by omega) (by rw [hmod]; omega)
      omega
    · have hnlm := no_local_min_height hp (k := a + (d + 1) + 1) (by omega) (by omega)
      dsimp only at hnlm
      simp only [show a + (d + 1) + 1 - 1 = a + d + 1 by omega] at hnlm
      dsimp only [Y] at hprev ⊢
      rw [hidx] at hnlm ⊢
      omega

private lemma edge_fan_of_nonneg {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p)
    (r a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbn : b < n)
    (hnonneg : 0 ≤ cross (p (r + 1) - p r) (p (r + b + 1) - p (r + b))) :
    0 < cross (p (r + 1) - p r) (p (r + a + 1) - p (r + a)) := by
  have hsh := (isConvexGon_shift hp r).1
  by_contra hle
  push Not at hle
  have hlt := edge_height_neg_after hsh ha hab hbn (by
    simpa only [show 1 + r = r + 1 by omega, show 0 + r = r by omega,
      show a + 1 + r = r + a + 1 by omega, show a + r = r + a by omega] using hle)
  have hlt' : cross (p (r + 1) - p r) (p (r + b + 1) - p (r + b)) < 0 := by
    simpa only [show 1 + r = r + 1 by omega, show 0 + r = r by omega,
      show b + 1 + r = r + b + 1 by omega, show b + r = r + b by omega] using hlt
  omega

private lemma edge_fan_neg_after {n : ℕ} {p : ℕ → V} (hp : IsConvexGon n p)
    (r a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbn : b < n)
    (hle : cross (p (r + 1) - p r) (p (r + a + 1) - p (r + a)) ≤ 0) :
    cross (p (r + 1) - p r) (p (r + b + 1) - p (r + b)) < 0 := by
  have hsh := (isConvexGon_shift hp r).1
  have hlt := edge_height_neg_after hsh ha hab hbn (by
    simpa only [show 1 + r = r + 1 by omega, show 0 + r = r by omega,
      show a + 1 + r = r + a + 1 by omega, show a + r = r + a by omega] using hle)
  simpa only [show 1 + r = r + 1 by omega, show 0 + r = r by omega,
    show b + 1 + r = r + b + 1 by omega, show b + r = r + b by omega] using hlt

private lemma exists_sign_change {m : ℕ} (f : ℕ → ℤ) (hf : ∀ r, f (r + m) = -f r) :
    ∃ r, 0 ≤ f r ∧ f (r + 1) ≤ 0 := by
  have haux : ∀ k r : ℕ, 0 ≤ f r → f (r + k + 1) ≤ 0 → ∃ s, 0 ≤ f s ∧ f (s + 1) ≤ 0 := by
    intro k
    induction k with
    | zero =>
      intro r hr0 hrk
      exact ⟨r, hr0, hrk⟩
    | succ k ih =>
      intro r hr0 hrk
      by_cases h1 : f (r + 1) ≤ 0
      · exact ⟨r, hr0, h1⟩
      · exact ih (r + 1) (by omega) (by rw [show r + 1 + k + 1 = r + (k + 1) + 1 by omega]; exact hrk)
  by_cases hm0 : m = 0
  · subst hm0
    have h0 := hf 0
    have h1 := hf 1
    simp only [add_zero] at h0 h1
    exact ⟨0, by omega, by rw [zero_add]; omega⟩
  · by_cases h0 : 0 ≤ f 0
    · exact haux (m - 1) 0 h0 (by rw [show 0 + (m - 1) + 1 = 0 + m by omega, hf 0]; omega)
    · have hm : 0 ≤ f m := by have := hf 0; rw [zero_add] at this; omega
      have h2m : f (m + (m - 1) + 1) ≤ 0 := by
        rw [show m + (m - 1) + 1 = m + m by omega, hf m]; omega
      exact haux (m - 1) m hm h2m

/-- Simpson Theorem 2: every strictly convex `2m`-gon can be replaced by a centrally symmetric
`2m`-gon of at most the same area. -/
private theorem symmetrize {m : ℕ} (hm : 2 ≤ m) {q : ℕ → V} (hq : IsConvexGon (2 * m) q) :
    ∃ v : Fin m → V, IsHalfFan m v ∧ area2 (2 * m) (symPoly (by omega) v) ≤ area2 (2 * m) q := by
  have hm0 : 0 < m := by omega
  let e : ℕ → V := fun k => q (k + 1) - q k
  have he_per : Function.Periodic e (2 * m) := fun k => by
    dsimp only [e]; rw [hq.2.1 k, show k + 2 * m + 1 = (k + 1) + 2 * m by omega, hq.2.1 (k + 1)]
  let f : ℕ → ℤ := fun r => cross (e r) (e (r + m))
  have hf : ∀ r, f (r + m) = -f r := fun r => by
    dsimp only [f]
    rw [show r + m + m = r + 2 * m by omega, he_per r, cross_antisymm]
  obtain ⟨r, hr_ge, hr_le⟩ := exists_sign_change f hf
  -- Shift q by r + 1 so that A = (e'_0, …, e'_{m-1}) and B = (e'_m, …, e'_{2m-1})
  let q' : ℕ → V := fun k => q (k + (r + 1))
  have hq'_conv : IsConvexGon (2 * m) q' := (isConvexGon_shift hq (r + 1)).1
  have hq'_area : area2 (2 * m) q' = area2 (2 * m) q := (isConvexGon_shift hq (r + 1)).2
  let e' : ℕ → V := fun k => q' (k + 1) - q' k
  have he'_eq : ∀ k, e' k = e (k + r + 1) := fun k => by
    dsimp only [e', q', e]
    rw [show k + 1 + (r + 1) = k + r + 1 + 1 by omega, show k + (r + 1) = k + r + 1 by omega]
  let vA : Fin m → V := fun i => e' i.val
  let vB : Fin m → V := fun i => e' (m + i.val)
  have hfanA : IsHalfFan m vA := by
    intro i j hij
    dsimp only [vA]
    rw [he'_eq i.val, he'_eq j.val]
    -- Show cross (e (r + 1 + i)) (e (r + m)) > 0 first
    have hrm_le : cross (e (r + m)) (e (r + 2 * m)) ≤ 0 := by
      rw [he_per r, cross_antisymm]; exact neg_nonpos.mpr hr_ge
    have hi_rm : 0 < cross (e (r + 1 + i.val)) (e (r + m)) := by
      have hneg := edge_fan_neg_after hq (r + m) m (m + 1 + i.val) (by omega) (by omega)
        (by omega) (by
          simpa only [e, show r + m + m = r + 2 * m by omega,
            show r + 2 * m + 1 = r + 2 * m + 1 by rfl] using hrm_le)
      have hper_i : e (r + m + (m + 1 + i.val)) = e (r + 1 + i.val) := by
        rw [show r + m + (m + 1 + i.val) = (r + 1 + i.val) + 2 * m by omega, he_per]
      change cross (e (r + m)) (e (r + m + (m + 1 + i.val))) < 0 at hneg
      rw [hper_i, cross_antisymm] at hneg
      omega
    by_cases hjm : j.val = m - 1
    · rw [show j.val + r + 1 = r + m by omega, show i.val + r + 1 = r + 1 + i.val by omega]
      exact hi_rm
    · have hres := edge_fan_of_nonneg hq (r + 1 + i.val) (j.val - i.val) (m - 1 - i.val)
        (by omega) (by omega) (by omega) (by
          change 0 ≤ cross (e (r + 1 + i.val)) (e (r + 1 + i.val + (m - 1 - i.val)))
          rw [show r + 1 + i.val + (m - 1 - i.val) = r + m by omega]
          exact hi_rm.le)
      change 0 < cross (e (r + 1 + i.val)) (e (r + 1 + i.val + (j.val - i.val))) at hres
      simpa only [show r + 1 + i.val = i.val + r + 1 by omega,
        show i.val + r + 1 + (j.val - i.val) = j.val + r + 1 by omega] using hres
  have hfanB : IsHalfFan m vB := by
    intro i j hij
    dsimp only [vB]
    rw [he'_eq (m + i.val), he'_eq (m + j.val)]
    -- Here cross (e (r + 1)) (e (r + 1 + m)) ≤ 0, i.e., cross (e (r + 1 + m)) (e (r + 1)) ≥ 0!
    have hr1_le : cross (e (r + 1)) (e (r + 1 + m)) ≤ 0 := hr_le
    by_cases hi0 : i.val = 0
    · have hj0 : 0 < j.val := by have : i.val < j.val := hij; omega
      have hres := edge_fan_of_nonneg hq (r + 1 + m) j.val m
        (by omega) (by omega) (by omega) (by
          change 0 ≤ cross (e (r + 1 + m)) (e (r + 1 + m + m))
          rw [show r + 1 + m + m = (r + 1) + 2 * m by omega, he_per, cross_antisymm]
          omega)
      change 0 < cross (e (r + 1 + m)) (e (r + 1 + m + j.val)) at hres
      rw [hi0]
      simpa only [show m + 0 + r + 1 = r + 1 + m by omega,
        show m + j.val + r + 1 = r + 1 + m + j.val by omega] using hres
    · have hi_r1 : 0 < cross (e (r + 1 + m + i.val)) (e (r + 1 + 2 * m)) := by
        have hneg := edge_fan_neg_after hq (r + 1) m (m + i.val) (by omega) (by omega)
          (by omega) (by
            simpa only [e] using hr1_le)
        change cross (e (r + 1)) (e (r + 1 + (m + i.val))) < 0 at hneg
        rw [show r + 1 + (m + i.val) = r + 1 + m + i.val by omega] at hneg
        rw [he_per (r + 1), cross_antisymm]
        omega
      have hres := edge_fan_of_nonneg hq (r + 1 + m + i.val) (j.val - i.val) (m - i.val)
        (by omega) (by omega) (by omega) (by
          change 0 ≤ cross (e (r + 1 + m + i.val)) (e (r + 1 + m + i.val + (m - i.val)))
          rw [show r + 1 + m + i.val + (m - i.val) = r + 1 + 2 * m by omega]
          exact hi_r1.le)
      change 0 < cross (e (r + 1 + m + i.val)) (e (r + 1 + m + i.val + (j.val - i.val))) at hres
      simpa only [show r + 1 + m + i.val = m + i.val + r + 1 by omega,
        show m + i.val + r + 1 + (j.val - i.val) = m + j.val + r + 1 by omega] using hres
  -- Now prove area2 (symPoly vA) + area2 (symPoly vB) = 2 * area2 q'
  have hsum_area : fanArea m vA + fanArea m vB = area2 (2 * m) q' := by
    rw [area2_eq_sum_edges hq'_conv.2.1]
    change _ = ∑ j ∈ range (2 * m), ∑ i ∈ range j, cross (e' i) (e' j)
    rw [show 2 * m = m + m by omega, Finset.sum_range_add]
    have hA : fanArea m vA = ∑ j ∈ range m, ∑ i ∈ range j, cross (e' i) (e' j) := by
      unfold fanArea
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmap : (Finset.univ.filter (· < j)).image Fin.val = range j.val := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, hx.trans j.isLt⟩, hx, rfl⟩⟩
      rw [← hmap, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
    have hB : fanArea m vB = ∑ j ∈ range m, ∑ i ∈ range j, cross (e' (m + i)) (e' (m + j)) := by
      unfold fanArea
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmap : (Finset.univ.filter (· < j)).image Fin.val = range j.val := by
        ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hx => ⟨⟨x, hx.trans j.isLt⟩, hx, rfl⟩⟩
      rw [← hmap, Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
    have hsplit : ∑ j ∈ range m, ∑ i ∈ range (m + j), cross (e' i) (e' (m + j)) =
        (∑ j ∈ range m, ∑ i ∈ range m, cross (e' i) (e' (m + j))) +
        (∑ j ∈ range m, ∑ i ∈ range j, cross (e' (m + i)) (e' (m + j))) := by
      simp_rw [Finset.sum_range_add, Finset.sum_add_distrib]
    have hcross_zero : ∑ j ∈ range m, ∑ i ∈ range m, cross (e' i) (e' (m + j)) = 0 := by
      have htot : (∑ i ∈ range m, e' i) + (∑ j ∈ range m, e' (m + j)) = 0 := by
        rw [← Finset.sum_range_add, show m + m = 2 * m by omega]
        exact edge_sum_zero hq'_conv.2.1
      have hneg : ∑ j ∈ range m, e' (m + j) = -(∑ i ∈ range m, e' i) :=
        eq_neg_of_add_eq_zero_right htot
      calc ∑ j ∈ range m, ∑ i ∈ range m, cross (e' i) (e' (m + j))
          = ∑ j ∈ range m, cross (∑ i ∈ range m, e' i) (e' (m + j)) := by
            simp_rw [cross_sum_left]
        _ = cross (∑ i ∈ range m, e' i) (∑ j ∈ range m, e' (m + j)) := by
            rw [cross_sum_right]
        _ = cross (∑ i ∈ range m, e' i) (-(∑ i ∈ range m, e' i)) := by rw [hneg]
        _ = 0 := by rw [cross_neg_right, cross_self, neg_zero]
    rw [hsplit, hcross_zero, zero_add, hA, hB]
  rw [← hq'_area, ← hsum_area]
  by_cases hle : fanArea m vA ≤ fanArea m vB
  · exact ⟨vA, hfanA, by rw [symPoly_area2]; omega⟩
  · exact ⟨vB, hfanB, by rw [symPoly_area2]; omega⟩

/-! ## Section 4: Unimodular adjacency in a minimum-area half-fan (Simpson Theorem 9a) -/

private def halfWeight {m : ℕ} (v : Fin m → V) (u : V) : ℤ :=
  ∑ i : Fin m, |cross (v i) u|

private lemma fanArea_eq_half_sum_abs {m : ℕ} {v : Fin m → V} (hv : IsHalfFan m v) :
    2 * fanArea m v = ∑ i : Fin m, ∑ j : Fin m, |cross (v i) (v j)| := by
  have h1 : ∀ i j : Fin m,
      |cross (v i) (v j)| =
        (if i < j then cross (v i) (v j) else 0) +
        (if j < i then cross (v j) (v i) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp only [h, ↓reduceIte, not_lt_of_gt h, add_zero]
      exact abs_of_pos (hv i j h)
    · simp [cross_self]
    · simp only [not_lt_of_gt h, h, ↓reduceIte, zero_add]
      rw [cross_antisymm, abs_neg]
      exact abs_of_pos (hv j i h)
  simp_rw [h1, Finset.sum_add_distrib]
  have hL : ∑ i : Fin m, ∑ j : Fin m, (if i < j then cross (v i) (v j) else 0) = fanArea m v := by
    rw [Finset.sum_comm]
    unfold fanArea
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_filter]
  have hR : ∑ i : Fin m, ∑ j : Fin m, (if j < i then cross (v j) (v i) else 0) = fanArea m v := by
    unfold fanArea
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  rw [hL, hR]; ring

private lemma fanArea_replace {m : ℕ} {v : Fin m → V} (hv : IsHalfFan m v)
    (k : Fin m) (c : V) (hvc : IsHalfFan m (Function.update v k c)) :
    fanArea m (Function.update v k c) =
      fanArea m v - halfWeight v (v k) + halfWeight v c - |cross (v k) c| := by
  let v' := Function.update v k c
  have h2 := fanArea_eq_half_sum_abs hv
  have h2' := fanArea_eq_half_sum_abs hvc
  -- Compare double sums directly: split out index k in both variables
  have hsplit : ∀ (w : Fin m → V),
      ∑ i : Fin m, ∑ j : Fin m, |cross (w i) (w j)| =
        (∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, |cross (w i) (w j)|) +
        2 * ∑ i ∈ Finset.univ.erase k, |cross (w i) (w k)| := by
    intro w
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    have hinner : ∀ i ∈ Finset.univ.erase k,
        ∑ j : Fin m, |cross (w i) (w j)| =
          |cross (w i) (w k)| + ∑ j ∈ Finset.univ.erase k, |cross (w i) (w j)| := fun i _ =>
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
    have hrow : ∑ j : Fin m, |cross (w k) (w j)| =
        ∑ i ∈ Finset.univ.erase k, |cross (w i) (w k)| := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), cross_self, abs_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ => by rw [cross_antisymm, abs_neg]
    rw [hrow]; ring
  have hs := hsplit v
  have hs' := hsplit v'
  have hsame : ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, |cross (v' i) (v' j)| =
      ∑ i ∈ Finset.univ.erase k, ∑ j ∈ Finset.univ.erase k, |cross (v i) (v j)| := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp [v', (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1]
  have hwk_v : ∑ i ∈ Finset.univ.erase k, |cross (v i) (v k)| = halfWeight v (v k) := by
    unfold halfWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), cross_self, abs_zero, zero_add]
  have hwk_c : ∑ i ∈ Finset.univ.erase k, |cross (v' i) (v' k)| =
      halfWeight v c - |cross (v k) c| := by
    have h1 : ∑ i ∈ Finset.univ.erase k, |cross (v' i) (v' k)| =
        ∑ i ∈ Finset.univ.erase k, |cross (v i) c| := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp [v', (Finset.mem_erase.mp hi).1]
    rw [h1]
    unfold halfWeight
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    ring
  rw [hsame, hwk_c] at hs'
  rw [hwk_v] at hs
  change 2 * fanArea m v' = ∑ i : Fin m, ∑ j : Fin m, |cross (v' i) (v' j)| at h2'
  rw [← h2] at hs
  rw [← h2'] at hs'
  change fanArea m v' = _
  omega

private lemma exists_min_halfFan (m : ℕ) (hm : 2 ≤ m) :
    ∃ v : Fin m → V, IsHalfFan m v ∧ ∀ w : Fin m → V, IsHalfFan m w → fanArea m v ≤ fanArea m w := by
  have hm0 : 0 < m := by omega
  have hpos : ∀ w : Fin m → V, IsHalfFan m w → 0 < fanArea m w := by
    intro w hw
    have ha := area2_pos (symPoly_isConvexGon hm hw)
    rw [symPoly_area2] at ha
    omega
  let P : ℕ → Prop := fun A => ∃ w : Fin m → V, IsHalfFan m w ∧ fanArea m w = (A : ℤ)
  have hex : ∃ A, P A := by
    obtain ⟨w, hw⟩ := exists_halfFan m hm
    exact ⟨(fanArea m w).toNat, w, hw, (Int.toNat_of_nonneg (hpos w hw).le).symm⟩
  classical
  let A₀ := Nat.find hex
  obtain ⟨v, hv, hvA⟩ := Nat.find_spec hex
  refine ⟨v, hv, fun w hw => ?_⟩
  have hle := Nat.find_min' hex (m := (fanArea m w).toNat)
    ⟨w, hw, (Int.toNat_of_nonneg (hpos w hw).le).symm⟩
  have hnn : 0 ≤ fanArea m w := (hpos w hw).le
  omega

private lemma min_halfFan_primitive {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : IsHalfFan m v)
    (hmin : ∀ w : Fin m → V, IsHalfFan m w → fanArea m v ≤ fanArea m w) (k : Fin m) :
    Nat.gcd (v k).1.natAbs (v k).2.natAbs = 1 := by
  set g := Nat.gcd (v k).1.natAbs (v k).2.natAbs
  have hv_ne : v k ≠ 0 := by
    intro h0
    have hother : ∃ j : Fin m, j ≠ k := by
      by_cases hk0 : k.val = 0
      · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
      · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
    obtain ⟨j, hjk⟩ := hother
    rcases lt_or_gt_of_ne hjk with h | h
    · have hc := hv j k h; rw [h0] at hc; simp [cross] at hc
    · have hc := hv k j h; rw [h0] at hc; simp [cross] at hc
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    have h1 : (v k).1.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).1
    have h2 : (v k).2.natAbs = 0 := (Nat.gcd_eq_zero_iff.mp hg0).2
    exact hv_ne (Prod.ext (Int.natAbs_eq_zero.mp h1) (Int.natAbs_eq_zero.mp h2))
  by_contra hg_ne1
  have hg2 : 2 ≤ g := by omega
  have hd1 : (g : ℤ) ∣ (v k).1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hd2 : (g : ℤ) ∣ (v k).2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  obtain ⟨x, hx⟩ := hd1
  obtain ⟨y, hy⟩ := hd2
  let c : V := (x, y)
  have hvc_eq : v k = ((g : ℤ) * c.1, (g : ℤ) * c.2) := Prod.ext hx hy
  have hfan' : IsHalfFan m (Function.update v k c) := by
    intro i j hij
    by_cases hik : i = k
    · subst hik
      have hjk : j ≠ i := hij.ne'
      simp only [Function.update_self, Function.update_of_ne hjk]
      have h0 := hv i j hij
      rw [hvc_eq, cross_smul_left] at h0
      nlinarith
    · by_cases hjk : j = k
      · subst hjk
        simp only [Function.update_self, Function.update_of_ne hik]
        have h0 := hv i j hij
        rw [hvc_eq, cross_smul_right] at h0
        nlinarith
      · simp only [Function.update_of_ne hik, Function.update_of_ne hjk]
        exact hv i j hij
  have hrep := fanArea_replace hv k c hfan'
  have hck : cross (v k) c = 0 := by rw [hvc_eq, cross_smul_left, cross_self, mul_zero]
  have hwc : halfWeight v (v k) = (g : ℤ) * halfWeight v c := by
    unfold halfWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hvc_eq, cross_smul_right, abs_mul, abs_of_pos (by exact_mod_cast hg_pos)]
  have hwc_pos : 0 < halfWeight v c := by
    have hother : ∃ j : Fin m, j ≠ k := by
      by_cases hk0 : k.val = 0
      · exact ⟨⟨1, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
      · exact ⟨⟨0, by omega⟩, Fin.ne_of_val_ne (by dsimp; omega)⟩
    obtain ⟨j, hjk⟩ := hother
    have hpos_j : 0 < |cross (v j) c| := by
      rcases lt_or_gt_of_ne hjk with h | h
      · have h0 := hfan' j k h
        simp only [Function.update_of_ne hjk, Function.update_self] at h0
        exact abs_pos.mpr h0.ne'
      · have h0 := hfan' k j h
        simp only [Function.update_of_ne hjk, Function.update_self] at h0
        rw [cross_antisymm, abs_neg]
        exact abs_pos.mpr h0.ne'
    have hle := Finset.single_le_sum (f := fun i : Fin m => |cross (v i) c|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    unfold halfWeight
    omega
  have hlt := hmin _ hfan'
  rw [hrep, hck, abs_zero, hwc] at hlt
  have hgZ : (2 : ℤ) ≤ g := by exact_mod_cast hg2
  nlinarith

/-- Bézout witness: every primitive vector `u₀` extends to a unimodular basis `cross u₀ u = 1`. -/
private lemma exists_unimodular_partner (u₀ : V)
    (hprim : Nat.gcd u₀.1.natAbs u₀.2.natAbs = 1) :
    ∃ u : V, cross u₀ u = 1 := by
  have hbez := Int.gcd_eq_gcd_ab u₀.1 u₀.2
  have hg : (Int.gcd u₀.1 u₀.2 : ℤ) = 1 := by
    change (Nat.gcd u₀.1.natAbs u₀.2.natAbs : ℤ) = 1
    exact_mod_cast hprim
  rw [hg] at hbez
  refine ⟨(-Int.gcdB u₀.1 u₀.2, Int.gcdA u₀.1 u₀.2), ?_⟩
  simp only [cross]
  linarith

/-- Replacing a vector in a half-fan by an interior combination `Δ • c = a • u₀ + b • u₁`
preserves `IsHalfFan` and satisfies `halfWeight v c ≤ max (halfWeight v u₀) (halfWeight v u₁)`. -/
private lemma halfWeight_convex_le {m : ℕ} (v : Fin m → V) {u₀ u₁ c : V} {Δ a b : ℤ}
    (hΔ : 0 < Δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ Δ)
    (hcomb : (Δ * c.1, Δ * c.2) = (a * u₀.1 + b * u₁.1, a * u₀.2 + b * u₁.2)) :
    halfWeight v c ≤ max (halfWeight v u₀) (halfWeight v u₁) := by
  have hmul : Δ * halfWeight v c ≤ a * halfWeight v u₀ + b * halfWeight v u₁ := by
    unfold halfWeight
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : Δ * |cross (v i) c| = |cross (v i) (Δ * c.1, Δ * c.2)| := by
      rw [cross_smul_right, abs_mul, abs_of_pos hΔ]
    rw [h1, hcomb]
    have h2 : cross (v i) (a * u₀.1 + b * u₁.1, a * u₀.2 + b * u₁.2) =
        a * cross (v i) u₀ + b * cross (v i) u₁ := by simp [cross]; ring
    rw [h2]
    calc |a * cross (v i) u₀ + b * cross (v i) u₁|
        ≤ |a * cross (v i) u₀| + |b * cross (v i) u₁| := abs_add_le _ _
      _ = a * |cross (v i) u₀| + b * |cross (v i) u₁| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hM : a * halfWeight v u₀ + b * halfWeight v u₁ ≤
      Δ * max (halfWeight v u₀) (halfWeight v u₁) := by
    have hm_nn : 0 ≤ max (halfWeight v u₀) (halfWeight v u₁) :=
      le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) (le_max_left _ _)
    have h1 : a * halfWeight v u₀ ≤ a * max (halfWeight v u₀) (halfWeight v u₁) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ha
    have h2 : b * halfWeight v u₁ ≤ b * max (halfWeight v u₀) (halfWeight v u₁) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hb
    nlinarith
  nlinarith

/-- Given primitive `u₀, u₁` with `Δ = cross u₀ u₁ ≥ 2`, construct `c` with
`Δ • c = a • u₀ + 1 • u₁` where `1 ≤ a < Δ`, `cross u₀ c = 1`, `cross c u₁ = a`. -/
private lemma exists_interior_vector {u₀ u₁ : V}
    (hp0 : Nat.gcd u₀.1.natAbs u₀.2.natAbs = 1)
    (hp1 : Nat.gcd u₁.1.natAbs u₁.2.natAbs = 1)
    (hΔ : 2 ≤ cross u₀ u₁) :
    ∃ (c : V) (a : ℤ), 1 ≤ a ∧ a < cross u₀ u₁ ∧
      cross u₀ c = 1 ∧ cross c u₁ = a ∧
      (cross u₀ u₁ * c.1, cross u₀ u₁ * c.2) = (a * u₀.1 + u₁.1, a * u₀.2 + u₁.2) := by
  set Δ := cross u₀ u₁
  obtain ⟨u, hu⟩ := exists_unimodular_partner u₀ hp0
  -- Express u₁ = α • u₀ + Δ • u where α = cross u₁ u
  let α : ℤ := cross u₁ u
  have hu1_eq : u₁ = (α * u₀.1 + Δ * u.1, α * u₀.2 + Δ * u.2) := by
    ext <;> dsimp only [α, Δ, cross] at hu ⊢
    · linear_combination -u₁.1 * hu
    · linear_combination -u₁.2 * hu
  -- Show Δ does not divide α (else Δ divides u₁, contradicting primitivity of u₁)
  have hndvd : ¬ Δ ∣ α := by
    rintro ⟨q, hq⟩
    have hd1 : Δ ∣ u₁.1 := ⟨q * u₀.1 + u.1, by
      have := congrArg Prod.fst hu1_eq; dsimp at this; rw [hq] at this; linarith⟩
    have hd2 : Δ ∣ u₁.2 := ⟨q * u₀.2 + u.2, by
      have := congrArg Prod.snd hu1_eq; dsimp at this; rw [hq] at this; linarith⟩
    have hd_nat : Δ.natAbs ∣ Nat.gcd u₁.1.natAbs u₁.2.natAbs :=
      Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr hd1) (Int.natAbs_dvd_natAbs.mpr hd2)
    rw [hp1] at hd_nat
    have := Nat.le_of_dvd (by omega) hd_nat
    omega
  let q := α / Δ
  let r := α % Δ
  have hr_ge : 0 ≤ r := Int.emod_nonneg α (by omega)
  have hr_lt : r < Δ := Int.emod_lt_of_pos α (by omega)
  have hr_ne0 : r ≠ 0 := fun hz => hndvd (Int.dvd_of_emod_eq_zero hz)
  have hr_pos : 1 ≤ r := by omega
  have hdiv : Δ * q + r = α := Int.mul_ediv_add_emod α Δ
  let c : V := ((q + 1) * u₀.1 + u.1, (q + 1) * u₀.2 + u.2)
  refine ⟨c, Δ - r, by omega, by omega, ?_, ?_, ?_⟩
  · have : cross u₀ c = cross u₀ u := by simp [c, cross]; ring
    rw [this, hu]
  · have hc1 : cross c u₁ = Δ * (q + 1) - α := by
      have h1 := congrArg Prod.fst hu1_eq
      have h2 := congrArg Prod.snd hu1_eq
      dsimp only at h1 h2
      simp only [c, cross] at hu ⊢
      rw [h1, h2]
      linear_combination (Δ * (q + 1) - α) * hu
    linarith
  · ext
    · have h1 := congrArg Prod.fst hu1_eq; dsimp only [c] at h1 ⊢
      linear_combination -h1 + u₀.1 * hdiv
    · have h2 := congrArg Prod.snd hu1_eq; dsimp only [c] at h2 ⊢
      linear_combination -h2 + u₀.2 * hdiv

/-- Simpson Theorem 9a: in a minimum-area half-fan, every consecutive pair has `cross = 1`,
including the wrap-around pair `(v_{m-1}, -v₀)` (equivalently `cross (v 0) (v (m - 1)) = 1`). -/
private lemma min_halfFan_adj_one {m : ℕ} (hm : 2 ≤ m) {v : Fin m → V} (hv : IsHalfFan m v)
    (hmin : ∀ w : Fin m → V, IsHalfFan m w → fanArea m v ≤ fanArea m w) :
    (∀ (k : ℕ) (hk : k + 1 < m), cross (v ⟨k, by omega⟩) (v ⟨k + 1, hk⟩) = 1) ∧
    cross (v ⟨0, by omega⟩) (v ⟨m - 1, by omega⟩) = 1 := by
  constructor
  · intro k hk
    let i₀ : Fin m := ⟨k, by omega⟩
    let i₁ : Fin m := ⟨k + 1, hk⟩
    have hpos : 0 < cross (v i₀) (v i₁) := hv i₀ i₁ (by simp [Fin.lt_def, i₀, i₁])
    by_contra hne1
    change cross (v i₀) (v i₁) ≠ 1 at hne1
    have hge2 : 2 ≤ cross (v i₀) (v i₁) := by omega
    obtain ⟨c, a, ha1, haΔ, hc0, hc1, hcomb⟩ :=
      exists_interior_vector (min_halfFan_primitive hm hv hmin i₀)
        (min_halfFan_primitive hm hv hmin i₁) hge2
    -- Helper: for any t < i₀, cross (v t) c > 0; for any t > i₁, cross c (v t) > 0
    have hlt_c : ∀ t : Fin m, t < i₀ → 0 < cross (v t) c := by
      intro t ht
      have h0 : 0 < cross (v t) (v i₀) := hv t i₀ ht
      have h1 : 0 < cross (v t) (v i₁) := hv t i₁ (ht.trans (by simp [Fin.lt_def, i₀, i₁]))
      have hm_eq : cross (v i₀) (v i₁) * cross (v t) c =
          a * cross (v t) (v i₀) + cross (v t) (v i₁) := by
        rw [← cross_smul_right, hcomb]; simp [cross]; ring
      nlinarith
    have hc_gt : ∀ t : Fin m, i₁ < t → 0 < cross c (v t) := by
      intro t ht
      have h0 : 0 < cross (v i₀) (v t) := hv i₀ t (lt_trans (by simp [Fin.lt_def, i₀, i₁]) ht)
      have h1 : 0 < cross (v i₁) (v t) := hv i₁ t ht
      have hm_eq : cross (v i₀) (v i₁) * cross c (v t) =
          a * cross (v i₀) (v t) + cross (v i₁) (v t) := by
        rw [← cross_smul_left, hcomb]; simp [cross]; ring
      nlinarith
    have hfan0 : IsHalfFan m (Function.update v i₀ c) := by
      intro x y hxy
      by_cases hx : x = i₀
      · subst hx
        have hne : y ≠ i₀ := hxy.ne'
        simp only [Function.update_self, Function.update_of_ne hne]
        by_cases hy : y = i₁
        · subst hy; exact by omega
        · have hy_ne : y.val ≠ k + 1 := fun h => hy (Fin.ext h)
          exact hc_gt y (by
            have hxy' : k < y.val := hxy
            change k + 1 < y.val
            omega)
      · by_cases hy : y = i₀
        · subst hy
          simp only [Function.update_self, Function.update_of_ne hx]
          exact hlt_c x hxy
        · simp only [Function.update_of_ne hx, Function.update_of_ne hy]
          exact hv x y hxy
    have hfan1 : IsHalfFan m (Function.update v i₁ c) := by
      intro x y hxy
      by_cases hx : x = i₁
      · subst hx
        have hne : y ≠ i₁ := hxy.ne'
        simp only [Function.update_self, Function.update_of_ne hne]
        exact hc_gt y hxy
      · by_cases hy : y = i₁
        · subst hy
          simp only [Function.update_self, Function.update_of_ne hx]
          by_cases hx0 : x = i₀
          · subst hx0; exact by omega
          · have hx_ne : x.val ≠ k := fun h => hx0 (Fin.ext h)
            exact hlt_c x (by
              have hxy' : x.val < k + 1 := hxy
              change x.val < k
              omega)
        · simp only [Function.update_of_ne hx, Function.update_of_ne hy]
          exact hv x y hxy
    have hwc := halfWeight_convex_le v (u₀ := v i₀) (u₁ := v i₁) (c := c)
      (Δ := cross (v i₀) (v i₁)) (a := a) (b := 1)
      (by omega) (by omega) (by omega) (by omega) (by simpa using hcomb)
    by_cases hle : halfWeight v (v i₁) ≤ halfWeight v (v i₀)
    · have hrep := fanArea_replace hv i₀ c hfan0
      have hge := hmin _ hfan0
      rw [max_eq_left hle] at hwc
      rw [hc0, abs_of_pos (by omega : (0 : ℤ) < 1)] at hrep
      omega
    · have hrep := fanArea_replace hv i₁ c hfan1
      have hge := hmin _ hfan1
      rw [max_eq_right (by omega : halfWeight v (v i₀) ≤ halfWeight v (v i₁))] at hwc
      rw [cross_antisymm (v i₁) c, abs_neg, hc1, abs_of_pos (by omega : (0 : ℤ) < a)] at hrep
      omega
  · -- Wrap-around pair: u₀ = v (m - 1), u₁ = -v 0, cross u₀ u₁ = cross (v 0) (v (m - 1))
    let i₀ : Fin m := ⟨0, by omega⟩
    let iL : Fin m := ⟨m - 1, by omega⟩
    have hpos : 0 < cross (v i₀) (v iL) := hv i₀ iL (by simp [Fin.lt_def, i₀, iL]; omega)
    by_contra hne1
    change cross (v i₀) (v iL) ≠ 1 at hne1
    have hge2 : 2 ≤ cross (v iL) (-v i₀) := by
      rw [cross_neg_right, cross_antisymm]; omega
    have hp_neg0 : Nat.gcd (-v i₀).1.natAbs (-v i₀).2.natAbs = 1 := by
      simpa using min_halfFan_primitive hm hv hmin i₀
    obtain ⟨c, a, ha1, haΔ, hcL, hc0, hcomb⟩ :=
      exists_interior_vector (min_halfFan_primitive hm hv hmin iL) hp_neg0 hge2
    -- Note: for any 0 < t < m - 1: cross (v t) c > 0 (since cross (v t) (v iL) > 0 and cross (v t) (-v i₀) > 0!)
    -- And cross (-c) (v t) = cross (v t) c > 0!
    -- Wait: check cross (v t) c for t = 0..m-2:
    --   t = 0: cross (v 0) c = -cross (-v 0) c = cross c (-v 0) = a > 0!
    --   0 < t < m-1: cross (v t) (v iL) > 0 AND cross (v t) (-v 0) = cross (v 0) (v t) > 0 => cross (v t) c > 0!
    -- And check cross (-c) (v t) for t = 1..m-1:
    --   t = m-1: cross (-c) (v iL) = cross (v iL) c = 1 > 0!
    --   0 < t < m-1: cross (-c) (v t) = cross (v t) c > 0!
    have hvt_c : ∀ t : Fin m, t < iL → 0 < cross (v t) c := by
      intro t ht
      by_cases ht0 : t = i₀
      · subst ht0
        have : cross (v i₀) c = cross c (-v i₀) := by rw [cross_neg_right, cross_antisymm]
        rw [this]; omega
      · have h1 : 0 < cross (v t) (v iL) := hv t iL ht
        have h2 : 0 < cross (v t) (-v i₀) := by
          rw [cross_neg_right, cross_antisymm, neg_neg]
          have ht_ne : t.val ≠ 0 := fun h => ht0 (Fin.ext h)
          exact hv i₀ t (by change 0 < t.val; omega)
        have hm_eq : cross (v iL) (-v i₀) * cross (v t) c =
            a * cross (v t) (v iL) + cross (v t) (-v i₀) := by
          rw [← cross_smul_right, hcomb]; simp [cross]; ring
        nlinarith
    have hnc_vt : ∀ t : Fin m, i₀ < t → 0 < cross (-c) (v t) := by
      intro t ht
      by_cases htL : t = iL
      · subst htL
        rw [cross_neg_left, cross_antisymm, neg_neg]; omega
      · rw [cross_neg_left, cross_antisymm, neg_neg]
        have ht_ne : t.val ≠ m - 1 := fun h => htL (Fin.ext h)
        exact hvt_c t (by change t.val < m - 1; omega)
    have hfanL : IsHalfFan m (Function.update v iL c) := by
      intro x y hxy
      by_cases hx : x = iL
      · subst hx; simp only [Fin.lt_def, iL] at hxy; omega
      · by_cases hy : y = iL
        · subst hy
          simp only [Function.update_self, Function.update_of_ne hx]
          exact hvt_c x hxy
        · simp only [Function.update_of_ne hx, Function.update_of_ne hy]
          exact hv x y hxy
    have hfan0 : IsHalfFan m (Function.update v i₀ (-c)) := by
      intro x y hxy
      by_cases hx : x = i₀
      · subst hx
        have hne : y ≠ i₀ := hxy.ne'
        simp only [Function.update_self, Function.update_of_ne hne]
        exact hnc_vt y hxy
      · by_cases hy : y = i₀
        · subst hy; simp only [Fin.lt_def, i₀] at hxy; omega
        · simp only [Function.update_of_ne hx, Function.update_of_ne hy]
          exact hv x y hxy
    have hw_neg : ∀ u : V, halfWeight v (-u) = halfWeight v u := fun u => by
      unfold halfWeight
      refine Finset.sum_congr rfl fun i _ => by rw [cross_neg_right, abs_neg]
    have hwc := halfWeight_convex_le v (u₀ := v iL) (u₁ := -v i₀) (c := c)
      (Δ := cross (v iL) (-v i₀)) (a := a) (b := 1)
      (by omega) (by omega) (by omega) (by omega) (by simpa using hcomb)
    rw [hw_neg] at hwc
    by_cases hle : halfWeight v (v i₀) ≤ halfWeight v (v iL)
    · have hrep := fanArea_replace hv iL c hfanL
      have hge := hmin _ hfanL
      rw [max_eq_left hle] at hwc
      rw [hcL, abs_of_pos (by omega : (0 : ℤ) < 1)] at hrep
      omega
    · have hrep := fanArea_replace hv i₀ (-c) hfan0
      have hge := hmin _ hfan0
      rw [max_eq_right (by omega : halfWeight v (v iL) ≤ halfWeight v (v i₀))] at hwc
      rw [hw_neg] at hrep
      have hcc0 : |cross (v i₀) (-c)| = a := by
        have : cross (v i₀) (-c) = -(cross c (-v i₀)) := by
          rw [cross_neg_right, cross_neg_right, cross_antisymm, neg_neg]
        rw [this, abs_neg, hc0, abs_of_pos (by omega)]
      rw [hcc0] at hrep
      omega

/-! ## Section 5: Stern–Brocot prefix-closure of unimodular chains (Simpson Theorem 9b) -/

private def sbPair (path : List Bool) : V × V :=
  path.foldl (fun (x : V × V) r => if r then (x.1 + x.2, x.2) else (x.1, x.1 + x.2))
    ((0, 1), (1, 1))

private def sbMediant (path : List Bool) : V :=
  (sbPair path).1 + (sbPair path).2

private lemma sbPair_append_false (path : List Bool) :
    sbPair (path ++ [false]) = ((sbPair path).1, sbMediant path) := by
  simp [sbPair, sbMediant, List.foldl_append]

private lemma sbPair_append_true (path : List Bool) :
    sbPair (path ++ [true]) = (sbMediant path, (sbPair path).2) := by
  simp [sbPair, sbMediant, List.foldl_append]

/-- Predicate that a list `L` is a Stern–Brocot chain from `(1, 1)` to `(0, 1)` generated by
a prefix-closed set `S` of binary paths, with every consecutive pair `(b, a)` of `L` realized
as `(sbPair p).2, (sbPair p).1` for a frontier slot `p ∉ S` whose strict prefixes all lie in `S`. -/
private def IsSBChain (L : List V) (S : Finset (List Bool)) : Prop :=
  (∀ q ∈ S, ∀ a b, q = a ++ b → a ∈ S) ∧
  S.card + 2 = L.length ∧
  (∀ v, v ∈ L ↔ v ∈ (({(0, 1), (1, 1)} : Finset V) ∪ S.image sbMediant)) ∧
  (∀ (i : ℕ) (h1 : i + 1 < L.length),
    ∃ p : List Bool, p ∉ S ∧ (∀ a b, p = a ++ b → b ≠ [] → a ∈ S) ∧
      sbPair p = (L[i + 1]'h1, L[i]'(by omega)))

/-- Strict coordinate-sum measure on vectors in `Cone((1, 1), (0, 1))`. -/
private def coordSum (v : V) : ℤ := v.1 + v.2

private lemma cone_coord_pos {u : V} (h1 : 0 < cross (1, 1) u) (h2 : 0 < cross u (0, 1)) :
    1 ≤ u.1 ∧ u.1 + 1 ≤ u.2 ∧ 3 ≤ coordSum u := by
  simp only [cross, coordSum] at h1 h2 ⊢
  omega

private lemma unimodular_chain_isSBChain :
    ∀ (k : ℕ) (L : List V) (hlen : L.length = k + 2),
      L[0]'(by omega) = (1, 1) →
      L[k + 1]'(by omega) = (0, 1) →
      (∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
        0 < cross (L[i]'hi) (L[j]'hj)) →
      (∀ (i : ℕ) (h : i + 1 < L.length),
        cross (L[i]'(by omega)) (L[i + 1]'h) = 1) →
      ∃ S : Finset (List Bool), IsSBChain L S := by
  intro k
  induction k with
  | zero =>
    intro L hlen h0 h1 _ _
    refine ⟨∅, ?_, by simp [hlen], ?_, ?_⟩
    · intro q hq; simp at hq
    · intro v
      match L, hlen, h0, h1 with
      | [a, b], _, rfl, rfl =>
        simp [or_comm]
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      refine ⟨[], by simp, fun a b heq hne => by
        exfalso; cases a <;> cases b <;> simp at heq hne, ?_⟩
      simp [sbPair, h0, h1]
  | succ k ih =>
    intro L hlen h0 hlast hfan hadj
    -- Find an interior index j ∈ {1, …, k + 1} maximizing coordSum (L[j])
    let idxs : Finset ℕ := Finset.Icc 1 (k + 1)
    have hne : idxs.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨j, hj_mem, hj_max⟩ :=
      Finset.exists_max_image idxs (fun t => if h : t < L.length then coordSum (L[t]'h) else 0) hne
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
    have hjk : j ≤ k + 1 := (Finset.mem_Icc.mp hj_mem).2
    have hj_lt : j < L.length := by omega
    have hjm_lt : j - 1 < L.length := by omega
    have hjp_lt : j + 1 < L.length := by omega
    let vL := L[j - 1]'hjm_lt
    let vM := L[j]'hj_lt
    let vR := L[j + 1]'hjp_lt
    have hdet1 : cross vL vM = 1 := by
      have h := hadj (j - 1) (by omega)
      simpa only [show j - 1 + 1 = j by omega] using h
    have hdet2 : cross vM vR = 1 := hadj j hjp_lt
    -- Express vR = c • vM - vL where c = cross vL vR
    let c : ℤ := cross vL vR
    have hrel : (vL.1 + vR.1, vL.2 + vR.2) = (c * vM.1, c * vM.2) := by
      ext <;> dsimp only [c, cross] at hdet1 hdet2 ⊢
      · linear_combination -vL.1 * hdet2 - vR.1 * hdet1
      · linear_combination -vL.2 * hdet2 - vR.2 * hdet1
    have hsum_eq : coordSum vL + coordSum vR = c * coordSum vM := by
      have h1 := congrArg Prod.fst hrel
      have h2 := congrArg Prod.snd hrel
      dsimp only [coordSum] at h1 h2 ⊢; linarith
    -- Show coordSum vM ≥ 3 and coordSum vL < coordSum vM and coordSum vR < coordSum vM
    have hM_cone : 1 ≤ vM.1 ∧ vM.1 + 1 ≤ vM.2 ∧ 3 ≤ coordSum vM := by
      apply cone_coord_pos
      · rw [← h0]; exact hfan 0 j (by omega) hj_lt (by omega)
      · rw [← hlast]; exact hfan j (k + 2) hj_lt (by omega) (by omega)
    have hL_le : coordSum vL ≤ coordSum vM := by
      by_cases h1 : j = 1
      · have hvL : vL = (1, 1) := by
          dsimp only [vL]; rw [← h0]; congr 1; omega
        rw [hvL]; simp only [coordSum]; omega
      · have hm := hj_max (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simp only [hjm_lt, hj_lt, ↓reduceDIte] at hm
        exact hm
    have hR_le : coordSum vR ≤ coordSum vM := by
      by_cases h1 : j = k + 1
      · have hvR : vR = (0, 1) := by
          dsimp only [vR]; rw [← hlast]; congr 1; omega
        rw [hvR]; simp only [coordSum]; omega
      · have hm := hj_max (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        simp only [hjp_lt, hj_lt, ↓reduceDIte] at hm
        exact hm
    have hL_ne : coordSum vL ≠ coordSum vM := by
      intro heq
      have hdiv : coordSum vM ∣ cross vL vM := by
        refine ⟨vL.1 - vM.1, ?_⟩
        dsimp only [coordSum, cross] at heq ⊢
        nlinarith
      rw [hdet1] at hdiv
      have := Int.le_of_dvd (by omega) hdiv
      omega
    have hR_ne : coordSum vR ≠ coordSum vM := by
      intro heq
      have hdiv : coordSum vM ∣ cross vM vR := by
        refine ⟨vM.1 - vR.1, ?_⟩
        dsimp only [coordSum, cross] at heq ⊢
        nlinarith
      rw [hdet2] at hdiv
      have := Int.le_of_dvd (by omega) hdiv
      omega
    have hL_pos : 0 < coordSum vL := by
      by_cases h1 : j = 1
      · have hvL : vL = (1, 1) := by dsimp only [vL]; rw [← h0]; congr 1; omega
        rw [hvL]; norm_num [coordSum]
      · have := cone_coord_pos (u := vL)
          (by rw [← h0]; exact hfan 0 (j - 1) (by omega) hjm_lt (by omega))
          (by rw [← hlast]; exact hfan (j - 1) (k + 2) hjm_lt (by omega) (by omega))
        omega
    have hR_pos : 0 < coordSum vR := by
      by_cases h1 : j = k + 1
      · have hvR : vR = (0, 1) := by dsimp only [vR]; rw [← hlast]; congr 1; omega
        rw [hvR]; norm_num [coordSum]
      · have := cone_coord_pos (u := vR)
          (by rw [← h0]; exact hfan 0 (j + 1) (by omega) hjp_lt (by omega))
          (by rw [← hlast]; exact hfan (j + 1) (k + 2) hjp_lt (by omega) (by omega))
        omega
    have hc_eq : c = 1 := by
      have hL_lt : coordSum vL < coordSum vM := lt_of_le_of_ne hL_le hL_ne
      have hR_lt : coordSum vR < coordSum vM := lt_of_le_of_ne hR_le hR_ne
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : c ≤ 0 := by omega
        nlinarith
      · have : 2 ≤ c := by omega
        nlinarith
    have hvM_eq : vM = vL + vR := by
      rw [hc_eq, one_mul, one_mul] at hrel
      ext
      · exact (congrArg Prod.fst hrel).symm
      · exact (congrArg Prod.snd hrel).symm
    have hdetLR : cross vL vR = 1 := hc_eq
    -- Delete index j from L to obtain L' of length k + 2
    let L' : List V := L.eraseIdx j
    have hlen' : L'.length = k + 2 := by
      dsimp only [L']; rw [List.length_eraseIdx_of_lt hj_lt]; omega
    have hget_lt : ∀ (i : ℕ) (hi : i < j),
        L'[i]'(by omega) = L[i]'(by omega) := fun i hi => by
      dsimp only [L']; exact List.getElem_eraseIdx_of_lt _ hi
    have hget_ge : ∀ (i : ℕ) (hi1 : j ≤ i) (hi2 : i < L'.length),
        L'[i]'hi2 = L[i + 1]'(by omega) := fun i hi1 hi2 => by
      dsimp only [L']; exact List.getElem_eraseIdx_of_ge _ hi1
    have h0' : L'[0]'(by omega) = (1, 1) := by
      rw [hget_lt 0 (by omega)]; exact h0
    have hlast' : L'[k + 1]'(by omega) = (0, 1) := by
      rw [hget_ge (k + 1) (by omega) (by omega)]; exact hlast
    have hfan' : ∀ (a b : ℕ) (ha : a < L'.length) (hb : b < L'.length), a < b →
        0 < cross (L'[a]'ha) (L'[b]'hb) := by
      intro a b ha hb hab
      by_cases ha_j : a < j <;> by_cases hb_j : b < j
      · rw [hget_lt a ha_j, hget_lt b hb_j]; exact hfan a b _ _ hab
      · rw [hget_lt a ha_j, hget_ge b (by omega) hb]; exact hfan a (b + 1) _ _ (by omega)
      · omega
      · rw [hget_ge a (by omega) ha, hget_ge b (by omega) hb]; exact hfan (a + 1) (b + 1) _ _ (by omega)
    have hadj' : ∀ (i : ℕ) (h : i + 1 < L'.length),
        cross (L'[i]'(by omega)) (L'[i + 1]'h) = 1 := by
      intro i h
      by_cases hi : i + 1 < j
      · rw [hget_lt i (by omega), hget_lt (i + 1) hi]; exact hadj i (by omega)
      · by_cases heq : i + 1 = j
        · rw [hget_lt i (by omega), hget_ge (i + 1) (by omega) h]
          have h1 : L[i]'(by omega) = vL := by dsimp only [vL]; congr 1; omega
          have h2 : L[i + 1 + 1]'(by omega) = vR := by dsimp only [vR]; congr 1; omega
          rw [h1, h2]; exact hdetLR
        · rw [hget_ge i (by omega) (by omega), hget_ge (i + 1) (by omega) h]
          exact hadj (i + 1) (by omega)
    obtain ⟨S', hpref', hcard', hmem', hslots'⟩ := ih L' hlen' h0' hlast' hfan' hadj'
    -- Slot at j - 1 in L' gives path p₀ ∉ S' with sbPair p₀ = (vR, vL)
    obtain ⟨p₀, hp₀_not, hp₀_pref, hp₀_pair⟩ := hslots' (j - 1) (by omega)
    have hp₀_pair' : sbPair p₀ = (vR, vL) := by
      rw [hp₀_pair, hget_lt (j - 1) (by omega), hget_ge (j - 1 + 1) (by omega) (by omega)]
      congr 1
      dsimp only [vR]; congr 1; omega
    have hp₀_med : sbMediant p₀ = vM := by
      unfold sbMediant; rw [hp₀_pair', hvM_eq]; ext <;> dsimp <;> ring
    refine ⟨insert p₀ S', ?_, ?_, ?_, ?_⟩
    · -- Prefix-closed
      intro q hq a b heq
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · by_cases hb : b = []
        · subst hb; simp at heq; subst heq; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hp₀_pref a b heq hb)
      · exact Finset.mem_insert_of_mem (hpref' q hq' a b heq)
    · -- Cardinality
      rw [Finset.card_insert_of_notMem hp₀_not]; omega
    · -- Membership equality
      intro v
      have hL_iff : v ∈ L ↔ v = vM ∨ v ∈ L' := by
        constructor
        · intro hv
          obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
          by_cases htj : t = j
          · left; subst htj; rfl
          · right
            by_cases hlt : t < j
            · rw [← hget_lt t hlt]; exact List.getElem_mem _
            · have : L'[t - 1]'(by omega) = L[t]'ht := by
                rw [hget_ge (t - 1) (by omega) (by omega)]; congr 1; omega
              rw [← this]; exact List.getElem_mem _
        · rintro (rfl | hv')
          · exact List.getElem_mem hj_lt
          · exact List.mem_of_mem_eraseIdx hv'
      rw [hL_iff, hmem', Finset.image_insert, hp₀_med]
      simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (rfl | h | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
    · -- Frontier slots for L
      intro i hi
      by_cases hi_lt : i + 1 < j
      · obtain ⟨p, hp_not, hp_pref, hp_pair⟩ := hslots' i (by omega)
        have hp_ne : p ≠ p₀ := by
          intro heq; subst heq
          have h1 := congrArg Prod.snd hp_pair
          have h2 := congrArg Prod.snd hp₀_pair'
          rw [h1] at h2
          rw [hget_lt i (by omega)] at h2
          dsimp only at h2
          -- L[i] = L[j - 1] with i < j - 1 contradicts hfan (cross = 0)
          have hc := hfan i (j - 1) (by omega) hjm_lt (by omega)
          change cross (L[i]'(by omega)) vL > 0 at hc
          rw [h2, cross_self] at hc; omega
        refine ⟨p, ?_, fun a b heq hne => Finset.mem_insert_of_mem (hp_pref a b heq hne), ?_⟩
        · simp [hp_ne, hp_not]
        · rw [hp_pair, hget_lt i (by omega), hget_lt (i + 1) hi_lt]
      · by_cases hi_eq1 : i + 1 = j
        · -- Adjacent pair (vL, vM) = (sbPair (p₀ ++ [true])).2, (sbPair (p₀ ++ [true])).1
          refine ⟨p₀ ++ [true], ?_, ?_, ?_⟩
          · intro hmem
            rcases Finset.mem_insert.mp hmem with h1 | h2
            · have := congrArg List.length h1; simp at this
            · exact hp₀_not (hpref' _ h2 p₀ [true] rfl)
          · intro a b heq hne
            have hblen : 1 ≤ b.length := List.length_pos_iff.mpr hne
            have halen : a.length ≤ p₀.length := by
              have := congrArg List.length heq; simp at this; omega
            have hpref_p0 : ∃ c, p₀ = a ++ c := by
              have htake := congrArg (List.take a.length) heq
              rw [List.take_left, List.take_append_of_le_length halen] at htake
              have htd := (List.take_append_drop a.length p₀).symm
              rw [htake] at htd
              exact ⟨p₀.drop a.length, htd⟩
            obtain ⟨c, hc⟩ := hpref_p0
            by_cases hc0 : c = []
            · subst hc0; simp at hc; subst hc; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hp₀_pref a c hc hc0)
          · rw [sbPair_append_true, hp₀_med, hp₀_pair']
            congr 1 <;> [dsimp only [vM]; dsimp only [vL]] <;> congr 1 <;> omega
        · by_cases hi_eq2 : i = j
          · -- Adjacent pair (vM, vR) = (sbPair (p₀ ++ [false])).2, (sbPair (p₀ ++ [false])).1
            refine ⟨p₀ ++ [false], ?_, ?_, ?_⟩
            · intro hmem
              rcases Finset.mem_insert.mp hmem with h1 | h2
              · have := congrArg List.length h1; simp at this
              · exact hp₀_not (hpref' _ h2 p₀ [false] rfl)
            · intro a b heq hne
              have halen : a.length ≤ p₀.length := by
                have := congrArg List.length heq
                have hblen : 1 ≤ b.length := List.length_pos_iff.mpr hne
                simp at this; omega
              have hpref_p0 : ∃ c, p₀ = a ++ c := by
                have htake := congrArg (List.take a.length) heq
                rw [List.take_left, List.take_append_of_le_length halen] at htake
                have htd := (List.take_append_drop a.length p₀).symm
                rw [htake] at htd
                exact ⟨p₀.drop a.length, htd⟩
              obtain ⟨c, hc⟩ := hpref_p0
              by_cases hc0 : c = []
              · subst hc0; simp at hc; subst hc; exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (hp₀_pref a c hc hc0)
            · rw [sbPair_append_false, hp₀_med, hp₀_pair']
              congr 1 <;> [dsimp only [vR]; dsimp only [vM]] <;> congr 1 <;> omega
          · -- i > j: slot at i - 1 in L'
            obtain ⟨p, hp_not, hp_pref, hp_pair⟩ := hslots' (i - 1) (by omega)
            have hp_ne : p ≠ p₀ := by
              intro heq; subst heq
              have h1 := congrArg Prod.fst hp_pair
              have h2 := congrArg Prod.fst hp₀_pair'
              rw [h1] at h2
              rw [hget_ge (i - 1 + 1) (by omega) (by omega)] at h2
              dsimp only at h2
              have hc := hfan (j + 1) (i - 1 + 1 + 1) hjp_lt (by omega) (by omega)
              change cross vR (L[i - 1 + 1 + 1]'(by omega)) > 0 at hc
              rw [h2, cross_self] at hc; omega
            refine ⟨p, ?_, fun a b heq hne => Finset.mem_insert_of_mem (hp_pref a b heq hne), ?_⟩
            · simp [hp_ne, hp_not]
            · rw [hp_pair, hget_ge (i - 1) (by omega) (by omega),
                hget_ge (i - 1 + 1) (by omega) (by omega)]
              congr 1 <;> congr 1 <;> omega

/-! ## Section 6: Assembly of `OMA.R_oeis_a357888_R1.H1` -/

theorem main_H1 : OMA.R_oeis_a357888_R1.H1 := by
  intro n hn heven
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := by obtain ⟨m, hm⟩ := heven; exact ⟨m, by omega⟩
  have hm4 : 4 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨v, hv_fan, hv_min⟩ := exists_min_halfFan m hm2
  obtain ⟨hadj, hwrap⟩ := min_halfFan_adj_one hm2 hv_fan hv_min
  -- Apply SL₂(ℤ) matrix mapping v 0 ↦ (1, 1) and v (m - 1) ↦ (0, 1)
  let v0 := v ⟨0, hm0⟩
  let vL := v ⟨m - 1, by omega⟩
  have hdet_v : v0.1 * vL.2 - v0.2 * vL.1 = 1 := hwrap
  let a : ℤ := vL.2
  let b : ℤ := -vL.1
  let c : ℤ := vL.2 - v0.2
  let d : ℤ := v0.1 - vL.1
  have hdet_M : a * d - b * c = 1 := by
    dsimp only [a, b, c, d]; linear_combination hdet_v
  let w : Fin m → V := fun i => sl2Apply a b c d (v i)
  have hw0 : w ⟨0, hm0⟩ = (1, 1) := by
    ext <;> simp only [w, sl2Apply, a, b, c, d]
    · change vL.2 * v0.1 + -vL.1 * v0.2 = 1; linarith
    · change (vL.2 - v0.2) * v0.1 + (v0.1 - vL.1) * v0.2 = 1; linarith
  have hwL : w ⟨m - 1, by omega⟩ = (0, 1) := by
    ext <;> simp only [w, sl2Apply, a, b, c, d]
    · change vL.2 * vL.1 + -vL.1 * vL.2 = 0; ring
    · change (vL.2 - v0.2) * vL.1 + (v0.1 - vL.1) * vL.2 = 1; linarith
  have hw_fan : IsHalfFan m w := fun i j hij => by
    dsimp only [w]; rw [cross_sl2Apply hdet_M]; exact hv_fan i j hij
  have hw_adj : ∀ (i : ℕ) (hi : i + 1 < m), cross (w ⟨i, by omega⟩) (w ⟨i + 1, hi⟩) = 1 :=
    fun i hi => by dsimp only [w]; rw [cross_sl2Apply hdet_M]; exact hadj i hi
  -- Build the list of w values and apply Stern–Brocot chain theorem
  let L : List V := List.ofFn w
  have hL_len : L.length = (m - 2) + 2 := by simp [L]; omega
  obtain ⟨S, hpref, hcard, hmem, _⟩ := unimodular_chain_isSBChain (m - 2) L hL_len
    (by simp [L, hw0])
    (by simp [L, show m - 2 + 1 = m - 1 by omega, hwL])
    (fun i j hi hj hij => by
      simp only [L, List.length_ofFn] at hi hj
      simp only [L, List.getElem_ofFn]
      exact hw_fan ⟨i, hi⟩ ⟨j, hj⟩ hij)
    (fun i hi => by
      simp only [L, List.length_ofFn] at hi
      simp only [L, List.getElem_ofFn]
      exact hw_adj i hi)
  -- Construct the final centrally symmetric polygon p := symPoly hm0 w
  refine ⟨symPoly hm0 w, symPoly_isConvexGon hm2 hw_fan, ?_, S, by omega, hpref, ?_⟩
  · -- Minimality of area2 (2 * m) (symPoly hm0 w)
    intro q hq
    obtain ⟨u, hu_fan, hu_le⟩ := symmetrize hm2 hq
    have hw_area : area2 (2 * m) (symPoly hm0 w) = area2 (2 * m) (symPoly hm0 v) := by
      rw [symPoly_area2, symPoly_area2]
      congr 1
      unfold fanArea
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      exact cross_sl2Apply hdet_M (v i) (v j)
    rw [hw_area]
    have hvu : area2 (2 * m) (symPoly hm0 v) ≤ area2 (2 * m) (symPoly hm0 u) := by
      rw [symPoly_area2, symPoly_area2]
      have := hv_min u hu_fan
      omega
    exact hvu.trans hu_le
  · -- Edge set containment
    rw [symPoly_edges hm0 w]
    have hD_eq : ({(0, 1), (1, 1)} : Finset V) ∪ S.image sbMediant = Finset.univ.image w := by
      ext x
      rw [← hmem]
      simp only [L, List.mem_ofFn, Finset.mem_image, Finset.mem_univ, true_and]
    change (({(0, 1), (1, 1)} : Finset V) ∪ S.image sbMediant) ∪
        (({(0, 1), (1, 1)} : Finset V) ∪ S.image sbMediant).image Neg.neg ⊆ _
    rw [hD_eq]

end Simpson1990Proof

theorem OMA.solution : OMA.R_oeis_a357888_R1.H1 := Simpson1990Proof.main_H1
