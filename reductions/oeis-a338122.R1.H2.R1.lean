import OMAReductions.R_oeis_a338122_R1

/-!
# Reduction oeis-a338122.R1.H2.R1: Euler + pairwise + triple crossing split

Using `OMA.R_oeis_a338122_R1.regions_by_sectors.1`, the `+120` shift of
`tallySectors n` is equivalent to the `+120` shift of `regionCount n`.
Deduplicating the three reversed triangle-side rays (`12 * j = 7 * n`) when
`12 ∣ n`, Euler's formula decomposes `regionCount n` into the base ray count
plus pairwise interior ray crossings minus triple interior ray crossings.
This splits `OMA.R_oeis_a338122_R1.H2` into:
- `H1`: Euler's formula relating `regionCount n`, `pairCrossings n`, and
  `tripleCrossings n`.
- `H2`: The exact `+120` growth of `pairCrossings n` (period-12 elementary
  counting of 2D ray intersections).
- `H3`: The exact `+120` growth of `tripleCrossings n` (period-12 constant,
  isolating the trigonometric Diophantine classification of triple concurrences).
Each hypothesis states its helpers inline with `let`, so it is self-contained;
the private copies below are only used inside `main`.
-/

namespace OMA.R_oeis_a338122_R1_H2_R1

open OMA.S_oeis_a338122

/-- Interior point of the clipped ray from vertex `i` in direction `j`. -/
private def onOpenClippedRay (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) : Prop :=
  ∃ t : ℝ, 0 < t ∧
    z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) ∧
    ∀ k : Fin 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
      rootPoint 3 k.val =
        rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) → t < u

/-- Number of pairwise interior crossings between deduplicated rays from
distinct vertices. -/
private noncomputable def pairCrossings (n : ℕ) : ℕ :=
  Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
    p.1.1 < p.2.1 ∧
    12 * p.1.2.val ≠ 7 * n ∧ 12 * p.2.2.val ≠ 7 * n ∧
    ∃ z : ℂ, onOpenClippedRay n p.1.1 p.1.2 z ∧ onOpenClippedRay n p.2.1 p.2.2 z}

/-- Number of triple interior crossings of deduplicated rays (one from each vertex). -/
private noncomputable def tripleCrossings (n : ℕ) : ℕ :=
  Nat.card {f : Fin 3 → Fin n //
    (∀ i : Fin 3, 12 * (f i).val ≠ 7 * n) ∧
    ∃ z : ℂ, ∀ i : Fin 3, onOpenClippedRay n i (f i) z}

/-- Period-12 slope coefficient for the `+120` shift of `pairCrossings`
(`0 ↦ -12`, `3, 6, 9 ↦ 6`, otherwise `12`). -/
private def pairSlope (r : ℕ) : ℤ :=
  if r % 12 = 0 then -12 else if r % 3 = 0 then 6 else 12

/-- Period-12 constant increment for the `+120` shift of `tripleCrossings`
(`0 ↦ 420`, `6 ↦ 240`, `4, 8 ↦ 360`, `2, 10 ↦ 180`, otherwise `30`). -/
private def tripleStep (r : ℕ) : ℤ :=
  if r % 12 = 0 then 420 else if r % 12 = 6 then 240 else
    if r % 4 = 0 then 360 else if r % 2 = 0 then 180 else 30

private noncomputable def tallySectors (n : ℕ) : ℕ :=
  Nat.card {f : Fin 3 → Fin n //
    (f 0 ≤ f 1 ∧ f 0 < f 2) ∧ ∃ z : ℂ, ∀ i : Fin 3,
      let y := (z - rootPoint 3 i) / rootPoint 3 i
      0 < (y / rootPoint n (f i)).im ∧
        (y / rootPoint n ((f i).val + 1)).im < 0}

private def lin (r : ℕ) : ℤ :=
  match r % 12 with
  | 0 => -26
  | 2 | 10 => 6
  | 3 | 9 => 5
  | 4 | 8 => 0
  | 6 => -2
  | _ => 11

private theorem steps_agree (n : ℕ) :
    30 * pairSlope (n % 12) - tripleStep (n % 12) = 30 * lin (n % 120) := by
  have hmod : (n % 120) % 12 = n % 12 := Nat.mod_mod_of_dvd n (by decide)
  unfold lin
  rw [hmod]
  generalize hr : n % 12 = r
  have hlt : r < 12 := by
    rw [← hr]
    exact Nat.mod_lt n (by decide)
  interval_cases r <;> decide

/-- Euler's formula for the planar arrangement of deduplicated rays. -/
def H1 : Prop :=
  let onOpenClippedRay (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) : Prop :=
    ∃ t : ℝ, 0 < t ∧
      z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) ∧
      ∀ k : Fin 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
        rootPoint 3 k.val =
          rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) → t < u
  let pairCrossings (n : ℕ) : ℕ :=
    Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
      p.1.1 < p.2.1 ∧
      12 * p.1.2.val ≠ 7 * n ∧ 12 * p.2.2.val ≠ 7 * n ∧
      ∃ z : ℂ, onOpenClippedRay n p.1.1 p.1.2 z ∧ onOpenClippedRay n p.2.1 p.2.2 z}
  let tripleCrossings (n : ℕ) : ℕ :=
    Nat.card {f : Fin 3 → Fin n //
      (∀ i : Fin 3, 12 * (f i).val ≠ 7 * n) ∧
      ∃ z : ℂ, ∀ i : Fin 3, onOpenClippedRay n i (f i) z}
  ∀ n : ℕ, 3 ≤ n →
    regionCount n =
      (3 * (n : ℤ) - 2 - (if 12 ∣ n then 3 else 0)) +
        (pairCrossings n : ℤ) - (tripleCrossings n : ℤ)

/-- Exact `+120` growth of pairwise interior ray crossings. -/
def H2 : Prop :=
  let onOpenClippedRay (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) : Prop :=
    ∃ t : ℝ, 0 < t ∧
      z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) ∧
      ∀ k : Fin 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
        rootPoint 3 k.val =
          rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) → t < u
  let pairCrossings (n : ℕ) : ℕ :=
    Nat.card {p : (Fin 3 × Fin n) × (Fin 3 × Fin n) //
      p.1.1 < p.2.1 ∧
      12 * p.1.2.val ≠ 7 * n ∧ 12 * p.2.2.val ≠ 7 * n ∧
      ∃ z : ℂ, onOpenClippedRay n p.1.1 p.1.2 z ∧ onOpenClippedRay n p.2.1 p.2.2 z}
  let pairSlope (r : ℕ) : ℤ :=
    if r % 12 = 0 then -12 else if r % 3 = 0 then 6 else 12
  ∀ n : ℕ, 3 ≤ n →
    (pairCrossings (n + 120) : ℤ) - (pairCrossings n : ℤ) =
      180 * (n : ℤ) + 10440 + 30 * pairSlope (n % 12)

/-- Exact `+120` growth of triple interior ray crossings. -/
def H3 : Prop :=
  let onOpenClippedRay (n : ℕ) (i : Fin 3) (j : Fin n) (z : ℂ) : Prop :=
    ∃ t : ℝ, 0 < t ∧
      z = rootPoint 3 i.val + (t : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) ∧
      ∀ k : Fin 3, k ≠ i → ∀ u : ℝ, 0 ≤ u →
        rootPoint 3 k.val =
          rootPoint 3 i.val + (u : ℂ) * (rootPoint 3 i.val * rootPoint n j.val) → t < u
  let tripleCrossings (n : ℕ) : ℕ :=
    Nat.card {f : Fin 3 → Fin n //
      (∀ i : Fin 3, 12 * (f i).val ≠ 7 * n) ∧
      ∃ z : ℂ, ∀ i : Fin 3, onOpenClippedRay n i (f i) z}
  let tripleStep (r : ℕ) : ℤ :=
    if r % 12 = 0 then 420 else if r % 12 = 6 then 240 else
      if r % 4 = 0 then 360 else if r % 2 = 0 then 180 else 30
  ∀ n : ℕ, 3 ≤ n →
    (tripleCrossings (n + 120) : ℤ) - (tripleCrossings n : ℤ) =
      tripleStep (n % 12)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a338122_R1.H2 := by
  intro hEuler0 hPair0 hTriple0
  have hEuler : ∀ n : ℕ, 3 ≤ n →
      regionCount n =
        (3 * (n : ℤ) - 2 - (if 12 ∣ n then 3 else 0)) +
          (pairCrossings n : ℤ) - (tripleCrossings n : ℤ) := hEuler0
  have hPair : ∀ n : ℕ, 3 ≤ n →
      (pairCrossings (n + 120) : ℤ) - (pairCrossings n : ℤ) =
        180 * (n : ℤ) + 10440 + 30 * pairSlope (n % 12) := hPair0
  have hTriple : ∀ n : ℕ, 3 ≤ n →
      (tripleCrossings (n + 120) : ℤ) - (tripleCrossings n : ℤ) =
        tripleStep (n % 12) := hTriple0
  change ∀ n : ℕ, 3 ≤ n →
    (tallySectors (n + 120) : ℤ) - (tallySectors n : ℤ) =
      60 * (n : ℤ) + 3600 + 10 * lin (n % 120)
  intro n hn
  have hmod12 : (n + 120) % 12 = n % 12 := by omega
  have hdiv : 12 ∣ n + 120 ↔ 12 ∣ n := by
    simp only [Nat.dvd_iff_mod_eq_zero, hmod12]
  have hparity : (n + 120) % 2 = n % 2 := by omega
  have hs : regionCount n = 3 * (tallySectors n : ℤ) + (n % 2 : ℕ) :=
    OMA.R_oeis_a338122_R1.regions_by_sectors.1 n (by omega)
  have hs' : regionCount (n + 120) = 3 * (tallySectors (n + 120) : ℤ) + ((n + 120) % 2 : ℕ) :=
    OMA.R_oeis_a338122_R1.regions_by_sectors.1 (n + 120) (by omega)
  rw [hparity] at hs'
  have he := hEuler n hn
  have he' := hEuler (n + 120) (by omega)
  simp only [hdiv] at he'
  push_cast at he'
  have hp := hPair n hn
  have ht := hTriple n hn
  have hsteps := steps_agree n
  linarith only [hs, hs', he, he', hp, ht, hsteps]

end OMA.R_oeis_a338122_R1_H2_R1
