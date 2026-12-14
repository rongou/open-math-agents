-- Credit: @MBimrose
import FormalConjectures.ErdosProblems.«100»

/-!
# Reduction `Erdos100.erdos_100.variants.strong.R4` (Erdős 100, strong variant)

Target: `∀ᶠ n in atTop, ∀ A : Finset ℝ², A.card = n → DistancesSeparated A →
diam (A : Set ℝ²) ≥ n − 1`.

`DistancesSeparated A` says that two *distinct* pairwise-distance values of `A` differ by at least
`1`.  Write `D(A)` for the set of distance values (including `0`, from the pairs `(p, p)`) and
`k = |D(A) \ {0}| = |D(A)| − 1` for the number of *positive* values realised by distinct points.
Two elementary facts are proved below from scratch: every distance of a separated set is `≥ 1`
(compare the pair `(p, q)` with `(p, p)`, distance `0`), and a finite set whose distinct elements
are `1`-separated and lie above `m` has at most `max − m + 1` elements (floor injection).

The reduction is a dichotomy on the **minimal positive distance** `a = min D(A)`, which every
separated set has, together with the number `k` of positive values:

* `k ≥ n − 1`  ⟹  `diam ≥ k ≥ n − 1`, since every distance value is at most `diam`;
* `a ≥ 2`  (any `k`)  ⟹  `diam ≥ k − 1 + a ≥ k + 1`, from the counting bound `k ≤ diam − a + 1`;
  in the near-maximal case `k = n − 2` this is exactly `n − 1 ≤ diam`;
* what remains is `a < 2` and `k ≤ n − 2`:
  - `H1` the minimal distance is a unit distance (`k = n − 2` and `1 ∈ D(A)`);
  - `H2` the minimal distance is *not* `1` (`k = n − 2` and `1 ∉ D(A)`); then necessarily
    `1 < a < 2`.  Under the *additional* assumption `diam < n − 1` — i.e. only in the branch in
    which the target can actually fail — rewriting the counting bound value-by-value gives, for the
    `i`-th value `vᵢ`, `a + i − 1 ≤ vᵢ < i + 1`; that is all: the spectrum is a **unit-gap
    perturbation of the arithmetic progression** `1, 2, …, k`, and the excess bound
    `(max D − min D) − (k − 1) < 1` together with the non-integrality of every value are
    consequences of that extra assumption, *not* of `H2` alone (`H2` by itself only pins
    `a ∈ (1, 2)` and `k = n − 2`);
  - `H3` `k ≤ n − 3` (sparse spectrum).

So `main` proves outright the two structural alternatives that are genuinely elementary —
a large spectrum (`k ≥ n − 1`) and a large minimal distance (`a ≥ 2`) — and leaves exactly the
three alternatives that correspond to the open core: unit minimal distance, irrational minimal
distance in `(1, 2)`, and a sparse spectrum.
-/

namespace OMA.R_Erdos100_erdos_100_variants_strong_R4

open Erdos100
open scoped EuclideanGeometry

private lemma one_le_dist_of_separated {A : Finset ℝ²} (hsep : Erdos100.DistancesSeparated A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) : (1 : ℝ) ≤ dist p q := by
  have hne : dist p q ≠ dist p p := by
    rw [dist_self]
    exact dist_ne_zero.mpr hpq
  have h := hsep p q p p hp hq hp hp hne
  rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h

/-- `Icc 0 N` in `ℤ` has at most `N + 1` elements. -/
private lemma card_Icc_int_le {N : ℤ} (hN : 0 ≤ N) :
    ((Finset.Icc (0 : ℤ) N).card : ℝ) ≤ (N : ℝ) + 1 := by
  have hcard : (Finset.Icc (0 : ℤ) N).card = (N + 1 - 0).toNat := by rw [Int.card_Icc]
  rw [hcard]
  have hone : N + 1 - 0 = N + 1 := by ring
  rw [hone]
  have hnonneg : (0 : ℤ) ≤ N + 1 := by omega
  have hEq : ((N + 1).toNat : ℝ) = (N : ℝ) + 1 := by
    have h1 : ((N + 1).toNat : ℤ) = N + 1 := Int.toNat_of_nonneg hnonneg
    exact_mod_cast h1
  rw [hEq]

/-- A finite set of reals with `1`-separated distinct elements, all `≥ m`, has at most
`max - m + 1` elements.  Proof: the shifted floors `x ↦ ⌊x - m⌋` are injective there (equal
floors give `|x - y| < 1`), and their image lies in `Icc 0 ⌊max - m⌋`. -/
private lemma card_le_max'_sub_min' {S : Finset ℝ} (hne : S.Nonempty) (m : ℝ)
    (hge : ∀ x ∈ S, m ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ |x - y|) :
    (S.card : ℝ) ≤ S.max' hne - m + 1 := by
  classical
  set M := S.max' hne with hM
  have hMS : M ∈ S := Finset.max'_mem S hne
  have hinj : ∀ x ∈ S, ∀ y ∈ S, ⌊x - m⌋ = ⌊y - m⌋ → x = y := by
    intro x hx y hy hxy
    by_contra hne'
    have h1 := hsep x hx y hy hne'
    have hx1 : ((⌊x - m⌋ : ℤ) : ℝ) ≤ x - m := Int.floor_le _
    have hx2 : x - m < ((⌊x - m⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hy1 : ((⌊x - m⌋ : ℤ) : ℝ) ≤ y - m := by rw [hxy]; exact Int.floor_le _
    have hy2 : y - m < ((⌊x - m⌋ : ℤ) : ℝ) + 1 := by rw [hxy]; exact Int.lt_floor_add_one _
    have h2 : |x - y| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hcard : S.card = (S.image (fun x : ℝ => ⌊x - m⌋)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hMle : M - m ≥ 0 := by linarith [hge M hMS]
  have hsub : S.image (fun x : ℝ => ⌊x - m⌋) ⊆ Finset.Icc (0 : ℤ) ⌊M - m⌋ := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have h1 : (0 : ℤ) ≤ ⌊x - m⌋ := Int.le_floor.mpr (by push_cast; linarith [hge x hx])
    have h2 : ⌊x - m⌋ ≤ ⌊M - m⌋ := Int.floor_mono (by linarith [Finset.le_max' S x hx])
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hle : (S.image (fun x : ℝ => ⌊x - m⌋)).card ≤ (Finset.Icc (0 : ℤ) ⌊M - m⌋).card :=
    Finset.card_le_card hsub
  have hIcc : ((Finset.Icc (0 : ℤ) ⌊M - m⌋).card : ℝ) ≤ M - m + 1 := by
    have hfloor : (0 : ℤ) ≤ ⌊M - m⌋ := Int.le_floor.mpr (by push_cast; linarith)
    have := card_Icc_int_le hfloor
    have h2 : ((⌊M - m⌋ : ℤ) : ℝ) ≤ M - m := Int.floor_le _
    linarith
  have hcast : (S.card : ℝ) ≤ ((Finset.Icc (0 : ℤ) ⌊M - m⌋).card : ℝ) := by
    rw [hcard]
    exact_mod_cast hle
  linarith

/- ## The minimal positive distance -/

/-- Every separated set with at least two points has a minimal distance `a`, which is a realisable
distance, `≥ 1`, is the minimum, and satisfies `k − 1 + a ≤ diam` where `k` is the number of
distinct distances.  (The last inequality is the counting bound `k ≤ diam − a + 1` rewritten.) -/
private lemma exists_min_spec (A : Finset ℝ²) (hsep : Erdos100.DistancesSeparated A)
    (hcard2 : 2 ≤ A.card) :
    ∃ a ∈ { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q },
      1 ≤ a ∧
      (∀ d ∈ { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }, a ≤ d) ∧
      (({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } : Set ℝ).ncard : ℝ) - 1 + a ≤
        Metric.diam (A : Set ℝ²) := by
  classical
  set D : Set ℝ := { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } with hD
  have hfin : D.Finite := by
    refine ((A.finite_toSet.prod A.finite_toSet).image (fun pq : ℝ² × ℝ² => dist pq.1 pq.2)).subset ?_
    rintro d ⟨p, hp, q, hq, _, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hne : hfin.toFinset.Nonempty := by
    refine ⟨dist p₀ q₀, ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨p₀, hp₀, q₀, hq₀, hpq₀, rfl⟩
  refine ⟨hfin.toFinset.min' hne, ?_, ?_, ?_, ?_⟩
  · rw [← Set.Finite.mem_toFinset]; exact Finset.min'_mem _ _
  · obtain ⟨p, hp, q, hq, hpq, hval⟩ := hfin.mem_toFinset.mp (Finset.min'_mem _ _)
    have hdist : (1 : ℝ) ≤ dist p q := one_le_dist_of_separated hsep hp hq hpq
    linarith
  · intro d hd
    exact Finset.min'_le _ _ (hfin.mem_toFinset.mpr hd)
  · have hge : ∀ x ∈ hfin.toFinset, hfin.toFinset.min' hne ≤ x := fun x hx => Finset.min'_le _ _ hx
    have hsepD : ∀ x ∈ hfin.toFinset, ∀ y ∈ hfin.toFinset, x ≠ y → (1 : ℝ) ≤ |x - y| := by
      intro x hx y hy hxy
      rw [Set.Finite.mem_toFinset] at hx hy
      obtain ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩ := hx
      obtain ⟨p₂, hp₂, q₂, hq₂, _, rfl⟩ := hy
      exact hsep p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hxy
    have hbound := card_le_max'_sub_min' hne (hfin.toFinset.min' hne) hge hsepD
    have hmax_le : hfin.toFinset.max' hne ≤ Metric.diam (A : Set ℝ²) := by
      apply Finset.max'_le
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      obtain ⟨p, hp, q, hq, _, rfl⟩ := hy
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    have hcard_eq : ((hfin.toFinset.card : ℕ) : ℝ) = ((D.ncard : ℕ) : ℝ) := by
      rw [Set.ncard_eq_toFinset_card D hfin]
    linarith

/- ## The three open alternatives -/

/-- Near-maximal spectrum with a unit minimal distance. -/
def H1 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ², A.card = n → Erdos100.DistancesSeparated A →
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } : Set ℝ).ncard = n - 2 →
    (1 : ℝ) ∈ { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } →
    Metric.diam (A : Set ℝ²) ≥ (n : ℝ) - 1

/-- Near-maximal spectrum with minimal distance `≠ 1`.  `H2` itself only pins `min D(A) ∈ (1, 2)`
and `k = n − 2`; if in addition `diam < n − 1` (the branch in which the target can fail), then the
counting bound value-by-value makes the spectrum a unit-gap perturbation of the arithmetic
progression `1, …, k`, with total excess `< 1` and every value non-integral. -/
def H2 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ², A.card = n → Erdos100.DistancesSeparated A →
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } : Set ℝ).ncard = n - 2 →
    (1 : ℝ) ∉ { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } →
    Metric.diam (A : Set ℝ²) ≥ (n : ℝ) - 1

/-- Sparse spectrum: at most `n - 3` distinct distances. -/
def H3 : Prop :=
  ∀ᶠ n in Filter.atTop, ∀ A : Finset ℝ², A.card = n → Erdos100.DistancesSeparated A →
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } : Set ℝ).ncard ≤ n - 3 →
    Metric.diam (A : Set ℝ²) ≥ (n : ℝ) - 1

theorem main : H1 → H2 → H3 → type_of% @Erdos100.erdos_100.variants.strong := by
  intro h1 h2 h3
  obtain ⟨N1, h1⟩ := Filter.eventually_atTop.mp h1
  obtain ⟨N2, h2⟩ := Filter.eventually_atTop.mp h2
  obtain ⟨N3, h3⟩ := Filter.eventually_atTop.mp h3
  rw [Filter.eventually_atTop]
  refine ⟨max (max N1 N2) (max N3 2), ?_⟩
  intro n hn A hcard hsep
  have hinner : max N3 2 ≤ n := le_trans (le_max_right _ _) hn
  have h1n : N1 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have h2n : N2 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have h3n : N3 ≤ n := le_trans (le_max_left _ _) hinner
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hinner
  have hcard2 : 2 ≤ A.card := by omega
  set D : Set ℝ := { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q } with hD
  obtain ⟨a, haD, ha1, hamin, hbd⟩ := exists_min_spec A hsep hcard2
  by_cases hge : n - 1 ≤ D.ncard
  · have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hge' : (n : ℝ) - 1 ≤ ((D.ncard : ℕ) : ℝ) := by
      rw [← hcast]
      exact_mod_cast hge
    -- `k ≤ diam`, derived here from `k - 1 + a ≤ diam` and `1 ≤ a` (no merged counting step used)
    have hk_le : ((D.ncard : ℕ) : ℝ) ≤ Metric.diam (A : Set ℝ²) := by linarith
    linarith
  · have hle : D.ncard ≤ n - 2 := by omega
    by_cases hnm : D.ncard = n - 2
    · have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
      have hk : ((D.ncard : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [hnm, hcast]
      by_cases ha2 : 2 ≤ a
      · -- a large minimal distance settles the near-maximal case
        have : (n : ℝ) - 1 ≤ ((D.ncard : ℕ) : ℝ) - 1 + a := by linarith
        linarith
      · have ha_lt : 1 ≤ a ∧ a < 2 := ⟨ha1, lt_of_not_ge ha2⟩
        by_cases hunit : (1 : ℝ) ∈ D
        · exact h1 n h1n A hcard hsep hnm hunit
        · exact h2 n h2n A hcard hsep hnm hunit
    · have hsp : D.ncard ≤ n - 3 := by omega
      exact h3 n h3n A hcard hsep hsp

end OMA.R_Erdos100_erdos_100_variants_strong_R4
