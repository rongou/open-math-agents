import OMAReductions.R_Erdos931_erdos_931_R1
import Mathlib

-- Reduction Erdos931.erdos_931.R1.H2.R2 of step Erdos931.erdos_931.R1.H2
-- Credit: @Eloitor

/-
A reduction via exceptional curves, inspired by Sunay Venkat,
Equal prime divisors in disjoint blocks of consecutive integers,
Sections 3.5 and 6.1 (Hexagon 2611.00599v1).

Only the first three later entries are needed in the radical estimate.
On the exceptional locus, reduction modulo common primes restricts each
irreducible component to the marked grid. Two missed rows or two missed
columns give a pair of smooth integers of bounded difference. Lines admit
an additional argument across the two blocks, including the case of one
missed row and one missed column.
-/

namespace OMA.R_Erdos931_erdos_931_R1_H2_R2

open Finset MvPolynomial

/-- Smooth numbers at bounded nonzero distance. This is the S-unit input
already formalized in the additional_condition variant, R2.H1. -/
def H1 : Prop :=
  ∀ B D : ℕ, ∃ M : ℕ, ∀ u v : ℕ, 0 < u → 0 < v → u ≠ v →
    u ≤ v + D → v ≤ u + D → (∀ p : ℕ, p.Prime → p ∣ u * v → p ≤ B) → u ≤ M

/-- A special case of the truncated Vojta estimate on the product of two
projective lines, with epsilon 1/4 and the fourth power clearing fractions.
It involves arbitrary pairs of starts and a later block of length just three. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (P : MvPolynomial (Fin 2) ℤ) (C : ℕ), P ≠ 0 ∧
    ∀ x y : ℕ, eval ![(x : ℤ), (y : ℤ)] P ≠ 0 →
      (x + k) ^ (4 * k - 5) * (y + 1) ^ 7 ≤ C *
        (∏ p ∈ (∏ i ∈ Icc 1 k, (x + i)).primeFactors ∪
          (∏ j ∈ Icc 1 3, (y + j)).primeFactors, p) ^ 4

/-- A single nonlinear irreducible curve, required to pass through the
negative grid in all but at most one row and all but at most one column. -/
def H3 : Prop :=
  ∀ (k l : ℕ), 3 ≤ l → l ≤ k → ∀ P : MvPolynomial (Fin 2) ℤ,
    Irreducible P → 2 ≤ P.totalDegree →
    (∀ i ∈ Icc 1 k, ∀ i' ∈ Icc 1 k, i ≠ i' →
      ∃ j ∈ Icc 1 l, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i' : ℤ), -(j : ℤ)] P = 0) →
    (∀ j ∈ Icc 1 l, ∀ j' ∈ Icc 1 l, j ≠ j' →
      ∃ i ∈ Icc 1 k, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i : ℤ), -(j' : ℤ)] P = 0) →
    ∃ B : ℕ, ∀ x y : ℕ, x + k ≤ y →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 l, (y + j)).primeFactors.card →
      eval ![(x : ℤ), (y : ℤ)] P = 0 → y ≤ B

section Proof

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos931.erdos_931.variants.additional_condition.R2.lean#L30-L31 (via LTS Wiki)
private theorem positive_block (n k : ℕ) : 0 < ∏ i ∈ Icc 1 k, (n + i) :=
  prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/Erdos931.erdos_931.variants.additional_condition.R2.lean#L33-L40 (via LTS Wiki)
private theorem match_prime {x y k l p i : ℕ} (hp : p.Prime) (hi : i ∈ Icc 1 k)
    (hd : p ∣ x + i)
    (heq : (∏ a ∈ Icc 1 k, (x + a)).primeFactors = (∏ b ∈ Icc 1 l, (y + b)).primeFactors) :
    ∃ j ∈ Icc 1 l, p ∣ y + j := by
  have hmem : p ∈ (∏ a ∈ Icc 1 k, (x + a)).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hd.trans (dvd_prod_of_mem (x + ·) hi), (positive_block x k).ne'⟩
  rw [heq] at hmem
  exact (hp.prime.dvd_finsetProd_iff _).mp (Nat.dvd_of_mem_primeFactors hmem)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-259626.lean#L6-L18 (via LTS Wiki)
private lemma eval_modEq {k : ℕ} {q : ℤ} (P : MvPolynomial (Fin k) ℤ)
    {u v : Fin k → ℤ} (h : ∀ j, u j ≡ v j [ZMOD q]) :
    MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD q] := by
  refine MvPolynomial.induction_on (motive := fun P =>
      MvPolynomial.eval u P ≡ MvPolynomial.eval v P [ZMOD q]) P ?_ ?_ ?_
  · intro c
    simp
  · intro p₁ p₂ hp₁ hp₂
    simp only [map_add]
    exact hp₁.add hp₂
  · intro p i hp
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (h i)

-- Adapted from real to integer coefficients.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/wp-hilbert-s-sixteenth-problem.R1.lean#L28-L89 (via LTS Wiki)
private lemma eval_eq_affine_of_totalDegree_le_one {p : MvPolynomial (Fin 2) ℤ}
    (hp : p.totalDegree ≤ 1) (x y : ℤ) :
    MvPolynomial.eval ![x, y] p =
      p.coeff 0 + p.coeff (Finsupp.single 0 1) * x + p.coeff (Finsupp.single 1 1) * y := by
  let d₀ : Fin 2 →₀ ℕ := 0
  let d₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let d₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hd01 : d₀ ≠ d₁ := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp [d₀, d₁] at h0
  have hd02 : d₀ ≠ d₂ := by
    intro h
    have h1 := Finsupp.ext_iff.mp h 1
    simp [d₀, d₂] at h1
  have hd12 : d₁ ≠ d₂ := by
    intro h
    have h0 := Finsupp.ext_iff.mp h 0
    simp [d₁, d₂] at h0
  have hsub : p.support ⊆ ({d₀, d₁, d₂} : Finset (Fin 2 →₀ ℕ)) := by
    intro d hd
    have hdeg : (d.sum fun _ e => e) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hd) hp
    have hsum2 : d 0 + d 1 ≤ 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hdeg
      exact hdeg
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hcases : (d 0 = 0 ∧ d 1 = 0) ∨ (d 0 = 1 ∧ d 1 = 0) ∨ (d 0 = 0 ∧ d 1 = 1) := by
      omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left
      ext i
      fin_cases i
      · simpa [d₀] using h0
      · simpa [d₀] using h1
    · right; left
      ext i
      fin_cases i
      · simpa [d₁] using h0
      · simpa [d₁] using h1
    · right; right
      ext i
      fin_cases i
      · simpa [d₂] using h0
      · simpa [d₂] using h1
  rw [MvPolynomial.eval_eq']
  have hexpand : ∑ d ∈ p.support, p.coeff d * ∏ i : Fin 2, (![x, y] i) ^ d i =
      ∑ d ∈ ({d₀, d₁, d₂} : Finset (Fin 2 →₀ ℕ)),
        p.coeff d * ∏ i : Fin 2, (![x, y] i) ^ d i := by
    refine Finset.sum_subset hsub fun d _ hnot => ?_
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]
  rw [hexpand]
  have hmem0 : d₀ ∉ ({d₁, d₂} : Finset (Fin 2 →₀ ℕ)) := by simp [hd01, hd02]
  have hmem1 : d₁ ∉ ({d₂} : Finset (Fin 2 →₀ ℕ)) := by simp [hd12]
  rw [Finset.sum_insert hmem0, Finset.sum_insert hmem1, Finset.sum_singleton]
  have hs01 : (Finsupp.single (0 : Fin 2) (1 : ℕ)) 1 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  have hs10 : (Finsupp.single (1 : Fin 2) (1 : ℕ)) 0 = 0 :=
    Finsupp.single_eq_of_ne (by decide)
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, d₀, d₁, d₂, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.single_eq_same, hs01, hs10]
  ring

/-- A collision off the exceptional locus forces (y + 1)² ≤ C. -/
private lemma height_bound {k l x y C : ℕ} (hl : 3 ≤ l) (hk : l ≤ k) (hxy : x + k ≤ y)
    (heq : (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors)
    (h : (x + k) ^ (4 * k - 5) * (y + 1) ^ 7 ≤ C *
        (∏ p ∈ (∏ i ∈ Icc 1 k, (x + i)).primeFactors ∪
          (∏ j ∈ Icc 1 3, (y + j)).primeFactors, p) ^ 4) :
    (y + 1) ^ 2 ≤ C := by
  have sub : (∏ j ∈ Icc 1 3, (y + j)).primeFactors ⊆
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors := by
    rw [heq]
    apply Nat.primeFactors_mono _ (positive_block y l).ne'
    exact prod_dvd_prod_of_subset _ _ _ (Icc_subset_Icc le_rfl hl)
  rw [union_eq_left.mpr sub] at h
  have hrad : (∏ p ∈ (∏ i ∈ Icc 1 k, (x + i)).primeFactors, p) ≤ (x + k) ^ k := by
    refine (Nat.le_of_dvd (positive_block x k) (Nat.prod_primeFactors_dvd _)).trans ?_
    have hprod := Finset.prod_le_pow_card (s := Icc 1 k) (f := fun i => x + i)
      (n := x + k) (fun i hi => Nat.add_le_add_left (mem_Icc.mp hi).2 x)
    simpa [Nat.card_Icc] using hprod
  have hpos : 0 < (x + k) ^ (4 * k) := pow_pos (by omega) _
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc
    (y + 1) ^ 2 * (x + k) ^ (4 * k) =
        (x + k) ^ (4 * k - 5) * ((x + k) ^ 5 * (y + 1) ^ 2) := by
      conv_lhs => rhs; rw [show 4 * k = 4 * k - 5 + 5 by omega, pow_add]
      ring
    _ ≤ (x + k) ^ (4 * k - 5) * ((y + 1) ^ 5 * (y + 1) ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _))
    _ = (x + k) ^ (4 * k - 5) * (y + 1) ^ 7 := by ring
    _ ≤ C * ((x + k) ^ k) ^ 4 := h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad _))
    _ = C * (x + k) ^ (4 * k) := by rw [← pow_mul, Nat.mul_comm k 4]

/-- If the earlier start is bounded, all later prime factors are bounded.
Apply the smooth difference estimate to the first two later terms. -/
private lemma lift_bound (hs : H1) (k l N : ℕ) (hl : 3 ≤ l) :
    ∃ B : ℕ, ∀ x y : ℕ, x ≤ N →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      y ≤ B := by
  obtain ⟨B,hB⟩ := hs (N + k) 1
  refine ⟨B, ?_⟩
  intro x y hx heq
  have small (j : ℕ) (hj : j ∈ Icc 1 l) (p : ℕ) (hp : p.Prime) (hd : p ∣ y + j) :
      p ≤ N + k := by
    obtain ⟨i,hi,hd'⟩ := match_prime hp hj hd heq.symm
    obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
    exact (Nat.le_of_dvd (by omega) hd').trans (by omega)
  refine (show y ≤ y + 1 by omega).trans (hB (y + 1) (y + 2)
    (by omega) (by omega) (by omega) (by omega) (by omega) ?_)
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact small 1 (mem_Icc.mpr ⟨by omega, by omega⟩) p hp h
  · exact small 2 (mem_Icc.mpr ⟨by omega, by omega⟩) p hp h

private lemma grid_dvd {x y i j p : ℕ} {P : MvPolynomial (Fin 2) ℤ}
    (hP : eval ![(x : ℤ), (y : ℤ)] P = 0)
    (hx : p ∣ x + i) (hy : p ∣ y + j) :
    p ∣ (eval ![-(i : ℤ), -(j : ℤ)] P).natAbs := by
  have hm : eval ![-(i : ℤ), -(j : ℤ)] P ≡ eval ![(x : ℤ), (y : ℤ)] P [ZMOD (p : ℤ)] := by
    apply eval_modEq
    intro t
    fin_cases t
    · change -(i : ℤ) ≡ (x : ℤ) [ZMOD (p : ℤ)]
      rw [Int.modEq_iff_dvd, sub_neg_eq_add]
      exact_mod_cast hx
    · change -(j : ℤ) ≡ (y : ℤ) [ZMOD (p : ℤ)]
      rw [Int.modEq_iff_dvd, sub_neg_eq_add]
      exact_mod_cast hy
  rw [hP, Int.modEq_iff_dvd, zero_sub, dvd_neg] at hm
  simpa using Int.natAbs_dvd_natAbs.mpr hm

/-- For a sufficiently large start, any two distinct entries contain
between them a prime above the given threshold. -/
private lemma two_entries (hs : H1) (k B : ℕ) :
    ∃ M : ℕ, ∀ x : ℕ, M < x → ∀ i ∈ Icc 1 k, ∀ i' ∈ Icc 1 k, i ≠ i' →
      ∃ p : ℕ, p.Prime ∧ B < p ∧ (p ∣ x + i ∨ p ∣ x + i') := by
  obtain ⟨M,hM⟩ := hs B k
  refine ⟨M, ?_⟩
  intro x hx i hi i' hi' hne
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hi₁',hi₂'⟩ := mem_Icc.mp hi'
  by_contra hn
  have hh := hM (x + i) (x + i') (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun p hp hd => le_of_not_gt fun hgt => hn ⟨p,hp,hgt,hp.dvd_mul.mp hd⟩)
  omega

/-- All grid evaluations have bounded absolute value. A larger common
prime can only link indices where the grid evaluation vanishes. -/
private lemma grid_threshold (P : MvPolynomial (Fin 2) ℤ) (k l : ℕ) :
    ∃ B : ℕ, ∀ x y : ℕ, eval ![(x : ℤ), (y : ℤ)] P = 0 →
      ∀ p : ℕ, B < p → ∀ i ∈ Icc 1 k, ∀ j ∈ Icc 1 l,
        p ∣ x + i → p ∣ y + j → eval ![-(i : ℤ), -(j : ℤ)] P = 0 := by
  let f := fun z : ℕ × ℕ => (eval ![-(z.1 : ℤ), -(z.2 : ℤ)] P).natAbs
  refine ⟨((Icc 1 k) ×ˢ (Icc 1 l)).sup f, ?_⟩
  intro x y he p hp i hi j hj hpi hpj
  by_contra hn
  have hp' : p ≤ f (i,j) :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (grid_dvd he hpi hpj)
  exact (not_le_of_gt hp) (hp'.trans (le_sup (mem_product.mpr ⟨hi,hj⟩)))

/-- If a > b, the longer (earlier) block stretches farther after
scaling. The two endpoints cannot both match. Nor can both of the
first two columns match, since their spacing b is less than a. -/
private lemma unmatched {x y k l a b : ℕ} (hl : 3 ≤ l) (hk : l ≤ k) (hab : b < a) (hb : 0 < b) :
    (∃ i ∈ Icc 1 k, ∀ j ∈ Icc 1 l, a * (x + i) ≠ b * (y + j)) ∧
    (∃ j ∈ Icc 1 l, ∀ i ∈ Icc 1 k, a * (x + i) ≠ b * (y + j)) := by
  constructor
  · by_cases h : ∃ j ∈ Icc 1 l, a * (x + 1) = b * (y + j)
    · obtain ⟨j,hj,e⟩ := h
      refine ⟨k, mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      intro j' hj' e'
      have h₁ := Nat.mul_le_mul_left b (mem_Icc.mp hj).1
      have h₂ := Nat.mul_le_mul_left b ((mem_Icc.mp hj').2.trans hk)
      have h₃ := Nat.mul_lt_mul_of_pos_left hab (show 0 < k - 1 by omega)
      have h₄ : (k - 1) + 1 = k := by omega
      have h₅ := congrArg (fun t => t * b) h₄
      have h₆ := congrArg (fun t => t * a) h₄
      linarith
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, fun j hj e => h ⟨j,hj,e⟩⟩
  · by_cases h : ∃ i ∈ Icc 1 k, a * (x + i) = b * (y + 1)
    · obtain ⟨i,hi,e⟩ := h
      refine ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      intro i' hi' e'
      rcases le_or_gt i' i with hle | hgt
      · nlinarith [Nat.mul_le_mul_left a hle]
      · nlinarith [Nat.mul_le_mul_left a (show i + 1 ≤ i' from hgt)]
    · exact ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, fun i hi e => h ⟨i,hi,e⟩⟩

/-- A grid root and a root at the actual starts give a proportional
pair of entries. The same multipliers work for every grid root. -/
private lemma affine_match {P : MvPolynomial (Fin 2) ℤ} (hne : P ≠ 0) (hdeg : P.totalDegree ≤ 1) :
    ∃ a b : ℕ, ∀ x y : ℕ, eval ![(x : ℤ), (y : ℤ)] P = 0 →
      0 < a + b ∧ ∀ i j : ℕ, eval ![-(i : ℤ), -(j : ℤ)] P = 0 →
      a * (x + i) = b * (y + j) := by
  let A := P.coeff (Finsupp.single 0 1)
  let B := P.coeff (Finsupp.single 1 1)
  refine ⟨A.natAbs, B.natAbs, ?_⟩
  intro x y he
  rw [eval_eq_affine_of_totalDegree_le_one hdeg] at he
  constructor
  · by_contra hn
    have ha : A = 0 := Int.natAbs_eq_zero.mp (by omega)
    have hb : B = 0 := Int.natAbs_eq_zero.mp (by omega)
    apply hne
    apply MvPolynomial.funext
    intro v
    have hv : v = ![v 0, v 1] := by ext t; fin_cases t <;> rfl
    rw [hv, eval_eq_affine_of_totalDegree_le_one hdeg, map_zero]
    dsimp [A, B] at ha hb
    simpa [ha, hb] using he
  intro i j hij
  rw [eval_eq_affine_of_totalDegree_le_one hdeg] at hij
  have hh : A * ((x : ℤ) + i) = -(B * ((y : ℤ) + j)) := by
    dsimp [A, B]
    linear_combination he - hij
  have hh' := congrArg Int.natAbs hh
  rw [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, ← Nat.cast_add, ← Nat.cast_add] at hh'
  exact hh'

/-- Uniformly bound the later start for every fixed affine equation.
One grid root fixes the offset. The unmatched scaled entries are smooth,
distinct and at bounded distance, even when neither block has two misses. -/
theorem affine_bound (hs : H1) {k l : ℕ} (hl : 3 ≤ l) (hk : l ≤ k)
    {P : MvPolynomial (Fin 2) ℤ} (hne : P ≠ 0) (hdeg : P.totalDegree ≤ 1) :
    ∃ M : ℕ, ∀ x y : ℕ, x + k ≤ y →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      eval ![(x : ℤ), (y : ℤ)] P = 0 → y ≤ M := by
  obtain ⟨a,b,hab⟩ := affine_match hne hdeg
  obtain ⟨B,hB⟩ := grid_threshold P k l
  obtain ⟨M,hM⟩ := hs (B + a + b) (a * k + b * l)
  obtain ⟨V,hV⟩ := two_entries hs l B
  refine ⟨max V M, ?_⟩
  intro x y hxy heq he
  rcases le_or_gt y V with hy | hy
  · exact le_max_of_le_left hy
  apply le_max_of_le_right
  have root : ∃ i ∈ Icc 1 k, ∃ j ∈ Icc 1 l, eval ![-(i : ℤ), -(j : ℤ)] P = 0 := by
    have h₁ : 1 ∈ Icc 1 l := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have h₂ : 2 ∈ Icc 1 l := mem_Icc.mpr ⟨by omega, by omega⟩
    obtain ⟨p,hp,hbig,hd⟩ := hV y hy 1 h₁ 2 h₂ (by decide)
    have hcol : ∃ t ∈ Icc 1 l, p ∣ y + t :=
      hd.elim (fun h => ⟨1,h₁,h⟩) (fun h => ⟨2,h₂,h⟩)
    obtain ⟨t,ht,hpt⟩ := hcol
    obtain ⟨s,hs',hps⟩ := match_prime hp ht hpt heq.symm
    exact ⟨s,hs',t,ht,hB x y he p hbig s hs' t ht hps hpt⟩
  obtain ⟨s,hs',t,ht',hst⟩ := root
  obtain ⟨hpos,hmatch⟩ := hab x y he
  have e := hmatch s t hst
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs'
  obtain ⟨ht₁,ht₂⟩ := mem_Icc.mp ht'
  have hb : 0 < b := by
    by_contra! h
    rw [show b = 0 by omega, zero_mul] at e
    exact (Nat.mul_pos (by omega) (by omega)).ne' e
  have hba : b < a := by
    by_contra! h
    exact (ne_of_lt ((Nat.mul_le_mul_right (x + s) h).trans_lt
      (Nat.mul_lt_mul_of_pos_left (show x + s < y + t by omega) hb))) e
  have ha : 0 < a := by omega
  obtain ⟨⟨i,hi,hu⟩,⟨j,hj,hv⟩⟩ := unmatched (x := x) (y := y) hl hk hba hb
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hj₁,hj₂⟩ := mem_Icc.mp hj
  have hyj : y ≤ b * (y + j) :=
    (show y ≤ y + j by omega).trans (Nat.le_mul_of_pos_left _ hb)
  refine hyj.trans (hM (b * (y + j)) (a * (x + i)) (by positivity) (by positivity)
    (hu j hj).symm ?_ ?_ ?_)
  · linarith [Nat.mul_le_mul_left b hj₂, Nat.mul_le_mul_left a hs₂,
      Nat.zero_le (b * t), Nat.zero_le (a * i)]
  · linarith [Nat.mul_le_mul_left a hi₂, Nat.mul_le_mul_left b ht₂,
      Nat.zero_le (a * s), Nat.zero_le (b * j)]
  intro p hp hd
  by_contra! hlarge
  have mark := hB x y he p (by omega)
  rcases hp.dvd_mul.mp hd with hd' | hd'
  · rcases hp.dvd_mul.mp hd' with hpb | hpj
    · have := Nat.le_of_dvd hb hpb
      omega
    obtain ⟨i',hi',hpi⟩ := match_prime hp hj hpj heq.symm
    exact hv i' hi' (hmatch i' j (mark i' hi' j hj hpi hpj))
  · rcases hp.dvd_mul.mp hd' with hpa | hpi
    · have := Nat.le_of_dvd ha hpa
      omega
    obtain ⟨j',hj',hpj⟩ := match_prime hp hi hpi heq
    exact hu j' hj' (hmatch i j' (mark i hi j' hj' hpi hpj))

/-- If no bound exists on an irreducible component then there is a point
large enough to force the grid conditions simultaneously. -/
private lemma irreducible_bound (hs : H1) (hc : H3) {k l : ℕ} (hl : 3 ≤ l) (hk : l ≤ k)
    (P : MvPolynomial (Fin 2) ℤ) (hp : Irreducible P) :
    ∃ B : ℕ, ∀ x y : ℕ, x + k ≤ y →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 l, (y + j)).primeFactors.card →
      eval ![(x : ℤ), (y : ℤ)] P = 0 → y ≤ B := by
  by_cases hdeg : 2 ≤ P.totalDegree
  case neg =>
    obtain ⟨M,hM⟩ := affine_bound hs hl hk hp.ne_zero (by omega)
    exact ⟨M, fun x y hxy heq _ he => hM x y hxy heq he⟩
  by_contra hn
  obtain ⟨B,hB⟩ := grid_threshold P k l
  obtain ⟨U,hU⟩ := two_entries hs k B
  obtain ⟨V,hV⟩ := two_entries hs l B
  obtain ⟨W,hW⟩ := lift_bound hs k l U hl
  have far := hn
  push Not at far
  obtain ⟨x,y,hxy,heq,_,he,hy⟩ := far (V + W)
  have hux : U < x := by
    by_contra! h
    have := hW x y h heq
    omega
  have rows : ∀ i ∈ Icc 1 k, ∀ i' ∈ Icc 1 k, i ≠ i' →
      ∃ j ∈ Icc 1 l, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i' : ℤ), -(j : ℤ)] P = 0 := by
    intro i hi i' hi' hne
    obtain ⟨p,hp',hbig,hd | hd⟩ := hU x hux i hi i' hi' hne
    · obtain ⟨j,hj,hpj⟩ := match_prime hp' hi hd heq
      exact ⟨j,hj,Or.inl (hB x y he p hbig i hi j hj hd hpj)⟩
    · obtain ⟨j,hj,hpj⟩ := match_prime hp' hi' hd heq
      exact ⟨j,hj,Or.inr (hB x y he p hbig i' hi' j hj hd hpj)⟩
  have cols : ∀ j ∈ Icc 1 l, ∀ j' ∈ Icc 1 l, j ≠ j' →
      ∃ i ∈ Icc 1 k, eval ![-(i : ℤ), -(j : ℤ)] P = 0 ∨
        eval ![-(i : ℤ), -(j' : ℤ)] P = 0 := by
    intro j hj j' hj' hne
    obtain ⟨p,hp',hbig,hd | hd⟩ := hV y (by omega) j hj j' hj' hne
    · obtain ⟨i,hi,hpi⟩ := match_prime hp' hj hd heq.symm
      exact ⟨i,hi,Or.inl (hB x y he p hbig i hi j hj hpi hd)⟩
    · obtain ⟨i,hi,hpi⟩ := match_prime hp' hj' hd heq.symm
      exact ⟨i,hi,Or.inr (hB x y he p hbig i hi j' hj' hpi hd)⟩
  exact hn (hc k l hl hk P hp hdeg rows cols)

/-- Factor the exceptional equation over the integers. An integral point
of a product lies on at least one of its factors. -/
private lemma exceptional_bound (hs : H1) (hc : H3) {k l : ℕ} (hl : 3 ≤ l) (hk : l ≤ k)
    (P : MvPolynomial (Fin 2) ℤ) :
    P ≠ 0 → ∃ B : ℕ, ∀ x y : ℕ, x + k ≤ y →
      (∏ i ∈ Icc 1 k, (x + i)).primeFactors = (∏ j ∈ Icc 1 l, (y + j)).primeFactors →
      4 ≤ (∏ j ∈ Icc 1 l, (y + j)).primeFactors.card →
      eval ![(x : ℤ), (y : ℤ)] P = 0 → y ≤ B := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact fun h => (h rfl).elim
  | unit u hu =>
    intro _
    refine ⟨0, ?_⟩
    intro x y _ _ _ he
    exact ((hu.map (eval ![(x : ℤ), (y : ℤ)])).ne_zero he).elim
  | mul Q R hq hr ih =>
    intro _
    obtain ⟨M,hM⟩ := ih hq
    obtain ⟨N,hN⟩ := irreducible_bound hs hc hl hk R hr
    refine ⟨max M N, ?_⟩
    intro x y hxy heq hcard he
    rw [map_mul, mul_eq_zero] at he
    rcases he with he | he
    · exact le_max_of_le_right (hN x y hxy heq hcard he)
    · exact le_max_of_le_left (hM x y hxy heq hcard he)

theorem main : H1 → H2 → H3 → OMA.R_Erdos931_erdos_931_R1.H2 := by
  intro hs hv hc k l hl hk
  obtain ⟨P,C,hp,hC⟩ := hv k (hl.trans hk)
  obtain ⟨B,hB⟩ := exceptional_bound hs hc hl hk P hp
  apply ((Set.finite_Iic (B + C)).prod (Set.finite_Iic (B + C))).subset
  rintro ⟨x,y⟩ ⟨hxy,heq,hcard⟩
  change x + k ≤ y at hxy
  change x ≤ B + C ∧ y ≤ B + C
  by_cases he : eval ![(x : ℤ), (y : ℤ)] P = 0
  · have := hB x y hxy heq hcard he
    omega
  · have h := height_bound hl hk hxy heq (hC x y he)
    have hy : y ≤ C := by nlinarith
    omega

end Proof

end OMA.R_Erdos931_erdos_931_R1_H2_R2
