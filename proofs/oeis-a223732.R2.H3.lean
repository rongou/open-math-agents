-- Credit: @MBimrose
/-
  oeis-a223732.R2.H3

  Target (reduction `oeis-a223732.R2`, hypothesis H3):
    for every `n > 3` with `n % 8 ∈ {1,2,5,6}`,
      `(zeroReps n).encard = 0`  or  `∃ m, 12 * (reducedForms (4*n)).encard = m * (zeroReps n).encard`.

  Route (nothing is assumed; every ingredient is proved in this file):
   * `zeroReps n`: for `n > 3` it is the disjoint union of the three coordinate planes, and each
     plane is the ordered signed primitive two-square representation set of `n`, so
     `(zeroReps n).encard = 3 * plane n`.  The primitive two-square count (classical, derived
     here from Jacobi's formula / Gaussian-integer counting) gives
     `plane n = 0 ∨ plane n = 4 * 2^k`, `k` = number of distinct odd primes of `n`.  Hence
     `(zeroReps n).encard = 0 ∨ (zeroReps n).encard = 12 * 2^k`.
   * `reducedForms (4*n)` are the primitive reduced positive definite forms of discriminant
     `-4n`; the canonical Gauss-reduced count `classes (4*n)` is the same finite set, so
     `(reducedForms (4*n)).encard = classes (4*n)`.
   * genus theory, proved below in the `OMA.R2H3Genus` part of this file, gives
     `2^k ∣ classes (4*n)`, hence `12 * classes (4*n)` is a natural multiple of
     `12 * 2^k = (zeroReps n).encard`.

  Provenance.  The file is self-contained: its only imports are `Mathlib` and the reduction
  module, and every ingredient is proved in it by the owner's agent swarm for this problem.
   * Genus theory (`namespace OMA.R2H3Genus`): written for the adjacent step of the same family,
     with the statement shapes required by the reduction ABI preserved and every proof body
     written anew; development commits 384b1fee (delivery) and 58bdeb67 (integration), also
     kernel-checked on its own as a 3610-line module, sha256 202be27b....  Nothing outside
     this project is imported or used to prove any part of this file.
   * The `plane_count` block (module sha256 f85565ba..., 797 lines, standalone kernel-checked,
     0 sorry): written in the owner's own project from Jacobi's two-square formula, whose
     statement shape is what the reduction needs.
   * The `rforms`/`classes` restatements and the two bridge lemmas are proved here.  The only
     mathematical sources are the classical ones named in the text (Jacobi's two-square
     formula, Gauss's theory of reduced forms and genus theory).
-/
import OMAReductions.R_oeis_a223732_R2
import Mathlib

namespace OMA.R2H3

open scoped ENNReal

/-! ## Public copies of the reduction's private definitions

The reduction defines its sets `private`; the bodies below restate them, so the final
theorem applies to them by definitional equality. -/

/-- Signed primitive representations of `n` with a zero coordinate. -/
def zreps (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1) ∧
    (t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0)}

/-- Primitive reduced positive definite forms of discriminant `-D`. -/
def rforms (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
  {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧
    q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}

/-- The canonical Gauss-reduced primitive form count of discriminant `-D`. -/
def classes (D : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (Nat.sqrt (D / 3) + 1),
    ((Finset.range (2 * a + 1)).filter fun i : ℕ =>
      let b : ℤ := (i : ℤ) - a
      let q := (D : ℤ) + b ^ 2
      let c := q / (4 * (a : ℤ))
      0 < a ∧ q % (4 * (a : ℤ)) = 0 ∧ (a : ℤ) ≤ c ∧
        (b.natAbs = a ∨ (a : ℤ) = c → 0 ≤ b) ∧
          a.gcd (b.natAbs.gcd c.natAbs) = 1).card

/-- Ordered signed primitive two-square representation count of `n` (the Gaussian plane count). -/
def plane (n : ℕ) : ℕ :=
  4 * ((Finset.range (Nat.sqrt n + 1)).filter fun x =>
    let y := Nat.sqrt (n - x ^ 2)
    0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n ∧ x.gcd y = 1).card

end OMA.R2H3

/- ===== [GENUS BEGIN] genus-theory development of the same family ===== -/
/- ===== [PART] rforms/classes bridge (0 sorry, kernel-checked) ===== -/

namespace OMA.R2H3Bridge
open scoped ENNReal

/- the R2 reduction's (private) `reducedForms` predicate, restated: -/
def rforms (D : ℕ) : Set (ℕ × ℤ × ℕ) :=
  {q | 0 < q.1 ∧ q.1 ≤ q.2.2 ∧
    q.2.1.natAbs ≤ q.1 ∧
    ((q.2.1.natAbs = q.1 ∨ q.1 = q.2.2) → 0 ≤ q.2.1) ∧
    (4 : ℤ) * (q.1 : ℤ) * (q.2.2 : ℤ) - q.2.1 ^ 2 = (D : ℤ) ∧
    Nat.gcd q.1 (Nat.gcd q.2.1.natAbs q.2.2) = 1}

/- the canonical reduced/class count (`classes` body, restated): -/
def classes (D : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (Nat.sqrt (D / 3) + 1),
    ((Finset.range (2 * a + 1)).filter fun i : ℕ =>
      let b : ℤ := (i : ℤ) - a
      let q := (D : ℤ) + b ^ 2
      let c := q / (4 * (a : ℤ))
      0 < a ∧ q % (4 * (a : ℤ)) = 0 ∧ (a : ℤ) ≤ c ∧
        (b.natAbs = a ∨ (a : ℤ) = c → 0 ≤ b) ∧
          a.gcd (b.natAbs.gcd c.natAbs) = 1).card

/-! ## Finset presentation of `classes` -/

/-- The per-`a` filter predicate of `classes`, as a named `Prop`
(definitionally the body of the lambda appearing in `classes`). -/
def formOK (D a i : ℕ) : Prop :=
  let b : ℤ := (i : ℤ) - a
  let q := (D : ℤ) + b ^ 2
  let c := q / (4 * (a : ℤ))
  0 < a ∧ q % (4 * (a : ℤ)) = 0 ∧ (a : ℤ) ≤ c ∧
    (b.natAbs = a ∨ (a : ℤ) = c → 0 ≤ b) ∧
      a.gcd (b.natAbs.gcd c.natAbs) = 1

instance (D a i : ℕ) : Decidable (formOK D a i) := by unfold formOK; infer_instance

theorem classes_eq_sum (D : ℕ) :
    classes D = ∑ a ∈ Finset.range (Nat.sqrt (D / 3) + 1),
      ((Finset.range (2 * a + 1)).filter (formOK D a)).card := rfl

/-- The finset of reduced forms of discriminant `-D`, as `(a, i)` pairs (so that the
second coordinate is the offset `i = a + b`). -/
def formSet (D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.range (Nat.sqrt (D / 3) + 1)).sigma
    (fun a => (Finset.range (2 * a + 1)).filter (formOK D a))

theorem formSet_card (D : ℕ) : (formSet D).card = classes D := by
  rw [formSet, Finset.card_sigma, classes_eq_sum]

/-- **`formOK` without division.**  A reduced form is a triple `(a, b, c)` of integers
with `b = i - a`, `b ^ 2 = 4 a c - D`, `0 < a ≤ c`, the boundary condition
`(|b| = a ∨ a = c) → 0 ≤ b`, and `gcd (a, b, c) = 1`.

The bridge `formOK_iff`, developed earlier in this project. -/
theorem formOK_iff {D a i : ℕ} :
    formOK D a i ↔
      0 < a ∧ ∃ c : ℤ, ((i : ℤ) - a) ^ 2 = 4 * (a : ℤ) * c - (D : ℤ) ∧
        (a : ℤ) ≤ c ∧
          ((((i : ℤ) - a).natAbs = a ∨ (a : ℤ) = c) → 0 ≤ (i : ℤ) - a) ∧
            a.gcd (((i : ℤ) - a).natAbs.gcd c.natAbs) = 1 := by
  constructor
  · intro h
    have h' := h
    unfold formOK at h'
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    have hq := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
    refine ⟨h1, ((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ)), by linarith, h3, ?_, ?_⟩
    · intro hb; exact h4 hb
    · exact h5
  · intro ⟨h1, c, heq, hle, hbnd, hgcd⟩
    unfold formOK
    have hq : (D : ℤ) + ((i : ℤ) - a) ^ 2 = 4 * (a : ℤ) * c := by linarith
    have h4a : (4 : ℤ) * (a : ℤ) ≠ 0 := by
      have : (0 : ℤ) < a := by exact_mod_cast h1
      positivity
    have hdiv : ((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ)) = c := by
      rw [hq]
      exact Int.ediv_eq_of_eq_mul_left h4a (by rw [mul_comm])
    refine ⟨h1, ?_, ?_, ?_, ?_⟩
    · rw [hq]; exact Int.emod_eq_zero_of_dvd ⟨c, rfl⟩
    · rw [hdiv]; exact hle
    · intro hb; rw [hdiv] at hb; exact hbnd hb
    · rw [hdiv]; exact hgcd

/-! ## The set `rforms D` as the image of `formSet D` -/

/-- Membership in `rforms D`, unfolded to the componentwise form. -/
theorem mem_rforms {D : ℕ} {a : ℕ} {b : ℤ} {c : ℕ} :
    (a, b, c) ∈ rforms D ↔
      0 < a ∧ a ≤ c ∧ b.natAbs ≤ a ∧
        ((b.natAbs = a ∨ a = c) → 0 ≤ b) ∧
          (4 : ℤ) * (a : ℤ) * (c : ℤ) - b ^ 2 = (D : ℤ) ∧
            Nat.gcd a (Nat.gcd b.natAbs c) = 1 :=
  Iff.rfl

/-- The reduced-form representative map `(a, i) ↦ (a, b, c)` with `b = i - a` and
`c = (D + b²)/(4a)` (as a natural number). -/
def formTripleN (D : ℕ) (x : Σ _ : ℕ, ℕ) : ℕ × ℤ × ℕ :=
  (x.1, (x.2 : ℤ) - x.1,
    (((D : ℤ) + ((x.2 : ℤ) - x.1) ^ 2) / (4 * (x.1 : ℤ))).toNat)

theorem formTripleN_mem {D : ℕ} {x : Σ _ : ℕ, ℕ} (hx : x ∈ formSet D) :
    formTripleN D x ∈ rforms D := by
  obtain ⟨a, i⟩ := x
  simp only [formSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
  obtain ⟨-, hi, hok⟩ := hx
  obtain ⟨ha, c', heq, hle, hbnd, hgcd⟩ := formOK_iff.mp hok
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have h4a : (4 : ℤ) * (a : ℤ) ≠ 0 := by positivity
  have hq : (D : ℤ) + ((i : ℤ) - a) ^ 2 = 4 * (a : ℤ) * c' := by linarith
  have hdiv : ((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ)) = c' := by
    rw [hq]
    exact Int.ediv_eq_of_eq_mul_left h4a (by rw [mul_comm])
  have hc'nn : (0 : ℤ) ≤ c' := by linarith
  have hc_cast : (((((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ))).toNat : ℕ) : ℤ) = c' := by
    rw [hdiv]
    exact Int.toNat_of_nonneg hc'nn
  -- rewriting the goal to the componentwise form
  have hgoal : formTripleN D ⟨a, i⟩ =
      (a, (i : ℤ) - a,
        (((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ))).toNat) := rfl
  rw [hgoal, mem_rforms]
  have hba : ((i : ℤ) - a).natAbs ≤ a := by
    have h1 : (i : ℤ) < 2 * (a : ℤ) + 1 := by exact_mod_cast hi
    have h2 : (0 : ℤ) ≤ (i : ℤ) := Int.natCast_nonneg i
    have h3 : |(i : ℤ) - a| ≤ (a : ℤ) := by
      rw [abs_le]; constructor <;> linarith
    have h4 : ((((i : ℤ) - a).natAbs : ℕ) : ℤ) ≤ (a : ℤ) := by
      rw [Int.natCast_natAbs]; exact h3
    exact_mod_cast h4
  refine ⟨ha, ?_, hba, ?_, ?_, ?_⟩
  · -- `a ≤ c`
    have h2 : (a : ℤ) ≤
        (((((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ))).toNat : ℕ) : ℤ) := by
      rw [hc_cast]; exact hle
    exact_mod_cast h2
  · -- boundary condition
    intro hb
    apply hbnd
    rcases hb with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      have h2 : (a : ℤ) =
          (((((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ))).toNat : ℕ) : ℤ) := by
        exact_mod_cast h
      rw [hc_cast] at h2
      exact h2
  · -- discriminant equation
    rw [hc_cast]
    linarith
  · -- primitivity
    have hcabs : c'.natAbs =
        (((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ))).toNat := by
      have h1 : ((c'.natAbs : ℕ) : ℤ) =
          (((((D : ℤ) + ((i : ℤ) - a) ^ 2) / (4 * (a : ℤ))).toNat : ℕ) : ℤ) := by
        rw [Int.natAbs_of_nonneg hc'nn, hdiv]
        exact (Int.toNat_of_nonneg hc'nn).symm
      exact_mod_cast h1
    rw [← hcabs]
    exact hgcd

theorem formTripleN_injOn {D : ℕ} :
    Set.InjOn (formTripleN D) ↑(formSet D) := by
  rintro ⟨a, i⟩ _ ⟨a', i'⟩ _ h
  simp only [formTripleN, Prod.mk.injEq] at h
  obtain ⟨ha, hb, -⟩ := h
  have haa : a = a' := ha
  subst haa
  have hii : i = i' := by
    have hz : (i : ℤ) = (i' : ℤ) := by linarith
    exact_mod_cast hz
  subst hii
  rfl

theorem exists_formTripleN {D : ℕ} {q : ℕ × ℤ × ℕ} (hq : q ∈ rforms D) :
    ∃ x ∈ formSet D, formTripleN D x = q := by
  obtain ⟨a, b, c⟩ := q
  rw [mem_rforms] at hq
  obtain ⟨ha, hac, hba, hbnd, hdisc, hgcd⟩ := hq
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  have h4a : (4 : ℤ) * (a : ℤ) ≠ 0 := by positivity
  have hacZ : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hac
  have hb_le : -(a : ℤ) ≤ b ∧ b ≤ (a : ℤ) := by
    have hcast : ((b.natAbs : ℕ) : ℤ) ≤ (a : ℤ) := by exact_mod_cast hba
    rw [Int.natCast_natAbs] at hcast
    exact abs_le.mp hcast
  have hb0 : 0 ≤ b + a := by linarith [hb_le.1]
  have hii : (((b + a).toNat : ℕ) : ℤ) = b + a := Int.toNat_of_nonneg hb0
  have hi : (b + a).toNat < 2 * a + 1 := by
    have hz : (((b + a).toNat : ℕ) : ℤ) < 2 * (a : ℤ) + 1 := by
      rw [hii]; linarith [hb_le.2]
    exact_mod_cast hz
  have hb' : (((b + a).toNat : ℕ) : ℤ) - a = b := by rw [hii]; ring
  have hq4 : (D : ℤ) + b ^ 2 = 4 * (a : ℤ) * (c : ℤ) := by linarith
  -- bound `a` by `sqrt (D/3)` from the discriminant equation
  have hb2 : b ^ 2 ≤ (a : ℤ) ^ 2 := by
    have h2 : b.natAbs ≤ (a : ℤ).natAbs := by simpa using hba
    exact Int.natAbs_le_iff_sq_le.mp h2
  have hprod : (a : ℤ) * (a : ℤ) ≤ (a : ℤ) * (c : ℤ) :=
    mul_le_mul_of_nonneg_left hacZ haZ.le
  have h3Z : 3 * (a : ℤ) ^ 2 ≤ (D : ℤ) := by nlinarith
  have h3Z' : 3 * ((a : ℤ) * (a : ℤ)) ≤ (D : ℤ) := by
    rw [pow_two] at h3Z; exact h3Z
  have h3nat : 3 * (a * a) ≤ D := by exact_mod_cast h3Z'
  have hdiv3 : a * a ≤ D / 3 :=
    (Nat.le_div_iff_mul_le (k := 3) (by norm_num)).mpr (by linarith)
  have hasqrt : a ≤ Nat.sqrt (D / 3) := Nat.le_sqrt.mpr hdiv3
  -- reconstruct the `formOK` predicate at `(a, b + a)`
  have hok : formOK D a (b + a).toNat := by
    rw [formOK_iff]
    refine ⟨ha, (c : ℤ), ?_, hacZ, ?_, ?_⟩
    · rw [hb']; linarith
    · intro h
      rw [hb']
      apply hbnd
      rw [hb'] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (by exact_mod_cast h)
    · rw [hb']
      simp only [Int.natAbs_natCast]
      exact hgcd
  refine ⟨⟨a, (b + a).toNat⟩, ?_, ?_⟩
  · simp only [formSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
    exact ⟨by omega, hi, hok⟩
  · simp only [formTripleN, Prod.mk.injEq]
    refine ⟨trivial, hb', ?_⟩
    have hnum : (D : ℤ) + ((((b + a).toNat : ℕ) : ℤ) - (a : ℕ)) ^ 2 = (4 : ℤ) * (a : ℤ) * (c : ℤ) := by
      rw [hb']; exact hq4
    rw [hnum, Int.mul_ediv_cancel_left (c : ℤ) h4a]
    exact Int.toNat_natCast c

theorem rforms_eq_image (D : ℕ) :
    rforms D = ↑((formSet D).image (formTripleN D)) := by
  ext q
  constructor
  · intro hq
    obtain ⟨x, hx, hfx⟩ := exists_formTripleN hq
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hx, hfx⟩)
  · intro hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact formTripleN_mem hx

theorem rforms_encard_eq_classes (n : ℕ) (hn : 0 < n) :
    (rforms (4 * n)).encard = (classes (4 * n) : ℕ∞) := by
  have _ : 0 < 4 * n := Nat.mul_pos (by norm_num) hn
  rw [rforms_eq_image, Set.encard_coe_eq_coe_finsetCard]
  rw [Finset.card_image_iff.mpr formTripleN_injOn, formSet_card]

end OMA.R2H3Bridge


/- ===== [PART] zeroReps decomposition and the primitive two-square count (0 sorry,
   kernel-checked, standard three axioms only). It contains its own copy of the
   `plane_count` block (sha256 f85565ba...), and then
   the new bridge: (zreps n).encard = 3 * plane n for n > 3. ===== -/
namespace OMA.A223732ClassBounds

open Finset

def plane (n : ℕ) : ℕ :=
  4 * ((range (Nat.sqrt n + 1)).filter fun x =>
    let y := Nat.sqrt (n - x ^ 2)
    0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n ∧ x.gcd y = 1).card

def oddPrimes (n : ℕ) : ℕ := (n.primeFactors.erase 2).card

theorem plane_eq_zero_of_prime_mod_four_three {n p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hpn : p ∣ n) : plane n = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold plane
  rw [mul_eq_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  right
  rintro x hx
  simp only [mem_filter, mem_range] at hx
  obtain ⟨-, hx0, hy0, hsq, hgcd⟩ := hx
  set y := Nat.sqrt (n - x ^ 2)
  have hcast : (x : ZMod p) ^ 2 + (y : ZMod p) ^ 2 = 0 := by
    have h1 : ((x ^ 2 + y ^ 2 : ℕ) : ZMod p) = (n : ZMod p) := by rw [hsq]
    have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
    rw [hn0] at h1
    simpa using h1
  by_cases hx0' : (x : ZMod p) = 0
  · have hy0' : (y : ZMod p) = 0 := by
      have h2 : (y : ZMod p) ^ 2 = 0 := by
        rw [hx0'] at hcast
        simpa using hcast
      exact sq_eq_zero_iff.mp h2
    have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp hx0'
    have hpy : p ∣ y := (ZMod.natCast_eq_zero_iff y p).mp hy0'
    have hp1 : p ∣ 1 := hgcd ▸ Nat.dvd_gcd hpx hpy
    exact hp.not_dvd_one hp1
  · have hxy : (x : ZMod p) ^ 2 = -((y : ZMod p) ^ 2) := by linear_combination hcast
    exact absurd hp4 (ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx0' hxy)

/-! ### Counting the roots of `t * t = -1` in `ZMod n` -/

noncomputable def rootCount (n : ℕ) : ℕ := Nat.card {t : ZMod n // t * t = -1}

theorem rootCount_mul {m k : ℕ} (h : m.Coprime k) :
    rootCount (m * k) = rootCount m * rootCount k := by
  unfold rootCount
  let e := ZMod.chineseRemainder h
  have key : {t : ZMod (m * k) // t * t = -1} ≃
      {q : ZMod m × ZMod k // q.1 * q.1 = -1 ∧ q.2 * q.2 = -1} :=
    e.toEquiv.subtypeEquiv (fun t => by
      constructor
      · intro ht
        have h2 : e (t * t) = e (-1) := by rw [ht]
        rw [map_mul, map_neg, map_one] at h2
        exact ⟨by simpa using congrArg Prod.fst h2, by simpa using congrArg Prod.snd h2⟩
      · rintro ⟨h1, h2⟩
        apply e.injective
        rw [map_mul, map_neg, map_one]
        exact Prod.ext h1 h2)
  rw [Nat.card_congr (key.trans (Equiv.subtypeProdEquivProd (p := fun a : ZMod m => a * a = -1)
    (q := fun b : ZMod k => b * b = -1))), Nat.card_prod]

theorem rootCount_one : rootCount 1 = 1 := by
  unfold rootCount
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩, ⟨⟨0, Subsingleton.elim _ _⟩⟩⟩

theorem rootCount_two : rootCount 2 = 1 := by
  unfold rootCount
  rw [Nat.card_eq_fintype_card]
  decide

/-- In `ZMod (p ^ a)` with `p` prime, a unit sum has a unit summand. -/
theorem isUnit_or_isUnit_of_add {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    {x y : ZMod (p ^ a)} (h : IsUnit (x + y)) : IsUnit x ∨ IsUnit y := by
  have hne : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  -- a nonunit residue modulo `p ^ a` is a multiple of `p`
  have key : ∀ z : ZMod (p ^ a), ¬ IsUnit z → p ∣ z.val := by
    intro z hz
    by_contra hzp
    exact hz (by
      rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right a ((Nat.Prime.coprime_iff_not_dvd hp).2 hzp).symm)
  by_contra hc
  push Not at hc
  obtain ⟨hx, hy⟩ := hc
  have hpx : p ∣ x.val := key x hx
  have hpy : p ∣ y.val := key y hy
  have hpa : p ∣ p ^ a := dvd_pow_self p ha
  rw [← ZMod.natCast_zmod_val (x + y), ZMod.isUnit_iff_coprime, ZMod.val_add] at h
  have hsum : p ∣ (x.val + y.val) % p ^ a :=
    (Nat.dvd_mod_iff hpa).2 (dvd_add hpx hpy)
  have hg : p ∣ 1 := by
    have h1 : p ∣ Nat.gcd ((x.val + y.val) % p ^ a) (p ^ a) := Nat.dvd_gcd hsum hpa
    rwa [Nat.Coprime.gcd_eq_one h] at h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp hg)

/-- Two roots of `-1` in `ZMod (p ^ a)`, `p` odd, differ by a sign. -/
theorem root_eq_or_neg {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0)
    {s t : ZMod (p ^ a)} (hs : s * s = -1) (ht : t * t = -1) : s = t ∨ s = -t := by
  have hzero : (s - t) * (s + t) = 0 := by linear_combination hs - ht
  have hsunit : IsUnit s := isUnit_iff_exists_inv.mpr ⟨-s, by linear_combination -hs⟩
  have h2unit : IsUnit (2 : ZMod (p ^ a)) := by
    rw [← Nat.cast_ofNat, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right a ((Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2))
  have hsum : IsUnit ((s - t) + (s + t)) := by
    rw [show (s - t) + (s + t) = 2 * s by ring]
    exact h2unit.mul hsunit
  rcases isUnit_or_isUnit_of_add hp ha hsum with hu | hu
  · right
    have h1 : s + t = 0 := (hu.mul_right_eq_zero).mp hzero
    linear_combination h1
  · left
    have h1 : s - t = 0 := (hu.mul_left_eq_zero).mp hzero
    linear_combination h1

theorem rootCount_prime_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (ha : a ≠ 0) :
    rootCount (p ^ a) = 0 ∨ rootCount (p ^ a) = 2 := by
  classical
  unfold rootCount
  by_cases hex : ∃ t : ZMod (p ^ a), t * t = -1
  · obtain ⟨t, ht⟩ := hex
    right
    have hneg : (-t) * (-t) = -1 := by rw [neg_mul_neg, ht]
    have hne : t ≠ -t := by
      intro h
      have h2 : (t * t) = -(t * t) := by
        have h1 := congrArg (fun u => t * u) h
        rw [mul_neg] at h1
        exact h1
      have h3 : (-1 : ZMod (p ^ a)) = 1 := by
        rw [ht] at h2
        simpa using h2
      have : Fact (2 < p ^ a) := ⟨by
        have h1 : 3 ≤ p := by have := hp.two_le; omega
        have h2 : p ≤ p ^ a := Nat.le_self_pow ha p
        omega⟩
      exact ZMod.neg_one_ne_one h3
    refine Nat.card_eq_two_iff.mpr ⟨⟨t, ht⟩, ⟨-t, hneg⟩, ?_, ?_⟩
    · intro heq
      exact hne (congrArg Subtype.val heq)
    · ext s
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      rcases s with ⟨s, hs⟩
      rcases root_eq_or_neg hp hp2 ha hs ht with h | h
      · left; exact Subtype.ext h
      · right; exact Subtype.ext h
  · left
    rw [Nat.card_eq_zero]
    left
    exact ⟨fun q => hex ⟨q.1, q.2⟩⟩

/-- Peeling off one odd prime factor: the shape of `rootCount` is preserved. -/
private lemma rootCount_odd_step {m q k s : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hmk : m = q ^ k * s) (hk : k ≠ 0) (hs : s ≠ 0) (hqns : ¬ q ∣ s)
    (ih : rootCount s = 0 ∨ rootCount s = 2 ^ s.primeFactors.card) :
    rootCount m = 0 ∨ rootCount m = 2 ^ m.primeFactors.card := by
  have hpk : q ^ k ≠ 0 := pow_ne_zero k hq.ne_zero
  have hcop : Nat.Coprime (q ^ k) s :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2 hqns)
  have hpf : (q ^ k * s).primeFactors = insert q s.primeFactors := by
    rw [Nat.primeFactors_mul hpk hs, Nat.primeFactors_prime_pow hk hq, Finset.singleton_union]
  have hqnot : q ∉ s.primeFactors := fun hmem => hqns ((Nat.mem_primeFactors.mp hmem).2.1)
  have hcard : (q ^ k * s).primeFactors.card = s.primeFactors.card + 1 := by
    rw [hpf, Finset.card_insert_of_notMem hqnot, Nat.add_comm]
  rw [hmk, rootCount_mul hcop, hcard]
  rcases rootCount_prime_pow hq hq2 hk with h | h
  · exact Or.inl (by rw [h, zero_mul])
  · rcases ih with h' | h'
    · exact Or.inl (by rw [h', mul_zero])
    · exact Or.inr (by rw [h, h', pow_succ]; ring)

/-- For odd `m`, the count of square roots of `-1` is zero or a power of two. -/
theorem rootCount_odd : ∀ m : ℕ, Odd m → rootCount m = 0 ∨ rootCount m = 2 ^ m.primeFactors.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  rcases eq_or_ne m 1 with rfl | hm1
  · exact Or.inr (by simp [rootCount_one])
  have hm0 : m ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hm
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr hqm)
  obtain ⟨k, s, hqns, hmk⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 q hq.one_lt.ne'
  have hs : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hmk
    exact hm0 hmk
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hmk
    exact hqns (hmk ▸ hqm)
  have hsm : s < m := by
    rw [hmk]
    have hs0 : 0 < s := Nat.pos_of_ne_zero hs
    have hqk : 1 < q ^ k := by
      have h2q : 2 ≤ q := hq.two_le
      have hle : q ≤ q ^ k := Nat.le_self_pow hk q
      omega
    simpa using mul_lt_mul_of_pos_right hqk hs0
  have hsodd : Odd s := by
    rw [hmk] at hm
    exact (Nat.odd_mul.mp hm).2
  exact rootCount_odd_step hq hq2 hmk hk hs hqns (ih s hsm hsodd)

/-- The root count for `n ≡ 1, 2 (mod 4)`, indexed by the odd prime divisors of `n`. -/
theorem rootCount_main (n : ℕ) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    rootCount n = 0 ∨ rootCount n = 2 ^ (n.primeFactors.erase 2).card := by
  rcases h4 with h4 | h4
  · -- `n` is odd: the factor `2` does not occur in its prime factorization
    have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    have hnot : 2 ∉ n.primeFactors := by
      intro hmem
      have h2dvd : 2 ∣ n := (Nat.mem_primeFactors.mp hmem).2.1
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2dvd)
    rw [Finset.erase_eq_of_notMem hnot]
    exact rootCount_odd n hodd
  · -- `n = 2 * m` with `m` odd: `2` contributes one root and nothing else
    obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    subst hm
    have hmodd : Odd m := by
      rw [Nat.odd_iff]
      omega
    have hm0 : m ≠ 0 := by rintro rfl; simp at h4
    have h2not : 2 ∉ m.primeFactors := by
      intro hmem
      have h2dvd : 2 ∣ m := (Nat.mem_primeFactors.mp hmem).2.1
      exact (Nat.not_even_iff_odd.mpr hmodd) (even_iff_two_dvd.mpr h2dvd)
    have hpf : (2 * m).primeFactors = insert 2 m.primeFactors := by
      rw [Nat.primeFactors_mul (by norm_num) hm0, Nat.Prime.primeFactors Nat.prime_two,
        Finset.singleton_union]
    have herase : (2 * m).primeFactors.erase 2 = m.primeFactors := by
      rw [hpf, Finset.erase_insert h2not]
    rw [herase, rootCount_mul ((Nat.coprime_two_left).mpr hmodd), rootCount_two, one_mul]
    exact rootCount_odd m hmodd

/-! ### Thue's lemma: a short vector congruent to `(t, 1)` -/

theorem exists_short_vec {n : ℕ} (hn : 1 < n) (t : ZMod n) :
    ∃ a b : ℤ, (a : ZMod n) = t * (b : ZMod n) ∧ (a ≠ 0 ∨ b ≠ 0) ∧
      |a| ≤ Nat.sqrt n ∧ |b| ≤ Nat.sqrt n := by
  classical
  have : NeZero n := ⟨by omega⟩
  set s := Nat.sqrt n with hs
  have hlt : Fintype.card (ZMod n) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, hs]
    have := Nat.lt_succ_sqrt n
    nlinarith
  obtain ⟨z, w, hzw, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun p : Fin (s + 1) × Fin (s + 1) =>
      (p.1.val : ZMod n) + t * (p.2.val : ZMod n)) hlt
  have heq' : (z.1.val : ZMod n) + t * (z.2.val : ZMod n) =
      (w.1.val : ZMod n) + t * (w.2.val : ZMod n) := heq
  refine ⟨(z.1.val : ℤ) - (w.1.val : ℤ), (w.2.val : ℤ) - (z.2.val : ℤ), ?_, ?_, ?_, ?_⟩
  · push_cast
    have h4 : (z.1.val : ZMod n) + t * (z.2.val : ZMod n) -
        ((w.1.val : ZMod n) + t * (w.2.val : ZMod n)) = 0 := by
      rw [heq']; ring
    have h5 : (z.1.val : ZMod n) - (w.1.val : ZMod n) -
        t * ((w.2.val : ZMod n) - (z.2.val : ZMod n)) = 0 := by
      calc (z.1.val : ZMod n) - (w.1.val : ZMod n) -
            t * ((w.2.val : ZMod n) - (z.2.val : ZMod n))
          = (z.1.val : ZMod n) + t * (z.2.val : ZMod n) -
            ((w.1.val : ZMod n) + t * (w.2.val : ZMod n)) := by ring
        _ = 0 := h4
    exact sub_eq_zero.mp h5
  · by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    refine hzw (Prod.ext ?_ ?_)
    · exact Fin.ext (by omega)
    · exact Fin.ext (by omega)
  · rw [abs_le]
    have h1 : (z.1.val : ℤ) ≤ s := by have := z.1.isLt; omega
    have h2 : (w.1.val : ℤ) ≤ s := by have := w.1.isLt; omega
    have h3 : (0 : ℤ) ≤ z.1.val := by exact_mod_cast Nat.zero_le z.1.val
    have h4 : (0 : ℤ) ≤ w.1.val := by exact_mod_cast Nat.zero_le w.1.val
    constructor <;> omega
  · rw [abs_le]
    have h1 : (z.2.val : ℤ) ≤ s := by have := z.2.isLt; omega
    have h2 : (w.2.val : ℤ) ≤ s := by have := w.2.isLt; omega
    have h3 : (0 : ℤ) ≤ z.2.val := by exact_mod_cast Nat.zero_le z.2.val
    have h4 : (0 : ℤ) ≤ w.2.val := by exact_mod_cast Nat.zero_le w.2.val
    constructor <;> omega

/-! ### The norm of a short vector congruent to `(t, 1)` is exactly `n` -/

theorem norm_eq_of_root {n : ℕ} (hn : 3 < n) (hn4 : n % 4 ≠ 0) {t : ZMod n} (ht : t * t = -1)
    {a b : ℤ} (hab : (a : ZMod n) = t * (b : ZMod n)) (hne : a ≠ 0 ∨ b ≠ 0)
    (ha : |a| ≤ Nat.sqrt n) (hb : |b| ≤ Nat.sqrt n) : a ^ 2 + b ^ 2 = n := by
  have hn0 : (0 : ℤ) < (n : ℤ) := by omega
  have hdvd : ((a ^ 2 + b ^ 2 : ℤ) : ZMod n) = 0 := by
    have hb' : (t * (b : ZMod n)) ^ 2 = -((b : ZMod n) ^ 2) := by
      calc (t * (b : ZMod n)) ^ 2 = (t * t) * ((b : ZMod n) ^ 2) := by ring
        _ = -((b : ZMod n) ^ 2) := by rw [ht]; ring
    push_cast
    rw [hab, hb']
    ring
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a ^ 2 + b ^ 2) n).mp hdvd
  set s := Nat.sqrt n with hs
  have hs2 : (s : ℤ) ^ 2 ≤ (n : ℤ) := by
    have h := Nat.sqrt_le n
    rw [← hs] at h
    have h' : (s : ℤ) * (s : ℤ) ≤ (n : ℤ) := by exact_mod_cast h
    simpa [sq] using h'
  have ha2 : a ^ 2 ≤ (s : ℤ) ^ 2 := by
    have h := abs_le.mp ha
    nlinarith [h.1, h.2]
  have hb2 : b ^ 2 ≤ (s : ℤ) ^ 2 := by
    have h := abs_le.mp hb
    nlinarith [h.1, h.2]
  have hsum_pos : 0 < a ^ 2 + b ^ 2 := by
    rcases hne with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg a]
  have hkpos : 0 < k := by nlinarith [hsum_pos, hn0, hk]
  have hkub : k ≤ 2 := by
    have hle : a ^ 2 + b ^ 2 ≤ 2 * (n : ℤ) := by nlinarith [ha2, hb2, hs2]
    nlinarith [hle, hk, hn0]
  have hcases : k = 1 ∨ k = 2 := by omega
  rcases hcases with h1 | h2
  · rw [h1, mul_one] at hk
    exact hk
  · exfalso
    rw [h2] at hk
    have hse : (s : ℤ) ^ 2 = (n : ℤ) := by nlinarith [ha2, hb2, hs2, hk]
    have hae : a ^ 2 = (s : ℤ) ^ 2 := by nlinarith [ha2, hb2, hs2, hk]
    have hbe : b ^ 2 = (s : ℤ) ^ 2 := by nlinarith [ha2, hb2, hs2, hk]
    have ha2n : a ^ 2 = (n : ℤ) := hae.trans hse
    have hbeq : b = a ∨ b = -a := by
      have h : b ^ 2 = a ^ 2 := by rw [hbe, hae]
      exact Int.natAbs_eq_natAbs_iff.mp (Int.natAbs_eq_iff_sq_eq.mpr h)
    have hfac : (1 + t) * (1 - t) = (2 : ZMod n) := by
      have h : (1 + t) * (1 - t) = 1 - t * t := by ring
      rw [h, ht]; ring
    have hfac' : (1 - t) * (1 + t) = (2 : ZMod n) := by
      rw [mul_comm]
      exact hfac
    have h2a : ((2 * a : ℤ) : ZMod n) = 0 := by
      rcases hbeq with hb' | hb'
      · have h1 : (a : ZMod n) = t * (a : ZMod n) := by
          rw [hb'] at hab
          exact hab
        have hzero : (1 - t) * (a : ZMod n) = 0 := by
          rw [sub_mul, one_mul, ← h1, sub_self]
        have h2 : (2 : ZMod n) * (a : ZMod n) = 0 := by
          rw [← hfac, mul_assoc, hzero, mul_zero]
        push_cast
        rw [show (2 : ZMod n) * (a : ZMod n) = 0 from h2]
      · have h1 : (a : ZMod n) = -(t * (a : ZMod n)) := by
          rw [hb'] at hab
          push_cast at hab
          rw [show t * (-(a : ZMod n)) = -(t * (a : ZMod n)) from by ring] at hab
          exact hab
        have hzero : (1 + t) * (a : ZMod n) = 0 := by
          have htA : t * (a : ZMod n) = -(a : ZMod n) := by
            have h2 := congrArg (fun u : ZMod n => -u) h1
            rw [show -(-(t * (a : ZMod n))) = t * (a : ZMod n) from by ring] at h2
            exact h2.symm
          rw [add_mul, one_mul, htA]
          exact add_neg_cancel _
        have h2 : (2 : ZMod n) * (a : ZMod n) = 0 := by
          rw [← hfac', mul_assoc, hzero, mul_zero]
        push_cast
        rw [show (2 : ZMod n) * (a : ZMod n) = 0 from h2]
    have hdvd2 : (n : ℤ) ∣ 2 * a := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 * a) n).mp h2a
    obtain ⟨m, hm⟩ := hdvd2
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_pow (by norm_num : 2 ≠ 0)] at ha2n
      omega
    have hkey : a * (2 - a * m) = 0 := by
      have h1 : a ^ 2 * m = (n : ℤ) * m := by rw [ha2n]
      nlinarith [hm, h1]
    have ham : a * m = 2 := by
      rcases mul_eq_zero.mp hkey with h | h
      · exact absurd h ha0
      · omega
    have hdva : a ∣ 2 := ⟨m, ham.symm⟩
    have hle : (a.natAbs : ℤ) ≤ 2 :=
      Int.le_of_dvd (by norm_num) (Int.natAbs_dvd.mpr hdva)
    have h1 : |a| ≤ (2 : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact hle
    have hsq : a ^ 2 ≤ (4 : ℤ) := by nlinarith [abs_le.mp h1]
    have hnle : n ≤ 4 := by omega
    have hn4e : n = 4 := by omega
    exact hn4 (by omega)

/-! ### From a root of `-1` to a positive primitive pair -/

theorem pair_of_root {n : ℕ} (hn : 3 < n) (hn4 : n % 4 ≠ 0) {t : ZMod n} (ht : t * t = -1) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x * x + y * y = n ∧ x.gcd y = 1 ∧
      (x : ZMod n) = t * (y : ZMod n) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨a, b, hab, hne, ha, hb⟩ := exists_short_vec (by omega) t
  have hnorm : a ^ 2 + b ^ 2 = (n : ℤ) := norm_eq_of_root hn hn4 ht hab hne ha hb
  have hcast : ∀ k : ℕ, ((k : ℤ) : ZMod n) = (k : ZMod n) := by
    intro k
    push_cast
    ring
  have hTcast : (((t.val : ℤ)) : ZMod n) = t := by
    rw [hcast t.val, ZMod.natCast_zmod_val]
  have hTa : ((a - (t.val : ℤ) * b : ℤ) : ZMod n) = 0 := by
    have h1 : ((a - (t.val : ℤ) * b : ℤ) : ZMod n)
        = (a : ZMod n) - (((t.val : ℤ)) : ZMod n) * (b : ZMod n) := by
      push_cast
      ring
    rw [h1, hTcast, hab]
    ring
  have hTb : ((b + (t.val : ℤ) * a : ℤ) : ZMod n) = 0 := by
    have h1 : ((b + (t.val : ℤ) * a : ℤ) : ZMod n)
        = (b : ZMod n) + (((t.val : ℤ)) : ZMod n) * (a : ZMod n) := by
      push_cast
      ring
    rw [h1, hTcast, hab]
    have h2 : t * (t * (b : ZMod n)) = -(b : ZMod n) := by
      calc t * (t * (b : ZMod n)) = (t * t) * (b : ZMod n) := by ring
        _ = -(b : ZMod n) := by rw [ht]; ring
    rw [h2]
    ring
  obtain ⟨α, hα⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - (t.val : ℤ) * b) n).mp hTa
  obtain ⟨β, hβ⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (b + (t.val : ℤ) * a) n).mp hTb
  have hbez : α * a + β * b = 1 := by
    have hn0 : (n : ℤ) ≠ 0 := by omega
    have hmul : (n : ℤ) * (α * a + β * b) = (n : ℤ) := by
      calc (n : ℤ) * (α * a + β * b)
          = a * ((n : ℤ) * α) + b * ((n : ℤ) * β) := by ring
        _ = a * (a - (t.val : ℤ) * b) + b * (b + (t.val : ℤ) * a) := by rw [← hα, ← hβ]
        _ = a ^ 2 + b ^ 2 := by ring
        _ = (n : ℤ) := hnorm
    exact mul_left_cancel₀ hn0 (by rw [hmul, mul_one])
  have hgcd_int : Int.gcd a b = 1 := by
    have hd : ((Int.gcd a b : ℕ) : ℤ) ∣ 1 := by
      have h := dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) α)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) β)
      rwa [hbez] at h
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp hd)
  have hgcd : a.natAbs.gcd b.natAbs = 1 := by
    rw [← Int.gcd_eq_natAbs, hgcd_int]
  have hsign : ∀ k : ℤ, (k : ZMod n) = ((k.natAbs : ℕ) : ZMod n) ∨
      (k : ZMod n) = -(((k.natAbs : ℕ) : ZMod n)) := by
    intro k
    have hc : (((k.natAbs : ℤ)) : ZMod n) = ((k.natAbs : ℕ) : ZMod n) := hcast k.natAbs
    rcases Int.natAbs_eq k with h | h
    · left
      have h1 : (k : ZMod n) = (((k.natAbs : ℤ)) : ZMod n) := congrArg (fun z : ℤ => (z : ZMod n)) h
      rw [h1, hc]
    · right
      have h1 : (k : ZMod n) = (((-(k.natAbs : ℤ)) : ℤ) : ZMod n) :=
        congrArg (fun z : ℤ => (z : ZMod n)) h
      have hneg : (((-(k.natAbs : ℤ)) : ℤ) : ZMod n) = -((((k.natAbs : ℤ)) : ZMod n)) := by
        push_cast
        ring
      rw [h1, hneg, hc]
  have hmulneg : ∀ (u : ZMod n), t * (-u) = -(t * u) := by
    intro u
    ring
  have hpair : (((a.natAbs : ℕ) : ZMod n) = t * ((b.natAbs : ℕ) : ZMod n)) ∨
      (((b.natAbs : ℕ) : ZMod n) = t * ((a.natAbs : ℕ) : ZMod n)) := by
    rcases hsign a with ha' | ha' <;> rcases hsign b with hb' | hb'
    · left
      rw [ha', hb'] at hab
      exact hab
    · right
      have h1 : ((a.natAbs : ℕ) : ZMod n) = -(t * ((b.natAbs : ℕ) : ZMod n)) := by
        rw [ha', hb'] at hab
        rw [hmulneg] at hab
        exact hab
      have h2 : t * ((a.natAbs : ℕ) : ZMod n) = ((b.natAbs : ℕ) : ZMod n) := by
        rw [h1]
        calc t * (-(t * ((b.natAbs : ℕ) : ZMod n)))
            = -((t * t) * ((b.natAbs : ℕ) : ZMod n)) := by ring
          _ = ((b.natAbs : ℕ) : ZMod n) := by rw [ht]; ring
      exact h2.symm
    · right
      rw [ha', hb'] at hab
      have h1 : ((a.natAbs : ℕ) : ZMod n) = -(t * ((b.natAbs : ℕ) : ZMod n)) :=
        neg_eq_iff_eq_neg.mp hab
      have h2 : t * ((a.natAbs : ℕ) : ZMod n) = ((b.natAbs : ℕ) : ZMod n) := by
        rw [h1]
        calc t * (-(t * ((b.natAbs : ℕ) : ZMod n)))
            = -((t * t) * ((b.natAbs : ℕ) : ZMod n)) := by ring
          _ = ((b.natAbs : ℕ) : ZMod n) := by rw [ht]; ring
      exact h2.symm
    · left
      rw [ha', hb'] at hab
      rw [hmulneg] at hab
      exact neg_inj.mp hab
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hz : (0 : ℕ).gcd b.natAbs = 1 := hgcd
    rw [Nat.gcd_zero_left] at hz
    have hb2 : b ^ 2 = (1 : ℤ) :=
      (Int.natAbs_eq_iff_sq_eq (a := b) (b := (1 : ℤ))).mp (by rw [hz]; rfl)
    have : (n : ℤ) = 1 := by nlinarith [hnorm, hb2]
    omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hz : a.natAbs.gcd 0 = 1 := hgcd
    rw [Nat.gcd_zero_right] at hz
    have ha2 : a ^ 2 = (1 : ℤ) :=
      (Int.natAbs_eq_iff_sq_eq (a := a) (b := (1 : ℤ))).mp (by rw [hz]; rfl)
    have : (n : ℤ) = 1 := by nlinarith [hnorm, ha2]
    omega
  have hposa : 0 < a.natAbs := Int.natAbs_pos.mpr ha0
  have hposb : 0 < b.natAbs := Int.natAbs_pos.mpr hb0
  have hsq : ∀ k : ℤ, ((k.natAbs : ℕ) : ℤ) ^ 2 = k ^ 2 := by
    intro k
    have h1 : ((k.natAbs : ℕ) : ℤ) = |k| := Int.natCast_natAbs k
    rw [h1, sq_abs]
  rcases hpair with hp | hp
  · refine ⟨a.natAbs, b.natAbs, hposa, hposb, ?_, hgcd, hp⟩
    have hk : ((a.natAbs * a.natAbs + b.natAbs * b.natAbs : ℕ) : ℤ) = (n : ℤ) := by
      push_cast
      have e1 : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
      have e2 : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
      rw [e1, e2]
      exact hnorm
    exact_mod_cast hk
  · refine ⟨b.natAbs, a.natAbs, hposb, hposa, ?_, ?_, hp⟩
    · have hk : ((b.natAbs * b.natAbs + a.natAbs * a.natAbs : ℕ) : ℤ) = (n : ℤ) := by
        push_cast
        have e1 : |a| * |a| = a ^ 2 := by rw [← sq, sq_abs]
        have e2 : |b| * |b| = b ^ 2 := by rw [← sq, sq_abs]
        rw [e1, e2]
        nlinarith [hnorm]
      exact_mod_cast hk
    · rw [Nat.gcd_comm]
      exact hgcd
/-! ### Positive primitive pairs versus the plane index set -/

/-- Positive primitive ordered pairs of two squares summing to `n`. -/
abbrev primPair (n : ℕ) : Type :=
  {p : ℕ × ℕ // 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = n ∧ p.1.gcd p.2 = 1}

/-- The index set whose cardinality `plane` multiplies by four. -/
def planeIndex (n : ℕ) : Finset ℕ :=
  (range (Nat.sqrt n + 1)).filter fun x =>
    let y := Nat.sqrt (n - x ^ 2)
    0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n ∧ x.gcd y = 1

lemma plane_eq_planeIndex (n : ℕ) : plane n = 4 * (planeIndex n).card := rfl

lemma sqrt_sub_sq {n x y : ℕ} (h : x ^ 2 + y ^ 2 = n) : Nat.sqrt (n - x ^ 2) = y := by
  have hx : x ^ 2 ≤ n := by omega
  have hy : n - x ^ 2 = y ^ 2 := by omega
  rw [hy, Nat.sqrt_eq']

lemma mem_planeIndex {n x : ℕ} :
    x ∈ planeIndex n ↔ 0 < x ∧ 0 < Nat.sqrt (n - x ^ 2) ∧
      x ^ 2 + Nat.sqrt (n - x ^ 2) ^ 2 = n ∧ x.gcd (Nat.sqrt (n - x ^ 2)) = 1 := by
  rw [planeIndex, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h1, h2, h3, h4⟩
    have hxx : x ^ 2 ≤ n := by omega
    have hle : x ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by rw [← sq]; exact hxx)
    omega

/-- The bijection between the plane index set and positive primitive pairs. -/
noncomputable def planeIndexEquiv (n : ℕ) : ↥(planeIndex n) ≃ primPair n where
  toFun x :=
    ⟨(x.1, Nat.sqrt (n - x.1 ^ 2)), mem_planeIndex.mp x.2⟩
  invFun p :=
    ⟨p.1.1, by
      obtain ⟨h1, h2, h3, h4⟩ := p.2
      rw [mem_planeIndex]
      exact ⟨h1, by rw [sqrt_sub_sq h3]; exact h2, by rw [sqrt_sub_sq h3]; exact h3,
        by rw [sqrt_sub_sq h3]; exact h4⟩⟩
  left_inv x := Subtype.ext rfl
  right_inv p := by
    obtain ⟨h1, h2, h3, h4⟩ := p.2
    refine Subtype.ext (Prod.ext rfl ?_)
    show Nat.sqrt (n - p.1.1 ^ 2) = p.1.2
    exact sqrt_sub_sq h3

/-! ### A primitive pair owns an invertible second coordinate -/

lemma coprime_of_primPair {n x y : ℕ} (hxy : x.gcd y = 1) (h : x ^ 2 + y ^ 2 = n) :
    y.Coprime n := by
  rw [sq, sq] at h
  have hc : y.Coprime x := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
    exact hxy
  have h1 : y.gcd n ∣ y * y := dvd_mul_of_dvd_left (Nat.gcd_dvd_left y n) y
  have h2 : y.gcd n ∣ x * x + y * y := h ▸ Nat.gcd_dvd_right y n
  have hgx : y.gcd n ∣ x * x := (Nat.dvd_add_iff_left h1).mpr h2
  have hgcx : (y.gcd n).Coprime x := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left y n) hc
  have hdvd : y.gcd n ∣ x := hgcx.dvd_of_dvd_mul_right hgx
  have h1 : y.gcd n ∣ 1 := hxy ▸ Nat.dvd_gcd hdvd (Nat.gcd_dvd_left y n)
  exact Nat.dvd_one.mp h1

/-! ### From a positive primitive pair to a root of `-1` -/

lemma root_of_primPair {n x y : ℕ} (hyc : y.Coprime n) (h : x ^ 2 + y ^ 2 = n) :
    let u : (ZMod n)ˣ := ZMod.unitOfCoprime y hyc
    ((x : ZMod n) * ↑u⁻¹) * ((x : ZMod n) * ↑u⁻¹) = -1 := by
  intro u
  rw [sq, sq] at h
  have hcast : ((x * x + y * y : ℕ) : ZMod n) = 0 := by rw [h, ZMod.natCast_self]
  push_cast at hcast
  have h1 : (x : ZMod n) * (x : ZMod n) = -((y : ZMod n) * (y : ZMod n)) := by
    linear_combination hcast
  have huy : ((u : ZMod n)) = (y : ZMod n) := ZMod.coe_unitOfCoprime y hyc
  have hkey : ((↑u⁻¹ : ZMod n) * (↑u⁻¹ : ZMod n)) * ((y : ZMod n) * (y : ZMod n)) = 1 := by
    have e : (↑u⁻¹ : ZMod n) * ((u : ZMod n)) = 1 := Units.inv_mul u
    calc (↑u⁻¹ * ↑u⁻¹) * ((y : ZMod n) * (y : ZMod n))
        = ((↑u⁻¹) * ((u : ZMod n))) * ((↑u⁻¹) * ((u : ZMod n))) := by rw [huy]; ring
      _ = 1 := by rw [e]; ring
  have hu : IsUnit (y : ZMod n) := (ZMod.isUnit_iff_coprime y n).mpr hyc
  have hyy : IsUnit ((y : ZMod n) * (y : ZMod n)) := hu.mul hu
  refine hyy.mul_right_cancel ?_
  calc ((x : ZMod n) * ↑u⁻¹) * ((x : ZMod n) * ↑u⁻¹) * ((y : ZMod n) * (y : ZMod n))
      = ((x : ZMod n) * (x : ZMod n)) *
          ((↑u⁻¹ * ↑u⁻¹) * ((y : ZMod n) * (y : ZMod n))) := by ring
    _ = ((x : ZMod n) * (x : ZMod n)) * 1 := by rw [hkey]
    _ = -((y : ZMod n) * (y : ZMod n)) := by rw [h1]; ring
    _ = -1 * ((y : ZMod n) * (y : ZMod n)) := by ring

/-- The map from positive primitive pairs to roots of `-1` modulo `n`. -/
noncomputable def pairToRoot (n : ℕ) (p : primPair n) : {t : ZMod n // t * t = -1} :=
  ⟨(p.1.1 : ZMod n) * ↑(ZMod.unitOfCoprime p.1.2
      (coprime_of_primPair p.2.2.2.2 p.2.2.2.1))⁻¹,
    root_of_primPair (coprime_of_primPair p.2.2.2.2 p.2.2.2.1) p.2.2.2.1⟩

lemma pairToRoot_fst (n : ℕ) (p : primPair n) :
    (pairToRoot n p).1 =
      (p.1.1 : ZMod n) * ↑(ZMod.unitOfCoprime p.1.2
        (coprime_of_primPair p.2.2.2.2 p.2.2.2.1))⁻¹ := rfl

lemma pairToRoot_mul (n : ℕ) (p : primPair n) :
    (pairToRoot n p).1 * (p.1.2 : ZMod n) = (p.1.1 : ZMod n) := by
  have huy : ((ZMod.unitOfCoprime p.1.2 (coprime_of_primPair p.2.2.2.2 p.2.2.2.1) : (ZMod n)ˣ) :
      ZMod n) = (p.1.2 : ZMod n) := ZMod.coe_unitOfCoprime p.1.2 _
  rw [pairToRoot_fst, ← huy, mul_assoc, Units.inv_mul, mul_one]

/-! ### The two directions are mutually inverse in the sense of cardinality -/

theorem pairToRoot_injective (n : ℕ) (hn : 3 < n) (hn4 : n % 4 ≠ 0) :
    Function.Injective (pairToRoot n) := by
  intro p q heq
  have e1 := pairToRoot_mul n p
  have e2 := pairToRoot_mul n q
  have ht : (pairToRoot n p).1 = (pairToRoot n q).1 := congrArg Subtype.val heq
  obtain ⟨⟨x, y⟩, hx, hy, hsq, hg⟩ := p
  obtain ⟨⟨x', y'⟩, hx', hy', hsq', hg'⟩ := q
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hsq0 : x ^ 2 + y ^ 2 = n := hsq
  have hg0 : x.gcd y = 1 := hg
  have hx0' : 0 < x' := hx'
  have hy0' : 0 < y' := hy'
  have hsq0' : x' ^ 2 + y' ^ 2 = n := hsq'
  have hg0' : x'.gcd y' = 1 := hg'

  have hmain : (x : ZMod n) * (y' : ZMod n) = (x' : ZMod n) * (y : ZMod n) := by
    rw [← e1, ← e2, ht]
    ring
  -- the integer cross difference is divisible by `n`
  set d : ℤ := (x : ℤ) * (y' : ℤ) - (x' : ℤ) * (y : ℤ) with hd
  have hdvd : (n : ℤ) ∣ d := by
    have hzero : (((x : ℤ) * (y' : ℤ) - (x' : ℤ) * (y : ℤ) : ℤ) : ZMod n) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hmain
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ n).mp hzero
  -- the Lagrange identity bounds it below `n`
  have hnorm : d ^ 2 + ((x : ℤ) * (x' : ℤ) + (y : ℤ) * (y' : ℤ)) ^ 2 = (n : ℤ) ^ 2 := by
    have h1 : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = (n : ℤ) := by
      have hc : (((x ^ 2 + y ^ 2 : ℕ)) : ℤ) = ((n : ℕ) : ℤ) := by exact_mod_cast hsq
      push_cast at hc
      exact hc
    have h2 : (x' : ℤ) ^ 2 + (y' : ℤ) ^ 2 = (n : ℤ) := by
      have hc : (((x' ^ 2 + y' ^ 2 : ℕ)) : ℤ) = ((n : ℕ) : ℤ) := by exact_mod_cast hsq'
      push_cast at hc
      exact hc
    have key : ((x : ℤ) * (y' : ℤ) - (x' : ℤ) * (y : ℤ)) ^ 2 +
        ((x : ℤ) * (x' : ℤ) + (y : ℤ) * (y' : ℤ)) ^ 2 =
        ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) * ((x' : ℤ) ^ 2 + (y' : ℤ) ^ 2) := by ring
    rw [h1, h2] at key
    rw [hd]
    rw [key]
    ring
  have he : (0 : ℤ) < (x : ℤ) * (x' : ℤ) + (y : ℤ) * (y' : ℤ) := by
    have hx1 : (1 : ℤ) ≤ (x : ℤ) := by exact_mod_cast hx
    have hx1' : (1 : ℤ) ≤ (x' : ℤ) := by exact_mod_cast hx'
    have hy1 : (1 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
    have hy1' : (1 : ℤ) ≤ (y' : ℤ) := by exact_mod_cast hy'
    have hxx' : (1 : ℤ) * 1 ≤ (x : ℤ) * (x' : ℤ) :=
      mul_le_mul hx1 hx1' (by norm_num) (by linarith)
    have hyy' : (1 : ℤ) * 1 ≤ (y : ℤ) * (y' : ℤ) :=
      mul_le_mul hy1 hy1' (by norm_num) (by linarith)
    nlinarith
  have hd0 : d = 0 := by
    have hlt : d ^ 2 < (n : ℤ) ^ 2 := by nlinarith
    have hdabs : |d| < (n : ℤ) := abs_lt_of_sq_lt_sq hlt (Nat.cast_nonneg n)
    obtain ⟨m, hm⟩ := hdvd
    have hnpos : (0 : ℤ) < (n : ℤ) := by omega
    have hmabs : |m| < 1 := by
      have habs : |d| = (n : ℤ) * |m| := by rw [hm, abs_mul, abs_of_pos hnpos]
      nlinarith
    rw [hm, Int.abs_lt_one_iff.mp hmabs, mul_zero]
  -- cross multiplication forces the pairs to agree
  have hcross : x * y' = x' * y := by
    have hz : (x : ℤ) * (y' : ℤ) - (x' : ℤ) * (y : ℤ) = 0 := by rw [← hd]; exact hd0
    have hz' : (x : ℤ) * (y' : ℤ) = (x' : ℤ) * (y : ℤ) := by linarith
    exact_mod_cast hz'
  have hxx : x = x' := by
    have hcx : x.Coprime y := Nat.coprime_iff_gcd_eq_one.mpr hg0
    have hcx' : x'.Coprime y' := Nat.coprime_iff_gcd_eq_one.mpr hg0'
    have hd1 : x ∣ x' * y := ⟨y', hcross.symm⟩
    have hd2 : x' ∣ x * y' := ⟨y, hcross⟩
    exact Nat.dvd_antisymm (hcx.dvd_of_dvd_mul_right hd1) (hcx'.dvd_of_dvd_mul_right hd2)
  have hyy : y = y' := by
    rw [← hxx] at hcross
    exact (Nat.mul_left_cancel hx0 hcross).symm
  exact Subtype.ext (Prod.ext hxx hyy)

theorem pairToRoot_surjective (n : ℕ) (hn : 3 < n) (hn4 : n % 4 ≠ 0) :
    Function.Surjective (pairToRoot n) := by
  rintro ⟨t, ht⟩
  obtain ⟨x, y, hx, hy, hsq, hg, hroot⟩ := pair_of_root hn hn4 ht
  have hsq2 : x ^ 2 + y ^ 2 = n := by rw [sq, sq]; exact hsq
  refine ⟨⟨(x, y), ⟨hx, hy, hsq2, hg⟩⟩, ?_⟩
  refine Subtype.ext ?_
  have huy : ((ZMod.unitOfCoprime y (coprime_of_primPair hg hsq2) : (ZMod n)ˣ) : ZMod n) =
      (y : ZMod n) := ZMod.coe_unitOfCoprime y _
  rw [pairToRoot_fst]
  calc (x : ZMod n) * ↑(ZMod.unitOfCoprime y (coprime_of_primPair hg hsq2))⁻¹
      = (t * (y : ZMod n)) * ↑(ZMod.unitOfCoprime y (coprime_of_primPair hg hsq2))⁻¹ := by
        rw [hroot]
    _ = t * (((ZMod.unitOfCoprime y (coprime_of_primPair hg hsq2) : (ZMod n)ˣ) : ZMod n) *
          ↑(ZMod.unitOfCoprime y (coprime_of_primPair hg hsq2))⁻¹) := by rw [← huy]; ring
    _ = t * 1 := by rw [Units.mul_inv]
    _ = t := by ring

/-- Cardinality of the positive primitive pairs equals the root count. -/
theorem card_primPair (n : ℕ) (hn : 3 < n) (hn4 : n % 4 ≠ 0) :
    Nat.card (primPair n) = rootCount n := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fintype (primPair n) := Fintype.ofEquiv ↥(planeIndex n) (planeIndexEquiv n)
  rw [rootCount]
  have h1 : Fintype.card (primPair n) ≤ Fintype.card {t : ZMod n // t * t = -1} :=
    Fintype.card_le_of_injective (pairToRoot n) (pairToRoot_injective n hn hn4)
  have h2 : Fintype.card {t : ZMod n // t * t = -1} ≤ Fintype.card (primPair n) :=
    Fintype.card_le_of_surjective (pairToRoot n) (pairToRoot_surjective n hn hn4)
  have e1 : Nat.card (primPair n) = Fintype.card (primPair n) := Nat.card_eq_fintype_card
  have e2 : Nat.card {t : ZMod n // t * t = -1} =
      Fintype.card {t : ZMod n // t * t = -1} := Nat.card_eq_fintype_card
  omega

theorem plane_eq_four_mul_rootCount (n : ℕ) (hn : 3 < n) (hn4 : n % 4 ≠ 0) :
    plane n = 4 * rootCount n := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  haveI : Fintype (primPair n) := Fintype.ofEquiv ↥(planeIndex n) (planeIndexEquiv n)
  rw [plane_eq_planeIndex]
  have h1 : (planeIndex n).card = Nat.card (primPair n) := by
    rw [← Fintype.card_coe (planeIndex n), Fintype.card_congr (planeIndexEquiv n),
      Nat.card_eq_fintype_card]
  rw [h1, card_primPair n hn hn4]

/-! ### The exact primitive plane count -/

theorem plane_count (n : ℕ) (hn : 3 < n) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    plane n = 0 ∨ plane n = 4 * 2 ^ (oddPrimes n) := by
  have hn4 : n % 4 ≠ 0 := by omega
  have hmul := plane_eq_four_mul_rootCount n hn hn4
  rcases rootCount_main n h4 with h | h
  · left
    rw [hmul, h, mul_zero]
  · right
    rw [hmul, h]
    rfl

end OMA.A223732ClassBounds

/-! ## The `zreps` decomposition and the H3 conclusion -/

namespace OMA.R2H3Zero

/-- The reduction's private `zeroReps` (`OMAReductions/R_oeis_a223732_R2.lean:11`),
restated as a public definition: coprime primitive representations of `n` as a sum
of three squares, at least one coordinate of which vanishes. -/
def zreps (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧
      Nat.gcd t.1.natAbs (Nat.gcd t.2.1.natAbs t.2.2.natAbs) = 1) ∧
    (t.1 = 0 ∨ t.2.1 = 0 ∨ t.2.2 = 0)}

/-- Ordered signed primitive two-square representations of `n`: `4` times the number
of positive primitive pairs `(x, y)` with `x ^ 2 + y ^ 2 = n`. -/
def plane (n : ℕ) : ℕ :=
  4 * ((Finset.range (Nat.sqrt n + 1)).filter fun x =>
    let y := Nat.sqrt (n - x ^ 2)
    0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = n ∧ x.gcd y = 1).card

/-- `plane` is definitionally four times the positive primitive pair index set. -/
lemma plane_eq_four_mul (n : ℕ) :
    plane n = 4 * (OMA.A223732ClassBounds.planeIndex n).card := rfl

/-- Positive ordered primitive pairs of squares summing to `n`. -/
def pp (n : ℕ) : Set (ℕ × ℕ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = n ∧ p.1.gcd p.2 = 1}

/-- Signed primitive pairs of squares summing to `n` with both coordinates nonzero. -/
def sp (n : ℕ) : Set (ℤ × ℤ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 = (n : ℤ) ∧ p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
    Nat.gcd p.1.natAbs p.2.natAbs = 1}

/-- The slice of `zreps n` with vanishing first coordinate. -/
def Z0 (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | t.1 = 0 ∧ t.2.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧ t.2.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
    Nat.gcd t.2.1.natAbs t.2.2.natAbs = 1}

/-- The slice of `zreps n` with vanishing second coordinate. -/
def Z1 (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | t.2.1 = 0 ∧ t.1 ^ 2 + t.2.2 ^ 2 = (n : ℤ) ∧ t.1 ≠ 0 ∧ t.2.2 ≠ 0 ∧
    Nat.gcd t.1.natAbs t.2.2.natAbs = 1}

/-- The slice of `zreps n` with vanishing third coordinate. -/
def Z2 (n : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t | t.2.2 = 0 ∧ t.1 ^ 2 + t.2.1 ^ 2 = (n : ℤ) ∧ t.1 ≠ 0 ∧ t.2.1 ≠ 0 ∧
    Nat.gcd t.1.natAbs t.2.1.natAbs = 1}

/-! ### Two nonzero coordinates

For `n > 3` a primitive pair of squares summing to `n` cannot have a zero
coordinate: `x = 0` with `gcd x y = 1` forces `y = ±1`, hence `n = 1`. -/

lemma coord_ne_zero {n : ℕ} (hn : 3 < n) {a b : ℤ} (h : a ^ 2 + b ^ 2 = (n : ℤ))
    (hg : Nat.gcd a.natAbs b.natAbs = 1) : a ≠ 0 ∧ b ≠ 0 := by
  have key : ∀ c d : ℤ, c ^ 2 + d ^ 2 = (n : ℤ) → Nat.gcd c.natAbs d.natAbs = 1 →
      c ≠ 0 := by
    intro c d hcd hgcd hc
    rw [hc] at hcd hgcd
    simp at hcd hgcd
    have hd1 : d ^ 2 = (1 : ℤ) := by
      rw [show d ^ 2 = ((d.natAbs : ℤ)) ^ 2 by rw [Int.natAbs_sq], hgcd]
      norm_num
    have hn1 : (n : ℤ) = 1 := by rw [← hcd]; exact hd1
    have hn1' : n = 1 := by exact_mod_cast hn1
    omega
  exact ⟨key a b h hg, key b a (by rw [add_comm]; exact h) (by rw [Nat.gcd_comm]; exact hg)⟩

/-! ### `zreps` as a disjoint union of the three slices -/

lemma zreps_eq_union {n : ℕ} (hn : 3 < n) : zreps n = Z0 n ∪ (Z1 n ∪ Z2 n) := by
  ext t
  rcases t with ⟨a, b, c⟩
  simp only [zreps, Z0, Z1, Z2, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hsum, hg⟩, h | h | h⟩
    · simp [h] at hsum hg
      have hnn := coord_ne_zero hn hsum hg
      exact Or.inl ⟨h, hsum, hnn.1, hnn.2, hg⟩
    · simp [h] at hsum hg
      have hnn := coord_ne_zero hn hsum hg
      exact Or.inr (Or.inl ⟨h, hsum, hnn.1, hnn.2, hg⟩)
    · simp [h] at hsum hg
      have hnn := coord_ne_zero hn hsum hg
      exact Or.inr (Or.inr ⟨h, hsum, hnn.1, hnn.2, hg⟩)
  · rintro (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · exact ⟨⟨by rw [h1]; simpa using h2, by rw [h1]; simpa using h5⟩, Or.inl h1⟩
    · exact ⟨⟨by rw [h1]; simpa using h2, by rw [h1]; simpa using h5⟩,
        Or.inr (Or.inl h1)⟩
    · exact ⟨⟨by rw [h1]; simpa using h2, by rw [h1]; simpa using h5⟩,
        Or.inr (Or.inr h1)⟩

lemma Z0_disjoint_Z1Z2 (n : ℕ) : Disjoint (Z0 n) (Z1 n ∪ Z2 n) := by
  rw [Set.disjoint_left]
  intro t ht htu
  simp only [Z0, Z1, Z2, Set.mem_setOf_eq, Set.mem_union] at ht htu
  obtain ⟨-, -, hb, hc, -⟩ := ht
  rcases htu with h | h
  · exact hb h.1
  · exact hc h.1

lemma Z1_disjoint_Z2 (n : ℕ) : Disjoint (Z1 n) (Z2 n) := by
  rw [Set.disjoint_left]
  intro t ht htu
  simp only [Z1, Z2, Set.mem_setOf_eq] at ht htu
  obtain ⟨-, -, -, hc, -⟩ := ht
  exact hc htu.1

/-! ### Each slice is a copy of the signed primitive two-square representations -/

lemma Z0_encard (n : ℕ) : (Z0 n).encard = (sp n).encard := by
  have hb : Set.BijOn (fun t : ℤ × ℤ × ℤ => (t.2.1, t.2.2)) (Z0 n) (sp n) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c⟩ ht
      simp only [Z0, Set.mem_setOf_eq] at ht
      exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
      simp only [Z0, Set.mem_setOf_eq] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hb, hc⟩ := heq
      rw [h₁.1, h₂.1, hb, hc]
    · rintro ⟨a, b⟩ ht
      simp only [sp, Set.mem_setOf_eq] at ht
      exact ⟨(0, a, b),
        ⟨rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩, rfl⟩
  exact Set.encard_congr hb.equiv

lemma Z1_encard (n : ℕ) : (Z1 n).encard = (sp n).encard := by
  have hb : Set.BijOn (fun t : ℤ × ℤ × ℤ => (t.1, t.2.2)) (Z1 n) (sp n) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c⟩ ht
      simp only [Z1, Set.mem_setOf_eq] at ht
      exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
      simp only [Z1, Set.mem_setOf_eq] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      obtain ⟨ha, hc⟩ := heq
      rw [h₁.1, h₂.1, ha, hc]
    · rintro ⟨a, b⟩ ht
      simp only [sp, Set.mem_setOf_eq] at ht
      exact ⟨(a, 0, b), ⟨rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩, rfl⟩
  exact Set.encard_congr hb.equiv

lemma Z2_encard (n : ℕ) : (Z2 n).encard = (sp n).encard := by
  have hb : Set.BijOn (fun t : ℤ × ℤ × ℤ => (t.1, t.2.1)) (Z2 n) (sp n) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b, c⟩ ht
      simp only [Z2, Set.mem_setOf_eq] at ht
      exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
    · rintro ⟨a₁, b₁, c₁⟩ h₁ ⟨a₂, b₂, c₂⟩ h₂ heq
      simp only [Z2, Set.mem_setOf_eq] at h₁ h₂
      simp only [Prod.mk.injEq] at heq
      obtain ⟨ha, hb⟩ := heq
      rw [h₁.1, h₂.1, ha, hb]
    · rintro ⟨a, b⟩ ht
      simp only [sp, Set.mem_setOf_eq] at ht
      exact ⟨(a, b, 0), ⟨rfl, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩, rfl⟩
  exact Set.encard_congr hb.equiv

/-! ### Signs: four signed pairs over each positive one -/

lemma int_eq_of_natAbs_eq_of_neg {a c : ℤ} (h : a.natAbs = c.natAbs) (hs : a < 0 ↔ c < 0) :
    a = c := by
  rcases lt_or_ge a 0 with ha | ha
  · have hc : c < 0 := hs.mp ha
    have e1 : ((a.natAbs : ℤ)) = -a := Int.ofNat_natAbs_of_nonpos ha.le
    have e2 : ((c.natAbs : ℤ)) = -c := Int.ofNat_natAbs_of_nonpos hc.le
    have e3 : ((a.natAbs : ℤ)) = ((c.natAbs : ℤ)) := by exact_mod_cast h
    linarith
  · have hc : 0 ≤ c := by
      by_contra hcc
      have hcl : c < 0 := by omega
      exact absurd (hs.mpr hcl) (by omega)
    have e1 : ((a.natAbs : ℤ)) = a := Int.natAbs_of_nonneg ha
    have e2 : ((c.natAbs : ℤ)) = c := Int.natAbs_of_nonneg hc
    have e3 : ((a.natAbs : ℤ)) = ((c.natAbs : ℤ)) := by exact_mod_cast h
    linarith

lemma sp_encard (n : ℕ) : (sp n).encard = (pp n).encard * 4 := by
  have hb : Set.BijOn (fun p : ℤ × ℤ =>
      ((p.1.natAbs, p.2.natAbs), (decide (p.1 < 0), decide (p.2 < 0))))
      (sp n) (pp n ×ˢ (Set.univ : Set (Bool × Bool))) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨a, b⟩ ht
      simp only [sp, Set.mem_setOf_eq] at ht
      refine Set.mem_prod.mpr ⟨⟨Int.natAbs_pos.mpr ht.2.1, Int.natAbs_pos.mpr ht.2.2.1,
        ?_, ht.2.2.2⟩, Set.mem_univ _⟩
      have hcast : ((a.natAbs ^ 2 : ℕ) : ℤ) + ((b.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        rw [Nat.cast_pow, Nat.cast_pow, Int.natAbs_sq, Int.natAbs_sq]
        exact ht.1
      have hfin : a.natAbs ^ 2 + b.natAbs ^ 2 = n := by exact_mod_cast hcast
      exact hfin
    · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [sp, Set.mem_setOf_eq] at h₁
      have hx : a₁.natAbs = a₂.natAbs := congrArg (fun z => z.1.1) heq
      have hy : b₁.natAbs = b₂.natAbs := congrArg (fun z => z.1.2) heq
      have hs1 : decide (a₁ < 0) = decide (a₂ < 0) := congrArg (fun z => z.2.1) heq
      have hs2 : decide (b₁ < 0) = decide (b₂ < 0) := congrArg (fun z => z.2.2) heq
      have hiff1 : a₁ < 0 ↔ a₂ < 0 := by
        by_cases h : a₁ < 0 <;> by_cases h' : a₂ < 0 <;>
          simp [h, h'] at hs1 ⊢
      have hiff2 : b₁ < 0 ↔ b₂ < 0 := by
        by_cases h : b₁ < 0 <;> by_cases h' : b₂ < 0 <;>
          simp [h, h'] at hs2 ⊢
      have ha : a₁ = a₂ := int_eq_of_natAbs_eq_of_neg hx hiff1
      have hb' : b₁ = b₂ := int_eq_of_natAbs_eq_of_neg hy hiff2
      rw [ha, hb']
    · rintro ⟨⟨x, y⟩, ⟨s, t⟩⟩ ht
      simp only [pp, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true] at ht
      obtain ⟨h1, h2, h3, h4⟩ := ht
      have hxpos : (0 : ℤ) < (x : ℤ) := by exact_mod_cast h1
      have hc : ((x : ℤ)) ^ 2 + ((y : ℤ)) ^ 2 = (n : ℤ) := by
        have h' : ((x ^ 2 + y ^ 2 : ℕ) : ℤ) = (n : ℤ) := by rw [h3]
        push_cast at h'
        exact h'
      have hxne : (cond s (-(x : ℤ)) (x : ℤ)) ≠ 0 := by
        cases s <;> simp only [cond_false, cond_true] <;> omega
      have hyne : (cond t (-(y : ℤ)) (y : ℤ)) ≠ 0 := by
        cases t <;> simp only [cond_false, cond_true] <;> omega
      have hxa : (cond s (-(x : ℤ)) (x : ℤ)).natAbs = x := by
        cases s <;> simp
      have hya : (cond t (-(y : ℤ)) (y : ℤ)).natAbs = y := by
        cases t <;> simp
      have hxs : decide ((cond s (-(x : ℤ)) (x : ℤ)) < 0) = s := by
        cases s <;> simp only [cond_false, cond_true]
        · simp only [decide_eq_false_iff_not, not_lt]; omega
        · simp only [decide_eq_true_eq]; omega
      have hys : decide ((cond t (-(y : ℤ)) (y : ℤ)) < 0) = t := by
        cases t <;> simp only [cond_false, cond_true]
        · simp only [decide_eq_false_iff_not, not_lt]; omega
        · simp only [decide_eq_true_eq]; omega
      refine ⟨(cond s (-(x : ℤ)) (x : ℤ), cond t (-(y : ℤ)) (y : ℤ)), ⟨?_, hxne, hyne, ?_⟩,
        ?_⟩
      · cases s <;> cases t <;> simp only [cond_false, cond_true] <;> linear_combination hc
      · rw [hxa, hya]
        exact h4
      · simp only [hxa, hya, hxs, hys]
  rw [Set.encard_congr hb.equiv, Set.encard_prod, Set.encard_univ, ENat.card_prod,
    ENat.card_eq_coe_fintype_card, Fintype.card_bool]
  push_cast
  ring

/-! ### Positive pairs versus the `plane` index set -/

lemma pp_encard (n : ℕ) :
    (pp n).encard = ((OMA.A223732ClassBounds.planeIndex n).card : ℕ∞) := by
  have hb : Set.BijOn (fun p : ℕ × ℕ => p.1) (pp n)
      (↑(OMA.A223732ClassBounds.planeIndex n) : Set ℕ) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩ ht
      simp only [pp, Set.mem_setOf_eq] at ht
      obtain ⟨h1, h2, h3, h4⟩ := ht
      simp only [Finset.mem_coe, OMA.A223732ClassBounds.mem_planeIndex]
      rw [OMA.A223732ClassBounds.sqrt_sub_sq h3]
      exact ⟨h1, h2, h3, h4⟩
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
      simp only [pp, Set.mem_setOf_eq] at h₁ h₂
      obtain ⟨-, -, h3₁, -⟩ := h₁
      obtain ⟨-, -, h3₂, -⟩ := h₂
      obtain rfl : x₁ = x₂ := heq
      have e1 : y₁ = Nat.sqrt (n - x₁ ^ 2) := (OMA.A223732ClassBounds.sqrt_sub_sq h3₁).symm
      have e2 : y₂ = Nat.sqrt (n - x₁ ^ 2) := (OMA.A223732ClassBounds.sqrt_sub_sq h3₂).symm
      rw [e1, e2]
    · rintro x hx
      simp only [Finset.mem_coe, OMA.A223732ClassBounds.mem_planeIndex] at hx
      obtain ⟨h1, h2, h3, h4⟩ := hx
      exact ⟨(x, Nat.sqrt (n - x ^ 2)), ⟨h1, h2, h3, h4⟩, rfl⟩
  rw [Set.encard_congr hb.equiv, Set.encard_coe_eq_coe_finsetCard]

/-- **The zero representations are three planes**: for `n > 3` the number of zero
primitive three-square representations is three times the ordered signed primitive
two-square count of `n`. -/
theorem zreps_encard_eq_three_plane (n : ℕ) (hn : 3 < n) :
    (zreps n).encard = (3 * plane n : ℕ∞) := by
  rw [zreps_eq_union hn, Set.encard_union_eq (Z0_disjoint_Z1Z2 n),
    Set.encard_union_eq (Z1_disjoint_Z2 n)]
  have hZ0 : (Z0 n).encard = ((OMA.A223732ClassBounds.planeIndex n).card : ℕ∞) * 4 := by
    rw [Z0_encard n, sp_encard n, pp_encard n]
  have hZ1 : (Z1 n).encard = ((OMA.A223732ClassBounds.planeIndex n).card : ℕ∞) * 4 := by
    rw [Z1_encard n, sp_encard n, pp_encard n]
  have hZ2 : (Z2 n).encard = ((OMA.A223732ClassBounds.planeIndex n).card : ℕ∞) * 4 := by
    rw [Z2_encard n, sp_encard n, pp_encard n]
  rw [hZ0, hZ1, hZ2, plane_eq_four_mul]
  push_cast
  ring

/-! ### The classical primitive two-square count -/

/-- The primitive two-square count is either zero or `4 * 2 ^ (#odd prime divisors)`;
this is Jacobi's `r₂(n) = 4 (d₁(n) - d₃(n))` (Hardy & Wright, Theorem 278) restricted
to primitive representations, via Möbius inversion.  Derived here from the pasted
`OMA.A223732ClassBounds.plane_count`. -/
theorem plane_zero_or (n : ℕ) (hn : 3 < n) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    plane n = 0 ∨ plane n = 4 * 2 ^ (n.primeFactors.erase 2).card := by
  have hpl : plane n = OMA.A223732ClassBounds.plane n := rfl
  rcases OMA.A223732ClassBounds.plane_count n hn h4 with h | h
  · exact Or.inl (by rw [hpl, h])
  · exact Or.inr (by rw [hpl, h]; simp [OMA.A223732ClassBounds.oddPrimes])

/-- **H3, zero case**: for `3 < n` with `n % 8 ∈ {1, 2, 5, 6}` the zero primitive
three-square count is either `0` or `12 * 2 ^ (#odd prime divisors)`. -/
theorem zero_card (n : ℕ) (hn : 3 < n)
    (h8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    (zreps n).encard = 0 ∨
      (zreps n).encard = (12 * 2 ^ (n.primeFactors.erase 2).card : ℕ∞) := by
  have h4 : n % 4 = 1 ∨ n % 4 = 2 := by
    rcases h8 with h | h | h | h <;> omega
  rw [zreps_encard_eq_three_plane n hn]
  rcases plane_zero_or n hn h4 with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by rw [h]; push_cast; ring)

end OMA.R2H3Zero


/- ===== [PART] genus theory for `genus_hole` =====
   This part is the genus-theory development written for the adjacent step
   `oeis-a223732.R1.H2.R3.H3` (development commit 58bdeb67..., source hash 384b1fee...); it was
   also kernel-checked on its own as a module with sha256 202be27b....  Every declaration it
   introduces is scoped under `namespace OMA.R2H3Genus`, so nothing else in this file is
   shadowed; the handoff lemma is `OMA.R2H3Genus.two_pow_dvd_classes_aux`. -/
namespace OMA.R2H3Genus


/-! ===== begin original module: SpecR2.lean ===== -/

/-!

This file intentionally contains definitions only.  The proofs are split between
`Reduced`, `ClassGroup`, `Ambiguous`, and `Main`.
The mathematical objects are primitive positive-definite integral binary quadratic
forms, proper equivalence by the SL(2,Z) action, and Gauss-reduced representatives.
-/


open Finset

/-- The discriminant `b² - 4ac` of the form `ax² + bxy + cy²`. -/
def discrim (a b c : ℤ) : ℤ := b ^ 2 - 4 * a * c

/-- Primitivity of an integral binary quadratic form. -/
def Primitive (a b c : ℤ) : Prop := Int.gcd (Int.gcd a b) c = 1

/-- Gauss's reducedness inequalities, including the boundary convention. -/
def IsGaussReduced (a b c : ℤ) : Prop :=
  0 < a ∧ discrim a b c < 0 ∧ |b| ≤ a ∧ a ≤ c ∧ ((|b| = a ∨ a = c) → 0 ≤ b)

/-- The SL(2,Z) substitution `(x,y) ↦ (u x + v y, w x + z y)` on a form. -/
def substitute (a b c u v w z : ℤ) : ℤ × ℤ × ℤ :=
  (a * u ^ 2 + b * u * w + c * w ^ 2,
    2 * a * u * v + b * (u * z + v * w) + 2 * c * w * z,
    a * v ^ 2 + b * v * z + c * z ^ 2)

/-- Proper equivalence: two forms differ by a unimodular substitution of determinant one. -/
def proper (f g : ℤ × ℤ × ℤ) : Prop :=
  ∃ u v w z : ℤ, u * z - v * w = 1 ∧
    g = substitute f.1 f.2.1 f.2.2 u v w z

/-- Primitive integral forms of discriminant `D`. -/
def Form (D : ℤ) := {q : ℤ × ℤ × ℤ // 0 < q.1 ∧ discrim q.1 q.2.1 q.2.2 = D ∧
  Primitive q.1 q.2.1 q.2.2}

/-- Primitive Gauss-reduced forms of discriminant `D`. -/
def Reduced (D : ℤ) := {q : ℤ × ℤ × ℤ //
  IsGaussReduced q.1 q.2.1 q.2.2 ∧ discrim q.1 q.2.1 q.2.2 = D ∧
    Primitive q.1 q.2.1 q.2.2}

/-- A finite bounding box for the reduced forms of discriminant `D`.

The bound is deliberately generous; `Reduced` proves that it contains every
reduced form, so this finset is exactly the set of reduced forms. -/
noncomputable def reducedForms (D : ℤ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  let N : ℤ := 4 * D.natAbs + 1
  exact (Finset.Icc (-N) N ×ˢ (Finset.Icc (-N) N ×ˢ Finset.Icc (-N) N)).filter
    (fun q => IsGaussReduced q.1 q.2.1 q.2.2 ∧ discrim q.1 q.2.1 q.2.2 = D ∧
      Primitive q.1 q.2.1 q.2.2)

/-- The number of primitive positive-definite reduced forms of discriminant `D`. -/
noncomputable def gaussClassNumber (D : ℤ) : ℕ := (reducedForms D).card

/-- The primitive reduced forms fixed by the inverse involution on the class group. -/
noncomputable def ambiguousReducedForms (D : ℤ) : Finset (ℤ × ℤ × ℤ) := by
  classical
  exact (reducedForms D).filter (fun q => q.2.1 = 0 ∨ q.2.1 = q.1 ∨ q.1 = q.2.2)

/-- Number of odd prime divisors. -/
def oddPrimes (n : ℕ) : ℕ := (n.primeFactors.erase 2).card

/-- Primitive positive-definite binary quadratic forms of discriminant `-D`, counted
by their reduced representative.  This is definitionally the `classes` body of the
R3.H3 reduction. -/
def classes (D : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (Nat.sqrt (D / 3) + 1),
    ((Finset.range (2 * a + 1)).filter fun i : ℕ =>
      let b : ℤ := (i : ℤ) - a
      let q := (D : ℤ) + b ^ 2
      let c := q / (4 * (a : ℤ))
      0 < a ∧ q % (4 * (a : ℤ)) = 0 ∧ (a : ℤ) ≤ c ∧
        (b.natAbs = a ∨ (a : ℤ) = c → 0 ≤ b) ∧
          a.gcd (b.natAbs.gcd c.natAbs) = 1).card

/-- The predicate in the sum defining `classes`, with the division exposed. -/
def formOK (D a i : ℕ) : Prop :=
  let b : ℤ := (i : ℤ) - a
  let q := (D : ℤ) + b ^ 2
  let c := q / (4 * (a : ℤ))
  0 < a ∧ q % (4 * (a : ℤ)) = 0 ∧ (a : ℤ) ≤ c ∧
    (b.natAbs = a ∨ (a : ℤ) = c → 0 ≤ b) ∧
      a.gcd (b.natAbs.gcd c.natAbs) = 1

instance (D a i : ℕ) : Decidable (formOK D a i) := by unfold formOK; infer_instance

theorem classes_eq_sum (D : ℕ) :
    classes D = ∑ a ∈ range (Nat.sqrt (D / 3) + 1),
      ((range (2 * a + 1)).filter (formOK D a)).card := rfl

/-- The finite set of `(a,i)` pairs indexing the reduced forms in `classes`. -/
def formSet (D : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (range (Nat.sqrt (D / 3) + 1)).sigma (fun a => (range (2 * a + 1)).filter (formOK D a))

theorem formSet_card (D : ℕ) : (formSet D).card = classes D := by
  rw [formSet, Finset.card_sigma, classes_eq_sum]


/-! ===== end original module: SpecR2.lean ===== -/

/-! ===== begin original module: UnitaryDivisors.lean ===== -/

/-!

A divisor `d` of `m` is *unitary* if it is coprime to the complementary divisor `m / d`.
Writing `m = ∏ p ∈ m.primeFactors, p ^ (m.factorization p)`, a divisor is unitary exactly
when, at every prime, it contains either the full power of that prime in `m` or none of it.

Consequently the unitary divisors of `m` are exactly the products
`∏ p ∈ t, p ^ (m.factorization p)` for `t ⊆ m.primeFactors`.  The map `t ↦ blockProd m t`
is injective on subsets of `m.primeFactors` (the exponent of `p` in the product records
whether `p ∈ t`), so the unitary divisors are in bijection with the subsets of
`m.primeFactors`, and their number is `2 ^ #(m.primeFactors)`.

Edge case: `Nat.divisors 0 = ∅` while `Nat.primeFactors 0 = ∅`, so the formula
`#(unitaryDivisors m) = 2 ^ #(m.primeFactors)` needs `m ≠ 0` (at `m = 0` the left side is
`0` but the right side is `1`).  The variant `unitaryDivisors'` below repairs this by
declaring the only unitary divisor of `0` to be `1`; it agrees with `unitaryDivisors` for
`m ≠ 0` and satisfies the formula for *all* `m`.

Everything here is a self-contained proof; no `sorry`, `admit`, `axiom`, `opaque` or
`native_decide` is used.
-/


open Finset

/-- The unitary divisors of `m`: the divisors `d` of `m` that are coprime to `m / d`. -/
def unitaryDivisors (m : ℕ) : Finset ℕ :=
  m.divisors.filter (fun d => Nat.Coprime d (m / d))

/-- The product of the full prime-power blocks of `m` over the primes in `t`,
namely `∏ p ∈ t, p ^ (m.factorization p)`.  For `t ⊆ m.primeFactors` this is a divisor
of `m`, and it is unitary. -/
def blockProd (m : ℕ) (t : Finset ℕ) : ℕ :=
  ∏ p ∈ t, p ^ m.factorization p

section BlockProdLemmas

variable {m : ℕ}

lemma blockProd_ne_zero {t : Finset ℕ} (ht : t ⊆ m.primeFactors) :
    blockProd m t ≠ 0 := by
  rw [blockProd]
  exact Finset.prod_ne_zero_iff.2 fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero

/-- The factorization of a product of full prime-power blocks is the finitely supported
function that keeps, for `p ∈ t`, the full exponent of `p` in `m`. -/
lemma factorization_blockProd {t : Finset ℕ} (ht : t ⊆ m.primeFactors) :
    (blockProd m t).factorization = ∑ p ∈ t, Finsupp.single p (m.factorization p) := by
  rw [blockProd,
    Nat.factorization_prod (fun p hp =>
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (ht hp)).ne_zero)]
  exact Finset.sum_congr rfl fun p hp =>
    (Nat.prime_of_mem_primeFactors (ht hp)).factorization_pow

/-- Pointwise form of `factorization_blockProd`. -/
lemma factorization_blockProd_apply {t : Finset ℕ} (ht : t ⊆ m.primeFactors) (p : ℕ) :
    (blockProd m t).factorization p = if p ∈ t then m.factorization p else 0 := by
  rw [factorization_blockProd ht, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  exact Finset.sum_ite_eq' t p (fun q => m.factorization q)

/-- `blockProd m t` divides `m` whenever `t ⊆ m.primeFactors`. -/
lemma blockProd_dvd (hm : m ≠ 0) {t : Finset ℕ} (ht : t ⊆ m.primeFactors) :
    blockProd m t ∣ m := by
  rw [← Nat.factorization_le_iff_dvd (blockProd_ne_zero ht) hm, Finsupp.le_def]
  intro p
  rw [factorization_blockProd_apply ht]
  split_ifs with h
  · exact le_rfl
  · exact Nat.zero_le _

end BlockProdLemmas

/-- Key characterization: for a divisor `d` of `m ≠ 0`, being coprime to `m / d` means
that at every prime the exponent of `p` in `d` is either `0` or the full exponent of `p`
in `m`.  (The two prime-factor sets are disjoint precisely when one of the exponents
`d.factorization p` and `(m / d).factorization p` vanishes, and these two exponents add
up to `m.factorization p`.) -/
lemma coprime_div_iff_factorization {m d : ℕ} (hm : m ≠ 0) (hdvd : d ∣ m) :
    Nat.Coprime d (m / d) ↔
      ∀ p, d.factorization p = 0 ∨ d.factorization p = m.factorization p := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hm (Nat.zero_dvd.mp hdvd)
  have hdm : d * (m / d) = m := Nat.mul_div_cancel' hdvd
  have hc0 : m / d ≠ 0 := by
    rintro h
    rw [h, mul_zero] at hdm
    exact hm hdm.symm
  have hfac : m.factorization = d.factorization + (m / d).factorization := by
    conv_lhs => rw [← hdm]
    exact Nat.factorization_mul hd0 hc0
  have hfac_apply : ∀ p, m.factorization p = d.factorization p + (m / d).factorization p :=
    fun p => by simpa only [Finsupp.add_apply] using congrArg (fun g : ℕ →₀ ℕ => g p) hfac
  constructor
  · intro hco p
    by_cases hp : d.factorization p = 0
    · exact Or.inl hp
    · refine Or.inr ?_
      have hpd : p ∈ d.primeFactors := by
        have : p ∈ (d.factorization).support := Finsupp.mem_support_iff.mpr hp
        rwa [Nat.support_factorization] at this
      have hpc : p ∉ (m / d).primeFactors :=
        (Finset.disjoint_left.mp hco.disjoint_primeFactors) hpd
      have hcz : (m / d).factorization p = 0 := by
        have : p ∉ ((m / d).factorization).support := by rwa [Nat.support_factorization]
        exact Finsupp.notMem_support_iff.mp this
      rw [hfac_apply p, hcz, add_zero]
  · intro h
    rw [← Nat.disjoint_primeFactors hd0 hc0, Finset.disjoint_left]
    intro p hpd hpc
    have hdpos : d.factorization p ≠ 0 := by
      have : p ∈ (d.factorization).support := by rwa [Nat.support_factorization]
      exact Finsupp.mem_support_iff.mp this
    have hcpos : (m / d).factorization p ≠ 0 := by
      have : p ∈ ((m / d).factorization).support := by rwa [Nat.support_factorization]
      exact Finsupp.mem_support_iff.mp this
    rcases h p with h0 | heq
    · exact hdpos h0
    · have hcz : (m / d).factorization p = 0 := by
        have := hfac_apply p
        omega
      exact hcpos hcz

/-- The prime factors of a unitary divisor of `m` are prime factors of `m`. -/
lemma primeFactors_subset_of_mem_unitaryDivisors (hm : m ≠ 0) {d : ℕ}
    (hd : d ∈ unitaryDivisors m) : d.primeFactors ⊆ m.primeFactors := by
  obtain ⟨hdmem, -⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hdmem
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hm (Nat.zero_dvd.mp hdvd)
  have hle : d.factorization ≤ m.factorization :=
    (Nat.factorization_le_iff_dvd hd0 hm).mpr hdvd
  rw [← Nat.support_factorization, ← Nat.support_factorization]
  exact Finsupp.support_mono hle

/-- Every unitary divisor is the product of the full prime-power blocks over its own
prime factor set. -/
lemma eq_blockProd_of_mem_unitaryDivisors (hm : m ≠ 0) {d : ℕ}
    (hd : d ∈ unitaryDivisors m) : d = blockProd m d.primeFactors := by
  obtain ⟨hdmem, hcop⟩ := Finset.mem_filter.mp hd
  obtain ⟨hdvd, -⟩ := Nat.mem_divisors.mp hdmem
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hm (Nat.zero_dvd.mp hdvd)
  have hL := (coprime_div_iff_factorization hm hdvd).mp hcop
  rw [blockProd]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpos : d.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
  rcases hL p with h0 | heq
  · exact absurd h0 hpos
  · rw [heq]

/-- A product of full prime-power blocks over `t ⊆ m.primeFactors` is a unitary divisor. -/
lemma blockProd_mem_unitaryDivisors (hm : m ≠ 0) {t : Finset ℕ}
    (ht : t ⊆ m.primeFactors) : blockProd m t ∈ unitaryDivisors m := by
  have hdvd := blockProd_dvd hm ht
  rw [unitaryDivisors, Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨hdvd, hm⟩, ?_⟩
  rw [coprime_div_iff_factorization hm hdvd]
  intro p
  rw [factorization_blockProd_apply ht]
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The unitary divisors of `m` are exactly the full-block products indexed by the subsets
of `m.primeFactors`. -/
lemma unitaryDivisors_eq_image_powerset (hm : m ≠ 0) :
    unitaryDivisors m = m.primeFactors.powerset.image (blockProd m) := by
  ext d
  constructor
  · intro hd
    refine Finset.mem_image.mpr
      ⟨d.primeFactors, Finset.mem_powerset.mpr
        (primeFactors_subset_of_mem_unitaryDivisors hm hd),
        (eq_blockProd_of_mem_unitaryDivisors hm hd).symm⟩
  · intro hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    exact blockProd_mem_unitaryDivisors hm (Finset.mem_powerset.mp ht)

/-- The full-block product map is injective on subsets of `m.primeFactors`: the exponent
of `p` in the product is the full exponent of `p` in `m` exactly when `p` belongs to the
indexing subset. -/
lemma blockProd_injOn :
    Set.InjOn (blockProd m) (↑(m.primeFactors.powerset) : Set (Finset ℕ)) := by
  intro s hs t ht hst
  rw [Finset.mem_coe, Finset.mem_powerset] at hs ht
  have hfac : (blockProd m s).factorization = (blockProd m t).factorization := by rw [hst]
  have hpoint : ∀ p, (if p ∈ s then m.factorization p else 0) =
      (if p ∈ t then m.factorization p else 0) := fun p => by
    have := congrArg (fun g : ℕ →₀ ℕ => g p) hfac
    rwa [factorization_blockProd_apply hs, factorization_blockProd_apply ht] at this
  ext p
  by_cases hp : p ∈ m.primeFactors
  · have hpos : m.factorization p ≠ 0 := by
      have : p ∈ (m.factorization).support := by rwa [Nat.support_factorization]
      exact Finsupp.mem_support_iff.mp this
    have h := hpoint p
    constructor
    · intro hps
      by_contra hpt
      rw [if_pos hps, if_neg hpt] at h
      exact hpos h
    · intro hpt
      by_contra hps
      rw [if_neg hps, if_pos hpt] at h
      exact hpos h.symm
  · constructor
    · intro hps
      exact absurd (hs hps) hp
    · intro hpt
      exact absurd (ht hpt) hp

/-- The number of unitary divisors of a nonzero `m` is `2 ^ #(m.primeFactors)`. -/
theorem card_unitaryDivisors (m : ℕ) (hm : m ≠ 0) :
    (unitaryDivisors m).card = 2 ^ m.primeFactors.card := by
  rw [unitaryDivisors_eq_image_powerset hm,
    Finset.card_image_of_injOn (blockProd_injOn), Finset.card_powerset]

/-- The degenerate case `m = 0`: `Nat.divisors 0 = ∅`, so there are no unitary divisors. -/
theorem card_unitaryDivisors_zero : (unitaryDivisors 0).card = 0 := by
  simp [unitaryDivisors]

/-- Variant of `unitaryDivisors` which declares `1` to be the only unitary divisor of `0`,
so that the cardinality formula holds for every natural number.  For `m ≠ 0`, `1` is
already a divisor of `m`, so this agrees with `unitaryDivisors m`. -/
def unitaryDivisors' (m : ℕ) : Finset ℕ :=
  (insert 1 m.divisors).filter (fun d => Nat.Coprime d (m / d))

/-- For nonzero `m` the variant agrees with the pinned definition. -/
theorem unitaryDivisors'_eq (m : ℕ) (hm : m ≠ 0) : unitaryDivisors' m = unitaryDivisors m := by
  rw [unitaryDivisors', unitaryDivisors, Finset.insert_eq_of_mem (Nat.one_mem_divisors.mpr hm)]

/-- For every `m`, the variant `unitaryDivisors'` has `2 ^ #(m.primeFactors)` elements. -/
theorem card_unitaryDivisors' (m : ℕ) :
    (unitaryDivisors' m).card = 2 ^ m.primeFactors.card := by
  by_cases hm : m = 0
  · subst hm
    have h0 : unitaryDivisors' 0 = {1} := by
      simp [unitaryDivisors']
    rw [h0, Finset.card_singleton, Nat.primeFactors_zero, Finset.card_empty, pow_zero]
  · rw [unitaryDivisors'_eq m hm]
    exact card_unitaryDivisors m hm



/-! ===== end original module: UnitaryDivisors.lean ===== -/

/-! ===== begin original module: Reduced.lean ===== -/

/-!

Original proof development for part A of this reauthoring.

The objects are the definitions of `Spec`:

* `discrim a b c = b ^ 2 - 4 * a * c`, the discriminant of `a x ^ 2 + b x y + c y ^ 2`;
* `Primitive a b c`, the condition `gcd a b c = 1`;
* `IsGaussReduced a b c`, Gauss reducedness `0 < a`, `discrim < 0`, `|b| ≤ a ≤ c`, and
  `0 ≤ b` on the boundary `|b| = a ∨ a = c`;
* `substitute a b c u v w z`, the coefficients of the form obtained from the substitution
  `(x, y) ↦ (u x + v y, w x + z y)`;
* `proper f g`, proper equivalence, i.e. `g` is obtained from `f` by a substitution of
  determinant one.

This file proves, without reference to complex numbers or the upper half plane:

1. the algebra of `substitute` (`substitute_zero`, `substitute_comp`, `substitute_inv`) and the
   invariance of the discriminant and of primitivity (`discrim_substitute`,
   `primitive_substitute`);
2. that `proper` is an equivalence relation preserving the discriminant, primitivity and, for
   negative discriminant, the sign of the leading coefficient;
3. existence of a reduced representative in every proper class of a positive definite form
   (`exists_proper_reduced`), by the Euclidean reduction algorithm;
4. uniqueness of the reduced representative (`eq_of_proper_of_reduced`), by comparing the
   minimal values represented by a reduced form;
5. the resulting bijection between proper classes and reduced forms of a negative
   discriminant (`reducedClassEquiv`);
6. that the finite bounding box of `reducedForms` contains every reduced primitive
   form of its discriminant (`mem_reducedForms`).
-/


/-! ## 1. The algebra of substitution -/

/-- Substitution by the identity matrix does not change a form. -/
theorem substitute_zero (a b c : ℤ) : substitute a b c 1 0 0 1 = (a, b, c) := by
  simp [substitute]

/-- Two successive substitutions compose; the quadruples multiply as two by two matrices. -/
theorem substitute_comp (a b c u v w z u' v' w' z' : ℤ) :
    substitute (substitute a b c u v w z).1 (substitute a b c u v w z).2.1
        (substitute a b c u v w z).2.2 u' v' w' z' =
      substitute a b c (u * u' + v * w') (u * v' + v * z') (w * u' + z * w')
        (w * v' + z * z') := by
  simp only [substitute]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Substitution by the inverse of a unimodular quadruple undoes the substitution. -/
theorem substitute_inv (a b c u v w z : ℤ) (hdet : u * z - v * w = 1) :
    substitute (substitute a b c u v w z).1 (substitute a b c u v w z).2.1
        (substitute a b c u v w z).2.2 z (-v) (-w) u = (a, b, c) := by
  rw [substitute_comp]
  have e1 : u * z + v * -w = 1 := by linarith
  have e2 : u * -v + v * u = 0 := by ring
  have e3 : w * z + z * -w = 0 := by ring
  have e4 : w * -v + z * u = 1 := by linarith
  rw [e1, e2, e3, e4, substitute_zero]

/-- A unimodular substitution multiplies the discriminant by the square of the determinant. -/
theorem discrim_substitute_mul (a b c u v w z : ℤ) :
    discrim (substitute a b c u v w z).1 (substitute a b c u v w z).2.1
        (substitute a b c u v w z).2.2 =
      discrim a b c * (u * z - v * w) ^ 2 := by
  simp only [substitute, discrim]
  ring

/-- A substitution of determinant one preserves the discriminant. -/
theorem discrim_substitute (a b c u v w z : ℤ) (hdet : u * z - v * w = 1) :
    discrim (substitute a b c u v w z).1 (substitute a b c u v w z).2.1
        (substitute a b c u v w z).2.2 = discrim a b c := by
  rw [discrim_substitute_mul, hdet]
  ring

/-- A common divisor of the three coefficients of a form divides all coefficients of any
substitution of it. -/
theorem dvd_substitute {a b c d : ℤ} (h1 : d ∣ a) (h2 : d ∣ b) (h3 : d ∣ c) (u v w z : ℤ) :
    d ∣ (substitute a b c u v w z).1 ∧ d ∣ (substitute a b c u v w z).2.1 ∧
      d ∣ (substitute a b c u v w z).2.2 := by
  obtain ⟨a', rfl⟩ := h1
  obtain ⟨b', rfl⟩ := h2
  obtain ⟨c', rfl⟩ := h3
  refine ⟨⟨a' * u ^ 2 + b' * u * w + c' * w ^ 2, ?_⟩,
    ⟨2 * a' * u * v + b' * (u * z + v * w) + 2 * c' * w * z, ?_⟩,
    ⟨a' * v ^ 2 + b' * v * z + c' * z ^ 2, ?_⟩⟩ <;>
    simp only [substitute] <;> ring

/-- A unimodular substitution preserves primitivity. -/
theorem primitive_substitute {a b c : ℤ} (h : Primitive a b c) (u v w z : ℤ)
    (hdet : u * z - v * w = 1) :
    Primitive (substitute a b c u v w z).1 (substitute a b c u v w z).2.1
      (substitute a b c u v w z).2.2 := by
  set g : ℤ × ℤ × ℤ := substitute a b c u v w z with hg
  have hback : substitute g.1 g.2.1 g.2.2 z (-v) (-w) u = (a, b, c) := by
    rw [hg]; exact substitute_inv a b c u v w z hdet
  set d : ℕ := Int.gcd (Int.gcd g.1 g.2.1 : ℤ) g.2.2 with hd
  have hd1 : (d : ℤ) ∣ g.1 := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _)
  have hd2 : (d : ℤ) ∣ g.2.1 := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _)
  have hd3 : (d : ℤ) ∣ g.2.2 := Int.gcd_dvd_right _ _
  obtain ⟨k1, k2, k3⟩ := dvd_substitute hd1 hd2 hd3 z (-v) (-w) u
  rw [hback] at k1 k2 k3
  have hga : d ∣ Int.gcd a b := Int.dvd_gcd k1 k2
  have hgabc : d ∣ Int.gcd (Int.gcd a b) c :=
    Int.dvd_gcd (Int.natCast_dvd_natCast.mpr hga) k3
  rw [h] at hgabc
  exact Nat.dvd_one.mp hgabc

/-! ## 2. Proper equivalence -/

/-- Proper equivalence is a setoid on coefficient triples. -/
theorem proper.refl (f : ℤ × ℤ × ℤ) : proper f f := by
  obtain ⟨a, b, c⟩ := f
  exact ⟨1, 0, 0, 1, by ring, (substitute_zero a b c).symm⟩

theorem proper.symm {f g : ℤ × ℤ × ℤ} (h : proper f g) : proper g f := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨u, v, w, z, hdet, rfl⟩ := h
  exact ⟨z, -v, -w, u, by linarith, (substitute_inv a b c u v w z hdet).symm⟩

theorem proper.trans {f g h : ℤ × ℤ × ℤ} (h1 : proper f g) (h2 : proper g h) : proper f h := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨u, v, w, z, hd1, rfl⟩ := h1
  obtain ⟨u', v', w', z', hd2, rfl⟩ := h2
  refine ⟨u * u' + v * w', u * v' + v * z', w * u' + z * w', w * v' + z * z', ?_, ?_⟩
  · have key : (u * u' + v * w') * (w * v' + z * z') - (u * v' + v * z') * (w * u' + z * w')
        = (u * z - v * w) * (u' * z' - v' * w') := by ring
    rw [key, hd1, hd2]
    ring
  · simpa using substitute_comp a b c u v w z u' v' w' z'

/-- Proper equivalence is an equivalence relation on coefficient triples. -/
theorem proper.equivalence : Equivalence proper :=
  ⟨proper.refl, fun h => proper.symm h, fun h1 h2 => proper.trans h1 h2⟩

/-- Properly equivalent forms have the same discriminant. -/
theorem proper.discrim_eq {f g : ℤ × ℤ × ℤ} (h : proper f g) :
    discrim g.1 g.2.1 g.2.2 = discrim f.1 f.2.1 f.2.2 := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨u, v, w, z, hdet, rfl⟩ := h
  exact discrim_substitute a b c u v w z hdet

/-- Properly equivalent forms are primitive simultaneously. -/
theorem proper.primitive_iff {f g : ℤ × ℤ × ℤ} (h : proper f g) :
    Primitive g.1 g.2.1 g.2.2 ↔ Primitive f.1 f.2.1 f.2.2 := by
  constructor
  · intro hg
    obtain ⟨u, v, w, z, hdet, rfl⟩ := h.symm
    exact primitive_substitute hg u v w z hdet
  · intro hf
    obtain ⟨u, v, w, z, hdet, rfl⟩ := h
    exact primitive_substitute hf u v w z hdet

/-- A positive definite form takes positive values away from the origin. -/
theorem formValue_pos {a b c : ℤ} (ha : 0 < a) (hD : discrim a b c < 0) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : 0 < a * x ^ 2 + b * x * y + c * y ^ 2 := by
  have e : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
      (2 * a * x + b * y) ^ 2 + (-discrim a b c) * y ^ 2 := by
    simp only [discrim]; ring
  have h4a : 0 < 4 * a := by linarith
  have hterm : 0 < (2 * a * x + b * y) ^ 2 + (-discrim a b c) * y ^ 2 := by
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0
        have : (2 * a * x) ^ 2 ≠ 0 := by
          have : 2 * a * x ≠ 0 := by
            refine mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') hx
          exact pow_ne_zero 2 this
        simpa using lt_of_le_of_ne (sq_nonneg (2 * a * x)) (Ne.symm this)
      · have hpos : 0 < (-discrim a b c) * y ^ 2 := by
          have h1 : 0 < -discrim a b c := by linarith
          have h2 : 0 < y ^ 2 := by positivity
          exact mul_pos h1 h2
        linarith [sq_nonneg (2 * a * x + b * y)]
    · have hpos : 0 < (-discrim a b c) * y ^ 2 := by
        have h1 : 0 < -discrim a b c := by linarith
        have h2 : 0 < y ^ 2 := by positivity
        exact mul_pos h1 h2
      linarith [sq_nonneg (2 * a * x + b * y)]
  rw [← e] at hterm
  exact pos_of_mul_pos_right hterm h4a.le

/-- Of two properly equivalent forms of negative discriminant, one has positive leading
coefficient exactly when the other has. -/
theorem proper.fst_pos_iff {f g : ℤ × ℤ × ℤ} (h : proper f g)
    (hD : discrim f.1 f.2.1 f.2.2 < 0) : 0 < g.1 ↔ 0 < f.1 := by
  have hD' : discrim g.1 g.2.1 g.2.2 < 0 := h.discrim_eq.trans_lt hD
  constructor
  · intro hg
    obtain ⟨u, v, w, z, hdet, rfl⟩ := h.symm
    exact formValue_pos hg hD' (by
      rcases eq_or_ne u 0 with hu | hu
      · right
        intro hw
        rw [hu, hw] at hdet
        simp at hdet
      · left; exact hu)
  · intro hf
    obtain ⟨u, v, w, z, hdet, rfl⟩ := h
    exact formValue_pos hf hD (by
      rcases eq_or_ne u 0 with hu | hu
      · right
        intro hw
        rw [hu, hw] at hdet
        simp at hdet
      · left; exact hu)

/-- A form of positive leading coefficient and negative discriminant has positive third
coefficient. -/
theorem c_pos_of {a b c : ℤ} (ha : 0 < a) (hd : discrim a b c < 0) : 0 < c := by
  have e : 4 * a * c = b ^ 2 - discrim a b c := by simp only [discrim]; ring
  have h1 : 0 < b ^ 2 - discrim a b c := by
    have := sq_nonneg b
    linarith
  have h4a : 0 < 4 * a := by linarith
  have hprod : 0 < 4 * a * c := by rwa [e]
  exact pos_of_mul_pos_right hprod h4a.le

/-! ## 3. Existence of a reduced representative -/

/-- Among the translates `b + 2 a k` of `b` there is one in `(-a, a]`. -/
theorem exists_translate_coeff {a b : ℤ} (ha : 0 < a) :
    ∃ k : ℤ, -a < b + 2 * a * k ∧ b + 2 * a * k ≤ a := by
  have h2a : 0 < 2 * a := by linarith
  set q := b / (2 * a) with hq
  set r := b % (2 * a) with hr
  have hb : b = 2 * a * q + r := by
    rw [hq, hr, Int.mul_ediv_add_emod]
  have hr0 : 0 ≤ r := by rw [hr]; exact Int.emod_nonneg b h2a.ne'
  have hr1 : r < 2 * a := by rw [hr]; exact Int.emod_lt_of_pos b h2a
  by_cases h : r ≤ a
  · refine ⟨-q, ?_, ?_⟩
    · have e : b + 2 * a * (-q) = r := by rw [hb]; ring
      rw [e]; linarith
    · have e : b + 2 * a * (-q) = r := by rw [hb]; ring
      rw [e]; linarith
  · push Not at h
    refine ⟨-q - 1, ?_, ?_⟩
    · have e : b + 2 * a * (-q - 1) = r - 2 * a := by rw [hb]; ring
      rw [e]; linarith
    · have e : b + 2 * a * (-q - 1) = r - 2 * a := by rw [hb]; ring
      rw [e]; linarith

/-- Translation of the second coefficient. -/
theorem substitute_translate (a b c l : ℤ) :
    substitute a b c 1 l 0 1 = (a, b + 2 * a * l, c + b * l + a * l ^ 2) := by
  simp only [substitute]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- Translation by `l` is a proper equivalence. -/
theorem proper_translate (a b c l : ℤ) :
    proper (a, b, c) (a, b + 2 * a * l, c + b * l + a * l ^ 2) :=
  ⟨1, l, 0, 1, by ring, (substitute_translate a b c l).symm⟩

/-- The flip `(a, b, c) ↦ (c, -b, a)` is a proper equivalence. -/
theorem substitute_flip (a b c : ℤ) : substitute a b c 0 (-1) 1 0 = (c, -b, a) := by
  simp only [substitute]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

theorem proper_flip (a b c : ℤ) : proper (a, b, c) (c, -b, a) :=
  ⟨0, -1, 1, 0, by ring, (substitute_flip a b c).symm⟩

/-- **Existence of a reduced representative.** Every form of positive leading coefficient and
negative discriminant is properly equivalent to a Gauss reduced form. -/
theorem exists_proper_reduced_aux (n : ℕ) :
    ∀ (a b c : ℤ), a.toNat = n → 0 < a → discrim a b c < 0 →
      ∃ g : ℤ × ℤ × ℤ, proper (a, b, c) g ∧ IsGaussReduced g.1 g.2.1 g.2.2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b c hn ha hD
    obtain ⟨k, hlo, hhi⟩ := exists_translate_coeff ha
    set b₁ : ℤ := b + 2 * a * k with hb₁
    set c₁ : ℤ := c + b * k + a * k ^ 2 with hc₁
    have htrans : proper (a, b, c) (a, b₁, c₁) := by
      rw [hb₁, hc₁]; exact proper_translate a b c k
    have hD₁ : discrim a b₁ c₁ < 0 := by
      rw [show discrim a b₁ c₁ = discrim a b c from by
        rw [hb₁, hc₁]
        simpa using (proper_translate a b c k).discrim_eq]
      exact hD
    have hc₁pos : 0 < c₁ := c_pos_of ha hD₁
    have hflip : proper (a, b₁, c₁) (c₁, -b₁, a) := proper_flip a b₁ c₁
    have hD₂ : discrim c₁ (-b₁) a < 0 := hflip.discrim_eq.trans_lt hD₁
    by_cases hlt : c₁ < a
    · obtain ⟨g, hg, hred⟩ := ih c₁.toNat (by omega) c₁ (-b₁) a rfl hc₁pos hD₂
      exact ⟨g, htrans.trans (hflip.trans hg), hred⟩
    · push Not at hlt
      by_cases hbd : a = c₁ ∧ b₁ < 0
      · refine ⟨(c₁, -b₁, a), htrans.trans hflip, hc₁pos, hD₂, ?_, ?_, ?_⟩
        · rw [abs_neg]
          exact (abs_le.mpr ⟨by linarith, hhi⟩).trans hlt
        · linarith [hbd.1]
        · intro _; linarith [hbd.2]
      · refine ⟨(a, b₁, c₁), htrans, ha, hD₁, ?_, hlt, ?_⟩
        · rw [abs_le]; exact ⟨by linarith, hhi⟩
        · intro h
          push Not at hbd
          rcases h with h | h
          · rcases (_root_.abs_eq ha.le).mp h with h' | h'
            · linarith
            · exfalso; linarith
          · exact hbd h

/-- **Existence of a reduced representative.** -/
theorem exists_proper_reduced (a b c : ℤ) (ha : 0 < a) (hD : discrim a b c < 0) :
    ∃ g : ℤ × ℤ × ℤ, proper (a, b, c) g ∧ IsGaussReduced g.1 g.2.1 g.2.2 :=
  exists_proper_reduced_aux a.toNat a b c rfl ha hD

/-! ## 4. Uniqueness of the reduced representative -/

theorem one_le_sq_of_ne {x : ℤ} (hx : x ≠ 0) : 1 ≤ x ^ 2 := by
  have := sq_pos_of_ne_zero hx
  omega

theorem IsGaussReduced.pos {a b c : ℤ} (h : IsGaussReduced a b c) : 0 < a := h.1
theorem IsGaussReduced.discr_neg {a b c : ℤ} (h : IsGaussReduced a b c) : discrim a b c < 0 := h.2.1
theorem IsGaussReduced.abs_le {a b c : ℤ} (h : IsGaussReduced a b c) : |b| ≤ a := h.2.2.1
theorem IsGaussReduced.le {a b c : ℤ} (h : IsGaussReduced a b c) : a ≤ c := h.2.2.2.1
theorem IsGaussReduced.boundary {a b c : ℤ} (h : IsGaussReduced a b c) :
    (|b| = a ∨ a = c) → 0 ≤ b := h.2.2.2.2

/-- A reduced form of positive leading coefficient has strictly negative `b` bound `-a < b`. -/
theorem IsGaussReduced.b_gt {a b c : ℤ} (h : IsGaussReduced a b c) : -a < b := by
  have h1 : -a ≤ b := (_root_.abs_le.mp h.abs_le).1
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact h2
  · exfalso
    have h3 : |b| = a := by rw [← h2, abs_neg, abs_of_pos h.pos]
    have h4 := h.boundary (Or.inl h3)
    linarith [h.pos]

/-- On nonzero integer coordinates, a reduced form dominates `a - |b| + c`.
The cross term is estimated by `-|b|·|x|·|y|`; the remaining quadratic expression
is bounded using `|b| ≤ a ≤ c` and `|x|, |y| ≥ 1`. -/
theorem val_ge_of_reduced_of_ne {a b c : ℤ} (h : IsGaussReduced a b c) {x y : ℤ}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    a - |b| + c ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  have ha := h.pos
  have hab := h.abs_le
  have hac := h.le
  have hX : 1 ≤ |x| := Int.one_le_abs hx
  have hY : 1 ≤ |y| := Int.one_le_abs hy
  have hX0 : 0 ≤ |x| := abs_nonneg x
  have hY0 : 0 ≤ |y| := abs_nonneg y
  have hXsq : 1 ≤ |x| ^ 2 := by rw [sq_abs]; exact one_le_sq_of_ne hx
  have hYsq : 1 ≤ |y| ^ 2 := by rw [sq_abs]; exact one_le_sq_of_ne hy
  have hXY : 1 ≤ |x| * |y| := by
    have hp := mul_nonneg (sub_nonneg.mpr hX) (sub_nonneg.mpr hY)
    nlinarith
  have hquad : 1 ≤ |x| ^ 2 - |x| * |y| + |y| ^ 2 := by
    nlinarith [sq_nonneg (|x| - |y|)]
  have hB : |b| * (|x| * |y| - 1) ≤ a * (|x| * |y| - 1) :=
    mul_le_mul_of_nonneg_right hab (by linarith)
  have hc : a * (|y| ^ 2 - 1) ≤ c * (|y| ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right hac (by linarith)
  have hquad' : 0 ≤ a * (|x| ^ 2 - |x| * |y| + |y| ^ 2 - 1) :=
    mul_nonneg ha.le (by linarith)
  have hterm : -(|b| * (|x| * |y|)) ≤ b * x * y := by
    simpa only [abs_mul, mul_assoc] using neg_abs_le (b * x * y)
  rw [← sq_abs x, ← sq_abs y]
  nlinarith

/-- A reduced positive-definite form represents only values at least `a` away from zero. -/
theorem val_ge_of_reduced {a b c : ℤ} (h : IsGaussReduced a b c) {x y : ℤ}
    (hxy : x ≠ 0 ∨ y ≠ 0) : a ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  have ha : 0 < a := h.pos
  have hab : |b| ≤ a := h.abs_le
  have hac : a ≤ c := h.le
  by_cases hx : x = 0
  · have hy : y ≠ 0 := hxy.resolve_left (not_not.mpr hx)
    subst x
    have hc0 : 0 ≤ c := by linarith
    have hcy : c ≤ c * y ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left (one_le_sq_of_ne hy) hc0
      simpa using hm
    simpa using hac.trans hcy
  · by_cases hy : y = 0
    · have hx' : x ≠ 0 := hxy.resolve_right (not_not.mpr hy)
      subst y
      have hax : a ≤ a * x ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left (one_le_sq_of_ne hx') ha.le
        simpa using hm
      simpa using hax
    · have hle := val_ge_of_reduced_of_ne h hx hy
      have hnonneg : 0 ≤ a - |b| := sub_nonneg.mpr hab
      linarith

lemma nonzero_fst_or_snd_of_det {u v w z : ℤ} (hdet : u * z - v * w = 1) :
    u ≠ 0 ∨ w ≠ 0 := by
  by_contra hn
  push Not at hn
  obtain ⟨rfl, rfl⟩ := hn
  simp at hdet

/-- A proper equivalence cannot decrease the first coefficient of a reduced form. -/
lemma fst_le_fst_of_proper_of_reduced {f g : ℤ × ℤ × ℤ}
    (hf : IsGaussReduced f.1 f.2.1 f.2.2) (hg : IsGaussReduced g.1 g.2.1 g.2.2)
    (h : proper f g) : f.1 ≤ g.1 := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  obtain ⟨u, v, w, z, hdet, hsub⟩ := h
  have hfst : a * u ^ 2 + b * u * w + c * w ^ 2 = a' := by
    have hc := congrArg Prod.fst hsub
    exact hc.symm
  rw [← hfst]
  exact val_ge_of_reduced hf (nonzero_fst_or_snd_of_det hdet)

/-- **Uniqueness of the reduced representative.** Properly equivalent reduced forms are
equal. -/
theorem eq_of_proper_of_reduced {f g : ℤ × ℤ × ℤ} (hf : IsGaussReduced f.1 f.2.1 f.2.2)
    (hg : IsGaussReduced g.1 g.2.1 g.2.2) (h : proper f g) : f = g := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨a', b', c'⟩ := g
  simp only at hf hg ⊢
  have hle : a ≤ a' := fst_le_fst_of_proper_of_reduced hf hg h
  have hge : a' ≤ a := fst_le_fst_of_proper_of_reduced hg hf (proper.symm h)
  have haa : a = a' := le_antisymm hle hge
  subst a'
  have hdisc : discrim a b' c' = discrim a b c := h.discrim_eq
  have hc_of_sq : b' ^ 2 = b ^ 2 → c' = c := by
    intro hb
    have he : 4 * a * (c' - c) = 0 := by
      simp only [discrim] at hdisc
      linear_combination -hdisc + hb
    have ha4 : 4 * a ≠ 0 := by have := hf.pos; positivity
    have hz := (mul_eq_zero.mp he).resolve_left ha4
    linarith
  have hc_of_b : b' = b → c' = c := by
    intro hb
    exact hc_of_sq (by rw [hb])
  suffices hbb : b' = b by rw [hbb, hc_of_b hbb]
  obtain ⟨u, v, w, z, hdet, hsub⟩ := h
  have hval : a = a * u ^ 2 + b * u * w + c * w ^ 2 := by
    have hc := congrArg Prod.fst hsub
    exact hc
  have hB : b' = 2 * a * u * v + b * (u * z + v * w) + 2 * c * w * z := by
    have hc := congrArg (fun q : ℤ × ℤ × ℤ => q.2.1) hsub
    exact hc
  have ha := hf.pos
  have hbFlo := hf.b_gt
  have hbFhi : b ≤ a := (_root_.abs_le.mp hf.abs_le).2
  have hbGlo := hg.b_gt
  have hbGhi : b' ≤ a := (_root_.abs_le.mp hg.abs_le).2
  by_cases hw : w = 0
  · subst w
    have huz : u * z = 1 := by simpa using hdet
    have hB0 : b' = b + 2 * a * (u * v) := by
      rw [hB]
      have hz' : u * z + v * 0 = 1 := by simpa using huz
      rw [hz']
      ring
    have ht1 : u * v < 1 := by
      by_contra hn
      have ht : 1 ≤ u * v := by omega
      have hm := mul_le_mul_of_nonneg_left ht ha.le
      nlinarith
    have ht0 : -1 < u * v := by
      by_contra hn
      have ht : u * v ≤ -1 := by omega
      have hm := mul_le_mul_of_nonneg_left ht ha.le
      nlinarith
    have ht : u * v = 0 := by omega
    rw [hB0, ht]
    ring
  · by_cases hu : u = 0
    · subst u
      have hvw : v * w = -1 := by
        simp only [zero_mul, zero_sub] at hdet
        linarith
      have hcw : c * w ^ 2 = a := by
        simpa using hval.symm
      have hw2 : 1 ≤ w ^ 2 := one_le_sq_of_ne hw
      have hc0 : 0 ≤ c := by linarith [hf.le]
      have hc_le : c ≤ c * w ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hw2 hc0
        simpa using hm
      have hca : c = a := by linarith [hf.le]
      have hB0 : b' = -b + 2 * a * (w * z) := by
        rw [hB, hca]
        have hvw' : (0 : ℤ) * z + v * w = -1 := by simpa using hvw
        rw [hvw']
        ring
      have ht_lo : 0 ≤ w * z := by
        by_contra hn
        have ht : w * z ≤ -1 := by omega
        have hm := mul_le_mul_of_nonneg_left ht ha.le
        nlinarith
      have ht_hi : w * z ≤ 1 := by
        by_contra hn
        have ht : 2 ≤ w * z := by omega
        have hm := mul_le_mul_of_nonneg_left ht ha.le
        nlinarith
      rcases (show w * z = 0 ∨ w * z = 1 by omega) with ht | ht
      · rw [ht] at hB0
        have hb'neg : b' = -b := by linarith
        have hcc : c' = c := hc_of_sq (by rw [hb'neg]; ring)
        have hb0 : 0 ≤ b := hf.boundary (Or.inr hca.symm)
        have hb'0 : 0 ≤ b' := hg.boundary (Or.inr (hca.symm.trans hcc.symm))
        linarith
      · rw [ht] at hB0
        have hb0 : 0 ≤ b := hf.boundary (Or.inr hca.symm)
        have hba : b = a := by linarith
        rw [hB0, hba]
        ring
    · have hge' := val_ge_of_reduced_of_ne hf hu hw
      rw [← hval] at hge'
      have hca : c = a := by linarith [hf.le, hf.abs_le]
      have hbabs : |b| = a := by linarith [hf.le, hf.abs_le]
      have hb0 : 0 ≤ b := hf.boundary (Or.inl hbabs)
      have hba : b = a := by
        rw [abs_of_nonneg hb0] at hbabs
        exact hbabs
      rw [hba, hca] at hdisc
      simp only [discrim] at hdisc
      have hb'lo : -a ≤ b' := (_root_.abs_le.mp hg.abs_le).1
      have hb'hi : b' ≤ a := (_root_.abs_le.mp hg.abs_le).2
      have hb'sq_le : b' ^ 2 ≤ a ^ 2 := by
        have hp := mul_nonneg (sub_nonneg.mpr hb'hi) (show 0 ≤ a + b' by linarith)
        have he : (a - b') * (a + b') = a ^ 2 - b' ^ 2 := by ring
        nlinarith
      have hmul : 4 * a * c' ≤ 4 * a * a := by nlinarith
      have hc'le : c' ≤ a := by
        apply le_of_mul_le_mul_left (a := 4 * a) _ (by positivity)
        nlinarith
      have hcc : c' = a := le_antisymm hc'le hg.le
      have hb'0 : 0 ≤ b' := hg.boundary (Or.inr hcc.symm)
      have hb'sq : b' ^ 2 = a ^ 2 := by
        have hd := hdisc
        rw [hcc] at hd
        nlinarith
      have hb'a : b' = a := (sq_eq_sq₀ hb'0 ha.le).mp hb'sq
      rw [hb'a, hba]


/-! ===== end original module: Reduced.lean ===== -/

/-! ===== begin original module: Bridge.lean ===== -/

/-!

The final genus argument needs the cardinality of the two-torsion subgroup.  This file
isolates the completely formal part: if a subgroup is cut out of a group by membership in
a finite set after an equivalence with a finite type, then its cardinality is that of the
set.  The number-theoretic input is the identification of two-torsion classes with
ambiguous reduced forms, proved separately from the class-group API.
-/


/-- Cardinality of a subgroup described by a finite set under an equivalence. -/
theorem card_subgroup_eq_card_finset_of_equiv {G R : Type*} [Group G] (H : Subgroup G)
    (e : G ≃ R) [Fintype R] (A : Finset R) (h : ∀ x, x ∈ H ↔ e x ∈ A) :
    Nat.card H = A.card := by
  classical
  let eH : H ≃ A := Equiv.subtypeEquiv e (fun x => h x)
  rw [Nat.card_congr eH, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Cardinality of a subgroup from a finite-set parametrization.

If every element of `A` gives an element of `H`, the parametrization is injective on
`A`, and every element of `H` is hit, then `Nat.card H = A.card`.  The map is allowed
to use the proof that its argument belongs to `A`; this is convenient for finite sets
of reduced forms, where constructing a class needs the reducedness certificate. -/
theorem card_subgroup_eq_card_of_finset_param {G S : Type*} [Group G]
    (H : Subgroup G) (A : Finset S) (f : ∀ q, q ∈ A → G)
    (hf : ∀ q hq, f q hq ∈ H)
    (hinj : ∀ q hq q' hq', f q hq = f q' hq' → q = q')
    (hsurj : ∀ x, x ∈ H → ∃ q hq, f q hq = x) :
    Nat.card H = A.card := by
  let F : {q // q ∈ A} → H := fun q => ⟨f q.1 q.2, hf q.1 q.2⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨q, hq⟩ ⟨q', hq'⟩ h
      apply Subtype.ext
      exact hinj q hq q' hq' (congrArg Subtype.val h)
    · rintro ⟨x, hx⟩
      obtain ⟨q, hq, hqx⟩ := hsurj x hx
      exact ⟨⟨q, hq⟩, Subtype.ext hqx⟩
  calc
    Nat.card H = Nat.card {q // q ∈ A} :=
      Nat.card_congr (Equiv.ofBijective F hF).symm
    _ = A.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]


/-! ===== end original module: Bridge.lean ===== -/

/-! ===== begin original module: ClassGroup.lean ===== -/
/-
Copyright (c) 2026 The OMA contributors.
Released under Apache 2.0 license as described in the file LICENSE.


This part reauthors the remaining half of the closure from scratch against
`Spec`.  The mathematical object is the group of proper equivalence
classes of primitive positive definite integral binary quadratic forms of a
fixed negative discriminant `D`, with Dirichlet's composition as product.
The main outputs are the `CommGroup` instance, the bijection with primitive
Gauss-reduced forms (`ofReduced_bijective`), its cardinality
(`card_posDefSubgroup`), and the criterion for a reduced form to be its own
inverse (`mk_eq_inv_iff`).

Everything below is organised independently of the old inlined Atlas modules:
the substitution action, Dirichlet's composition theorem, and the reduction
theory are developed here in namespaces that do not collide with the other
clean interfaces.  Internal helpers live in `CG`; the exported API lives in
`CleanH3`.
-/


open Finset


namespace CG

/-! ## The substitution action on triples -/

/-- Substitution matrices compose: substituting twice is substituting once by
the product matrix. -/
theorem substitute_substitute (a b c u v w z u' v' w' z' : ℤ) :
    substitute (substitute a b c u v w z).1 (substitute a b c u v w z).2.1
        (substitute a b c u v w z).2.2 u' v' w' z' =
      substitute a b c (u * u' + v * w') (u * v' + v * z')
        (w * u' + z * w') (w * v' + z * z') := by
  simp only [substitute, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The identity matrix acts trivially. -/
theorem substitute_one (a b c : ℤ) : substitute a b c 1 0 0 1 = (a, b, c) := by
  simp only [substitute, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The translate substitution `(x, y) ↦ (x + l y, y)` on the coefficients. -/
theorem substitute_translate (a b c l : ℤ) :
    substitute a b c 1 l 0 1 = (a, b + 2 * a * l, c + b * l + a * l ^ 2) := by
  simp only [substitute, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

/-- The discriminant scales by the square of the determinant. -/
theorem discrim_substitute (a b c u v w z : ℤ) :
    discrim (substitute a b c u v w z).1 (substitute a b c u v w z).2.1
        (substitute a b c u v w z).2.2 =
      (u * z - v * w) ^ 2 * discrim a b c := by
  simp only [discrim, substitute]
  ring

/-- Proper equivalence, unfolded into matrix entries. -/
theorem proper_iff_exists {f g : ℤ × ℤ × ℤ} :
    proper f g ↔ ∃ p q r s : ℤ, p * s - q * r = 1 ∧
      g = (f.1 * p ^ 2 + f.2.1 * p * r + f.2.2 * r ^ 2,
        2 * f.1 * p * q + f.2.1 * (p * s + q * r) + 2 * f.2.2 * r * s,
        f.1 * q ^ 2 + f.2.1 * q * s + f.2.2 * s ^ 2) :=
  Iff.rfl

theorem proper_refl (f : ℤ × ℤ × ℤ) : proper f f := by
  obtain ⟨a, b, c⟩ := f
  exact ⟨1, 0, 0, 1, by ring, (substitute_one a b c).symm⟩

theorem proper_symm {f g : ℤ × ℤ × ℤ} (h : proper f g) : proper g f := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨u, v, w, z, hd, hfg⟩ := h
  subst hfg
  refine ⟨z, -v, -w, u, by linear_combination hd, ?_⟩
  rw [substitute_substitute]
  have h1 : u * z + v * -w = 1 := by linear_combination hd
  have h2 : u * -v + v * u = 0 := by ring
  have h3 : w * z + z * -w = 0 := by ring
  have h4 : w * -v + z * u = 1 := by linear_combination hd
  rw [h1, h2, h3, h4]
  exact (substitute_one a b c).symm

theorem proper_trans {f g h : ℤ × ℤ × ℤ} (h₁ : proper f g) (h₂ : proper g h) : proper f h := by
  obtain ⟨a, b, c⟩ := f
  obtain ⟨u, v, w, z, hd, hfg⟩ := h₁
  obtain ⟨u', v', w', z', hd', hgh⟩ := h₂
  rw [hfg] at hgh
  refine ⟨u * u' + v * w', u * v' + v * z', w * u' + z * w', w * v' + z * z',
    ?_, ?_⟩
  · linear_combination (u' * z' - v' * w') * hd + hd'
  · exact hgh.trans (substitute_substitute a b c u v w z u' v' w' z')

theorem proper_equivalence : Equivalence proper :=
  ⟨proper_refl, fun h => proper_symm h, fun h₁ h₂ => proper_trans h₁ h₂⟩

theorem proper_discrim {f g : ℤ × ℤ × ℤ} (h : proper f g) :
    discrim g.1 g.2.1 g.2.2 = discrim f.1 f.2.1 f.2.2 := by
  obtain ⟨u, v, w, z, hd, rfl⟩ := h
  rw [discrim_substitute, hd]
  ring

/-- The translate of a form is properly equivalent to it. -/
theorem proper_translate (a b c l : ℤ) :
    proper (a, b, c) (a, b + 2 * a * l, c + b * l + a * l ^ 2) := by
  refine ⟨1, l, 0, 1, by ring, ?_⟩
  rw [substitute_translate]

/-- A translation congruence produces an integral last coefficient, an unchanged
discriminant and a properly equivalent form. -/
theorem proper_translate_mod {a b c b' : ℤ} (ha : a ≠ 0) (hb : b' ≡ b [ZMOD 2 * a]) :
    discrim a b' ((b' ^ 2 - discrim a b c) / (4 * a)) = discrim a b c ∧
      proper (a, b, c) (a, b', (b' ^ 2 - discrim a b c) / (4 * a)) := by
  obtain ⟨l, hl⟩ : 2 * a ∣ b' - b := Int.modEq_iff_dvd.mp hb.symm
  have hb' : b' = b + 2 * a * l := by linarith
  have key : b' ^ 2 - discrim a b c = 4 * a * (c + b * l + a * l ^ 2) := by
    rw [hb']; simp only [discrim]; ring
  have h4 : (4 : ℤ) * a ≠ 0 := by
    intro hzero
    exact ha (by linarith)
  have hc : (b' ^ 2 - discrim a b c) / (4 * a) = c + b * l + a * l ^ 2 := by
    rw [key]
    exact Int.mul_ediv_cancel_left _ h4
  refine ⟨?_, ?_⟩
  · rw [hc, hb']
    simp only [discrim]
    ring
  · rw [hc, hb']
    exact proper_translate a b c l

/-- Negating the middle coefficient preserves the discriminant. -/
theorem discrim_neg_middle (a b c : ℤ) : discrim a (-b) c = discrim a b c := by
  simp only [discrim, neg_sq]

/-- Negating the middle coefficient preserves primitivity. -/
theorem primitive_neg_middle (a b c : ℤ) : Primitive a (-b) c ↔ Primitive a b c := by
  simp only [Primitive, Int.gcd_neg]

/-! ## Primitivity and discriminant arithmetic -/

/-- A prime dividing all three coefficients divides the three-fold gcd. -/
theorem int_dvd_gcd_three {k : ℕ} {a b c : ℤ} (ha : (k : ℤ) ∣ a) (hb : (k : ℤ) ∣ b)
    (hc : (k : ℤ) ∣ c) : k ∣ Int.gcd (Int.gcd a b) c :=
  Int.dvd_gcd (Int.natCast_dvd_natCast.mpr (Int.dvd_gcd ha hb)) hc

/-- The last coefficient of a form is determined by the other data. -/
theorem eq_of_discrim_eq {a b c c' : ℤ} (ha : a ≠ 0)
    (h : discrim a b c = discrim a b c') : c = c' := by
  simp only [discrim] at h
  have h4 : 4 * a * c = 4 * a * c' := by linear_combination -h
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) ha) h4

/-- Middle coefficients of forms with the same discriminant have the same parity. -/
theorem two_dvd_sub_of_discrim_eq {a b c a' b' c' : ℤ}
    (h : discrim a' b' c' = discrim a b c) : 2 ∣ b' - b := by
  obtain ⟨u, hu⟩ := Int.even_mul_pred_self b
  obtain ⟨u', hu'⟩ := Int.even_mul_pred_self b'
  simp only [discrim] at h
  exact ⟨2 * (a' * c' - a * c) - u' + u, by linear_combination -hu' + hu + h⟩

/-- A common middle coefficient modulo two coprime moduli exists when the two
middle coefficients have the same parity. -/
theorem exists_modEq_two_mul {a₁ a₂ b₁ b₂ : ℤ} (h : IsCoprime a₁ a₂) (hb : 2 ∣ b₂ - b₁) :
    ∃ B : ℤ, B ≡ b₁ [ZMOD 2 * a₁] ∧ B ≡ b₂ [ZMOD 2 * a₂] := by
  obtain ⟨u, v, huv⟩ := h
  obtain ⟨t, ht⟩ := hb
  refine ⟨b₁ + 2 * a₁ * (u * t), ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨-(u * t), by ring⟩
  · rw [Int.modEq_iff_dvd]
    exact ⟨t * v, by linear_combination ht - 2 * t * huv⟩

/-- A form with the same first coefficient, a congruent middle coefficient and
the same discriminant is properly equivalent. -/
theorem proper_of_eq_add {a b c B C l : ℤ} (ha : a ≠ 0) (hB : B = b + 2 * a * l)
    (hd : discrim a B C = discrim a b c) : proper (a, b, c) (a, B, C) := by
  have h1 : discrim a (b + 2 * a * l) (c + b * l + a * l ^ 2) = discrim a b c := by
    simp only [discrim]; ring
  have hC : C = c + b * l + a * l ^ 2 := by
    refine eq_of_discrim_eq (a := a) (b := b + 2 * a * l) ha ?_
    rw [hB] at hd
    rw [hd, h1]
  subst hC hB
  exact proper_translate a b c l

/-- Coprime first coefficients and equal middle coefficients give an integral
multiplier. -/
theorem exists_eq_mul_of_gcd_eq_one {a₁ a₂ b c₁ c₂ : ℤ} (hD : ¬ IsSquare (discrim a₁ b c₁))
    (hdisc : discrim a₂ b c₂ = discrim a₁ b c₁) (h : Int.gcd a₁ a₂ = 1) :
    a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ ∃ j : ℤ, c₁ = j * a₂ ∧ c₂ = j * a₁ := by
  have ha₁ : a₁ ≠ 0 := by
    rintro rfl
    exact hD ⟨b, by simp only [discrim, mul_zero, sub_zero]; ring⟩
  have ha₂ : a₂ ≠ 0 := by
    rintro rfl
    apply hD
    rw [show discrim 0 b c₂ = b ^ 2 from by simp only [discrim, mul_zero, sub_zero]; ring] at hdisc
    exact ⟨b, by rw [← hdisc]; ring⟩
  have hac : a₁ * c₁ = a₂ * c₂ := by
    simp only [discrim] at hdisc
    have h4 : (4 : ℤ) * (a₁ * c₁) = 4 * (a₂ * c₂) := by linear_combination hdisc
    exact mul_left_cancel₀ (by norm_num) h4
  have hcop : IsCoprime a₁ a₂ := Int.isCoprime_iff_gcd_eq_one.mpr h
  obtain ⟨j, hj⟩ : a₁ ∣ c₂ :=
    hcop.dvd_of_dvd_mul_left ⟨c₁, by linear_combination hac.symm⟩
  refine ⟨ha₁, ha₂, j, ?_, ?_⟩
  · apply mul_left_cancel₀ ha₁
    rw [hac, hj]
    ring
  · rw [hj]
    ring

/-- Dirichlet's aligned composition: the composition of primitive aligned
forms is primitive, has the same discriminant, and stays positive. -/
theorem composition_of_aligned {a₁ a₂ b c₁ c₂ j : ℤ}
    (hp₁ : Primitive a₁ b c₁) (hp₂ : Primitive a₂ b c₂)
    (hj₁ : c₁ = j * a₂) (hj₂ : c₂ = j * a₁) :
    Primitive (a₁ * a₂) b j ∧ discrim (a₁ * a₂) b j = discrim a₁ b c₁ ∧
      (0 < a₁ → 0 < a₂ → 0 < a₁ * a₂) := by
  refine ⟨?_, ?_, fun h₁ h₂ => mul_pos h₁ h₂⟩
  · unfold Primitive at *
    by_contra hne
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
    have hpg' : (p : ℤ) ∣ (Int.gcd (Int.gcd (a₁ * a₂) b) j : ℤ) :=
      Int.natCast_dvd_natCast.mpr hpg
    have h12 : (p : ℤ) ∣ (Int.gcd (a₁ * a₂) b : ℤ) := hpg'.trans (Int.gcd_dvd_left _ _)
    have hA : (p : ℤ) ∣ a₁ * a₂ := h12.trans (Int.gcd_dvd_left _ _)
    have hB : (p : ℤ) ∣ b := h12.trans (Int.gcd_dvd_right _ _)
    have hJ : (p : ℤ) ∣ j := hpg'.trans (Int.gcd_dvd_right _ _)
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpp.dvd_or_dvd hA with h | h
    · have hc₁ : (p : ℤ) ∣ c₁ := by rw [hj₁]; exact dvd_mul_of_dvd_left hJ a₂
      have hdvd : p ∣ Int.gcd (Int.gcd a₁ b) c₁ := int_dvd_gcd_three h hB hc₁
      rw [hp₁] at hdvd
      exact hp.not_dvd_one hdvd
    · have hc₂ : (p : ℤ) ∣ c₂ := by rw [hj₂]; exact dvd_mul_of_dvd_left hJ a₁
      have hdvd : p ∣ Int.gcd (Int.gcd a₂ b) c₂ := int_dvd_gcd_three h hB hc₂
      rw [hp₂] at hdvd
      exact hp.not_dvd_one hdvd
  · rw [hj₁]
    simp only [discrim]
    ring

/-! ## Moving common factors of the last coefficients -/

/-- Knapp's Lemma 1.11: a common factor of the last coefficients, coprime to
both first coefficients, can be moved to the first coefficients. -/
theorem mul_fst_div_snd {a₁ a₂ b c₁ c₂ l : ℤ}
    (h : proper (a₁, b, c₁) (a₂, b, c₂)) (hl : Int.gcd (Int.gcd a₁ a₂) l = 1)
    (hl₁ : l ∣ c₁) (hl₂ : l ∣ c₂) :
    proper (l * a₁, b, c₁ / l) (l * a₂, b, c₂ / l) := by
  rcases eq_or_ne l 0 with rfl | hl0
  · obtain rfl := zero_dvd_iff.mp hl₁
    obtain rfl := zero_dvd_iff.mp hl₂
    simpa using proper_refl ((0 : ℤ), b, (0 : ℤ))
  obtain ⟨p, q, r, s, hdet, he⟩ := proper_iff_exists.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨ha₂, hb, hc₂⟩ := he
  -- the middle coefficient equation forces `a₁ p q + b q r + c₁ r s = 0`
  have hE : a₁ * p * q + b * q * r + c₁ * r * s = 0 := by
    have h2 : 2 * (a₁ * p * q + b * q * r + c₁ * r * s) = 0 := by
      linear_combination (-1 : ℤ) * hb - b * hdet
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have h₁ : a₂ * q + c₁ * r = 0 := by linear_combination q * ha₂ + p * hE - c₁ * r * hdet
  have h₂ : a₁ * q + c₂ * r = 0 := by linear_combination r * hc₂ + s * hE - a₁ * q * hdet
  have hlq : l ∣ q := by
    obtain ⟨t₂, ht₂⟩ := hl₂
    obtain ⟨t₁, ht₁⟩ := hl₁
    have d₁ : l ∣ a₁ * q := by
      refine ⟨-(t₂ * r), ?_⟩
      linear_combination h₂ - ht₂ * r
    have d₂ : l ∣ a₂ * q := by
      refine ⟨-(t₁ * r), ?_⟩
      linear_combination h₁ - ht₁ * r
    have e : (Int.gcd a₁ a₂ : ℤ) * q = Int.gcdA a₁ a₂ * (a₁ * q) + Int.gcdB a₁ a₂ * (a₂ * q) := by
      rw [Int.gcd_eq_gcd_ab]
      ring
    have hg : l ∣ (Int.gcd a₁ a₂ : ℤ) * q := by
      rw [e]
      exact dvd_add (dvd_mul_of_dvd_right d₁ _) (dvd_mul_of_dvd_right d₂ _)
    have hcop : IsCoprime l (Int.gcd a₁ a₂ : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact hl
    exact hcop.dvd_of_dvd_mul_left hg
  obtain ⟨q', rfl⟩ := hlq
  obtain ⟨c₁', rfl⟩ := hl₁
  obtain ⟨c₂', rfl⟩ := hl₂
  rw [Int.mul_ediv_cancel_left c₁' hl0, Int.mul_ediv_cancel_left c₂' hl0]
  refine ⟨p, q', l * r, s, by linear_combination hdet, ?_⟩
  simp only [substitute, Prod.mk.injEq]
  refine ⟨by linear_combination l * ha₂, by linear_combination hb, ?_⟩
  exact mul_left_cancel₀ hl0 (by linear_combination hc₂)

theorem proper_subst {f : ℤ × ℤ × ℤ} {u v w z : ℤ} (h : u * z - v * w = 1) :
    proper f (substitute f.1 f.2.1 f.2.2 u v w z) :=
  ⟨u, v, w, z, h, rfl⟩

/-- A form with nonsquare discriminant has nonzero first coefficient. -/
theorem fst_ne_zero_of_not_isSquare {a b c : ℤ} (h : ¬ IsSquare (discrim a b c)) : a ≠ 0 := by
  rintro rfl
  exact h ⟨b, by simp only [discrim, mul_zero, sub_zero]; ring⟩

/-- Every primitive value of a form is represented at a primitive vector. -/
theorem exists_properlyEquivalent_fst_eq (f : ℤ × ℤ × ℤ) {x₀ y₀ : ℤ} (h : Int.gcd x₀ y₀ = 1) :
    ∃ b' c' : ℤ,
      proper f (f.1 * x₀ ^ 2 + f.2.1 * x₀ * y₀ + f.2.2 * y₀ ^ 2, b', c') ∧
      discrim (f.1 * x₀ ^ 2 + f.2.1 * x₀ * y₀ + f.2.2 * y₀ ^ 2) b' c' =
        discrim f.1 f.2.1 f.2.2 := by
  obtain ⟨γ, h₀, h₁⟩ := (Int.isCoprime_iff_gcd_eq_one.mpr h).exists_SL2_col 0
  set p : ℤ := (↑γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 with hp
  set q : ℤ := (↑γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 with hq
  set r : ℤ := (↑γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 with hr
  set s : ℤ := (↑γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 with hs
  have hdet : p * s - q * r = 1 := by
    rw [hp, hq, hr, hs, ← Matrix.det_fin_two (↑γ : Matrix (Fin 2) (Fin 2) ℤ),
      Matrix.SpecialLinearGroup.det_coe]
  have hx : p = x₀ := h₀
  have hy : r = y₀ := h₁
  have hfst : (substitute f.1 f.2.1 f.2.2 p q r s).1 =
      f.1 * x₀ ^ 2 + f.2.1 * x₀ * y₀ + f.2.2 * y₀ ^ 2 := by
    simp only [substitute]
    rw [hx, hy]
  refine ⟨(substitute f.1 f.2.1 f.2.2 p q r s).2.1,
    (substitute f.1 f.2.1 f.2.2 p q r s).2.2, ?_, ?_⟩
  · rw [← hfst]
    exact proper_subst hdet
  · rw [← hfst]
    exact proper_discrim (proper_subst hdet)

/-! ## Primitively represented values

The next lemma is Knapp's Lemma 1.10: a primitive form represents a value coprime to any given
nonzero integer at a primitive vector.  The witnesses are the products of the primes dividing `m`
and `a` but not `c`, and of the primes dividing `m` but not `a`; each prime dividing `m` then
avoids the value by one of three cases. -/

theorem exists_gcd_eq_one_value {a b c m : ℤ} (hprim : Primitive a b c) (hm : m ≠ 0) :
    ∃ x₀ y₀ : ℤ, Int.gcd x₀ y₀ = 1 ∧ Int.gcd m (a * x₀ ^ 2 + b * x₀ * y₀ + c * y₀ ^ 2) = 1 := by
  classical
  set S := m.natAbs.primeFactors with hS
  set TX := S.filter (fun p : ℕ => (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c) with hTX
  set TY := S.filter (fun p : ℕ => ¬ (p : ℤ) ∣ a) with hTY
  set X : ℕ := ∏ p ∈ TX, p with hX
  set Y : ℕ := ∏ p ∈ TY, p with hY
  -- membership in a product of primes, for a subfamily of the prime factors of `m`
  have mem : ∀ {T : Finset ℕ}, T ⊆ S → ∀ {p : ℕ}, p.Prime → (p ∣ ∏ q ∈ T, q ↔ p ∈ T) := by
    intro T hT p hp
    constructor
    · intro hd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hd
      have hq' : q.Prime := Nat.prime_of_mem_primeFactors (hT hq)
      rwa [(Nat.prime_dvd_prime_iff_eq hp hq').mp hpq]
    · intro hpT
      exact Finset.dvd_prod_of_mem _ hpT
  have hXiff : ∀ {p : ℕ}, p.Prime → p ∈ S → ((p : ℤ) ∣ (X : ℤ) ↔ (p : ℤ) ∣ a ∧ ¬ (p : ℤ) ∣ c) := by
    intro p hp hpS
    rw [Int.natCast_dvd_natCast, hX, mem (Finset.filter_subset _ _) hp, Finset.mem_filter]
    exact and_iff_right hpS
  have hYiff : ∀ {p : ℕ}, p.Prime → p ∈ S → ((p : ℤ) ∣ (Y : ℤ) ↔ ¬ (p : ℤ) ∣ a) := by
    intro p hp hpS
    rw [Int.natCast_dvd_natCast, hY, mem (Finset.filter_subset _ _) hp, Finset.mem_filter]
    exact and_iff_right hpS
  refine ⟨(X : ℤ), (Y : ℤ), ?_, ?_⟩
  · rw [Int.gcd_natCast_natCast]
    refine Nat.coprime_of_dvd fun p hp hpX hpY => ?_
    have h₁ := (mem (Finset.filter_subset _ _) hp).mp hpX
    have h₂ := (mem (Finset.filter_subset _ _) hp).mp hpY
    exact (Finset.mem_filter.mp h₂).2 (Finset.mem_filter.mp h₁).2.1
  · rw [Int.gcd_eq_natAbs]
    refine Nat.coprime_of_dvd fun p hp hpm hpv => ?_
    have hpS : p ∈ S := Nat.mem_primeFactors.mpr ⟨hp, hpm, Int.natAbs_ne_zero.mpr hm⟩
    have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hv : (p : ℤ) ∣ a * (X : ℤ) ^ 2 + b * (X : ℤ) * (Y : ℤ) + c * (Y : ℤ) ^ 2 :=
      Int.natCast_dvd.mpr hpv
    have hnot1 : ¬ (p : ℤ) ∣ ((1 : ℕ) : ℤ) := fun h =>
      hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
    by_cases ha : (p : ℤ) ∣ a
    · by_cases hc : (p : ℤ) ∣ c
      · -- `p` divides `a` and `c`, hence not `X` or `Y`; it must divide `b`, against primitivity
        have nX : ¬ (p : ℤ) ∣ (X : ℤ) := fun h => ((hXiff hp hpS).mp h).2 hc
        have nY : ¬ (p : ℤ) ∣ (Y : ℤ) := fun h => (hYiff hp hpS).mp h ha
        have hbXY : (p : ℤ) ∣ b * (X : ℤ) * (Y : ℤ) := by
          have e : b * (X : ℤ) * (Y : ℤ) =
              (a * (X : ℤ) ^ 2 + b * (X : ℤ) * (Y : ℤ) + c * (Y : ℤ) ^ 2)
                - a * (X : ℤ) ^ 2 - c * (Y : ℤ) ^ 2 := by ring
          rw [e]
          exact dvd_sub (dvd_sub hv (dvd_mul_of_dvd_left ha _)) (dvd_mul_of_dvd_left hc _)
        have hb : (p : ℤ) ∣ b := by
          rcases hpp.dvd_or_dvd hbXY with h | h
          · rcases hpp.dvd_or_dvd h with h | h
            · exact h
            · exact absurd h nX
          · exact absurd h nY
        refine hnot1 ?_
        rw [← hprim]
        exact Int.natCast_dvd_natCast.mpr (int_dvd_gcd_three ha hb hc)
      · -- `p` divides `a` but not `c`: it divides `X` and not `Y`, so it divides `c * Y ^ 2`
        have hXp : (p : ℤ) ∣ (X : ℤ) := (hXiff hp hpS).mpr ⟨ha, hc⟩
        have nY : ¬ (p : ℤ) ∣ (Y : ℤ) := fun h => (hYiff hp hpS).mp h ha
        have hcY : (p : ℤ) ∣ c * (Y : ℤ) ^ 2 := by
          have e : c * (Y : ℤ) ^ 2 =
              (a * (X : ℤ) ^ 2 + b * (X : ℤ) * (Y : ℤ) + c * (Y : ℤ) ^ 2)
                - a * (X : ℤ) ^ 2 - b * (X : ℤ) * (Y : ℤ) := by ring
          rw [e]
          exact dvd_sub (dvd_sub hv (dvd_mul_of_dvd_left ha _))
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hXp _) _)
        rcases hpp.dvd_or_dvd hcY with h | h
        · exact hc h
        · exact nY (hpp.dvd_of_dvd_pow h)
    · -- `p` does not divide `a`: it divides `Y` and not `X`, so it divides `a * X ^ 2`
      have hYp : (p : ℤ) ∣ (Y : ℤ) := (hYiff hp hpS).mpr ha
      have nX : ¬ (p : ℤ) ∣ (X : ℤ) := fun h => ha ((hXiff hp hpS).mp h).1
      have haX : (p : ℤ) ∣ a * (X : ℤ) ^ 2 := by
        have e : a * (X : ℤ) ^ 2 =
            (a * (X : ℤ) ^ 2 + b * (X : ℤ) * (Y : ℤ) + c * (Y : ℤ) ^ 2)
              - b * (X : ℤ) * (Y : ℤ) - c * (Y : ℤ) ^ 2 := by ring
        rw [e]
        exact dvd_sub (dvd_sub hv (dvd_mul_of_dvd_right hYp _))
          (dvd_mul_of_dvd_right (dvd_pow hYp two_ne_zero) _)
      rcases hpp.dvd_or_dvd haX with h | h
      · exact ha h
      · exact nX (hpp.dvd_of_dvd_pow h)

/-- Proper equivalence with a negative discriminant preserves the sign of the first
coefficient (the first coefficient is the value of the form at a nonzero vector). -/
theorem fst_pos_of_proper {f g : ℤ × ℤ × ℤ} (h : proper f g) (hf : 0 < f.1)
    (hd : discrim f.1 f.2.1 f.2.2 < 0) : 0 < g.1 := by
  obtain ⟨p, q, r, s, hdet, hg⟩ := proper_iff_exists.mp h
  have hg1 : g.1 = f.1 * p ^ 2 + f.2.1 * p * r + f.2.2 * r ^ 2 := by rw [hg]
  rw [hg1]
  have h4 : 4 * f.1 * (f.1 * p ^ 2 + f.2.1 * p * r + f.2.2 * r ^ 2) =
      (2 * f.1 * p + f.2.1 * r) ^ 2 - discrim f.1 f.2.1 f.2.2 * r ^ 2 := by
    simp only [discrim]
    ring
  rcases eq_or_ne r 0 with hr | hr
  · subst hr
    have hp0 : p ≠ 0 := by
      intro h0
      rw [h0] at hdet
      simp at hdet
    nlinarith [sq_pos_of_ne_zero hp0, hf]
  · have hpos : 0 < (2 * f.1 * p + f.2.1 * r) ^ 2 - discrim f.1 f.2.1 f.2.2 * r ^ 2 := by
      nlinarith [sq_nonneg (2 * f.1 * p + f.2.1 * r), sq_pos_of_ne_zero hr, hd]
    nlinarith [h4, hpos, hf]

/-- Knapp's Theorem 1.12(a): two classes of forms of one nonsquare discriminant contain
united (in particular aligned) representatives whose first coefficients are coprime to any
given nonzero integer. -/
theorem exists_aligned {f₁ f₂ : ℤ × ℤ × ℤ}
    (hp₁ : Primitive f₁.1 f₁.2.1 f₁.2.2) (hp₂ : Primitive f₂.1 f₂.2.1 f₂.2.2)
    (hD : ¬ IsSquare (discrim f₁.1 f₁.2.1 f₁.2.2))
    (hdisc : discrim f₂.1 f₂.2.1 f₂.2.2 = discrim f₁.1 f₁.2.1 f₁.2.2) {m : ℤ} (hm : m ≠ 0) :
    ∃ a₁ a₂ b c₁ c₂ j : ℤ, proper f₁ (a₁, b, c₁) ∧ proper f₂ (a₂, b, c₂) ∧
      c₁ = j * a₂ ∧ c₂ = j * a₁ ∧ Int.gcd a₁ a₂ = 1 ∧ Int.gcd a₁ m = 1 ∧
      Int.gcd a₂ m = 1 := by
  obtain ⟨x, y, hxy, hm₁⟩ := exists_gcd_eq_one_value hp₁ hm
  obtain ⟨b₁, c₁', he₁, hd₁⟩ := exists_properlyEquivalent_fst_eq f₁ hxy
  set A₁ := f₁.1 * x ^ 2 + f₁.2.1 * x * y + f₁.2.2 * y ^ 2 with hA₁
  have hA₁0 : A₁ ≠ 0 :=
    fst_ne_zero_of_not_isSquare (b := b₁) (c := c₁') (by rw [hd₁]; exact hD)
  obtain ⟨x', y', hxy', hm₂⟩ := exists_gcd_eq_one_value hp₂ (mul_ne_zero hm hA₁0)
  obtain ⟨b₂, c₂', he₂, hd₂⟩ := exists_properlyEquivalent_fst_eq f₂ hxy'
  set A₂ := f₂.1 * x' ^ 2 + f₂.2.1 * x' * y' + f₂.2.2 * y' ^ 2 with hA₂
  have hc₂ : IsCoprime (m * A₁) A₂ := Int.isCoprime_iff_gcd_eq_one.mpr hm₂
  have hcopA : IsCoprime A₁ A₂ := hc₂.of_mul_left_right
  have hcopm : IsCoprime m A₂ := hc₂.of_mul_left_left
  -- the two middle coefficients have the same parity
  obtain ⟨u₁, hu₁⟩ := Int.even_mul_pred_self b₁
  obtain ⟨u₂, hu₂⟩ := Int.even_mul_pred_self b₂
  set t := 2 * (A₂ * c₂' - A₁ * c₁') - u₂ + u₁ with ht_def
  have ht : b₂ - b₁ = 2 * t := by
    simp only [discrim] at hd₁ hd₂ hdisc
    linear_combination -hu₂ + hu₁ + hd₂ - hd₁ + hdisc
  obtain ⟨u, v, huv⟩ := hcopA
  have T₁ := proper_translate A₁ b₁ c₁' (u * t)
  have T₂ := proper_translate A₂ b₂ c₂' (-(v * t))
  have hbb : b₂ + 2 * A₂ * -(v * t) = b₁ + 2 * A₁ * (u * t) := by
    linear_combination ht - 2 * t * huv
  rw [hbb] at T₂
  have E₁ := proper_trans he₁ T₁
  have E₂ := proper_trans he₂ T₂
  set b := b₁ + 2 * A₁ * (u * t) with hb_def
  set C₁ := c₁' + b₁ * (u * t) + A₁ * (u * t) ^ 2 with hC₁
  set C₂ := c₂' + b₂ * -(v * t) + A₂ * (-(v * t)) ^ 2 with hC₂
  have hDa : discrim A₁ b C₁ = discrim f₁.1 f₁.2.1 f₁.2.2 := proper_discrim E₁
  have hDb : discrim A₂ b C₂ = discrim f₂.1 f₂.2.1 f₂.2.2 := proper_discrim E₂
  have hgA : Int.gcd A₁ A₂ = 1 := Int.isCoprime_iff_gcd_eq_one.mp ⟨u, v, huv⟩
  obtain ⟨-, -, j, hj₁, hj₂⟩ := exists_eq_mul_of_gcd_eq_one (b := b) (c₁ := C₁) (c₂ := C₂)
    (by rw [hDa]; exact hD) (by rw [hDb, hDa]; exact hdisc) hgA
  exact ⟨A₁, A₂, b, C₁, C₂, j, E₁, E₂, hj₁, hj₂, hgA,
    by rw [Int.gcd_comm]; exact hm₁, Int.isCoprime_iff_gcd_eq_one.mp hcopm.symm⟩

/-- Lemma 1.11 with the common factor already displayed in the last coefficients. -/
theorem proper_mul_fst {a₁ a₂ b c₁ c₂ l : ℤ} (hl0 : l ≠ 0)
    (h : proper (a₁, b, l * c₁) (a₂, b, l * c₂)) (hl : Int.gcd (Int.gcd a₁ a₂) l = 1) :
    proper (l * a₁, b, c₁) (l * a₂, b, c₂) := by
  have h' := mul_fst_div_snd h hl (dvd_mul_right l c₁) (dvd_mul_right l c₂)
  rwa [Int.mul_ediv_cancel_left c₁ hl0, Int.mul_ediv_cancel_left c₂ hl0] at h'

/-- The step (∗∗) of Knapp's proof of Theorem 1.12(b): compositions of united forms agree
when the two pairs of first coefficients are coprime. -/
theorem composition_of_coprime {a₁ a₂ b c₁ c₂ j a₁' a₂' b' c₁' c₂' j' : ℤ}
    (hD : ¬ IsSquare (discrim a₁ b c₁))
    (hj₁ : c₁ = j * a₂) (hj₂ : c₂ = j * a₁) (hj₁' : c₁' = j' * a₂') (hj₂' : c₂' = j' * a₁')
    (h₁ : proper (a₁, b, c₁) (a₁', b', c₁')) (h₂ : proper (a₂, b, c₂) (a₂', b', c₂'))
    (hcop : IsCoprime (a₁ * a₂) (a₁' * a₂')) :
    proper (a₁ * a₂, b, j) (a₁' * a₂', b', j') := by
  have hdisc' : discrim a₁' b' c₁' = discrim a₁ b c₁ := proper_discrim h₁
  have hdisc : b' ^ 2 - 4 * a₁' * c₁' = b ^ 2 - 4 * a₁ * c₁ := hdisc'
  have hne : ∀ {a b₀ c : ℤ}, discrim a b₀ c = discrim a₁ b c₁ → a ≠ 0 :=
    fun h => fst_ne_zero_of_not_isSquare (by rw [h]; exact hD)
  have ha₁ : a₁ ≠ 0 := hne rfl
  have ha₂ : a₂ ≠ 0 := hne (a := a₂) (b₀ := b) (c := c₂) (by
    simp only [discrim]
    rw [hj₁, hj₂]
    ring)
  have ha₁' : a₁' ≠ 0 := hne hdisc'
  have hdisc₂' : discrim a₂' b' c₂' = discrim a₁ b c₁ := by
    have e : a₂' * c₂' = a₁' * c₁' := by rw [hj₁', hj₂']; ring
    simp only [discrim]
    linear_combination hdisc - 4 * e
  have ha₂' : a₂' ≠ 0 := hne (a := a₂') (b₀ := b') (c := c₂') hdisc₂'
  have hc₁ : IsCoprime a₁ (a₁' * a₂') := hcop.of_mul_left_left
  have hc₂ : IsCoprime a₁ a₂' := hc₁.of_mul_right_right
  obtain ⟨B, hB, hB'⟩ := exists_modEq_two_mul hcop (two_dvd_sub_of_discrim_eq hdisc')
  obtain ⟨l, hl⟩ : 2 * (a₁ * a₂) ∣ B - b := hB.symm.dvd
  obtain ⟨l', hl'⟩ : 2 * (a₁' * a₂') ∣ B - b' := hB'.symm.dvd
  obtain ⟨n, hn⟩ : ∃ n, B ^ 2 - (b ^ 2 - 4 * a₁ * c₁) = 4 * (a₁ * a₂) * n :=
    ⟨a₁ * a₂ * l ^ 2 + b * l + j, by
      rw [hj₁]
      linear_combination (B + b + 2 * (a₁ * a₂) * l) * hl⟩
  obtain ⟨k, hk⟩ : ∃ k, B ^ 2 - (b ^ 2 - 4 * a₁ * c₁) = 4 * (a₁' * a₂') * k :=
    ⟨a₁' * a₂' * l' ^ 2 + b' * l' + j', by
      rw [← hdisc, hj₁']
      linear_combination (B + b' + 2 * (a₁' * a₂') * l') * hl'⟩
  have hac : a₁ * a₂ * n = a₁' * a₂' * k := by
    have h4 : 4 * (a₁ * a₂ * n) = 4 * (a₁' * a₂' * k) := by linear_combination hk - hn
    exact mul_left_cancel₀ (by norm_num) h4
  obtain ⟨m, hm⟩ : a₁ ∣ k := hc₁.dvd_of_dvd_mul_left ⟨a₂ * n, by linear_combination -hac⟩
  have hX : B ^ 2 - (b ^ 2 - 4 * a₁ * c₁) = 4 * (a₁' * a₂') * (a₁ * m) := by rw [hk, hm]
  have E₁ : proper (a₁, b, c₁) (a₁, B, a₂' * (a₁' * m)) :=
    proper_of_eq_add ha₁ (l := a₂ * l) (by linarith)
      (by simp only [discrim]; linear_combination hX)
  have E₂ : proper (a₁', b', c₁') (a₁', B, a₂' * (a₁ * m)) :=
    proper_of_eq_add ha₁' (l := a₂' * l') (by linarith)
      (by simp only [discrim]; linear_combination hX - hdisc)
  have E₃ : proper (a₂, b, c₂) (a₂, B, a₁ * n) :=
    proper_of_eq_add ha₂ (l := a₁ * l) (by linarith)
      (by simp only [discrim]; linear_combination hn + 4 * a₂ * hj₂ - 4 * a₁ * hj₁)
  have E₄ : proper (a₂', b', c₂') (a₂', B, a₁ * (a₁' * m)) :=
    proper_of_eq_add ha₂' (l := a₁' * l') (by linarith)
      (by simp only [discrim]
          linear_combination hX - hdisc + 4 * a₂' * hj₂' - 4 * a₁' * hj₁')
  have E₅ : proper (a₁ * a₂, b, j) (a₁ * a₂, B, n) :=
    proper_of_eq_add (mul_ne_zero ha₁ ha₂) (l := l) (by linarith)
      (by simp only [discrim]; linear_combination hn - 4 * a₁ * hj₁)
  have E₆ : proper (a₁' * a₂', b', j') (a₁' * a₂', B, a₁ * m) :=
    proper_of_eq_add (mul_ne_zero ha₁' ha₂') (l := l') (by linarith)
      (by simp only [discrim]; linear_combination hX - hdisc - 4 * a₁' * hj₁')
  have hA := proper_mul_fst ha₂' (proper_trans (proper_symm E₁) (proper_trans h₁ E₂))
    (Int.isCoprime_iff_gcd_eq_one.mp (hc₂.of_isCoprime_of_dvd_left (Int.gcd_dvd_left _ _)))
  have hB₂ := proper_mul_fst ha₁ (proper_trans (proper_symm E₃) (proper_trans h₂ E₄))
    (Int.isCoprime_iff_gcd_eq_one.mp (hc₂.symm.of_isCoprime_of_dvd_left (Int.gcd_dvd_right _ _)))
  rw [mul_comm a₂' a₁, mul_comm a₂' a₁'] at hA
  exact proper_trans E₅ (proper_trans hB₂ (proper_trans hA (proper_symm E₆)))

/-- Knapp's Theorem 1.12(b): the class of the composition of aligned forms is independent of
the chosen united representatives. -/
theorem composition_class_well_defined
    {a₁' a₂' b' c₁' c₂' j' a₁'' a₂'' b'' c₁'' c₂'' j'' : ℤ}
    (hp₁ : Primitive a₁' b' c₁') (hp₂ : Primitive a₂' b' c₂')
    (hD : ¬ IsSquare (discrim a₁' b' c₁'))
    (hj₁' : c₁' = j' * a₂') (hj₂' : c₂' = j' * a₁')
    (hj₁'' : c₁'' = j'' * a₂'') (hj₂'' : c₂'' = j'' * a₁'')
    (h₁ : proper (a₁', b', c₁') (a₁'', b'', c₁''))
    (h₂ : proper (a₂', b', c₂') (a₂'', b'', c₂'')) :
    proper (a₁' * a₂', b', j') (a₁'' * a₂'', b'', j'') := by
  have hdisc₂ : discrim a₂' b' c₂' = discrim a₁' b' c₁' := by
    simp only [discrim]
    rw [hj₁', hj₂']
    ring
  have hne : ∀ {a b₀ c : ℤ}, discrim a b₀ c = discrim a₁' b' c₁' → a ≠ 0 :=
    fun h => fst_ne_zero_of_not_isSquare (by rw [h]; exact hD)
  have hm : a₁' * a₂' * (a₁'' * a₂'') ≠ 0 :=
    mul_ne_zero (mul_ne_zero (hne rfl) (hne hdisc₂))
      (mul_ne_zero (hne (proper_discrim h₁)) (hne ((proper_discrim h₂).trans hdisc₂)))
  obtain ⟨a₁, a₂, b, c₁, c₂, j, e₁, e₂, hj₁, hj₂, -, hm₁, hm₂⟩ :=
    exists_aligned (f₁ := (a₁', b', c₁')) (f₂ := (a₂', b', c₂')) hp₁ hp₂ hD hdisc₂ hm
  have hcm : IsCoprime (a₁ * a₂) (a₁' * a₂' * (a₁'' * a₂'')) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr hm₁).mul_left (Int.isCoprime_iff_gcd_eq_one.mpr hm₂)
  have hD₀ : ¬ IsSquare (discrim a₁ b c₁) := by
    rw [proper_discrim e₁]
    exact hD
  have k₁ := composition_of_coprime hD₀ hj₁ hj₂ hj₁' hj₂' (proper_symm e₁) (proper_symm e₂)
    (hcm.of_isCoprime_of_dvd_right (dvd_mul_right _ _))
  have k₂ := composition_of_coprime hD₀ hj₁ hj₂ hj₁'' hj₂''
    (proper_trans (proper_symm e₁) h₁) (proper_trans (proper_symm e₂) h₂)
    (hcm.of_isCoprime_of_dvd_right (dvd_mul_left _ _))
  exact proper_trans (proper_symm k₁) k₂

end CG


/-! ## The class group of primitive positive definite forms

Proper equivalence is an equivalence relation on primitive positive definite forms of a fixed
discriminant, and the quotient carries a commutative group structure: Dirichlet's composition of
aligned forms.  This section specialises to negative discriminants, where every class has a
Gauss-reduced representative, so the quotient is finite and its cardinality is
`gaussClassNumber`. -/

open CG

/-- Proper equivalence as a setoid on primitive positive definite forms of discriminant `D`. -/
def properSetoid (D : ℤ) : Setoid (Form D) where
  r f g := proper f.1 g.1
  iseqv := ⟨fun f => proper_refl f.1, fun h => proper_symm h, fun h₁ h₂ => proper_trans h₁ h₂⟩

/-- The set of proper equivalence classes of primitive positive definite forms of
discriminant `D`.  For `D < 0` this is the form class group. -/
def PosDefClass (D : ℤ) : Type := Quotient (properSetoid D)

/-- The class of the primitive positive definite form `(a, b, c)` of discriminant `D`. -/
def mk {D : ℤ} (a b c : ℤ) (ha : 0 < a) (hd : discrim a b c = D) (hp : Primitive a b c) :
    PosDefClass D :=
  Quotient.mk _ ⟨(a, b, c), ha, hd, hp⟩

/-- Two primitive positive definite forms of discriminant `D` define the same class exactly when
they are properly equivalent. -/
theorem mk_eq_mk_iff {D : ℤ} {a b c a' b' c' : ℤ} {ha : 0 < a} {hd : discrim a b c = D}
    {hp : Primitive a b c} {ha' : 0 < a'} {hd' : discrim a' b' c' = D}
    {hp' : Primitive a' b' c'} :
    mk a b c ha hd hp = mk a' b' c' ha' hd' hp' ↔ proper (a, b, c) (a', b', c') :=
  ⟨fun h => Quotient.exact (s := properSetoid _) h, fun h => Quotient.sound (s := properSetoid _) h⟩

/-- Every class is the class of a primitive positive definite form of discriminant `D`. -/
private theorem exists_mk {D : ℤ} (x : PosDefClass D) :
    ∃ (a b c : ℤ) (ha : 0 < a) (hd : discrim a b c = D) (hp : Primitive a b c),
      mk a b c ha hd hp = x := by
  induction x using Quotient.inductionOn with
  | h f =>
    obtain ⟨⟨a, b, c⟩, ha, hd, hp⟩ := f
    exact ⟨a, b, c, ha, hd, hp, rfl⟩

/-- A negative integer is not a square. -/
theorem not_isSquare_of_neg {D : ℤ} (hD : D < 0) : ¬ IsSquare D := by
  rintro ⟨k, hk⟩
  nlinarith [sq_nonneg k]

/-- A form with middle coefficient congruent to `b` modulo `2a` is properly equivalent to a
form with middle coefficient `B`. -/
theorem translate {a b c B : ℤ} (ha : a ≠ 0) (hB : B ≡ b [ZMOD 2 * a]) :
    ∃ (l C : ℤ), B = b + 2 * a * l ∧ proper (a, b, c) (a, B, C) := by
  obtain ⟨l, hl⟩ : 2 * a ∣ B - b := Int.modEq_iff_dvd.mp hB.symm
  refine ⟨l, c + b * l + a * l ^ 2, by linear_combination hl, ?_⟩
  have h := proper_translate a b c l
  rw [show b + 2 * a * l = B by linear_combination -hl] at h
  exact h

/-- **Dirichlet composition exists.** For `D < 0` any two classes contain aligned forms
`(a₁, b, c₁)` and `(a₂, b, c₂)`, and the composition `(a₁a₂, b, j)` is again a primitive
positive definite form of discriminant `D`. -/
theorem exists_mul {D : ℤ} (hD : D < 0) (x y : PosDefClass D) :
    ∃ z : PosDefClass D, ∃ (a₁ a₂ b c₁ c₂ j : ℤ) (ha₁ : 0 < a₁)
      (hd₁ : discrim a₁ b c₁ = D) (hp₁ : Primitive a₁ b c₁) (ha₂ : 0 < a₂)
      (hd₂ : discrim a₂ b c₂ = D) (hp₂ : Primitive a₂ b c₂)
      (hd : discrim (a₁ * a₂) b j = D) (hp : Primitive (a₁ * a₂) b j),
      mk a₁ b c₁ ha₁ hd₁ hp₁ = x ∧ mk a₂ b c₂ ha₂ hd₂ hp₂ = y ∧
        c₁ = j * a₂ ∧ c₂ = j * a₁ ∧ z = mk (a₁ * a₂) b j (mul_pos ha₁ ha₂) hd hp := by
  obtain ⟨a, b, c, ha, hd, hp, rfl⟩ := exists_mk x
  obtain ⟨a', b', c', ha', hd', hp', rfl⟩ := exists_mk y
  have hns : ¬ IsSquare (discrim a b c) := by rw [hd]; exact not_isSquare_of_neg hD
  obtain ⟨a₁, a₂, B, c₁, c₂, j, e₁, e₂, hj₁, hj₂, -, -, -⟩ :=
    exists_aligned (f₁ := (a, b, c)) (f₂ := (a', b', c')) hp hp' hns (hd'.trans hd.symm)
      one_ne_zero
  have hd₁ : discrim a₁ B c₁ = D := (proper_discrim e₁).trans hd
  have hd₂ : discrim a₂ B c₂ = D := (proper_discrim e₂).trans hd'
  have hp₁ : Primitive a₁ B c₁ := e₁.primitive_iff.mpr hp
  have hp₂ : Primitive a₂ B c₂ := e₂.primitive_iff.mpr hp'
  have ha₁ : 0 < a₁ := (e₁.fst_pos_iff (by rw [hd]; exact hD)).mpr ha
  have ha₂ : 0 < a₂ := (e₂.fst_pos_iff (by rw [hd']; exact hD)).mpr ha'
  obtain ⟨hpj, hdj, -⟩ := composition_of_aligned hp₁ hp₂ hj₁ hj₂
  exact ⟨_, a₁, a₂, B, c₁, c₂, j, ha₁, hd₁, hp₁, ha₂, hd₂, hp₂, hdj.trans hd₁, hpj,
    (mk_eq_mk_iff.mpr e₁).symm, (mk_eq_mk_iff.mpr e₂).symm, hj₁, hj₂, rfl⟩

/-- The product of two classes: the class of the composition of aligned representatives. -/
noncomputable instance instMul (D : ℤ) [Fact (D < 0)] : Mul (PosDefClass D) :=
  ⟨fun x y => (exists_mul Fact.out x y).choose⟩

/-- **Dirichlet composition computes the product.** The product of the classes of the aligned
forms `(a₁, b, c₁)` and `(a₂, b, c₂)` is the class of their composition `(a₁a₂, b, j)`. -/
theorem mk_mul_mk {D : ℤ} [Fact (D < 0)] {a₁ a₂ b c₁ c₂ j : ℤ} {ha₁ : 0 < a₁}
    {hd₁ : discrim a₁ b c₁ = D} {hp₁ : Primitive a₁ b c₁} {ha₂ : 0 < a₂}
    {hd₂ : discrim a₂ b c₂ = D} {hp₂ : Primitive a₂ b c₂} (hj₁ : c₁ = j * a₂)
    (hj₂ : c₂ = j * a₁) {hd : discrim (a₁ * a₂) b j = D} {hp : Primitive (a₁ * a₂) b j} :
    mk a₁ b c₁ ha₁ hd₁ hp₁ * mk a₂ b c₂ ha₂ hd₂ hp₂ =
      mk (a₁ * a₂) b j (mul_pos ha₁ ha₂) hd hp := by
  obtain ⟨A₁, A₂, B, C₁, C₂, J, hA₁, hD₁, hP₁, hA₂, hD₂, hP₂, hD₃, hP₃, e₁, e₂, hJ₁, hJ₂,
    hz⟩ := (exists_mul Fact.out (mk a₁ b c₁ ha₁ hd₁ hp₁) (mk a₂ b c₂ ha₂ hd₂ hp₂)).choose_spec
  change (exists_mul Fact.out _ _).choose = _
  rw [hz, mk_eq_mk_iff]
  have hns : ¬ IsSquare (discrim A₁ B C₁) := by
    rw [hD₁]; exact not_isSquare_of_neg Fact.out
  exact composition_class_well_defined hP₁ hP₂ hns hJ₁ hJ₂ hj₁ hj₂ (mk_eq_mk_iff.mp e₁)
    (mk_eq_mk_iff.mp e₂)

/-- The discriminant of the form `(1, D % 2, (D % 2 - D) / 4)` is `D`, when `D` is `0` or `1`
modulo `4`. -/
theorem discrim_one_form {D : ℤ} (h4 : D % 4 = 0 ∨ D % 4 = 1) :
    discrim 1 (D % 2) ((D % 2 - D) / 4) = D := by
  have h2 : D % 2 = 0 ∨ D % 2 = 1 := Int.emod_two_eq_zero_or_one D
  rcases h2 with h2 | h2 <;> simp only [discrim, h2] <;> omega

/-- A form with first coefficient `1` is primitive. -/
theorem primitive_one_form (b c : ℤ) : Primitive 1 b c := by
  simp [Primitive]

/-- The identity class: the class of `(1, D % 2, (D % 2 - D) / 4)`. -/
noncomputable instance instOne (D : ℤ) [Fact (D % 4 = 0 ∨ D % 4 = 1)] : One (PosDefClass D) :=
  ⟨mk 1 (D % 2) ((D % 2 - D) / 4) one_pos (discrim_one_form Fact.out) (primitive_one_form _ _)⟩

theorem one_def {D : ℤ} [Fact (D % 4 = 0 ∨ D % 4 = 1)] :
    (1 : PosDefClass D) =
      mk 1 (D % 2) ((D % 2 - D) / 4) one_pos (discrim_one_form Fact.out)
        (primitive_one_form _ _) := rfl

/-- A form `(1, b, c)` of discriminant `D` is a translate of the identity form. -/
theorem mk_one_eq_one {D : ℤ} [Fact (D % 4 = 0 ∨ D % 4 = 1)] {b c : ℤ} {ha : 0 < (1 : ℤ)}
    {hd : discrim 1 b c = D} {hp : Primitive 1 b c} : mk 1 b c ha hd hp = 1 := by
  rw [one_def, mk_eq_mk_iff]
  obtain ⟨l, hl⟩ := two_dvd_sub_of_discrim_eq (h := discrim_one_form Fact.out |>.trans hd.symm)
  refine proper_of_eq_add one_ne_zero (l := l) (by linear_combination hl) ?_
  exact (discrim_one_form Fact.out).trans hd.symm

/-- The identity class is neutral for the product. -/
theorem mul_identity {D : ℤ} [Fact (D < 0)] [Fact (D % 4 = 0 ∨ D % 4 = 1)]
    (x : PosDefClass D) : x * 1 = x := by
  obtain ⟨a, b, c, ha, hd, hp, rfl⟩ := exists_mk x
  have hd' : discrim 1 b (a * c) = D := by rw [← hd]; simp only [discrim]; ring
  rw [← mk_one_eq_one (b := b) (c := a * c) (ha := one_pos) (hd := hd')
      (hp := primitive_one_form _ _),
    mk_mul_mk (j := c) (by ring) (by ring) (hd := by rw [mul_one]; exact hd)
      (hp := by rw [mul_one]; exact hp), mk_eq_mk_iff, mul_one]
  exact proper_refl _

theorem discrim_neg_middle (a b c : ℤ) : discrim a (-b) c = discrim a b c := by
  simp only [discrim, neg_sq]

theorem primitive_neg_middle (a b c : ℤ) : Primitive a (-b) c ↔ Primitive a b c := by
  unfold Primitive
  rw [Int.gcd_neg]

/-- Negating the middle coefficient transports proper equivalence. -/
theorem proper_neg_middle {f g : ℤ × ℤ × ℤ} (h : proper f g) :
    proper (f.1, -f.2.1, f.2.2) (g.1, -g.2.1, g.2.2) := by
  obtain ⟨u, v, w, z, hdet, hg⟩ := h
  refine ⟨u, -v, -w, z, by linear_combination hdet, ?_⟩
  rw [hg]
  simp only [substitute]
  exact Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- The inverse class: the class of `(a, -b, c)`. -/
noncomputable instance instInv (D : ℤ) : Inv (PosDefClass D) :=
  ⟨Quotient.map
    (fun f : Form D => ⟨(f.1.1, -f.1.2.1, f.1.2.2), f.2.1,
      by rw [discrim_neg_middle]; exact f.2.2.1,
      (primitive_neg_middle _ _ _).mpr f.2.2.2⟩)
    (fun _ _ h => proper_neg_middle h)⟩

/-- The inverse of the class of `(a, b, c)` is the class of `(a, -b, c)`. -/
theorem inv_mk {D : ℤ} {a b c : ℤ} {ha : 0 < a} {hd : discrim a b c = D}
    {hp : Primitive a b c} :
    (mk a b c ha hd hp)⁻¹ = mk a (-b) c ha (by rw [discrim_neg_middle]; exact hd)
      ((primitive_neg_middle a b c).mpr hp) := rfl

/-- The product of the classes of `(a, b, c)` and `(a, -b, c)` is the identity. -/
theorem mk_mul_mk_neg {D : ℤ} [Fact (D < 0)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] {a b c : ℤ}
    {ha : 0 < a} {hd : discrim a b c = D} {hp : Primitive a b c}
    {hd' : discrim a (-b) c = D} {hp' : Primitive a (-b) c} :
    mk a b c ha hd hp * mk a (-b) c ha hd' hp' = 1 := by
  have hdc : discrim c b a = D := by rw [← hd]; simp only [discrim]; ring
  have hflip : proper (a, -b, c) (c, b, a) := by
    simpa using proper_flip a (-b) c
  have hpc : Primitive c b a := hflip.primitive_iff.mpr hp'
  have hc : 0 < c := c_pos_of ha (by rw [hd]; exact Fact.out)
  have e : mk a (-b) c ha hd' hp' = mk c b a hc hdc hpc := mk_eq_mk_iff.mpr hflip
  have hd₁ : discrim 1 (-b) (a * c) = D := by rw [← hd]; simp only [discrim]; ring
  rw [e, mk_mul_mk (j := 1) (by ring) (by ring) (hd := by rw [← hd]; simp only [discrim]; ring)
      (hp := (composition_of_aligned hp hpc (j := 1) (by ring) (by ring)).1),
    ← mk_one_eq_one (b := -b) (c := a * c) (ha := one_pos) (hd := hd₁)
      (hp := primitive_one_form _ _),
    mk_eq_mk_iff]
  exact proper_flip (a * c) b 1

/-- The product of classes is commutative. -/
theorem mul_comm_class {D : ℤ} [Fact (D < 0)] (x y : PosDefClass D) : x * y = y * x := by
  obtain ⟨-, a₁, a₂, b, c₁, c₂, j, ha₁, hd₁, hp₁, ha₂, hd₂, hp₂, hd, hp, rfl, rfl, hj₁, hj₂,
    -⟩ := exists_mul Fact.out x y
  rw [mk_mul_mk hj₁ hj₂ (hd := hd) (hp := hp),
    mk_mul_mk hj₂ hj₁ (hd := by rw [mul_comm]; exact hd) (hp := by rw [mul_comm]; exact hp),
    mk_eq_mk_iff, mul_comm a₁ a₂]
  exact proper_refl _

/-- The product of classes is associative (Knapp's Theorem 1.12(c)). -/
theorem mul_assoc_class {D : ℤ} [Fact (D < 0)] (x y z : PosDefClass D) :
    x * y * z = x * (y * z) := by
  have hD : D < 0 := Fact.out
  have hns : ∀ {a b c : ℤ}, discrim a b c = D → ¬ IsSquare (discrim a b c) :=
    fun h => by rw [h]; exact not_isSquare_of_neg hD
  have hne : ∀ {a b c : ℤ}, discrim a b c = D → a ≠ 0 :=
    fun h => fst_ne_zero_of_not_isSquare (hns h)
  obtain ⟨a₁, b₁, c₁, ha₁, hd₁, hp₁, rfl⟩ := exists_mk x
  obtain ⟨a', b', c', ha', hd', hp', rfl⟩ := exists_mk y
  obtain ⟨a'', b'', c'', ha'', hd'', hp'', rfl⟩ := exists_mk z
  -- three forms whose first coefficients are pairwise coprime
  obtain ⟨x₂, y₂, hxy₂, hg₂⟩ := exists_gcd_eq_one_value hp' (hne hd₁)
  obtain ⟨b₂, c₂, e₂, -⟩ := exists_properlyEquivalent_fst_eq (a', b', c') hxy₂
  set a₂ := a' * x₂ ^ 2 + b' * x₂ * y₂ + c' * y₂ ^ 2 with ha₂def
  have hd₂ : discrim a₂ b₂ c₂ = D := (proper_discrim e₂).trans hd'
  obtain ⟨x₃, y₃, hxy₃, hg₃⟩ := exists_gcd_eq_one_value hp'' (mul_ne_zero (hne hd₁) (hne hd₂))
  obtain ⟨b₃, c₃, e₃, -⟩ := exists_properlyEquivalent_fst_eq (a'', b'', c'') hxy₃
  set a₃ := a'' * x₃ ^ 2 + b'' * x₃ * y₃ + c'' * y₃ ^ 2 with ha₃def
  have hd₃ : discrim a₃ b₃ c₃ = D := (proper_discrim e₃).trans hd''
  have h₁₂ : IsCoprime a₁ a₂ := Int.isCoprime_iff_gcd_eq_one.mpr hg₂
  have h₁₂₃ : IsCoprime (a₁ * a₂) a₃ := Int.isCoprime_iff_gcd_eq_one.mpr hg₃
  -- a common middle coefficient `B` congruent to each `bⱼ` modulo `2 aⱼ`
  obtain ⟨B₀, hB₀₁, hB₀₂⟩ := exists_modEq_two_mul h₁₂
    (two_dvd_sub_of_discrim_eq (hd₂.trans hd₁.symm))
  obtain ⟨B, hB, hB₃⟩ := exists_modEq_two_mul h₁₂₃ (b₁ := B₀) (b₂ := b₃) (by
    obtain ⟨t, ht⟩ := (Int.ModEq.of_dvd (⟨a₁, by ring⟩ : (2 : ℤ) ∣ 2 * a₁) hB₀₁).symm.dvd
    obtain ⟨u, hu⟩ := two_dvd_sub_of_discrim_eq (hd₃.trans hd₁.symm)
    exact ⟨u - t, by linear_combination hu - ht⟩)
  have hB₁ : B ≡ b₁ [ZMOD 2 * a₁] :=
    (Int.ModEq.of_dvd ⟨a₂, by ring⟩ hB).trans hB₀₁
  have hB₂ : B ≡ b₂ [ZMOD 2 * a₂] :=
    (Int.ModEq.of_dvd ⟨a₁, by ring⟩ hB).trans hB₀₂
  obtain ⟨l₁, C₁, -, E₁⟩ := translate (hne hd₁) hB₁
  obtain ⟨l₂, C₂, -, E₂⟩ := translate (hne hd₂) hB₂
  obtain ⟨l₃, C₃, -, E₃⟩ := translate (hne hd₃) hB₃
  have hD₁ : discrim a₁ B C₁ = D := (proper_discrim E₁).trans hd₁
  have hD₂ : discrim a₂ B C₂ = D := (proper_discrim E₂).trans hd₂
  have hD₃ : discrim a₃ B C₃ = D := (proper_discrim E₃).trans hd₃
  have hP₁ : Primitive a₁ B C₁ := E₁.primitive_iff.mpr hp₁
  have ha₂ : 0 < a₂ := fst_pos_of_proper e₂ ha' (by rw [hd']; exact hD)
  have ha₃ : 0 < a₃ := fst_pos_of_proper e₃ ha'' (by rw [hd'']; exact hD)
  have hP₂ : Primitive a₂ B C₂ := E₂.primitive_iff.mpr (e₂.primitive_iff.mpr hp')
  have hP₃ : Primitive a₃ B C₃ := E₃.primitive_iff.mpr (e₃.primitive_iff.mpr hp'')
  have k₁ : mk a₁ b₁ c₁ ha₁ hd₁ hp₁ = mk a₁ B C₁ ha₁ hD₁ hP₁ := mk_eq_mk_iff.mpr E₁
  have k₂ : mk a' b' c' ha' hd' hp' = mk a₂ B C₂ ha₂ hD₂ hP₂ :=
    mk_eq_mk_iff.mpr (proper_trans e₂ E₂)
  have k₃ : mk a'' b'' c'' ha'' hd'' hp'' = mk a₃ B C₃ ha₃ hD₃ hP₃ :=
    mk_eq_mk_iff.mpr (proper_trans e₃ E₃)
  rw [k₁, k₂, k₃]
  have h₂₃ : Int.gcd a₂ a₃ = 1 := Int.isCoprime_iff_gcd_eq_one.mp h₁₂₃.of_mul_left_right
  obtain ⟨-, -, j₁₂, hj₁, hj₂⟩ :=
    exists_eq_mul_of_gcd_eq_one (hns hD₁) (hD₂.trans hD₁.symm) hg₂
  obtain ⟨-, -, j₂₃, hj₂', hj₃⟩ :=
    exists_eq_mul_of_gcd_eq_one (hns hD₂) (hD₃.trans hD₂.symm) h₂₃
  obtain ⟨hp₁₂, hd₁₂', -⟩ := composition_of_aligned hP₁ hP₂ hj₁ hj₂
  obtain ⟨hp₂₃, hd₂₃', -⟩ := composition_of_aligned hP₂ hP₃ hj₂' hj₃
  have hd₁₂ : discrim (a₁ * a₂) B j₁₂ = D := hd₁₂'.trans hD₁
  have hd₂₃ : discrim (a₂ * a₃) B j₂₃ = D := hd₂₃'.trans hD₂
  rw [mk_mul_mk hj₁ hj₂ (hd := hd₁₂) (hp := hp₁₂),
    mk_mul_mk hj₂' hj₃ (hd := hd₂₃) (hp := hp₂₃)]
  obtain ⟨-, -, j, hj₁₂, hj₃'⟩ := exists_eq_mul_of_gcd_eq_one (hns hd₁₂) (hD₃.trans hd₁₂.symm)
    (Int.isCoprime_iff_gcd_eq_one.mp h₁₂₃)
  obtain ⟨-, -, j', hj₁', hj₂₃⟩ := exists_eq_mul_of_gcd_eq_one (hns hD₁) (hd₂₃.trans hD₁.symm)
    (Int.isCoprime_iff_gcd_eq_one.mp (h₁₂.mul_right h₁₂₃.of_mul_left_left))
  obtain ⟨hpL, hdL, -⟩ := composition_of_aligned hp₁₂ hP₃ hj₁₂ hj₃'
  obtain ⟨hpR, hdR, -⟩ := composition_of_aligned hP₁ hp₂₃ hj₁' hj₂₃
  rw [mk_mul_mk hj₁₂ hj₃' (hd := hdL.trans hd₁₂) (hp := hpL),
    mk_mul_mk hj₁' hj₂₃ (hd := hdR.trans hD₁) (hp := hpR), mk_eq_mk_iff]
  have hjj : j = j' := eq_of_discrim_eq (a := a₁ * a₂ * a₃) (b := B)
    (mul_ne_zero (mul_ne_zero (hne hd₁) (hne hd₂)) (hne hd₃))
    (by rw [hdL.trans hd₁₂, mul_assoc, hdR.trans hD₁])
  rw [hjj, mul_assoc]
  exact proper_refl _

/-- **The form class group.** For a negative discriminant `D ≡ 0, 1 (mod 4)` the proper
equivalence classes of primitive positive definite forms of discriminant `D` form a commutative
group under Dirichlet composition. -/
noncomputable instance instCommGroup (D : ℤ) [Fact (D < 0)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] :
    CommGroup (PosDefClass D) where
  mul := (· * ·)
  one := 1
  inv := (· ⁻¹)
  mul_assoc := mul_assoc_class
  one_mul x := by rw [mul_comm_class, mul_identity]
  mul_one := mul_identity
  inv_mul_cancel x := by
    obtain ⟨a, b, c, ha, hd, hp, rfl⟩ := exists_mk x
    rw [inv_mk, mul_comm_class, mk_mul_mk_neg]
  mul_comm := mul_comm_class


/-! ## Reduction, cardinality and the inverse criterion -/

/-- Coefficient bounds for a Gauss-reduced form, in terms of its discriminant. -/
theorem reduced_abs_le {a b c : ℤ} (h : IsGaussReduced a b c) :
    |a| ≤ -discrim a b c ∧ |b| ≤ -discrim a b c ∧ |c| ≤ -discrim a b c := by
  obtain ⟨ha, hd, hb, hc, -⟩ := h
  obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
  have hsq : b ^ 2 ≤ a ^ 2 := by nlinarith
  have h4 : 4 * a * c = b ^ 2 - discrim a b c := by simp only [discrim]; ring
  have hac : a ^ 2 ≤ a * c := by nlinarith
  have haa : a ^ 2 ≤ -discrim a b c := by nlinarith
  have hcpos : 0 < c := by nlinarith
  have hcc : c ≤ -discrim a b c := by nlinarith
  have haa' : a ≤ -discrim a b c := by nlinarith
  refine ⟨by rwa [abs_of_pos ha], ?_, by rwa [abs_of_pos hcpos]⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The bounding box in `reducedForms` contains every primitive reduced form. -/
theorem mem_reducedForms {D : ℤ} {q : ℤ × ℤ × ℤ} :
    q ∈ reducedForms D ↔ IsGaussReduced q.1 q.2.1 q.2.2 ∧ discrim q.1 q.2.1 q.2.2 = D ∧
      Primitive q.1 q.2.1 q.2.2 := by
  classical
  rw [reducedForms]
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · rintro ⟨hred, hd, hp⟩
    have hDneg : discrim q.1 q.2.1 q.2.2 < 0 := hred.discr_neg
    have hD : D < 0 := by rw [← hd]; exact hDneg
    have hN : ((D.natAbs : ℤ)) = -D := Int.ofNat_natAbs_of_nonpos hD.le
    obtain ⟨h1, h2, h3⟩ := reduced_abs_le hred
    have hNge : -discrim q.1 q.2.1 q.2.2 = (D.natAbs : ℤ) := by rw [hd]; exact hN.symm
    refine ⟨⟨?_, ⟨?_, ?_⟩⟩, hred, hd, hp⟩
    · obtain ⟨l, u⟩ := abs_le.mp h1
      constructor <;> omega
    · obtain ⟨l, u⟩ := abs_le.mp h2
      constructor <;> omega
    · obtain ⟨l, u⟩ := abs_le.mp h3
      constructor <;> omega

/-- The class of a reduced form, as a function on the finite set `reducedForms D`. -/
noncomputable def ofReduced (D : ℤ) (hD : D < 0) (q : {q : ℤ × ℤ × ℤ // q ∈ reducedForms D}) :
    PosDefClass D :=
  mk q.1.1 q.1.2.1 q.1.2.2 (mem_reducedForms.mp q.2).1.pos (mem_reducedForms.mp q.2).2.1
    (mem_reducedForms.mp q.2).2.2

/-- `ofReduced` computes as the class of the form. -/
theorem ofReduced_mk {D : ℤ} (hD : D < 0) (q : ℤ × ℤ × ℤ) (hq : q ∈ reducedForms D) :
    ofReduced D hD ⟨q, hq⟩ =
      mk q.1 q.2.1 q.2.2 (mem_reducedForms.mp hq).1.pos (mem_reducedForms.mp hq).2.1
        (mem_reducedForms.mp hq).2.2 := rfl

/-- **Every class has a unique reduced representative**: `ofReduced` is a bijection. -/
theorem ofReduced_bijective {D : ℤ} (hD : D < 0) :
    Function.Bijective (ofReduced D hD) := by
  constructor
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have h1 := mem_reducedForms.mp hx
    have h2 := mem_reducedForms.mp hy
    rw [ofReduced_mk, ofReduced_mk] at hxy
    have hprop : proper x y := mk_eq_mk_iff.mp hxy
    have hxy' : x = y := eq_of_proper_of_reduced h1.1 h2.1 hprop
    exact Subtype.ext hxy'
  · intro x
    obtain ⟨a, b, c, ha, hd, hp, rfl⟩ := exists_mk x
    have hDneg : discrim a b c < 0 := by rw [hd]; exact hD
    obtain ⟨g, hg, hred⟩ := exists_proper_reduced a b c ha hDneg
    have hgd : discrim g.1 g.2.1 g.2.2 = D := (proper_discrim hg).trans hd
    have hgp : Primitive g.1 g.2.1 g.2.2 := hg.primitive_iff.mpr hp
    refine ⟨⟨g, mem_reducedForms.mpr ⟨hred, hgd, hgp⟩⟩, ?_⟩
    rw [ofReduced_mk, mk_eq_mk_iff]
    exact proper_symm hg

/-- **The class number is the number of reduced forms.** -/
theorem card_posDefSubgroup (D : ℤ) [Fact (D < 0)] [Fact (D % 4 = 0 ∨ D % 4 = 1)] :
    Nat.card (PosDefClass D) = gaussClassNumber D := by
  classical
  have hcard : Nat.card (PosDefClass D) = Nat.card {q : ℤ × ℤ × ℤ // q ∈ reducedForms D} :=
    (Nat.card_congr (Equiv.ofBijective (ofReduced D Fact.out) (ofReduced_bijective Fact.out))).symm
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_coe, gaussClassNumber]

/-- Finiteness of the class group. -/
noncomputable instance instFinite (D : ℤ) [Fact (D < 0)] : Finite (PosDefClass D) :=
  Finite.of_surjective (ofReduced D Fact.out) (ofReduced_bijective Fact.out).2

/-- The class group is a fintype. -/
noncomputable instance instFintype (D : ℤ) [Fact (D < 0)] : Fintype (PosDefClass D) :=
  Fintype.ofFinite _

/-- Negating the middle coefficient preserves Gauss-reducedness, provided the boundary
condition is not violated. -/
theorem isGaussReduced_neg_middle {a b c : ℤ} (h : IsGaussReduced a b c)
    (hb : b ≤ 0 ∨ ¬(b = a ∨ a = c)) : IsGaussReduced a (-b) c := by
  obtain ⟨ha, hd, hab, hac, hbd⟩ := h
  refine ⟨ha, by rwa [discrim_neg_middle], by rwa [abs_neg], hac, ?_⟩
  intro hpre
  rcases hb with hb | hb
  · omega
  · have hp' : |b| = a ∨ a = c := by simpa only [abs_neg] using hpre
    have hb0 : 0 ≤ b := hbd hp'
    rcases hp' with hp | hp
    · exfalso
      exact hb (Or.inl (by rw [abs_of_nonneg hb0] at hp; exact hp))
    · exfalso
      exact hb (Or.inr hp)

/-- **A reduced class is its own inverse exactly for ambiguous forms.** -/
theorem mk_eq_inv_iff {D : ℤ} [Fact (D < 0)] {a b c : ℤ} {ha : 0 < a}
    {hd : discrim a b c = D} {hp : Primitive a b c} (hred : IsGaussReduced a b c) :
    mk a b c ha hd hp = (mk a b c ha hd hp)⁻¹ ↔ b = 0 ∨ b = a ∨ a = c := by
  have hDneg : discrim a b c < 0 := by rw [hd]; exact Fact.out
  have hneg : Primitive a (-b) c := (primitive_neg_middle a b c).mpr hp
  constructor
  · intro h
    rw [inv_mk, mk_eq_mk_iff] at h
    by_contra hne
    push_neg at hne
    obtain ⟨hb0, hba, hac⟩ := hne
    have hbneg : IsGaussReduced a (-b) c := by
      rcases lt_trichotomy b 0 with hlt | heq | hgt
      · exact isGaussReduced_neg_middle hred (Or.inl hlt.le)
      · exact absurd heq hb0
      · exact isGaussReduced_neg_middle hred (Or.inr (by tauto))
    have heq : (a, b, c) = (a, -b, c) := eq_of_proper_of_reduced hred hbneg h
    have : b = -b := by simpa using congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) heq
    omega
  · rintro (rfl | hba | hca)
    · rw [inv_mk, mk_eq_mk_iff]
      simpa using proper_refl (a, 0, c)
    · subst hba
      rw [inv_mk, mk_eq_mk_iff]
      convert proper_translate b b c (-1) using 1 <;> ring
    · subst hca
      rw [inv_mk, mk_eq_mk_iff]
      simpa using proper_flip _ b _

/-- `-4n` is a negative discriminant. -/
theorem neg_four_mul_lt (n : ℕ) (hn : 0 < n) : (-(4 * (n : ℤ)) : ℤ) < 0 := by
  have : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  omega

/-- `-4n` is `0` modulo `4`. -/
theorem neg_four_mul_mod4 (n : ℕ) : (-(4 * (n : ℤ)) : ℤ) % 4 = 0 ∨ (-(4 * (n : ℤ)) : ℤ) % 4 = 1 := by
  left; omega

theorem fact_neg_four_mul_lt (n : ℕ) (hn : 0 < n) : Fact ((-(4 * (n : ℤ)) : ℤ) < 0) :=
  ⟨neg_four_mul_lt n hn⟩

theorem fact_neg_four_mul_mod4 (n : ℕ) :
    Fact ((-(4 * (n : ℤ)) : ℤ) % 4 = 0 ∨ (-(4 * (n : ℤ)) : ℤ) % 4 = 1) :=
  ⟨neg_four_mul_mod4 n⟩


/-! ===== end original module: ClassGroup.lean ===== -/

/-! ===== begin original module: Classes.lean ===== -/

/-!

`Spec.classes D` is the finite sum, over `a ≤ √(D/3)` and offsets `i < 2a+1`,
of the index pairs whose decoded triple `(a, i - a, (D + (i-a)²)/(4a))` is a
primitive Gauss-reduced form of discriminant `-D`.  `Spec.gaussClassNumber D`
is the cardinality of the finite search `Spec.reducedForms D` over all triples
in the box `|x| ≤ 4|D| + 1`.

This file proves that the two counts agree for `D > 0` by exhibiting a
bijection between the index set `formSet D` and `reducedForms (-D)`:

* every primitive Gauss-reduced form of discriminant `-D` satisfies `3a² ≤ D`
  and `c ≤ D`, so the generous box loses nothing;
* the decoding map `(a, i) ↦ (a, i-a, (D + (i-a)²)/(4a))` is injective on the
  index set because its first two coordinates already recover `(a, i)`;
* conversely, a boxed form with `b = i - a` yields the index `i = a + b`, and
  the discriminantal equation `D + b² = 4ac` makes the defining division exact.

Only `Spec` is imported; no statement below is taken from another
development.
-/


open Finset

/-! ### Elementary cast bookkeeping -/

/-- The absolute value of an integer is a natural number exactly when the
integer is the cast of that natural number's `natAbs`. -/
theorem abs_eq_cast_iff_natAbs {b : ℤ} {a : ℕ} : |b| = (a : ℤ) ↔ b.natAbs = a := by
  rw [← Int.natCast_natAbs, Int.natCast_inj]

/-- The three-term gcd of a nat/integer mix, in either world. -/
theorem gcd₃_cast (a : ℕ) (b c : ℤ) :
    Int.gcd (Int.gcd (a : ℤ) b) c = a.gcd (b.natAbs.gcd c.natAbs) := by
  simp [Int.gcd_eq_natAbs, Nat.gcd_assoc]

/-! ### The search box contains every reduced form -/

/-- A primitive Gauss-reduced form of discriminant `-D`, `D > 0`, satisfies
`3a² ≤ D` (from `|b| ≤ a ≤ c` and `b² - 4ac = -D`), hence `a`, `|b|` and `c`
all fit in the `4D + 1` box of `Spec.reducedForms`. -/
theorem reduced_fits_box {D : ℕ} (hD : 0 < D) {a b c : ℤ}
    (hred : IsGaussReduced a b c) (hdisc : discrim a b c = -(D : ℤ)) :
    |b| ≤ a ∧ 0 < a ∧ a ≤ (D : ℤ) ∧ 0 < c ∧ c ≤ (D : ℤ) := by
  obtain ⟨ha, -, hb, hac, -⟩ := hred
  have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have h4ac : 4 * a * c = b ^ 2 + (D : ℤ) := by
    unfold discrim at hdisc
    linarith
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
  have h3 : 3 * a ^ 2 ≤ (D : ℤ) := by nlinarith [h4ac, hb2, hac]
  have ha1 : (1 : ℤ) ≤ a := by linarith
  have ha_sq : a ≤ a ^ 2 := by nlinarith
  have haD : a ≤ (D : ℤ) := by nlinarith
  have hcpos : 0 < c := by nlinarith
  -- `4ac = b² + D ≤ a² + D ≤ 2aD ≤ 4aD`
  have hsq_le : a ^ 2 ≤ a * (D : ℤ) := by nlinarith [mul_le_mul_of_nonneg_left haD ha.le]
  have hD_le : (D : ℤ) ≤ a * (D : ℤ) := by nlinarith [mul_le_mul_of_nonneg_right ha1 hDZ.le]
  have hprod : (0 : ℤ) ≤ a * (D : ℤ) := by nlinarith
  have hmul : 4 * a * c ≤ 4 * a * (D : ℤ) := by nlinarith
  exact ⟨hb, ha, haD, hcpos, Int.le_of_mul_le_mul_left hmul (by linarith)⟩

/-- Membership criterion for the cleaned finite search. -/
theorem mem_reducedForms_of_red {D : ℕ} (hD : 0 < D) {a b c : ℤ}
    (hred : IsGaussReduced a b c) (hdisc : discrim a b c = -(D : ℤ))
    (hprim : Primitive a b c) : (a, b, c) ∈ reducedForms (-(D : ℤ)) := by
  obtain ⟨hb, ha, haD, hcpos, hcD⟩ := reduced_fits_box hD hred hdisc
  have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have hN : (-(D : ℤ)).natAbs = D := by rw [Int.natAbs_neg, Int.natAbs_natCast]
  have hbig : (D : ℤ) ≤ 4 * (D : ℤ) + 1 := by linarith
  simp only [reducedForms, hN, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, hred, hdisc, hprim⟩
  · linarith
  · linarith
  · rw [abs_le] at hb
    linarith
  · rw [abs_le] at hb
    linarith
  · linarith
  · linarith

/-- Unpacking membership in the cleaned finite search. -/
theorem red_of_mem_reducedForms {D : ℕ} {q : ℤ × ℤ × ℤ}
    (hq : q ∈ reducedForms (-(D : ℤ))) :
    IsGaussReduced q.1 q.2.1 q.2.2 ∧ discrim q.1 q.2.1 q.2.2 = -(D : ℤ) ∧
      Primitive q.1 q.2.1 q.2.2 := by
  simp only [reducedForms, Finset.mem_filter] at hq
  exact hq.2

/-! ### The decoding map -/

/-- The triple encoded by the index pair `(a, i)`: the coefficient `b` is the
offset `i - a` and the coefficient `c` solves `D + b² = 4ac`. -/
noncomputable def formTriple (D : ℕ) (x : Σ _ : ℕ, ℕ) : ℤ × ℤ × ℤ :=
  ((x.1 : ℤ), (x.2 : ℤ) - (x.1 : ℤ),
    ((D : ℤ) + ((x.2 : ℤ) - (x.1 : ℤ)) ^ 2) / (4 * (x.1 : ℤ)))

/-- The decoding map lands in the finite search: `formOK` supplies positivity,
the exact division `c = (D + b²)/(4a)`, the inequalities `a ≤ c` and
`|b| ≤ a` (the latter from the index range), the boundary convention and
primitivity. -/
theorem formTriple_mem_reducedForms {D a i : ℕ} (hD : 0 < D)
    (hi : i < 2 * a + 1) (hok : formOK D a i) :
    formTriple D ⟨a, i⟩ ∈ reducedForms (-(D : ℤ)) := by
  have hok' := hok
  unfold formOK at hok'
  obtain ⟨h1, h2, h3, h4, h5⟩ := hok'
  have haZ : (0 : ℤ) < (a : ℤ) := by exact_mod_cast h1
  have hiZ : (i : ℤ) < 2 * (a : ℤ) + 1 := by exact_mod_cast hi
  have hb_abs : |(i : ℤ) - (a : ℤ)| ≤ (a : ℤ) := by
    rw [abs_le]
    constructor <;> linarith
  have hdiv : 4 * (a : ℤ) * (((D : ℤ) + ((i : ℤ) - (a : ℤ)) ^ 2) / (4 * (a : ℤ))) =
      (D : ℤ) + ((i : ℤ) - (a : ℤ)) ^ 2 :=
    Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
  have hdisc : discrim (a : ℤ) ((i : ℤ) - (a : ℤ))
      (((D : ℤ) + ((i : ℤ) - (a : ℤ)) ^ 2) / (4 * (a : ℤ))) = -(D : ℤ) := by
    unfold discrim
    linarith
  have hred : IsGaussReduced (a : ℤ) ((i : ℤ) - (a : ℤ))
      (((D : ℤ) + ((i : ℤ) - (a : ℤ)) ^ 2) / (4 * (a : ℤ))) := by
    refine ⟨haZ, ?_, hb_abs, h3, ?_⟩
    · rw [hdisc]
      have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
      linarith
    · intro hb
      apply h4
      rcases hb with hb | hb
      · exact Or.inl (abs_eq_cast_iff_natAbs.mp hb)
      · exact Or.inr hb
  have hprim : Primitive (a : ℤ) ((i : ℤ) - (a : ℤ))
      (((D : ℤ) + ((i : ℤ) - (a : ℤ)) ^ 2) / (4 * (a : ℤ))) := by
    show Int.gcd (Int.gcd (a : ℤ) ((i : ℤ) - (a : ℤ))) _ = 1
    rw [gcd₃_cast]
    exact h5
  exact mem_reducedForms_of_red hD hred hdisc hprim

/-- Membership of an index in `formSet D` decodes to membership of its triple
in the cleaned finite search. -/
theorem formTriple_mem_formSet {D : ℕ} (hD : 0 < D) {x : Σ _ : ℕ, ℕ}
    (hx : x ∈ formSet D) : formTriple D x ∈ reducedForms (-(D : ℤ)) := by
  obtain ⟨a, i⟩ := x
  simp only [formSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hx
  exact formTriple_mem_reducedForms hD hx.2.1 hx.2.2

/-- The decoding map is injective on the index set: its first two coordinates
already determine `(a, i)`. -/
theorem formTriple_injOn {D : ℕ} :
    Set.InjOn (formTriple D) ↑(formSet D) := by
  rintro ⟨a, i⟩ - ⟨a', i'⟩ - h
  simp only [formTriple, Prod.mk.injEq] at h
  obtain ⟨h1, h2, -⟩ := h
  have haa : a = a' := by exact_mod_cast h1
  have hii : i = i' := by
    have : (i : ℤ) = (i' : ℤ) := by linarith
    exact_mod_cast this
  rw [haa, hii]

/-- Every boxed form of discriminant `-D` is decoded from an index pair in
`formSet D`: the index is `(a, a + b)`, and the discriminantal equation makes
the defining division exact. -/
theorem exists_formTriple_of_mem {D : ℕ} (hD : 0 < D) {q : ℤ × ℤ × ℤ}
    (hq : q ∈ reducedForms (-(D : ℤ))) :
    ∃ x ∈ formSet D, formTriple D x = q := by
  obtain ⟨hred, hdisc, hprim⟩ := red_of_mem_reducedForms hq
  obtain ⟨a, b, c⟩ := q
  simp only at hred hdisc hprim ⊢
  have haZ : (0 : ℤ) < a := hred.1
  have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hD
  have ha : 0 < a.toNat := by
    have := Int.toNat_of_nonneg haZ.le
    omega
  have hacast : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg haZ.le
  have hbnd := abs_le.mp hred.2.2.1
  have hb0 : 0 ≤ b + a := by linarith [hbnd.1]
  have hicast : (((b + a).toNat : ℕ) : ℤ) = b + a := Int.toNat_of_nonneg hb0
  have hb' : (((b + a).toNat : ℕ) : ℤ) - ((a.toNat : ℕ) : ℤ) = b := by
    rw [hicast, hacast]
    ring
  have hi : (b + a).toNat < 2 * a.toNat + 1 := by
    have hz : (((b + a).toNat : ℕ) : ℤ) < 2 * ((a.toNat : ℕ) : ℤ) + 1 := by
      rw [hicast, hacast]
      linarith [hbnd.2]
    exact_mod_cast hz
  have hq4 : (D : ℤ) + b ^ 2 = 4 * a * c := by
    unfold discrim at hdisc
    linarith
  have h4a : (4 : ℤ) * a ≠ 0 := by positivity
  have hcdiv : ((D : ℤ) + b ^ 2) / (4 * a) = c := by
    rw [hq4]
    exact Int.mul_ediv_cancel_left c h4a
  have hb2 : b ^ 2 ≤ a ^ 2 := by nlinarith [sq_abs b, abs_nonneg b]
  have h3 : 3 * a ^ 2 ≤ (D : ℤ) := by nlinarith [hq4, hb2, hred.2.2.2.1]
  have h3nat : a.toNat * a.toNat * 3 ≤ D := by
    have hz : ((a.toNat : ℕ) : ℤ) * ((a.toNat : ℕ) : ℤ) * 3 ≤ (D : ℤ) := by
      rw [hacast]
      linarith [h3]
    exact_mod_cast hz
  have hdiv3 : a.toNat * a.toNat ≤ D / 3 :=
    (Nat.le_div_iff_mul_le (by norm_num)).mpr (by linarith)
  have hok : formOK D a.toNat (b + a).toNat := by
    unfold formOK
    refine ⟨ha, ?_, ?_, ?_, ?_⟩
    · rw [hb', hacast]
      exact Int.emod_eq_zero_of_dvd ⟨c, hq4⟩
    · rw [hb', hacast, hcdiv]
      exact hred.2.2.2.1
    · intro hbc
      rw [hb']
      apply hred.2.2.2.2
      rcases hbc with hbc | hbc
      · left
        rw [← abs_eq_cast_iff_natAbs, hb', hacast] at hbc
        exact hbc
      · right
        rw [hb', hacast, hcdiv] at hbc
        exact hbc
    · rw [hb', hacast, hcdiv]
      rw [← gcd₃_cast a.toNat b c, hacast]
      exact hprim
  refine ⟨⟨a.toNat, (b + a).toNat⟩, ?_, ?_⟩
  · simp only [formSet, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
    exact ⟨Nat.lt_succ_of_le (Nat.le_sqrt.mpr hdiv3), hi, hok⟩
  · simp only [formTriple, Prod.mk.injEq]
    exact ⟨hacast, hb', by rw [hb', hacast]; exact hcdiv⟩

/-! ### The class-number identity -/

/-- The canonical class count equals the Gauss class number. -/
theorem classes_eq_gaussClassNumber (D : ℕ) (hD : 0 < D) :
    classes D = gaussClassNumber (-(D : ℤ)) := by
  rw [← formSet_card D, gaussClassNumber]
  exact Finset.card_bij (fun x _ => formTriple D x)
    (fun x hx => formTriple_mem_formSet hD hx)
    (fun x hx y hy hxy => formTriple_injOn hx hy hxy)
    (fun q hq => by
      obtain ⟨x, hx, hxq⟩ := exists_formTriple_of_mem hD hq
      exact ⟨x, hx, hxq⟩)


/-! ===== end original module: Classes.lean ===== -/

/-! ===== begin original module: AmbiguousCount.lean ===== -/

/-!

A primitive positive definite form `(a, b, c)` is *ambiguous* when its class is its own
inverse.  Gauss's count of the ambiguous classes is read off from the reduced ambiguous
forms: those reduced forms with `b = 0`, `b = a` or `a = c`.  This file counts them for
the discriminant `-4n`, where the parametrisation is particularly simple:

* a form with `b = 0` is `(x, 0, y)` with `x * y = n`, `x` and `y` coprime and `x ≤ y`;
* for odd `n`, the forms with `b ≠ 0` come from the *same* coprime pairs `(x, y)` via
  `(x, y) ↦ (2x, 2x, (x + y)/2)` when `3x ≤ y`, and
  `(x, y) ↦ ((x + y)/2, y - x, (x + y)/2)` otherwise;
* for even `n` every ambiguous form has `b = 0`.

The index set of coprime pairs with `x * y = n`, `x ≤ y` is counted through the unitary
divisors of `n` (`card_unitaryDivisors`), of which there are `2 ^ ω(n)`; the
pairs with `x ≤ y` are half of them, via the involution `(x, y) ↦ (y, x)`.

Everything here is a self-contained proof, with every step checked by the kernel.
-/


open Finset

/-! ### Coprime factor pairs -/

/-- All coprime factorisations `m = x * y`, as pairs `(x, y)`. -/
def coprimePairsAll (m : ℕ) : Finset (ℕ × ℕ) :=
  (Nat.divisorsAntidiagonal m).filter (fun p => Nat.Coprime p.1 p.2)

/-- The coprime factorisations of `m` with the smaller factor first. -/
def coprimePairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (coprimePairsAll m).filter (fun p => p.1 ≤ p.2)

/-- Member of `coprimePairsAll` unfolded into arithmetic data. -/
theorem mem_coprimePairsAll {m : ℕ} {p : ℕ × ℕ} :
    p ∈ coprimePairsAll m ↔ p.1 * p.2 = m ∧ m ≠ 0 ∧ Nat.Coprime p.1 p.2 := by
  rw [coprimePairsAll, Finset.mem_filter, Nat.mem_divisorsAntidiagonal]
  tauto

/-- Member of `coprimePairs` unfolded into arithmetic data. -/
theorem mem_coprimePairs {m : ℕ} {p : ℕ × ℕ} :
    p ∈ coprimePairs m ↔ p.1 * p.2 = m ∧ m ≠ 0 ∧ Nat.Coprime p.1 p.2 ∧ p.1 ≤ p.2 := by
  rw [coprimePairs, Finset.mem_filter, mem_coprimePairsAll]
  tauto

/-- A coprime factor pair of `m` has positive entries. -/
theorem coprimePairs_pos {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ coprimePairsAll m) :
    0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨h1, h2, -⟩ := mem_coprimePairsAll.1 hp
  have hm : 0 < m := Nat.pos_of_ne_zero h2
  rw [← h1] at hm
  exact ⟨Nat.pos_of_mul_pos_right hm, Nat.pos_of_mul_pos_left hm⟩

/-- The unitary divisors of `m ≠ 0` correspond to the coprime factor pairs of `m`. -/
theorem card_coprimePairsAll (m : ℕ) (hm : m ≠ 0) :
    (coprimePairsAll m).card = 2 ^ m.primeFactors.card := by
  have h : (unitaryDivisors m).card = (coprimePairsAll m).card := by
    refine Finset.card_bij (fun d _ => (d, m / d)) ?_ ?_ ?_
    · intro d hd
      rw [unitaryDivisors, Finset.mem_filter] at hd
      obtain ⟨hdvd, hcop⟩ := hd
      obtain ⟨hdvd', hne⟩ := Nat.mem_divisors.1 hdvd
      exact mem_coprimePairsAll.2 ⟨Nat.mul_div_cancel' hdvd', hne, hcop⟩
    · intro d _ e _ hde
      exact congrArg Prod.fst hde
    · intro p hp
      obtain ⟨hp1, hpne, hpcop⟩ := mem_coprimePairsAll.1 hp
      obtain ⟨hp1pos, -⟩ := coprimePairs_pos hp
      have hdvd : p.1 ∣ m := ⟨p.2, hp1.symm⟩
      have hdiv : m / p.1 = p.2 := by
        rw [← hp1, Nat.mul_div_right p.2 hp1pos]
      refine ⟨p.1, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hdvd, hpne⟩, ?_⟩
        rw [hdiv]
        exact hpcop
      · exact Prod.ext rfl hdiv
  rw [← card_unitaryDivisors m hm]
  exact h.symm

/-- Swapping the two entries is an involution of the coprime factor pairs of `m`. -/
theorem card_coprimePairsAll_lt (m : ℕ) (_hm : 1 < m) :
    ((coprimePairsAll m).filter (fun p => p.1 < p.2)).card =
      ((coprimePairsAll m).filter (fun p => p.2 < p.1)).card := by
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpall, hplt⟩ := Finset.mem_filter.1 hp
    obtain ⟨hprod, hne, hcop⟩ := mem_coprimePairsAll.1 hpall
    exact Finset.mem_filter.2
      ⟨mem_coprimePairsAll.2 ⟨by rw [mul_comm]; exact hprod, hne, hcop.symm⟩, hplt⟩
  · intro p _ q _ hpq
    exact Prod.ext (congrArg Prod.snd hpq) (congrArg Prod.fst hpq)
  · intro p hp
    obtain ⟨hpall, hplt⟩ := Finset.mem_filter.1 hp
    obtain ⟨hprod, hne, hcop⟩ := mem_coprimePairsAll.1 hpall
    exact ⟨(p.2, p.1),
      Finset.mem_filter.2
        ⟨mem_coprimePairsAll.2 ⟨by rw [mul_comm]; exact hprod, hne, hcop.symm⟩, hplt⟩,
      rfl⟩

/-- Among the coprime factor pairs of `m > 1` there is no pair with equal entries. -/
theorem coprimePairsAll_no_eq {m : ℕ} (hm : 1 < m) {p : ℕ × ℕ}
    (hp : p ∈ coprimePairsAll m) : p.1 ≠ p.2 := by
  obtain ⟨hprod, -, hcop⟩ := mem_coprimePairsAll.1 hp
  rintro heq
  rw [← heq] at hcop
  have h1 : p.1 = 1 := Nat.coprime_self p.1 |>.1 hcop
  rw [h1, one_mul] at hprod
  omega

/-- The coprime factorisations of `m > 1` with the smaller factor first. -/
theorem card_coprimePairs (m : ℕ) (hm : 1 < m) :
    (coprimePairs m).card = 2 ^ (m.primeFactors.card - 1) := by
  set lt := (coprimePairsAll m).filter (fun p => p.1 < p.2) with hlt
  set gt := (coprimePairsAll m).filter (fun p => p.2 < p.1) with hgt
  have hmem_lt : ∀ p : ℕ × ℕ, p ∈ lt ↔
      p.1 * p.2 = m ∧ m ≠ 0 ∧ Nat.Coprime p.1 p.2 ∧ p.1 < p.2 := by
    intro p
    rw [hlt, Finset.mem_filter, mem_coprimePairsAll]
    tauto
  have hcp : coprimePairs m = lt := by
    refine Finset.ext fun p => ?_
    rw [mem_coprimePairs, hmem_lt]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, lt_of_le_of_ne h4 (coprimePairsAll_no_eq hm (mem_coprimePairsAll.2 ⟨h1, h2, h3⟩))⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, le_of_lt h4⟩
  have hmem_gt : ∀ p : ℕ × ℕ, p ∈ gt ↔
      p.1 * p.2 = m ∧ m ≠ 0 ∧ Nat.Coprime p.1 p.2 ∧ p.2 < p.1 := by
    intro p
    rw [hgt, Finset.mem_filter, mem_coprimePairsAll]
    tauto
  have hsplit : (coprimePairsAll m).card = lt.card + gt.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := coprimePairsAll m)
      (p := fun q : ℕ × ℕ => q.1 < q.2)
    have h2 : (coprimePairsAll m).filter (fun q => ¬ q.1 < q.2) = gt := by
      refine Finset.ext fun q => ?_
      constructor
      · intro h
        obtain ⟨hq, hltq⟩ := Finset.mem_filter.1 h
        obtain ⟨h1, h2, h3⟩ := mem_coprimePairsAll.1 hq
        exact (hmem_gt q).2 ⟨h1, h2, h3, by
          have := coprimePairsAll_no_eq hm hq
          omega⟩
      · intro h
        obtain ⟨h1, h2, h3, hgtq⟩ := (hmem_gt q).1 h
        exact Finset.mem_filter.2 ⟨mem_coprimePairsAll.2 ⟨h1, h2, h3⟩, by omega⟩
    rw [h2] at h1
    exact h1.symm
  have hlt_gt : lt.card = gt.card := card_coprimePairsAll_lt m hm
  have hall : (coprimePairsAll m).card = 2 ^ m.primeFactors.card :=
    card_coprimePairsAll m (by omega)
  have hpos : 0 < m.primeFactors.card := Finset.card_pos.2 (Nat.nonempty_primeFactors.2 hm)
  have hcard : m.primeFactors.card = (m.primeFactors.card - 1) + 1 := by omega
  have hpow : 2 ^ m.primeFactors.card = 2 * 2 ^ (m.primeFactors.card - 1) := by
    nth_rewrite 1 [hcard]
    rw [pow_succ]
    exact mul_comm _ _
  rw [hcp]
  have hcard2 : 2 * lt.card = 2 * 2 ^ (m.primeFactors.card - 1) := by
    rw [← hpow, ← hall]
    omega
  omega

/-! ### Ambiguous reduced forms of discriminant `-4n` -/

/-- The discriminant `-4n`. -/
def D4 (n : ℕ) : ℤ := -((4 * n : ℕ) : ℤ)

theorem D4_neg {n : ℕ} (hn : 0 < n) : D4 n < 0 := by
  have h4 : 0 < 4 * n := Nat.mul_pos (by norm_num) hn
  have h : (0 : ℤ) < ((4 * n : ℕ) : ℤ) := by exact_mod_cast h4
  unfold D4
  omega

/-- The ambiguous reduced forms of discriminant `d`: a reduced form is ambiguous when
its class is its own inverse, which for reduced forms means `b = 0`, `b = a` or `a = c`. -/
noncomputable def ambiguousForms (d : ℤ) : Finset (ℤ × ℤ × ℤ) :=
  (reducedForms d).filter (fun q => q.2.1 = 0 ∨ q.2.1 = q.1 ∨ q.1 = q.2.2)

theorem ambiguousForms_eq_ambiguousReducedForms (d : ℤ) :
    ambiguousForms d = ambiguousReducedForms d := rfl

theorem mem_ambiguousForms {d : ℤ} {q : ℤ × ℤ × ℤ} :
    q ∈ ambiguousForms d ↔
      q ∈ reducedForms d ∧ (q.2.1 = 0 ∨ q.2.1 = q.1 ∨ q.1 = q.2.2) :=
  Finset.mem_filter

/-- An ambiguous form is a reduced form of the same discriminant. -/
theorem reduced_of_mem_ambiguous {n : ℕ} {q : ℤ × ℤ × ℤ}
    (hq : q ∈ ambiguousForms (D4 n)) :
    IsGaussReduced q.1 q.2.1 q.2.2 ∧ discrim q.1 q.2.1 q.2.2 = D4 n ∧
      Primitive q.1 q.2.1 q.2.2 :=
  red_of_mem_reducedForms (mem_ambiguousForms.1 hq).1

/-- The reduced form `(x, 0, y)` attached to a factor pair `(x, y)`. -/
def zeroForm (p : ℕ × ℕ) : ℤ × ℤ × ℤ := ((p.1 : ℤ), 0, (p.2 : ℤ))

theorem zeroForm_injective : Function.Injective zeroForm := by
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  have h1 : ((a : ℕ) : ℤ) = ((a' : ℕ) : ℤ) := congrArg Prod.fst h
  have h2 : ((b : ℕ) : ℤ) = ((b' : ℕ) : ℤ) := congrArg (fun x => x.2.2) h
  exact Prod.ext (Int.natCast_inj.1 h1) (Int.natCast_inj.1 h2)

theorem D4_discrim_zero {n : ℕ} {p : ℕ × ℕ} (hprod : p.1 * p.2 = n) :
    discrim (p.1 : ℤ) 0 (p.2 : ℤ) = D4 n := by
  have hmul : ((p.1 : ℤ)) * ((p.2 : ℤ)) = (n : ℤ) := by exact_mod_cast hprod
  unfold discrim D4
  push_cast
  nlinarith [hmul]

/-- A coprime factor pair of `n` gives a reduced zero form of discriminant `-4n`. -/
theorem zeroForm_mem {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ coprimePairs n) :
    zeroForm p ∈ ambiguousForms (D4 n) := by
  obtain ⟨hprod, hne, hcop, hle⟩ := mem_coprimePairs.1 hp
  have hn0 : 0 < n := Nat.pos_of_ne_zero hne
  have h1pos : 0 < p.1 := by
    rcases Nat.eq_zero_or_pos p.1 with h | h
    · rw [h, zero_mul] at hprod
      omega
    · exact h
  have hdisc := D4_discrim_zero (p := p) hprod
  have hred : IsGaussReduced (p.1 : ℤ) 0 (p.2 : ℤ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact_mod_cast h1pos
    · rw [hdisc]
      exact D4_neg hn0
    · rw [abs_zero]
      exact_mod_cast h1pos.le
    · exact_mod_cast hle
    · intro _
      exact Int.le_refl 0
  have hprim : Primitive (p.1 : ℤ) 0 (p.2 : ℤ) := by
    unfold Primitive
    rw [Int.gcd_zero_right, Int.natAbs_natCast, Int.gcd_natCast_natCast,
      Nat.coprime_iff_gcd_eq_one.mp hcop]
  refine mem_ambiguousForms.2
    ⟨mem_reducedForms_of_red (D := 4 * n) (by omega) hred hdisc hprim, Or.inl rfl⟩

/-- Every zero ambiguous form of discriminant `-4n` comes from a coprime factor pair. -/
theorem exists_zeroForm_of_mem_zero {n : ℕ} {a b c : ℤ}
    (hq : (a, b, c) ∈ ambiguousForms (D4 n)) (hb : b = 0) :
    ∃ p ∈ coprimePairs n, zeroForm p = (a, b, c) := by
  subst hb
  obtain ⟨hred, hdisc, hprim⟩ := reduced_of_mem_ambiguous hq
  obtain ⟨ha, hneg, -, hac, -⟩ := hred
  have hacz : a * c = (n : ℤ) := by
    have h4 : (4 : ℤ) * (a * c) = 4 * (n : ℤ) := by
      unfold discrim D4 at hdisc
      push_cast at hdisc
      linarith
    exact Int.eq_of_mul_eq_mul_left (by norm_num) h4
  have h4ac : (0 : ℤ) < 4 * (a * c) := by
    unfold discrim at hneg
    linarith
  have hpos : 0 < a * c := Int.pos_of_mul_pos_right h4ac (by norm_num)
  have hn0 : 0 < n := by
    have : (0 : ℤ) < (n : ℤ) := by
      rw [← hacz]
      exact hpos
    exact_mod_cast this
  have hcpos : 0 < c := Int.pos_of_mul_pos_right hpos ha
  have hcop : Nat.Coprime a.toNat c.toNat := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h := hprim
    unfold Primitive at h
    rw [Int.gcd_zero_right, Int.gcd_eq_natAbs] at h
    simp only [Int.natAbs_natCast] at h
    have han : a.natAbs = a.toNat := by
      exact Nat.cast_injective (by
        rw [Int.natAbs_of_nonneg ha.le, Int.toNat_of_nonneg ha.le])
    have hcn : c.natAbs = c.toNat := by
      exact Nat.cast_injective (by
        rw [Int.natAbs_of_nonneg hcpos.le, Int.toNat_of_nonneg hcpos.le])
    rwa [han, hcn] at h
  have hprod : a.toNat * c.toNat = n := by
    apply Int.natCast_inj.1
    push_cast
    rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hcpos.le, hacz]
  refine ⟨(a.toNat, c.toNat), ?_, ?_⟩
  · refine mem_coprimePairs.2 ⟨hprod, hn0.ne', hcop, Int.toNat_le_toNat hac⟩
  · unfold zeroForm
    rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hcpos.le]

/-- The zero ambiguous forms are exactly the images of the coprime factor pairs of `n`. -/
theorem card_zeroForm {n : ℕ} :
    ((ambiguousForms (D4 n)).filter (fun q => q.2.1 = 0)).card
      = (coprimePairs n).card := by
  have himage : (ambiguousForms (D4 n)).filter (fun q => q.2.1 = 0)
      = (coprimePairs n).image zeroForm := by
    refine Finset.ext fun q => ?_
    constructor
    · intro h
      obtain ⟨hq, hb⟩ := Finset.mem_filter.1 h
      obtain ⟨a, b, c⟩ := q
      obtain ⟨p, hp, hpq⟩ := exists_zeroForm_of_mem_zero hq hb
      exact Finset.mem_image.2 ⟨p, hp, hpq⟩
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_filter.2 ⟨zeroForm_mem hp, rfl⟩
  rw [himage, Finset.card_image_of_injOn (fun p _ q _ h => zeroForm_injective h)]


/-! ===== end original module: AmbiguousCount.lean ===== -/

/-! ===== begin original module: AmbiguousOne.lean ===== -/


open Finset

/-- There is exactly one coprime factor pair of `1`. -/
theorem card_coprimePairs_one : (coprimePairs 1).card = 1 := by
  have h : coprimePairs 1 = {(1, 1)} := by
    refine Finset.ext fun p => ?_
    rw [mem_coprimePairs, Finset.mem_singleton]
    constructor
    · rintro ⟨hprod, -, -, -⟩
      rcases p with ⟨x, y⟩
      simp only at hprod
      rw [Nat.eq_one_of_mul_eq_one_right hprod, Nat.eq_one_of_mul_eq_one_left hprod]
    · rintro rfl
      exact ⟨one_mul 1, Nat.one_ne_zero, Nat.coprime_self 1 |>.mpr rfl, le_refl 1⟩
  rw [h, Finset.card_singleton]

/-- At `n = 1` every ambiguous form of discriminant `-4` is a zero form. -/
theorem b_eq_zero_of_one {a b c : ℤ} (hq : (a, b, c) ∈ ambiguousForms (D4 1)) : b = 0 := by
  by_contra hb
  obtain ⟨hred, hdisc, -⟩ := reduced_of_mem_ambiguous hq
  obtain ⟨ha, hneg, habs, hac, -⟩ := hred
  unfold discrim D4 at hdisc
  push_cast at hdisc
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ |b| := Int.one_le_abs hb
  have hbsq : (1 : ℤ) ≤ b ^ 2 := by
    nlinarith [hb1, abs_nonneg b, sq_abs b]
  have hsq : b ^ 2 ≤ a ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg b) habs 2
    rwa [sq_abs] at h
  have hle : 4 * a * a ≤ 4 * a * c := by nlinarith [ha, hac]
  have h3 : 3 * a ^ 2 ≤ 4 := by nlinarith [hdisc, hle, hsq]
  have ha_le : a ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ a := by omega
    nlinarith [h2, h3]
  have ha_eq : a = 1 := le_antisymm ha_le ha1
  have hb_eq : b ^ 2 = 1 := by
    have h : b ^ 2 ≤ 1 := by nlinarith [hsq, ha_eq]
    nlinarith [hbsq, h]
  have hc : 4 * c = 5 := by nlinarith [hdisc, ha_eq, hb_eq]
  omega

/-- The count at `n = 1`. -/
theorem card_ambiguousForms_one : (ambiguousForms (D4 1)).card = 2 ^ oddPrimes 1 := by
  have hf : (ambiguousForms (D4 1)).filter (fun q => q.2.1 = 0) = ambiguousForms (D4 1) := by
    refine Finset.filter_true_of_mem ?_
    intro q hq
    obtain ⟨a, b, c⟩ := q
    exact b_eq_zero_of_one hq
  rw [← hf, card_zeroForm, card_coprimePairs_one]
  have h1 : (1 : ℕ).primeFactors = ∅ := Nat.primeFactors_eq_empty.2 (Or.inr rfl)
  have h0 : oddPrimes 1 = 0 := by rw [oddPrimes, h1]; rfl
  rw [h0, pow_zero]


/-! ===== end original module: AmbiguousOne.lean ===== -/

/-! ===== begin original module: AmbiguousEven.lean ===== -/

/-!

For `n ≡ 2 (mod 4)` the only ambiguous reduced forms of discriminant `-4n` are the
zero forms `(x, 0, y)`, and their number is `2 ^ ω(n)` where `ω(n)` counts the odd
prime divisors of `n`.  Both statements are Gauss's count of ambiguous classes
specialised to the even case:

* if `b = a`, the discriminantal equation reads `a² = 4(ac - n)`, so `a = 2α` and
  `n = α(2c - α)` is a product of two integers of the same parity;
* if `a = c`, it reads `b² = 4(a² - n)`, so `b = 2β` and `n = (a - β)(a + β)` is again
  a product of two integers of the same parity;
* a product of two integers of the same parity is either odd or divisible by `4`, and
  `n ≡ 2 (mod 4)` is neither.

The count then follows from `card_zeroForm`: the ambiguous forms are the zero forms,
which are in bijection with the coprime factor pairs of `n`, of which there are
`2 ^ (ω(n) - 1)`.

Everything here is a self-contained proof, with every step checked by the kernel.
-/


open Finset

/-! ### A parity obstruction -/

/-- A product of two integers of the same parity (`x ≡ y` mod `2`) is either odd or
divisible by `4`; since `n % 4 = 2` is neither odd nor divisible by `4`, such a product
cannot equal `n`. -/
theorem even_parity_mul_ne {n : ℕ} (h4 : n % 4 = 2) {x y : ℤ}
    (hxy : x * y = (n : ℤ)) (hpar : (2 : ℤ) ∣ x - y) : False := by
  have h2n : (2 : ℤ) ∣ (n : ℤ) := by
    have h : 2 ∣ n := by omega
    exact_mod_cast h
  have h4n : ¬ (4 : ℤ) ∣ (n : ℤ) := by
    intro hd
    have h : 4 ∣ n := by exact_mod_cast hd
    omega
  by_cases hx : (2 : ℤ) ∣ x
  · -- both factors are even, so their product is divisible by `4`
    have hyx : (2 : ℤ) ∣ y - x := by
      have h : y - x = -(x - y) := by ring
      rw [h]
      exact dvd_neg.2 hpar
    have hy : (2 : ℤ) ∣ y := by
      have h : y = x + (y - x) := by ring
      rw [h]
      exact dvd_add hx hyx
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact h4n ⟨u * v, by rw [← hxy]; ring⟩
  · -- both factors are odd, so their product is odd
    have hy : ¬ (2 : ℤ) ∣ y := by
      intro h
      apply hx
      have hyx : (2 : ℤ) ∣ y - x := by
        have h' : y - x = -(x - y) := by ring
        rw [h']
        exact dvd_neg.2 hpar
      have h' : x = y - (y - x) := by ring
      rw [h']
      exact dvd_sub h hyx
    have h2xy : (2 : ℤ) ∣ x * y := by
      rw [hxy]
      exact h2n
    rcases (Prime.dvd_mul Int.prime_two).1 h2xy with h | h
    · exact hx h
    · exact hy h

/-! ### Every ambiguous form is a zero form -/

/-- For `n ≡ 2 (mod 4)` every ambiguous reduced form of discriminant `-4n` has `b = 0`. -/
theorem b_eq_zero_of_even {n : ℕ} {a b c : ℤ} (h4 : n % 4 = 2)
    (hq : (a, b, c) ∈ ambiguousForms (D4 n)) : b = 0 := by
  obtain ⟨-, hdisc, -⟩ := reduced_of_mem_ambiguous hq
  rcases (mem_ambiguousForms.1 hq).2 with hb | hba | hac
  · exact hb
  · -- case `b = a`
    exfalso
    have hba' : b = a := hba
    rw [hba'] at hdisc
    have h1 : a ^ 2 = 4 * (a * c - (n : ℤ)) := by
      unfold discrim D4 at hdisc
      push_cast at hdisc
      linarith
    have h2a2 : (2 : ℤ) ∣ a ^ 2 := ⟨2 * (a * c - (n : ℤ)), by linarith⟩
    have h2a : (2 : ℤ) ∣ a := Prime.dvd_of_dvd_pow Int.prime_two h2a2
    obtain ⟨α, rfl⟩ := h2a
    have hkey : α * (2 * c - α) = (n : ℤ) := by nlinarith [h1]
    have hpar : (2 : ℤ) ∣ α - (2 * c - α) := ⟨α - c, by ring⟩
    exact even_parity_mul_ne h4 hkey hpar
  · -- case `a = c`
    exfalso
    have hac' : a = c := hac
    rw [hac'] at hdisc
    have h1 : b ^ 2 = 4 * (c ^ 2 - (n : ℤ)) := by
      unfold discrim D4 at hdisc
      push_cast at hdisc
      linarith
    have h2b2 : (2 : ℤ) ∣ b ^ 2 := ⟨2 * (c ^ 2 - (n : ℤ)), by linarith⟩
    have h2b : (2 : ℤ) ∣ b := Prime.dvd_of_dvd_pow Int.prime_two h2b2
    obtain ⟨β, rfl⟩ := h2b
    have hkey : (c - β) * (c + β) = (n : ℤ) := by nlinarith [h1]
    have hpar : (2 : ℤ) ∣ (c - β) - (c + β) := ⟨-β, by ring⟩
    exact even_parity_mul_ne h4 hkey hpar

/-- For `n ≡ 2 (mod 4)` the ambiguous forms of discriminant `-4n` are exactly the
coprime factor pairs of `n`, so there are `2 ^ ω(n)` of them. -/
theorem card_ambiguous_of_even {n : ℕ} (hn : 1 < n) (h4 : n % 4 = 2) :
    (ambiguousForms (D4 n)).card = 2 ^ oddPrimes n := by
  have h2dvd : 2 ∣ n := by omega
  have h2mem : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, h2dvd, by omega⟩
  have hfilter :
      (ambiguousForms (D4 n)).filter (fun q => q.2.1 = 0) = ambiguousForms (D4 n) := by
    refine Finset.filter_true_of_mem ?_
    intro q hq
    exact b_eq_zero_of_even h4 hq
  have hcard : (ambiguousForms (D4 n)).card = (coprimePairs n).card := by
    rw [← card_zeroForm, hfilter]
  have hcp : (coprimePairs n).card = 2 ^ (n.primeFactors.card - 1) := card_coprimePairs n hn
  have hoddcard : oddPrimes n = n.primeFactors.card - 1 := by
    unfold oddPrimes
    rw [Finset.card_erase_of_mem h2mem]
  rw [hcard, hcp, hoddcard]


/-! ===== end original module: AmbiguousEven.lean ===== -/

/-! ===== begin original module: AmbiguousOdd.lean ===== -/

/-!

For odd `n > 1` the ambiguous reduced forms of discriminant `-4n` come in two families,
both indexed by coprime factor pairs `x · y = n`:

* the zero forms `(x, 0, y)`,
* the diagonal forms `(2x, 2x, (x+y)/2)` when `3x ≤ y`,
* the off-diagonal forms `((x+y)/2, y-x, (x+y)/2)` when `3x > y`.

The two nonzero families together form one form for each coprime factor pair, so the
nonzero ambiguous forms are in bijection with the pairs `x ≤ y` of coprime factors of
`n`, of which there are `2^(ω(n)-1)`.  Adding the zero forms gives `2^ω(n)`.

The hypothesis `n ≡ 1 (mod 4)` is exactly what makes `(x+y)/2` odd for every coprime
factor pair of `n`, which in turn makes all these forms primitive: a prime dividing
two of the three entries would divide both `x` and `y`.

-/


open Finset

/-! ### Parity of coprime factor pairs -/

/-- Both factors of an odd number are odd. -/
theorem odd_factors_odd {x y n : ℕ} (hxy : x * y = n) (hodd : n % 2 = 1) :
    x % 2 = 1 ∧ y % 2 = 1 := by
  have h : (x % 2) * (y % 2) % 2 = 1 := by
    rw [← Nat.mul_mod, hxy, hodd]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h <;> simp_all

/-- For `n ≡ 1 (mod 4)` the sum of the two entries of a factor pair of `n` is `2 mod 4`. -/
theorem odd_sum_mod_four {x y n : ℕ} (hxy : x * y = n) (hodd : n % 2 = 1)
    (h4 : n % 4 = 1) : (x + y) % 4 = 2 := by
  have h : (x % 4) * (y % 4) % 4 = 1 := by
    rw [← Nat.mul_mod, hxy, h4]
  obtain ⟨hx2, hy2⟩ := odd_factors_odd hxy hodd
  have hx : x % 4 = 1 ∨ x % 4 = 3 := by omega
  have hy : y % 4 = 1 ∨ y % 4 = 3 := by omega
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy] at h <;> omega

/-- Twice the half-sum: `2 * ((x+y)/2) = x + y` when `x + y ≡ 2 (mod 4)`. -/
theorem two_mul_half_sum {x y : ℕ} (h : (x + y) % 4 = 2) :
    2 * ((x + y) / 2) = x + y := by omega

/-- The half-sum `(x+y)/2` of a factor pair of `n ≡ 1 (mod 4)` is odd. -/
theorem half_sum_odd {x y n : ℕ} (hxy : x * y = n) (hodd : n % 2 = 1) (h4 : n % 4 = 1) :
    ((x + y) / 2) % 2 = 1 := by
  have h := odd_sum_mod_four hxy hodd h4
  omega

/-! ### The form attached to a coprime factor pair -/

/-- `2x` is coprime to the half-sum `(x+y)/2` for a coprime odd factor pair. -/
theorem coprime_two_mul_half {x y m : ℕ} (hm2 : m % 2 = 1)
    (h2m : 2 * m = x + y) (hcop : Nat.Coprime x y) : Nat.Coprime (2 * x) m := by
  rw [Nat.coprime_mul_iff_left]
  refine ⟨?_, ?_⟩
  · rw [Nat.coprime_two_left]
    exact Nat.odd_iff.2 hm2
  · rw [Nat.coprime_iff_gcd_eq_one]
    set d : ℕ := Nat.gcd x m with hd
    have hdx : d ∣ x := Nat.gcd_dvd_left _ _
    have hdm : d ∣ m := Nat.gcd_dvd_right _ _
    have hdodd : d % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one d with h | h
      · exfalso
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero h
        have h2m' : 2 ∣ m := dvd_trans h2d hdm
        obtain ⟨k, hk⟩ := h2m'
        omega
      · exact h
    have hdyd : d ∣ y := by
      have h : d ∣ x + y := by
        have h' : d ∣ 2 * m := dvd_mul_of_dvd_right hdm 2
        rwa [h2m] at h'
      have h' := Nat.dvd_sub h hdx
      rwa [Nat.add_sub_cancel_left] at h'
    have : d ∣ Nat.gcd x y := Nat.dvd_gcd hdx hdyd
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    exact Nat.dvd_one.1 this

/-- `m` and `y - x` are coprime when `2m = x + y` and `x`, `y` are coprime and odd. -/
theorem coprime_half_diff {x y m : ℕ} (hle : x ≤ y) (h2m : 2 * m = x + y)
    (hcop : Nat.Coprime x y) (hdodd : m % 2 = 1) : Nat.Coprime m (y - x) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd m (y - x) with hd
  have hdm : d ∣ m := Nat.gcd_dvd_left _ _
  have hdb : d ∣ y - x := Nat.gcd_dvd_right _ _
  have hd2 : Nat.Coprime d 2 := by
    rw [Nat.coprime_two_right, Nat.odd_iff]
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exfalso
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero h
      have h2m' : 2 ∣ m := dvd_trans h2d hdm
      obtain ⟨k, hk⟩ := h2m'
      omega
    · exact h
  have hsumd : d ∣ x + y := by
    have h' : d ∣ 2 * m := dvd_mul_of_dvd_right hdm 2
    rwa [h2m] at h'
  have h2y : d ∣ 2 * y := by
    have h' : (x + y) + (y - x) = 2 * y := by omega
    rw [← h']
    exact dvd_add hsumd hdb
  have h2x : d ∣ 2 * x := by
    have h' : (x + y) - (y - x) = 2 * x := by omega
    rw [← h']
    exact Nat.dvd_sub hsumd hdb
  have hdx : d ∣ x := Nat.Coprime.dvd_of_dvd_mul_left hd2 h2x
  have hdy : d ∣ y := Nat.Coprime.dvd_of_dvd_mul_left hd2 h2y
  have : d ∣ Nat.gcd x y := Nat.dvd_gcd hdx hdy
  rw [Nat.Coprime.gcd_eq_one hcop] at this
  exact Nat.dvd_one.1 this

/-- The ambiguous form attached to a coprime factor pair of `n`. -/
def oddAmbForm (p : ℕ × ℕ) : ℤ × ℤ × ℤ :=
  if 3 * p.1 ≤ p.2 then
    (2 * (p.1 : ℤ), 2 * (p.1 : ℤ), (((p.1 + p.2) / 2 : ℕ) : ℤ))
  else
    ((((p.1 + p.2) / 2 : ℕ) : ℤ), ((p.2 - p.1 : ℕ) : ℤ), (((p.1 + p.2) / 2 : ℕ) : ℤ))

/-- The diagonal form `(2x, 2x, (x+y)/2)` is an ambiguous form of discriminant `-4n`. -/
theorem odd_diagForm_mem {n : ℕ} (hn : 1 < n) (h4 : n % 4 = 1) {x y : ℕ}
    (hprod : x * y = n) (hcop : Nat.Coprime x y) (hbr : 3 * x ≤ y) :
    (2 * (x : ℤ), 2 * (x : ℤ), (((x + y) / 2 : ℕ) : ℤ)) ∈ ambiguousForms (D4 n) := by
  have hn0 : 0 < n := by omega
  have hodd : n % 2 = 1 := by omega
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, zero_mul] at hprod
      omega
    · exact h
  set m : ℕ := (x + y) / 2 with hm
  have hm2b : 2 * m = x + y := by rw [hm]; exact two_mul_half_sum (odd_sum_mod_four hprod hodd h4)
  have hmodd : m % 2 = 1 := by rw [hm]; exact half_sum_odd hprod hodd h4
  have hxz : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx0
  have hxy : (x : ℤ) * (y : ℤ) = (n : ℤ) := by
    rw [← hprod]
    push_cast
    ring
  have hmz : 2 * (m : ℤ) = (x : ℤ) + (y : ℤ) := by exact_mod_cast hm2b
  have hbrz : 3 * (x : ℤ) ≤ (y : ℤ) := by exact_mod_cast hbr
  have hdisc : discrim (2 * (x : ℤ)) (2 * (x : ℤ)) (m : ℤ) = D4 n := by
    unfold discrim D4
    push_cast
    nlinarith [hmz, hxy]
  have hred : IsGaussReduced (2 * (x : ℤ)) (2 * (x : ℤ)) (m : ℤ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · rw [hdisc]
      exact D4_neg hn0
    · rw [abs_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * (x : ℤ))]
    · nlinarith
    · intro _
      linarith
  have hprim : Primitive (2 * (x : ℤ)) (2 * (x : ℤ)) (m : ℤ) := by
    have h2x : (2 * (x : ℤ)) = ((2 * x : ℕ) : ℤ) := by push_cast; ring
    have hcopmain : Nat.Coprime (2 * x) m := coprime_two_mul_half hmodd hm2b hcop
    unfold Primitive
    rw [h2x, Int.gcd_self, Int.natAbs_natCast, Int.gcd_natCast_natCast,
      Nat.Coprime.gcd_eq_one hcopmain]
  refine mem_ambiguousForms.2
    ⟨mem_reducedForms_of_red (D := 4 * n) (by omega) hred hdisc hprim, ?_⟩
  exact Or.inr (Or.inl rfl)

/-- The off-diagonal form `((x+y)/2, y-x, (x+y)/2)` is an ambiguous form of discriminant `-4n`. -/
theorem odd_offDiagForm_mem {n : ℕ} (hn : 1 < n) (h4 : n % 4 = 1) {x y : ℕ}
    (hprod : x * y = n) (hcop : Nat.Coprime x y) (hle : x ≤ y) (hbr : ¬ 3 * x ≤ y) :
    ((((x + y) / 2 : ℕ) : ℤ), ((y - x : ℕ) : ℤ), (((x + y) / 2 : ℕ) : ℤ)) ∈
      ambiguousForms (D4 n) := by
  have hn0 : 0 < n := by omega
  have hodd : n % 2 = 1 := by omega
  have hx0 : 0 < x := by
    rcases Nat.eq_zero_or_pos x with h | h
    · rw [h, zero_mul] at hprod
      omega
    · exact h
  have hy0 : 0 < y := by
    rcases Nat.eq_zero_or_pos y with h | h
    · rw [h, mul_zero] at hprod
      omega
    · exact h
  set m : ℕ := (x + y) / 2 with hm
  have hm2b : 2 * m = x + y := by rw [hm]; exact two_mul_half_sum (odd_sum_mod_four hprod hodd h4)
  have hmodd : m % 2 = 1 := by rw [hm]; exact half_sum_odd hprod hodd h4
  have hxz : (0 : ℤ) < (x : ℤ) := by exact_mod_cast hx0
  have hyz : (0 : ℤ) < (y : ℤ) := by exact_mod_cast hy0
  have hleez : (x : ℤ) ≤ (y : ℤ) := by exact_mod_cast hle
  have hxy : (x : ℤ) * (y : ℤ) = (n : ℤ) := by
    rw [← hprod]
    push_cast
    ring
  have hmz : 2 * (m : ℤ) = (x : ℤ) + (y : ℤ) := by exact_mod_cast hm2b
  have hbrz : (y : ℤ) < 3 * (x : ℤ) := by
    have h : y < 3 * x := by omega
    exact_mod_cast h
  have hyx : ((y - x : ℕ) : ℤ) = (y : ℤ) - (x : ℤ) := Nat.cast_sub hle
  have hbpos : (0 : ℤ) ≤ (y : ℤ) - (x : ℤ) := by linarith
  have hbm : (y : ℤ) - (x : ℤ) ≤ (m : ℤ) := by nlinarith [hmz, hbrz]
  have hmpos : (0 : ℤ) < (m : ℤ) := by nlinarith [hmz, hxz, hyz]
  have hdisc : discrim (m : ℤ) ((y - x : ℕ) : ℤ) (m : ℤ) = D4 n := by
    rw [hyx]
    unfold discrim D4
    push_cast
    nlinarith [hmz, hxy]
  have hred : IsGaussReduced (m : ℤ) ((y - x : ℕ) : ℤ) (m : ℤ) := by
    refine ⟨hmpos, ?_, ?_, le_refl _, ?_⟩
    · rw [hdisc]
      exact D4_neg hn0
    · rw [hyx, abs_of_nonneg hbpos]
      exact hbm
    · intro _
      rw [hyx]
      exact hbpos
  have hprim : Primitive (m : ℤ) ((y - x : ℕ) : ℤ) (m : ℤ) := by
    have hcopmain : Nat.Coprime m (y - x) := coprime_half_diff hle hm2b hcop hmodd
    unfold Primitive
    rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast, hcopmain, Nat.gcd_one_left]
  refine mem_ambiguousForms.2
    ⟨mem_reducedForms_of_red (D := 4 * n) (by omega) hred hdisc hprim, ?_⟩
  exact Or.inr (Or.inr rfl)

/-! ### Injectivity of the pair-to-form map -/

theorem oddAmbForm_of_le {p : ℕ × ℕ} (h : 3 * p.1 ≤ p.2) :
    oddAmbForm p = (2 * (p.1 : ℤ), 2 * (p.1 : ℤ), (((p.1 + p.2) / 2 : ℕ) : ℤ)) := by
  unfold oddAmbForm
  rw [if_pos h]

theorem oddAmbForm_of_gt {p : ℕ × ℕ} (h : ¬ 3 * p.1 ≤ p.2) :
    oddAmbForm p =
      ((((p.1 + p.2) / 2 : ℕ) : ℤ), ((p.2 - p.1 : ℕ) : ℤ), (((p.1 + p.2) / 2 : ℕ) : ℤ)) := by
  unfold oddAmbForm
  rw [if_neg h]

theorem oddAmbForm_injOn {n : ℕ} (h4 : n % 4 = 1) :
    Set.InjOn oddAmbForm ↑(coprimePairs n) := by
  have hodd : n % 2 = 1 := by omega
  intro p hp q hq hpq
  obtain ⟨hprodp, -, -, hlep⟩ := mem_coprimePairs.1 hp
  obtain ⟨hprodq, -, -, hleq⟩ := mem_coprimePairs.1 hq
  have h2p : 2 * ((p.1 + p.2) / 2) = p.1 + p.2 :=
    two_mul_half_sum (odd_sum_mod_four hprodp hodd h4)
  have h2q : 2 * ((q.1 + q.2) / 2) = q.1 + q.2 :=
    two_mul_half_sum (odd_sum_mod_four hprodq hodd h4)
  by_cases hbp : 3 * p.1 ≤ p.2
  · by_cases hbq : 3 * q.1 ≤ q.2
    · rw [oddAmbForm_of_le hbp, oddAmbForm_of_le hbq] at hpq
      have h1 : 2 * (p.1 : ℤ) = 2 * (q.1 : ℤ) := by
        have := congrArg Prod.fst hpq
        simpa using this
      have h3 : ((p.1 + p.2) / 2 : ℕ) = ((q.1 + q.2) / 2 : ℕ) := by
        have := congrArg (fun x => x.2.2) hpq
        exact Int.natCast_inj.1 (by simpa using this)
      have hp1 : p.1 = q.1 := by
        apply Int.natCast_inj.1
        linarith
      have hsum : p.1 + p.2 = q.1 + q.2 := by omega
      exact Prod.ext hp1 (by omega)
    · rw [oddAmbForm_of_le hbp, oddAmbForm_of_gt hbq] at hpq
      have h1 : 2 * (p.1 : ℤ) = (((q.1 + q.2) / 2 : ℕ) : ℤ) := by
        have := congrArg Prod.fst hpq
        simpa using this
      have h2 : 2 * (p.1 : ℤ) = ((q.2 - q.1 : ℕ) : ℤ) := by
        have := congrArg (fun x => x.2.1) hpq
        simpa using this
      have h3 : ((p.1 + p.2) / 2 : ℕ) = ((q.1 + q.2) / 2 : ℕ) := by
        have := congrArg (fun x => x.2.2) hpq
        exact Int.natCast_inj.1 (by simpa using this)
      have h1n : 2 * p.1 = (q.1 + q.2) / 2 := Int.natCast_inj.1 (by push_cast; exact h1)
      have h2n : 2 * p.1 = q.2 - q.1 := Int.natCast_inj.1 (by push_cast; exact h2)
      have hsum : p.1 + p.2 = q.1 + q.2 := by omega
      omega
  · by_cases hbq : 3 * q.1 ≤ q.2
    · rw [oddAmbForm_of_gt hbp, oddAmbForm_of_le hbq] at hpq
      have h1 : (((p.1 + p.2) / 2 : ℕ) : ℤ) = 2 * (q.1 : ℤ) := by
        have := congrArg Prod.fst hpq
        simpa using this
      have h2 : ((p.2 - p.1 : ℕ) : ℤ) = ((2 * (q.1 : ℤ))) := by
        have := congrArg (fun x => x.2.1) hpq
        simpa using this
      have h3 : ((p.1 + p.2) / 2 : ℕ) = ((q.1 + q.2) / 2 : ℕ) := by
        have := congrArg (fun x => x.2.2) hpq
        exact Int.natCast_inj.1 (by simpa using this)
      have h1n : (p.1 + p.2) / 2 = 2 * q.1 := Int.natCast_inj.1 (by push_cast; exact h1)
      have h2n : p.2 - p.1 = 2 * q.1 := Int.natCast_inj.1 (by push_cast; exact h2)
      have hsum : p.1 + p.2 = q.1 + q.2 := by omega
      omega
    · rw [oddAmbForm_of_gt hbp, oddAmbForm_of_gt hbq] at hpq
      have h1 : ((p.1 + p.2) / 2 : ℕ) = ((q.1 + q.2) / 2 : ℕ) := by
        have := congrArg Prod.fst hpq
        exact Int.natCast_inj.1 (by simpa using this)
      have h2 : p.2 - p.1 = q.2 - q.1 := by
        have := congrArg (fun x => x.2.1) hpq
        exact Int.natCast_inj.1 (by simpa using this)
      have hsum : p.1 + p.2 = q.1 + q.2 := by omega
      exact Prod.ext (by omega) (by omega)

/-! ### Reconstructing the factor pair from a nonzero ambiguous form -/

/-- Coprimality of the pair reconstructed from a primitive diagonal form. -/
theorem coprime_of_primitive {x y c : ℕ} (hxpos : 0 < x) (hxodd : x % 2 = 1)
    (hsum : x + y = 2 * c) (hprim : Nat.Coprime (2 * x) c) : Nat.Coprime x y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd x y with hd
  have hdx : d ∣ x := Nat.gcd_dvd_left _ _
  have hdy : d ∣ y := Nat.gcd_dvd_right _ _
  have hd1 : d ∣ 2 * x := dvd_mul_of_dvd_right hdx 2
  have hd2 : d ∣ 2 * c := by
    have h : d ∣ x + y := dvd_add hdx hdy
    rwa [hsum] at h
  have hd3 : d ∣ Nat.gcd (2 * x) (2 * c) := Nat.dvd_gcd hd1 hd2
  have hcopxc : Nat.Coprime x c := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h : Nat.gcd x c ∣ Nat.gcd (2 * x) c :=
      Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left x c) 2) (Nat.gcd_dvd_right x c)
    rw [Nat.Coprime.gcd_eq_one hprim] at h
    exact Nat.dvd_one.1 h
  have hd2' : d ∣ 2 := by
    rw [Nat.gcd_mul_left 2 x c, Nat.Coprime.gcd_eq_one hcopxc, Nat.mul_one] at hd3
    exact hd3
  have hdle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd2'
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdx hxpos
  have hdodd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exfalso
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero h
      have h2x : 2 ∣ x := dvd_trans h2d hdx
      omega
    · exact h
  omega

/-- Coprimality of the pair reconstructed from a primitive off-diagonal form. -/
theorem coprime_of_diff {x y a b : ℕ} (hxpos : 0 < x) (hxodd : x % 2 = 1)
    (hsum : x + y = 2 * a) (hdiff : y = x + b) (hprim : Nat.Coprime a b) :
    Nat.Coprime x y := by
  rw [Nat.coprime_iff_gcd_eq_one]
  set d : ℕ := Nat.gcd x y with hd
  have hdx : d ∣ x := Nat.gcd_dvd_left _ _
  have hdy : d ∣ y := Nat.gcd_dvd_right _ _
  have hd1 : d ∣ 2 * a := by
    have h : d ∣ x + y := dvd_add hdx hdy
    rwa [hsum] at h
  have hd2 : d ∣ b := by
    have h : d ∣ y - x := Nat.dvd_sub hdy hdx
    rwa [show y - x = b by omega] at h
  have hd3 : d ∣ Nat.gcd (2 * a) b := Nat.dvd_gcd hd1 hd2
  have h2 : Nat.gcd (2 * a) b ∣ 2 := by
    have hb : Nat.gcd (2 * a) b ∣ Nat.gcd (2 * a) (2 * b) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
        (dvd_mul_of_dvd_right (Nat.gcd_dvd_right (2 * a) b) 2)
    rwa [Nat.gcd_mul_left 2 a b, Nat.Coprime.gcd_eq_one hprim, Nat.mul_one] at hb
  have hd2' : d ∣ 2 := dvd_trans hd3 h2
  have hdle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hd2'
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdx hxpos
  have hdodd : d % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one d with h | h
    · exfalso
      have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero h
      have h2x : 2 ∣ x := dvd_trans h2d hdx
      omega
    · exact h
  omega

/-- Every nonzero ambiguous form of discriminant `-4n` (`n ≡ 1 mod 4`) comes from a unique
coprime factor pair. -/
theorem exists_oddAmbForm_of_mem {n : ℕ} (hn : 1 < n) (h4 : n % 4 = 1) {a b c : ℤ}
    (hq : (a, b, c) ∈ ambiguousForms (D4 n)) (hbne : b ≠ 0) :
    ∃ p ∈ coprimePairs n, oddAmbForm p = (a, b, c) := by
  have hodd : n % 2 = 1 := by omega
  obtain ⟨hred, hdisc, hprim⟩ := reduced_of_mem_ambiguous hq
  have hred' : IsGaussReduced a b c := hred
  have hdisc' : discrim a b c = D4 n := hdisc
  have hprim' : Primitive a b c := hprim
  obtain ⟨ha, -, habs, hac, hbnd⟩ := hred'
  by_cases hba : b = a
  · -- The diagonal case.
    rw [hba] at hdisc' hprim'
    have hkey : a * (4 * c - a) = 4 * (n : ℤ) := by
      unfold discrim D4 at hdisc'
      push_cast at hdisc'
      linarith
    have h2a : (2 : ℤ) ∣ a := by
      have h4a : (2 : ℤ) ∣ a * (4 * c - a) := by
        rw [hkey]
        exact ⟨2 * (n : ℤ), by ring⟩
      rcases (Int.prime_two.dvd_mul).1 h4a with h | h
      · exact h
      · have h2c : (2 : ℤ) ∣ 4 * c := ⟨2 * c, by ring⟩
        have h' := dvd_sub h2c h
        rwa [show 4 * c - (4 * c - a) = a by ring] at h'
    obtain ⟨al, rfl⟩ := h2a
    have hal_pos : 0 < al := by linarith
    have hkey' : al * (2 * c - al) = (n : ℤ) := by nlinarith [hkey]
    have hc_pos : 0 < c := by linarith
    have hy_pos : 0 < 2 * c - al := by linarith
    set xN : ℕ := al.toNat with hxN
    set yN : ℕ := (2 * c - al).toNat with hyN
    have hxNz : ((xN : ℕ) : ℤ) = al := by
      rw [hxN]
      exact Int.toNat_of_nonneg hal_pos.le
    have hyNz : ((yN : ℕ) : ℤ) = 2 * c - al := by
      rw [hyN]
      exact Int.toNat_of_nonneg hy_pos.le
    have hcNz : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg hc_pos.le
    have hprodN : xN * yN = n := by
      apply Int.natCast_inj.1
      push_cast
      rw [hxNz, hyNz, hkey']
    have hsumN : xN + yN = 2 * c.toNat := by
      apply Int.natCast_inj.1
      push_cast
      rw [hxNz, hyNz, hcNz]
      ring
    obtain ⟨hxodd, -⟩ := odd_factors_odd hprodN hodd
    have hcopN : Nat.Coprime (2 * xN) c.toNat := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h := hprim'
      unfold Primitive at h
      rw [Int.gcd_self] at h
      have hnatAbs : (2 * al).natAbs = 2 * xN := by
        apply Nat.cast_injective (R := ℤ)
        rw [Int.natAbs_of_nonneg (by linarith : (0 : ℤ) ≤ 2 * al)]
        push_cast
        rw [hxNz]
      rw [hnatAbs, ← hcNz, Int.gcd_natCast_natCast] at h
      exact Int.natCast_inj.1 (by simpa using h)
    have hcopxy : Nat.Coprime xN yN := coprime_of_primitive (by omega) hxodd hsumN hcopN
    have hbr : 3 * xN ≤ yN := by
      have h : 3 * (xN : ℤ) ≤ (yN : ℤ) := by
        rw [hxNz, hyNz]
        linarith
      exact_mod_cast h
    have hle : xN ≤ yN := by omega
    refine ⟨(xN, yN), mem_coprimePairs.2 ⟨hprodN, by omega, hcopxy, hle⟩, ?_⟩
    rw [oddAmbForm_of_le hbr]
    have h1 : 2 * (xN : ℤ) = 2 * al := by rw [hxNz]
    have h3 : (((xN + yN) / 2 : ℕ) : ℤ) = c := by
      have hhalf : (xN + yN) / 2 = c.toNat := by omega
      rw [hhalf, hcNz]
    rw [h1, h3, ← hba]
  · -- The off-diagonal case; then necessarily `a = c`.
    have hceq : a = c := by
      rcases (mem_ambiguousForms.1 hq).2 with hb0 | h | h
      · exact absurd hb0 hbne
      · exact absurd h hba
      · exact h
    have hb_nonneg : 0 ≤ b := hbnd (Or.inr hceq)
    have hbpos : 0 < b := by omega
    rw [← hceq] at hdisc'
    have hkey : b ^ 2 = 4 * (a ^ 2 - (n : ℤ)) := by
      unfold discrim D4 at hdisc'
      push_cast at hdisc'
      linarith
    have h2b : (2 : ℤ) ∣ b := by
      have hb2 : (2 : ℤ) ∣ b ^ 2 := by
        rw [hkey]
        exact ⟨2 * (a ^ 2 - (n : ℤ)), by ring⟩
      exact Int.prime_two.dvd_of_dvd_pow hb2
    obtain ⟨be, rfl⟩ := h2b
    have hbe_pos : 0 < be := by linarith
    have hkey2 : be ^ 2 = a ^ 2 - (n : ℤ) := by nlinarith [hkey]
    have hlt : 2 * be < a := by
      have h1 : |2 * be| = 2 * be := abs_of_nonneg (by linarith)
      rw [h1] at habs
      omega
    have hfact : (a - be) * (a + be) = (n : ℤ) := by nlinarith [hkey2]
    have hx_pos : 0 < a - be := by linarith
    have hy_pos : 0 < a + be := by linarith
    set xN : ℕ := (a - be).toNat with hxN
    set yN : ℕ := (a + be).toNat with hyN
    have hxNz : ((xN : ℕ) : ℤ) = a - be := by
      rw [hxN]
      exact Int.toNat_of_nonneg hx_pos.le
    have hyNz : ((yN : ℕ) : ℤ) = a + be := by
      rw [hyN]
      exact Int.toNat_of_nonneg hy_pos.le
    have han : ((a.toNat : ℕ) : ℤ) = a := Int.toNat_of_nonneg ha.le
    have hbn : ((be.toNat : ℕ) : ℤ) = be := Int.toNat_of_nonneg hbe_pos.le
    have hbn2 : ((2 * be.toNat : ℕ) : ℤ) = 2 * be := by
      push_cast
      rw [hbn]
    have hprodN : xN * yN = n := by
      apply Int.natCast_inj.1
      push_cast
      rw [hxNz, hyNz, hfact]
    have hsumNat : xN + yN = 2 * a.toNat := by
      apply Int.natCast_inj.1
      push_cast
      rw [hxNz, hyNz, han]
      ring
    have hdiffNat : yN = xN + 2 * be.toNat := by
      apply Int.natCast_inj.1
      push_cast
      rw [hxNz, hyNz, hbn]
      ring
    obtain ⟨hxodd, -⟩ := odd_factors_odd hprodN hodd
    have hcopab : Nat.Coprime a.toNat (2 * be.toNat) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h := hprim'
      unfold Primitive at h
      rw [← hceq] at h
      rw [← han, ← hbn2] at h
      rw [Int.gcd_natCast_natCast, Int.gcd_natCast_natCast] at h
      have h2 : Nat.gcd a.toNat (2 * be.toNat) = 1 := by
        have h3 : Nat.gcd (Nat.gcd a.toNat (2 * be.toNat)) a.toNat
            = Nat.gcd a.toNat (2 * be.toNat) :=
          Nat.dvd_antisymm (Nat.gcd_dvd_left _ _)
            (Nat.dvd_gcd dvd_rfl (Nat.gcd_dvd_left _ _))
        have h4 : Nat.gcd (Nat.gcd a.toNat (2 * be.toNat)) a.toNat = 1 :=
          Int.natCast_inj.1 (by simpa using h)
        omega
      exact h2
    have hcopxy : Nat.Coprime xN yN :=
      coprime_of_diff (by omega) hxodd hsumNat hdiffNat hcopab
    have hbr : ¬ 3 * xN ≤ yN := by
      have h : ¬ (3 * (xN : ℤ) ≤ (yN : ℤ)) := by
        rw [hxNz, hyNz]
        linarith
      exact fun hle => h (by exact_mod_cast hle)
    have hle : xN ≤ yN := by
      have h : (xN : ℤ) ≤ (yN : ℤ) := by
        rw [hxNz, hyNz]
        linarith
      exact_mod_cast h
    refine ⟨(xN, yN), mem_coprimePairs.2 ⟨hprodN, by omega, hcopxy, hle⟩, ?_⟩
    rw [oddAmbForm_of_gt hbr]
    have h1 : (((xN + yN) / 2 : ℕ) : ℤ) = a := by
      have hhalf : (xN + yN) / 2 = a.toNat := by omega
      rw [hhalf, han]
    have h2 : ((yN - xN : ℕ) : ℤ) = 2 * be := by
      have hsub : yN - xN = 2 * be.toNat := by omega
      rw [hsub, hbn2]
    rw [h1, h2, ← hceq]

/-! ### Counting the nonzero ambiguous forms -/

theorem card_nonzero_ambiguous_of_odd {n : ℕ} (hn : 1 < n) (h4 : n % 4 = 1) :
    ((ambiguousForms (D4 n)).filter (fun q => q.2.1 ≠ 0)).card = (coprimePairs n).card := by
  have himage : (ambiguousForms (D4 n)).filter (fun q => q.2.1 ≠ 0)
      = (coprimePairs n).image oddAmbForm := by
    refine Finset.ext fun q => ?_
    constructor
    · intro h
      obtain ⟨hq, hneq⟩ := Finset.mem_filter.1 h
      obtain ⟨a, b, c⟩ := q
      obtain ⟨p, hp, hpq⟩ := exists_oddAmbForm_of_mem hn h4 hq hneq
      exact Finset.mem_image.2 ⟨p, hp, hpq⟩
    · intro h
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨hprod, hne, hcop, hle⟩ := mem_coprimePairs.1 hp
      have hodd : n % 2 = 1 := by omega
      have hp1pos : 0 < p.1 := by
        rcases Nat.eq_zero_or_pos p.1 with h | h
        · rw [h, zero_mul] at hprod
          omega
        · exact h
      have hplt : p.1 < p.2 := by
        rcases Nat.lt_or_ge p.1 p.2 with h | h
        · exact h
        · rcases Nat.eq_or_lt_of_le h with heq | hlt
          · exfalso
            have hcop11 : Nat.Coprime p.1 p.1 := heq ▸ hcop
            have hone : p.1 = 1 := (Nat.coprime_self p.1).1 hcop11
            rw [heq, hone, one_mul] at hprod
            omega
          · exact absurd hlt (by omega)
      by_cases hbr : 3 * p.1 ≤ p.2
      · have hmem : oddAmbForm p ∈ ambiguousForms (D4 n) := by
          rw [oddAmbForm_of_le hbr]
          exact odd_diagForm_mem hn h4 hprod hcop hbr
        have hne0 : (oddAmbForm p).2.1 ≠ 0 := by
          rw [oddAmbForm_of_le hbr]
          have hpos : (0 : ℤ) < 2 * (p.1 : ℤ) := by
            have h : (0 : ℤ) < (p.1 : ℤ) := by exact_mod_cast hp1pos
            linarith
          intro h
          linarith
        exact Finset.mem_filter.2 ⟨hmem, hne0⟩
      · have hmem : oddAmbForm p ∈ ambiguousForms (D4 n) := by
          rw [oddAmbForm_of_gt hbr]
          exact odd_offDiagForm_mem hn h4 hprod hcop hle hbr
        have hne0 : (oddAmbForm p).2.1 ≠ 0 := by
          rw [oddAmbForm_of_gt hbr]
          have hpos : (0 : ℤ) < ((p.2 - p.1 : ℕ) : ℤ) := by
            rw [Nat.cast_sub hle]
            have h : (p.1 : ℤ) < (p.2 : ℤ) := by exact_mod_cast hplt
            linarith
          intro h
          linarith
        exact Finset.mem_filter.2 ⟨hmem, hne0⟩
  rw [himage, Finset.card_image_of_injOn (oddAmbForm_injOn h4)]

/-- The number of ambiguous reduced forms of discriminant `-4n` for odd `n > 1` is `2^ω(n)`. -/
theorem card_ambiguous_of_odd {n : ℕ} (hn : 1 < n) (h4 : n % 4 = 1) :
    (ambiguousForms (D4 n)).card = 2 ^ oddPrimes n := by
  have hodd : n % 2 = 1 := by omega
  have hsplit := Finset.card_filter_add_card_filter_not (s := ambiguousForms (D4 n))
    (p := fun q : ℤ × ℤ × ℤ => q.2.1 = 0)
  have hnonzero : ((ambiguousForms (D4 n)).filter (fun q => q.2.1 ≠ 0)).card
      = (coprimePairs n).card := card_nonzero_ambiguous_of_odd hn h4
  have hcard : (ambiguousForms (D4 n)).card = 2 * (coprimePairs n).card := by
    rw [← hsplit, card_zeroForm, hnonzero]
    omega
  rw [hcard, card_coprimePairs n hn]
  have h2notmem : 2 ∉ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    rintro ⟨-, hdvd, -⟩
    obtain ⟨k, hk⟩ := hdvd
    omega
  have hoddPrimes : oddPrimes n = n.primeFactors.card := by
    unfold oddPrimes
    rw [Finset.erase_eq_self.2 h2notmem]
  rw [hoddPrimes]
  have hpos : 0 < n.primeFactors.card :=
    Finset.card_pos.2 (Nat.nonempty_primeFactors.2 hn)
  obtain ⟨k, hk⟩ : ∃ k, n.primeFactors.card = k + 1 := ⟨n.primeFactors.card - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_succ, Nat.mul_comm]

/-! ### The general count -/

/-- The number of ambiguous reduced forms of discriminant `-4n` is `2 ^ ω(n)` for every
`n ≡ 1` or `2` modulo `4`.  This is the pure counting input to the two-torsion bound;
the `n = 1` case is `card_ambiguousForms_one`, and `n > 1` splits into the even and odd
cases established above. -/
theorem card_ambiguousForms (n : ℕ) (hn : 0 < n) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    (ambiguousForms (D4 n)).card = 2 ^ oddPrimes n := by
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · have hn1 : n = 1 := by omega
    subst hn1
    exact card_ambiguousForms_one
  · rcases h4 with h4 | h4
    · exact card_ambiguous_of_odd (by omega) h4
    · exact card_ambiguous_of_even (by omega) h4


/-! ===== end original module: AmbiguousOdd.lean ===== -/

/-! ===== begin original module: Assembly.lean ===== -/

/-!
Final group-theoretic assembly for R3.H3.

The class group and two-torsion cardinality computations are isolated as hypotheses
here, so the last step is independent of the details of Gauss composition.  The
one remaining input is the independently proved identification of the canonical
class count with the Gauss class number.
-/


/-- Any subgroup whose cardinality is the genus number gives the required divisibility. -/
theorem two_pow_dvd_classes_of_subgroup_card
    (n : ℕ) (hn : 0 < n) (G : Type*) [Group G] (H : Subgroup G)
    (hclasses : classes (4 * n) = gaussClassNumber (-((4 * n : ℕ) : ℤ)))
    (hcard : Nat.card G = gaussClassNumber (-((4 * n : ℕ) : ℤ)))
    (hH : Nat.card H = 2 ^ (oddPrimes n)) :
    2 ^ (oddPrimes n) ∣ classes (4 * n) := by
  rw [hclasses, ← hcard, ← hH]
  exact Subgroup.card_subgroup_dvd_card H

/-- The subgroup of elements of order dividing two in a commutative group. -/
def twoTorsionSubgroup (G : Type*) [CommGroup G] : Subgroup G where
  carrier := {x | x ^ 2 = 1}
  one_mem' := one_pow 2
  mul_mem' := by
    intro x y hx hy
    change x ^ 2 = 1 at hx
    change y ^ 2 = 1 at hy
    change (x * y) ^ 2 = 1
    rw [mul_pow, hx, hy, one_mul]
  inv_mem' := by
    intro x hx
    change x ^ 2 = 1 at hx
    change x⁻¹ ^ 2 = 1
    rw [inv_pow, hx, inv_one]

@[simp] theorem mem_twoTorsionSubgroup {G : Type*} [CommGroup G] {x : G} :
    x ∈ twoTorsionSubgroup G ↔ x ^ 2 = 1 := Iff.rfl

/-- If the positive-definite form class group has cardinality `gaussClassNumber (-4n)`
and its two-torsion has cardinality `2 ^ oddPrimes n`, then the genus number divides
the canonical class count. -/
theorem two_pow_dvd_classes_of_twoTorsion_card
    (n : ℕ) (hn : 0 < n) (G : Type*) [CommGroup G]
    (hclasses : classes (4 * n) = gaussClassNumber (-((4 * n : ℕ) : ℤ)))
    (hcard : Nat.card G = gaussClassNumber (-((4 * n : ℕ) : ℤ)))
    (h2 : Nat.card (twoTorsionSubgroup G) = 2 ^ (oddPrimes n)) :
    2 ^ (oddPrimes n) ∣ classes (4 * n) :=
  two_pow_dvd_classes_of_subgroup_card n hn G (twoTorsionSubgroup G) hclasses hcard h2

/-- The final arithmetic bridge from the discriminant `-4n` back to the R3 target. -/
theorem two_pow_dvd_classes_aux_of_data
    (n : ℕ) (hn : 0 < n) (G : Type*) [CommGroup G]
    (hclasses : classes (4 * n) = gaussClassNumber (-((4 * n : ℕ) : ℤ)))
    (hcard : Nat.card G = gaussClassNumber (-((4 * n : ℕ) : ℤ)))
    (h2 : Nat.card (twoTorsionSubgroup G) = 2 ^ (oddPrimes n)) :
    2 ^ (oddPrimes n) ∣ classes (4 * n) :=
  two_pow_dvd_classes_of_subgroup_card n hn G (twoTorsionSubgroup G) hclasses hcard h2


/-! ===== end original module: Assembly.lean ===== -/

/-! ===== begin original module: TwoTorsion.lean ===== -/

/-!

The class-group-dependent step in the genus argument is the identification of the
subgroup of elements of order dividing two with the finite set of ambiguous Gauss
reduced forms.  The only analytic/reduction-theoretic input needed here is the
criterion for a reduced form to equal its inverse; the cardinality is then a
completely formal parametrization argument.
-/


/-- In a commutative group, order dividing two is equivalent to being fixed by
inversion. -/
theorem sq_eq_one_iff_inv_eq {G : Type*} [CommGroup G] (x : G) :
    x ^ 2 = 1 ↔ x⁻¹ = x := by
  rw [pow_two]
  constructor
  · intro h
    have h' : x * x⁻¹ = 1 := mul_inv_cancel x
    exact (mul_left_cancel (h.trans h'.symm)).symm
  · intro h
    calc
      x * x = x * x⁻¹ := congrArg (fun y => x * y) h.symm
      _ = 1 := mul_inv_cancel x

section

variable (n : ℕ) [Fact (D4 n < 0)] [Fact (D4 n % 4 = 0 ∨ D4 n % 4 = 1)]

/-- The class of a reduced form is two-torsion exactly when the form is ambiguous.
This is the reduced-form criterion supplied by the class-group development. -/
theorem card_twoTorsionSubgroup_eq_ambiguousForms_of
    (hn : 0 < n)
    (mk_eq_inv_iff' : ∀ {a b c : ℤ} (_hred : IsGaussReduced a b c)
      {ha : 0 < a} {hd : discrim a b c = D4 n} {hp : Primitive a b c},
      mk a b c ha hd hp = (mk a b c ha hd hp)⁻¹ ↔
        b = 0 ∨ b = a ∨ a = c) :
    Nat.card (twoTorsionSubgroup (PosDefClass (D4 n))) =
      (ambiguousForms (D4 n)).card := by
  classical
  apply card_subgroup_eq_card_of_finset_param
    (twoTorsionSubgroup (PosDefClass (D4 n))) (ambiguousForms (D4 n))
    (fun q hq =>
      let h := reduced_of_mem_ambiguous hq
      mk q.1 q.2.1 q.2.2 h.1.pos h.2.1 h.2.2)
  · intro q hq
    have h := reduced_of_mem_ambiguous hq
    have hamb : q.2.1 = 0 ∨ q.2.1 = q.1 ∨ q.1 = q.2.2 :=
      (mem_ambiguousForms.1 hq).2
    rw [mem_twoTorsionSubgroup, sq_eq_one_iff_inv_eq]
    exact ((mk_eq_inv_iff' h.1).2 hamb).symm
  · intro q hq q' hq' heq
    have h := reduced_of_mem_ambiguous hq
    have h' := reduced_of_mem_ambiguous hq'
    apply eq_of_proper_of_reduced h.1 h'.1
    exact mk_eq_mk_iff.1 heq
  · intro x hx
    induction x using Quotient.inductionOn with
    | _ f =>
      rcases f with ⟨⟨a, b, c⟩, ha, hd, hp⟩
      have hdisc : discrim a b c < 0 := by
        rw [hd]
        exact Fact.out
      obtain ⟨g, hproper, hgred⟩ := exists_proper_reduced a b c ha hdisc
      have hgdisc : discrim g.1 g.2.1 g.2.2 = D4 n := by
        rw [hproper.discrim_eq, hd]
      have hgprim : Primitive g.1 g.2.1 g.2.2 := hproper.primitive_iff.2 hp
      have hgmem : g ∈ reducedForms (D4 n) := by
        apply mem_reducedForms_of_red (D := 4 * n) (Nat.mul_pos (by norm_num) hn)
          hgred
        · exact hgdisc
        · exact hgprim
      have hclass : mk g.1 g.2.1 g.2.2 hgred.pos hgdisc hgprim =
          mk a b c ha hd hp := mk_eq_mk_iff.2 hproper.symm
      have hx' : (mk a b c ha hd hp) ^ 2 = 1 := hx
      have hg_sq : (mk g.1 g.2.1 g.2.2 hgred.pos hgdisc hgprim) ^ 2 = 1 := by
        rw [hclass]
        exact hx'
      have hg_inv : mk g.1 g.2.1 g.2.2 hgred.pos hgdisc hgprim =
          (mk g.1 g.2.1 g.2.2 hgred.pos hgdisc hgprim)⁻¹ :=
        (sq_eq_one_iff_inv_eq _).1 hg_sq |>.symm
      have hamb : g.2.1 = 0 ∨ g.2.1 = g.1 ∨ g.1 = g.2.2 :=
        (mk_eq_inv_iff' hgred).1 hg_inv
      have hq : g ∈ ambiguousForms (D4 n) := mem_ambiguousForms.2 ⟨hgmem, hamb⟩
      exact ⟨g, hq, hclass⟩

end

section

variable (n : ℕ) [Fact (D4 n < 0)] [Fact (D4 n % 4 = 0 ∨ D4 n % 4 = 1)]

/-- Two-torsion classes are parametrized by ambiguous reduced forms. -/
theorem card_twoTorsionSubgroup_eq_ambiguousForms (hn : 0 < n) :
    Nat.card (twoTorsionSubgroup (PosDefClass (D4 n))) =
      (ambiguousForms (D4 n)).card := by
  apply card_twoTorsionSubgroup_eq_ambiguousForms_of n hn
  intro a b c hred ha hd hp
  exact mk_eq_inv_iff hred

end


/-! ===== end original module: TwoTorsion.lean ===== -/

/-! ===== begin original module: Genus.lean ===== -/

/-!

The only remaining input after the class-group and two-torsion developments is the
combinatorial count of ambiguous reduced forms.  This file keeps that count as an
explicit hypothesis, so the full class-group/cardinality assembly can be checked
independently of the parity-specific computation.
-/


/-- The canonical discriminant used for `n` is `0` modulo `4`. -/
theorem D4_mod4_aux (n : ℕ) : D4 n % 4 = 0 ∨ D4 n % 4 = 1 := by
  left
  dsimp [D4]
  omega

/-- Genus divisibility, reduced to the cardinality of the ambiguous reduced forms. -/
theorem two_pow_dvd_classes_aux_of_ambiguousCard
    (n : ℕ) (hn : 0 < n) (_h4 : n % 4 = 1 ∨ n % 4 = 2)
    (hamb : (ambiguousForms (D4 n)).card = 2 ^ oddPrimes n) :
    2 ^ oddPrimes n ∣ classes (4 * n) := by
  haveI : Fact (D4 n < 0) := ⟨D4_neg hn⟩
  haveI : Fact (D4 n % 4 = 0 ∨ D4 n % 4 = 1) := ⟨D4_mod4_aux n⟩
  apply two_pow_dvd_classes_of_twoTorsion_card n hn (PosDefClass (D4 n))
  · exact classes_eq_gaussClassNumber (4 * n) (Nat.mul_pos (by norm_num) hn)
  · exact card_posDefSubgroup (D4 n)
  · rw [card_twoTorsionSubgroup_eq_ambiguousForms n hn, hamb]

/-- The two-torsion subgroup of the form class group has the genus cardinality. -/
theorem card_twoTorsionSubgroup (n : ℕ) (hn : 0 < n)
    (h4 : n % 4 = 1 ∨ n % 4 = 2)
    [Fact (D4 n < 0)] [Fact (D4 n % 4 = 0 ∨ D4 n % 4 = 1)] :
    Nat.card (twoTorsionSubgroup (PosDefClass (D4 n))) = 2 ^ oddPrimes n := by
  rw [card_twoTorsionSubgroup_eq_ambiguousForms n hn, card_ambiguousForms n hn h4]

/-- Genus divisibility for the carried H3 congruence classes. -/
theorem two_pow_dvd_classes_aux (n : ℕ) (hn : 0 < n)
    (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    2 ^ oddPrimes n ∣ classes (4 * n) :=
  two_pow_dvd_classes_aux_of_ambiguousCard n hn h4 (card_ambiguousForms n hn h4)


/-! ===== end original module: Genus.lean ===== -/


end OMA.R2H3Genus

namespace OMA.R2H3

/-! ## Bridges between the reduction's private sets and the canonical counts -/

/-- `(reducedForms (4 * n)).encard = classes (4 * n)`: the reduction's finiteness-based
set count equals the canonical Gauss-reduced form count (proved above). -/
theorem rforms_encard_eq_classes (n : ℕ) (hn : 0 < n) :
    (rforms (4 * n)).encard = (classes (4 * n) : ℕ∞) :=
  OMA.R2H3Bridge.rforms_encard_eq_classes n hn

/-- `(zeroReps n).encard = 3 * plane n` for `n > 3`: the zero-coordinate representations
form three pairwise disjoint coordinate planes, each of which is the ordered signed
primitive two-square count of `n` (proved here). -/
theorem zreps_encard_eq_three_plane (n : ℕ) (hn : 3 < n) :
    (zreps n).encard = (3 * plane n : ℕ∞) :=
  OMA.R2H3Zero.zreps_encard_eq_three_plane n hn

/-- The primitive two-square count is `0` or `4 * 2 ^ k`, `k` = number of distinct odd
prime divisors of `n` (from the `plane_count` block above). -/
theorem plane_zero_or (n : ℕ) (hn : 3 < n) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    plane n = 0 ∨ plane n = 4 * 2 ^ (n.primeFactors.erase 2).card := by
  have h : OMA.R2H3Zero.plane = plane := rfl
  simpa [h] using OMA.R2H3Zero.plane_zero_or n hn h4

/-! ## Genus theory included in this file -/

/-- **Genus theory** (the target of the adjacent step `oeis-a223732.R1.H2.R3.H3`): for `n > 0` with
`n % 4 = 1` or `2`, the primitive reduced form count `classes (4 * n)` of discriminant
`-4 n` is divisible by `2 ^ k`, `k` = the number of distinct odd prime divisors of `n`.
This is Gauss's genus theory (`2 ^ k` splits into `k - 1` genera plus the even class number
of a non-fundamental discriminant); it is proved in this file by
`OMA.R2H3Genus.two_pow_dvd_classes_aux`. -/
theorem genus_hole (n : ℕ) (hn : 0 < n) (h4 : n % 4 = 1 ∨ n % 4 = 2) :
    2 ^ (n.primeFactors.erase 2).card ∣ classes (4 * n) := by
  -- from the independent genus block described in the part header above
  have h := _root_.OMA.R2H3Genus.two_pow_dvd_classes_aux n hn h4
  first
  | exact h
  | simpa only [classes, OMA.R2H3Genus.classes] using h
  | simpa only [classes, OMA.R2H3Genus.classes, OMA.R2H3Genus.oddPrimes] using h
  | simpa only [OMA.R2H3Genus.classes, OMA.R2H3Genus.oddPrimes] using h


/-! ## Assembly -/

theorem main (n : ℕ) (hn : 3 < n)
    (h8 : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 5 ∨ n % 8 = 6) :
    (zreps n).encard = 0 ∨
      ∃ m : ℕ, 12 * (rforms (4 * n)).encard = (m : ℕ∞) * (zreps n).encard := by
  have hn0 : 0 < n := by omega
  have h4 : n % 4 = 1 ∨ n % 4 = 2 := by omega
  set k := (n.primeFactors.erase 2).card with hk
  have hZ3 : (zreps n).encard = (3 * plane n : ℕ∞) := zreps_encard_eq_three_plane n hn
  rcases plane_zero_or n hn h4 with hp | hp
  · left
    rw [hZ3, hp, Nat.cast_zero, mul_zero]
  · right
    have hZ : (zreps n).encard = ((12 * 2 ^ k : ℕ) : ℕ∞) := by
      rw [hZ3, hp]
      push_cast
      ring
    have hR : (rforms (4 * n)).encard = (classes (4 * n) : ℕ∞) := rforms_encard_eq_classes n hn0
    have hdvd : 2 ^ k ∣ classes (4 * n) := by
      simpa [hk] using genus_hole n hn0 h4
    obtain ⟨m, hm⟩ := hdvd
    refine ⟨m, ?_⟩
    rw [hR, hZ]
    have e1 : 12 * (classes (4 * n) : ℕ∞) = ((12 * classes (4 * n) : ℕ) : ℕ∞) := by
      push_cast
      ring
    have e2 : ((12 * classes (4 * n) : ℕ) : ℕ∞) = (((12 * 2 ^ k) * m : ℕ) : ℕ∞) := by
      congr 1
      rw [hm]
      ring
    have e3 : (((12 * 2 ^ k) * m : ℕ) : ℕ∞) = (m : ℕ∞) * ((12 * 2 ^ k : ℕ) : ℕ∞) := by
      push_cast
      ring
    rw [e1, e2, e3]

end OMA.R2H3

/-- `oeis-a223732.R2.H3` proves the exact H3 target using the included genus theory. -/
theorem OMA.solution : OMA.R_oeis_a223732_R2.H3 := OMA.R2H3.main
