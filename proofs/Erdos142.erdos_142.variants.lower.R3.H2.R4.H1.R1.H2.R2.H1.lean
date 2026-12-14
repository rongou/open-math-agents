import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R2
import Mathlib

-- Credit: @longvvy
/-!
# Reciprocal sums for sets avoiding short three-term progressions

In each dyadic interval we split at three halves of its left endpoint.
If a, a+d, a+2d lie on the same side of this split, then 4d ≤ a.
Thus each of the two pieces is progression-free within each dyadic block.

The Kelley–Meka formalization and harmonic estimates below are adapted from
proofs/Erdos142.erdos_142.variants.lower.R3.H2.R4.H1.R1.H1.lean
in lefttosolve2/open-math-agents (Apache-2.0, blob 2dc5d1134f0b6898ec8203a719708fe9f5beb4ce).
We retain the original KM estimates, localize their harmonic argument to
individual dyadic blocks, and prove the two-piece bound for this step.
-/

/-!
# The Kelley–Meka bound for `Erdos142.r 3 N`

`Erdos142.r 3 N` is the largest size of a subset of `{1, …, N}` without a non-trivial three-term
arithmetic progression. Main results of this file:

* `KM.kelley_meka`:
  `∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ β > (0 : ℝ), ∀ N ≥ 2,
    (Erdos142.r 3 N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ β)`,
  proved with `C = 6` and `β = 1/9`. (`β` is a real number: written without its type, Lean would read
  the exponent as a natural number, and that statement is false.)
* `KM.kelley_meka_ninth`: the same bound with the exponent written out,
  `∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ N ≥ 2,
    (Erdos142.r 3 N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ((1 : ℝ) / 9))`.
* `KM.r_three_isLittleO`: `r_3(N) = o(N / log N)`, the case `k = 3` of
  `Erdos142.erdos_142.variants.lower`.
* `KM.km_card_le`: the statement in a finite abelian group of odd order.

The proof is the Kelley–Meka argument (arXiv:2302.05537) in the form of Bloom and Sisask
(arXiv:2302.07211, with the bootstrapping of arXiv:2309.02353), carried out in a finite abelian
group of odd order with Bohr sets, in counting normalisation. See `notes.md` of lane `rm-km` for
the dependency list and for what differs from the papers. The exponent `1/9` is the one of
arXiv:2309.02353; it needs Chang's lemma relative to a Bohr set with a width loss that is polynomial
in the rank (`local_chang_poly`).
-/

open Finset
open scoped Pointwise

namespace KM

/- ## Bridge to a cyclic group

The block up to `exists_card_eq_r` is copied from `lanes/rm-roth/Roth.lean`, which copied it from
`lanes/rm-ideas/Target.lean` (same fleet). `r_three_le_addRothNumber_zmod` is copied from
`lanes/rm-ideas/Target.lean`. -/

/-- For `k ≥ 2`, a set of naturals is `k`-AP-free in the sense of the Erdős 142 file iff it
contains no `a, a + d, …, a + (k - 1) d` with `d > 0`. -/
lemma isAPOfLengthFree_iff {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S := by
  constructor
  · intro h a d hd hall
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have hAP : Set.IsAPOfLength
        (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj,
          Finset.card_range]
      · ext x
        simp [smul_eq_mul]
    have hsub : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact hall i hi
    have h1 : (k : ℕ∞) ≤ 1 := h _ hsub hAP
    have h2 : k ≤ 1 := by exact_mod_cast h1
    omega
  · intro h t ht hAP
    exfalso
    obtain ⟨a, d, hcard, heq⟩ := hAP
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have ht1 : t = {a} := by
        rw [heq]
        ext x
        constructor
        · rintro ⟨n, -, rfl⟩
          simp
        · intro hx
          have hx' : x = a := hx
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), by simp [hx']⟩
      rw [ht1] at hcard
      simp at hcard
      have : k = 1 := by exact_mod_cast hcard.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩

/-- For sets of naturals, `IsAPOfLengthFree 3` is Mathlib's `ThreeAPFree`. -/
lemma isAPOfLengthFree_three_iff (S : Set ℕ) :
    S.IsAPOfLengthFree ((3 : ℕ) : ℕ∞) ↔ ThreeAPFree S := by
  rw [isAPOfLengthFree_iff (by norm_num)]
  constructor
  · intro h a ha b hb c hc habc
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · apply h a (b - a) (by omega)
      intro i hi
      interval_cases i
      · simpa using ha
      · have e : a + 1 * (b - a) = b := by omega
        rw [e]; exact hb
      · have e : a + 2 * (b - a) = c := by omega
        rw [e]; exact hc
    · apply h c (b - c) (by omega)
      intro i hi
      interval_cases i
      · simpa using hc
      · have e : c + 1 * (b - c) = b := by omega
        rw [e]; exact hb
      · have e : c + 2 * (b - c) = a := by omega
        rw [e]; exact ha
  · intro h a d hd hall
    have h0 := hall 0 (by norm_num)
    have h1 := hall 1 (by norm_num)
    have h2 := hall 2 (by norm_num)
    have := h h0 h1 h2 (by ring)
    omega

/-- The set of cardinalities whose supremum defines `Erdos142.r k N`. -/
lemma mem_cards {k N x : ℕ} :
    x ∈ {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = x := by
  constructor
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩
  · rintro ⟨S, h1, h2, h3⟩
    exact ⟨S, h1, h2, h3⟩

lemma cards_bddAbove (k N : ℕ) : BddAbove
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  intro x hx
  obtain ⟨S, hS, -, rfl⟩ := mem_cards.1 hx
  simpa using Finset.card_le_card hS

lemma empty_free (k : ℕ) : (∅ : Set ℕ).IsAPOfLengthFree k := by
  intro t ht hAP
  have h := hAP.card
  rw [Set.subset_empty_iff.mp ht] at h
  simp at h
  simp [← h]

lemma cards_nonempty (k N : ℕ) :
    {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N) (_ : (S : Set ℕ).IsAPOfLengthFree k)}.Nonempty :=
  ⟨0, mem_cards.2 ⟨∅, by simp, by simpa using empty_free k, by simp⟩⟩

/-- Any admissible set is a lower bound witness for `r k N`. -/
lemma card_le_r {k N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 N)
    (hf : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N :=
  le_csSup (cards_bddAbove k N) (mem_cards.2 ⟨S, hS, hf, rfl⟩)

/-- The supremum defining `r k N` is attained. -/
lemma exists_card_eq_r (k N : ℕ) : ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧
    (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = Erdos142.r k N :=
  mem_cards.1 (Nat.sSup_mem (cards_nonempty k N) (cards_bddAbove k N))

theorem r_three_le_addRothNumber_zmod (N M : ℕ) [NeZero M] (h : 2 * N ≤ M + 1) :
    Erdos142.r 3 N ≤ addRothNumber (Finset.univ : Finset (ZMod M)) := by
  classical
  obtain ⟨S, hS, hf, hc⟩ := exists_card_eq_r 3 N
  have hfree : ThreeAPFree (S : Set ℕ) := (isAPOfLengthFree_three_iff _).1 hf
  have key : ∀ x y : ℕ, (x : ZMod M) = (y : ZMod M) → (x : ℤ) - y < M → (y : ℤ) - x < M →
      x = y := by
    intro x y hxy h1 h2
    have hdvd : (M : ℤ) ∣ (y : ℤ) - x :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (x : ℤ) (y : ℤ) M).1 (by exact_mod_cast hxy)
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (by
      rw [abs_lt]
      constructor <;> linarith)
    omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod M) (S : Set ℕ) := by
    intro a ha b hb hab
    have ha' := Finset.mem_Icc.1 (hS ha)
    have hb' := Finset.mem_Icc.1 (hS hb)
    exact key a b hab (by omega) (by omega)
  have hfree' : ThreeAPFree ((S.image (Nat.cast : ℕ → ZMod M) : Finset (ZMod M)) : Set (ZMod M)) := by
    intro a' ha' b' hb' c' hc' habc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha')
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb')
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hc')
    have ha1 := Finset.mem_Icc.1 (hS ha)
    have hb1 := Finset.mem_Icc.1 (hS hb)
    have hc1 := Finset.mem_Icc.1 (hS hc)
    have hsum : ((a + c : ℕ) : ZMod M) = ((b + b : ℕ) : ZMod M) := by
      push_cast
      exact habc
    have heq : a + c = b + b := key _ _ hsum (by push_cast; omega) (by push_cast; omega)
    rw [hfree (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) (Finset.mem_coe.2 hc) heq]
  rw [← hc, ← Finset.card_image_of_injOn hinj]
  exact hfree'.le_addRothNumber (Finset.subset_univ _)
noncomputable section

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Convolution, counting normalisation. -/
def conv (f g : G → ℝ) (x : G) : ℝ := ∑ y, f y * g (x - y)

/-- Difference convolution, counting normalisation. -/
def dconv (f g : G → ℝ) (x : G) : ℝ := ∑ y, f (x + y) * g y

/-- Indicator function of a finite set. -/
def ind (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

/-- The Bohr set with frequency set `Γ` and width `ν`. -/
def bohr (Γ : Finset (AddChar G ℂ)) (ν : ℝ) : Finset G :=
  univ.filter fun x => ∀ γ ∈ Γ, ‖1 - γ x‖ ≤ ν

/-- One-sided regularity of the Bohr set `bohr Γ ν`. -/
def Regular (Γ : Finset (AddChar G ℂ)) (ν : ℝ) : Prop :=
  ∀ κ : ℝ, 0 ≤ κ → 100 * (Γ.card : ℝ) * κ ≤ 1 →
    ((bohr Γ ((1 + κ) * ν)).card : ℝ) ≤ (1 + 100 * Γ.card * κ) * (bohr Γ ν).card

/-! ### Part `BohrCover` -/


/- ## Helpers for `bohr_cover` -/

/-- Two non-negative reals with the same natural floor after scaling by `s` are `s`-close. -/
theorem cov_floor_eq {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ⌊a / s⌋₊ = ⌊b / s⌋₊) : |a - b| < s := by
  have h1 := Nat.lt_floor_add_one (a / s)
  have h2 := Nat.lt_floor_add_one (b / s)
  have h3 := Nat.floor_le (div_nonneg ha hs.le)
  have h4 := Nat.floor_le (div_nonneg hb hs.le)
  rw [h] at h1 h3
  have e1 : a / s < b / s + 1 := by linarith
  have e2 : b / s < a / s + 1 := by linarith
  have ha' : a = a / s * s := by field_simp
  have hb' : b = b / s * s := by field_simp
  rw [abs_lt]
  constructor <;> nlinarith

/-- Floor bound: a value in `[0, c]` with `c < n * s` has scaled floor `< n`. -/
theorem cov_floor_lt {a s c : ℝ} {n : ℕ} (hs : 0 < s) (ha : 0 ≤ a) (hac : a ≤ c)
    (hc : c < n * s) : ⌊a / s⌋₊ < n := by
  rw [Nat.floor_lt (div_nonneg ha hs.le), div_lt_iff₀ hs]
  linarith

/-- Coordinates of a point within `R` of `1`. -/
theorem cov_re_im_bound (z : ℂ) (R : ℝ) (h : ‖1 - z‖ ≤ R) :
    0 ≤ z.re - (1 - R) ∧ z.re - (1 - R) ≤ 2 * R ∧ 0 ≤ z.im + R ∧ z.im + R ≤ 2 * R := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm (1 - z)).trans h)
  have h2 := abs_le.mp ((Complex.abs_im_le_norm (1 - z)).trans h)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im] at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Coordinates of a point on the unit circle. -/
theorem cov_unit_bound (z : ℂ) (h : ‖z‖ = 1) :
    0 ≤ z.re + 1 ∧ z.re + 1 ≤ 2 ∧ 0 ≤ z.im + 1 ∧ z.im + 1 ≤ 2 := by
  have h1 := abs_le.mp ((Complex.abs_re_le_norm z).trans h.le)
  have h2 := abs_le.mp ((Complex.abs_im_le_norm z).trans h.le)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit [DecidableEq G] in
theorem cov_norm_one_sub (γ : AddChar G ℂ) (x y : G) :
    ‖1 - γ (x - y)‖ = ‖γ y - γ x‖ := by
  rw [AddChar.map_sub_eq_div]
  have hy : γ y ≠ 0 := by
    intro h
    have := AddChar.norm_apply γ y
    rw [h, norm_zero] at this
    exact zero_ne_one this
  rw [show (1 : ℂ) - γ x / γ y = (γ y - γ x) / γ y by field_simp]
  rw [norm_div, AddChar.norm_apply, div_one]

omit [DecidableEq G] in
theorem cov_close (γ : AddChar G ℂ) (x y : G) (s : ℝ)
    (hre : |(γ x).re - (γ y).re| < s) (him : |(γ x).im - (γ y).im| < s) :
    ‖1 - γ (x - y)‖ ≤ 2 * s := by
  rw [cov_norm_one_sub]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im, abs_sub_comm, abs_sub_comm (γ y).im]
  linarith

/- ## Helpers for `exists_regular` -/

omit [DecidableEq G] in
theorem cov_zero_mem (Γ : Finset (AddChar G ℂ)) {ν : ℝ} (hν : 0 ≤ ν) : (0 : G) ∈ bohr Γ ν := by
  simp [bohr, AddChar.map_zero_eq_one, hν]

omit [DecidableEq G] in
theorem cov_mono (Γ : Finset (AddChar G ℂ)) {ν ν' : ℝ} (h : ν ≤ ν') :
    bohr Γ ν ⊆ bohr Γ ν' := by
  intro x hx
  simp only [bohr, mem_filter, mem_univ, true_and] at hx ⊢
  exact fun γ hγ => (hx γ hγ).trans h

theorem cov_pow_le (κ : ℝ) (m : ℕ) (hκ : 0 ≤ κ) (hm : (m : ℝ) * κ ≤ 1 / 2) :
    (1 + κ) ^ m ≤ 1 + 2 * m * κ := by
  have h1 : (1 + κ) ^ m ≤ Real.exp (m * κ) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp κ]) m
  have hmk : 0 ≤ (m : ℝ) * κ := by positivity
  have h2 := Real.exp_bound_div_one_sub_of_interval hmk (by linarith)
  have h3 : 1 / (1 - (m : ℝ) * κ) ≤ 1 + 2 * m * κ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/- ## Leaf statements -/

/-- L1. Grid covering bound for Bohr sets. -/
theorem bohr_cover (Γ₁ Γ₂ : Finset (AddChar G ℂ)) (R w : ℝ) (n₁ n₂ : ℕ) (hw : 0 < w)
    (h₁ : 2 * R < n₁ * (w / 2)) (h₂ : 2 < n₂ * (w / 2)) :
    ((bohr Γ₁ R).card : ℝ) ≤
      (n₁ : ℝ) ^ (2 * Γ₁.card) * (n₂ : ℝ) ^ (2 * Γ₂.card) * (bohr (Γ₁ ∪ Γ₂) w).card := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = w / 2 := ⟨_, rfl⟩
  rw [← hs] at h₁ h₂
  have hs0 : 0 < s := by rw [hs]; linarith
  let Φ : G → (Γ₁ → ℕ × ℕ) × (Γ₂ → ℕ × ℕ) := fun x =>
    (fun γ => (⌊((γ.1 x).re - (1 - R)) / s⌋₊, ⌊((γ.1 x).im + R) / s⌋₊),
     fun γ => (⌊((γ.1 x).re + 1) / s⌋₊, ⌊((γ.1 x).im + 1) / s⌋₊))
  let t : Finset ((Γ₁ → ℕ × ℕ) × (Γ₂ → ℕ × ℕ)) :=
    Fintype.piFinset (fun _ : Γ₁ => range n₁ ×ˢ range n₁) ×ˢ
      Fintype.piFinset (fun _ : Γ₂ => range n₂ ×ˢ range n₂)
  have ht : t.card = (n₁ * n₁) ^ Γ₁.card * (n₂ * n₂) ^ Γ₂.card := by
    simp [t, Finset.card_product, Fintype.card_piFinset]
  have hmaps : ∀ x ∈ bohr Γ₁ R, Φ x ∈ t := by
    intro x hx
    simp only [bohr, mem_filter, mem_univ, true_and] at hx
    simp only [t, Φ, mem_product, Fintype.mem_piFinset, mem_range]
    refine ⟨fun γ => ?_, fun γ => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := cov_re_im_bound (γ.1 x) R (hx γ.1 γ.2)
      exact ⟨cov_floor_lt hs0 a1 a2 h₁, cov_floor_lt hs0 a3 a4 h₁⟩
    · obtain ⟨a1, a2, a3, a4⟩ := cov_unit_bound (γ.1 x) (AddChar.norm_apply _ _)
      exact ⟨cov_floor_lt hs0 a1 a2 h₂, cov_floor_lt hs0 a3 a4 h₂⟩
  have hfib : ∀ b ∈ t, ((bohr Γ₁ R).filter fun a => Φ a = b).card ≤
      (bohr (Γ₁ ∪ Γ₂) w).card := by
    intro b _
    rcases Finset.eq_empty_or_nonempty ((bohr Γ₁ R).filter fun a => Φ a = b) with he | ⟨y, hy⟩
    · rw [he]; simp
    refine Finset.card_le_card_of_injOn (fun x => x - y) ?_ ?_
    · intro x hx
      rw [mem_coe, mem_filter] at hx
      rw [mem_filter] at hy
      have hΦ : Φ x = Φ y := hx.2.trans hy.2.symm
      have hxb := hx.1
      have hyb := hy.1
      simp only [bohr, mem_filter, mem_univ, true_and] at hxb hyb
      rw [mem_coe]
      simp only [bohr, mem_filter, mem_univ, true_and]
      intro γ hγ
      have hw2 : w = 2 * s := by rw [hs]; ring
      rw [hw2]
      rcases mem_union.mp hγ with hγ | hγ
      · have e := congrFun (congrArg Prod.fst hΦ) ⟨γ, hγ⟩
        simp only [Φ, Prod.mk.injEq] at e
        obtain ⟨a1, -, a3, -⟩ := cov_re_im_bound (γ x) R (hxb γ hγ)
        obtain ⟨b1, -, b3, -⟩ := cov_re_im_bound (γ y) R (hyb γ hγ)
        have r1 := cov_floor_eq hs0 a1 b1 e.1
        have r2 := cov_floor_eq hs0 a3 b3 e.2
        rw [sub_sub_sub_cancel_right] at r1
        rw [add_sub_add_right_eq_sub] at r2
        exact cov_close γ x y s r1 r2
      · have e := congrFun (congrArg Prod.snd hΦ) ⟨γ, hγ⟩
        simp only [Φ, Prod.mk.injEq] at e
        obtain ⟨a1, -, a3, -⟩ := cov_unit_bound (γ x) (AddChar.norm_apply _ _)
        obtain ⟨b1, -, b3, -⟩ := cov_unit_bound (γ y) (AddChar.norm_apply _ _)
        have r1 := cov_floor_eq hs0 a1 b1 e.1
        have r2 := cov_floor_eq hs0 a3 b3 e.2
        rw [add_sub_add_right_eq_sub] at r1 r2
        exact cov_close γ x y s r1 r2
    · intro x _ x' _ h
      simpa using h
  have hcard := Finset.card_le_mul_card_image_of_maps_to hmaps _ hfib
  rw [ht] at hcard
  have hc : ((bohr Γ₁ R).card : ℝ) ≤
      (((bohr (Γ₁ ∪ Γ₂) w).card * ((n₁ * n₁) ^ Γ₁.card * (n₂ * n₂) ^ Γ₂.card) : ℕ) : ℝ) := by
    exact_mod_cast hcard
  push_cast at hc
  calc ((bohr Γ₁ R).card : ℝ) ≤ _ := hc
    _ = _ := by rw [pow_mul, pow_mul]; ring

/-- `c 2 ≤ 289 ^ d * c (1 / 2)`, from `bohr_cover` with `Γ₂ = ∅`. -/
theorem cov_two_half (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (hν : 0 < ν) :
    ((bohr Γ (2 * ν)).card : ℝ) ≤ (289 : ℝ) ^ Γ.card * (bohr Γ (1 / 2 * ν)).card := by
  obtain ⟨n₂, hn₂⟩ := exists_nat_gt (8 / ν)
  have h₂ : 2 < (n₂ : ℝ) * (ν / 2 / 2) := by
    rw [div_lt_iff₀ hν] at hn₂
    linarith
  have h := bohr_cover Γ ∅ (2 * ν) (ν / 2) 17 n₂ (by linarith) (by push_cast; linarith) h₂
  simp only [card_empty, mul_zero, pow_zero, mul_one, union_empty] at h
  rw [show ν / 2 = 1 / 2 * ν by ring, pow_mul] at h
  norm_num at h ⊢
  exact h

/-- L2. Every Bohr set has a regular dilate. -/
theorem exists_regular (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (hν : 0 < ν) :
    ∃ ρ : ℝ, 1 / 2 ≤ ρ ∧ ρ ≤ 1 ∧ Regular Γ (ρ * ν) := by
  rcases Nat.eq_zero_or_pos Γ.card with hd | hd
  · refine ⟨1, by norm_num, le_rfl, ?_⟩
    intro κ _ _
    rw [Finset.card_eq_zero.mp hd]
    simp [bohr]
  by_contra hcon
  push Not at hcon
  obtain ⟨d, hd'⟩ : ∃ d, d = Γ.card := ⟨_, rfl⟩
  rw [← hd'] at hd
  obtain ⟨c, hc⟩ : ∃ c : ℝ → ℝ, c = fun ρ => ((bohr Γ (ρ * ν)).card : ℝ) := ⟨_, rfl⟩
  have hc0 : 0 < c (1 / 2) := by
    simp only [hc]
    exact_mod_cast Finset.card_pos.mpr ⟨0, cov_zero_mem Γ (by positivity)⟩
  have h2 : c 2 ≤ (289 : ℝ) ^ d * c (1 / 2) := by
    simp only [hc, hd']
    exact cov_two_half Γ ν hν
  have key : ∀ n : ℕ, ∃ ρ : ℝ, 1 / 2 ≤ ρ ∧ ρ ≤ 1 ∧
      c (1 / 2) * (2 * ρ) ^ (50 * d) ≤ c ρ ∧ (n : ℝ) ≤ c ρ := by
    intro n
    induction n with
    | zero => exact ⟨1 / 2, le_rfl, by norm_num, by norm_num, by simp only [hc, Nat.cast_zero]; positivity⟩
    | succ n ih =>
      obtain ⟨ρ, hρ1, hρ2, hρΦ, hρn⟩ := ih
      have hnr := hcon ρ hρ1 hρ2
      simp only [Regular, not_forall, not_le] at hnr
      obtain ⟨κ, hκ0, hκ1, hgt⟩ := hnr
      rw [← hd', ← mul_assoc] at hgt
      rw [← hd'] at hκ1
      have hgt' : (1 + 100 * (d : ℝ) * κ) * c ρ < c ((1 + κ) * ρ) := by simp only [hc]; exact hgt
      have hdpos : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have hκs : κ ≤ 1 / 100 := by nlinarith
      have hpow : (1 + κ) ^ (50 * d) ≤ 1 + 100 * (d : ℝ) * κ := by
        have := cov_pow_le κ (50 * d) hκ0 (by push_cast; linarith)
        push_cast at this
        linarith
      have hcρ0 : 0 ≤ c ρ := by simp only [hc]; positivity
      have hΦ' : c (1 / 2) * (2 * ((1 + κ) * ρ)) ^ (50 * d) ≤ c ((1 + κ) * ρ) := by
        have e : (2 * ((1 + κ) * ρ)) ^ (50 * d) = (1 + κ) ^ (50 * d) * (2 * ρ) ^ (50 * d) := by
          rw [← mul_pow]; ring_nf
        rw [e]
        have hp0 : 0 ≤ (1 + κ) ^ (50 * d) := by positivity
        calc c (1 / 2) * ((1 + κ) ^ (50 * d) * (2 * ρ) ^ (50 * d))
            = (1 + κ) ^ (50 * d) * (c (1 / 2) * (2 * ρ) ^ (50 * d)) := by ring
          _ ≤ (1 + κ) ^ (50 * d) * c ρ := mul_le_mul_of_nonneg_left hρΦ hp0
          _ ≤ (1 + 100 * (d : ℝ) * κ) * c ρ := mul_le_mul_of_nonneg_right hpow hcρ0
          _ ≤ c ((1 + κ) * ρ) := hgt'.le
      have hlt : c ρ < c ((1 + κ) * ρ) := by
        have : 0 ≤ 100 * (d : ℝ) * κ * c ρ := by positivity
        nlinarith
      have hn1 : ((n + 1 : ℕ) : ℝ) ≤ c ((1 + κ) * ρ) := by
        simp only [hc] at hlt ⊢
        have hlt' : (bohr Γ (ρ * ν)).card < (bohr Γ ((1 + κ) * ρ * ν)).card := by
          exact_mod_cast hlt
        have hn' : n ≤ (bohr Γ (ρ * ν)).card := by
          simp only [hc] at hρn
          exact_mod_cast hρn
        exact_mod_cast (by omega : n + 1 ≤ (bohr Γ ((1 + κ) * ρ * ν)).card)
      by_cases hle : (1 + κ) * ρ ≤ 1
      · exact ⟨(1 + κ) * ρ, by nlinarith, hle, hΦ', hn1⟩
      · exfalso
        push Not at hle
        have hle2 : (1 + κ) * ρ ≤ 2 := by nlinarith
        have hmono : c ((1 + κ) * ρ) ≤ c 2 := by
          simp only [hc]
          exact_mod_cast Finset.card_le_card (cov_mono Γ (by nlinarith))
        have hbig : (2 : ℝ) ^ (50 * d) ≤ (2 * ((1 + κ) * ρ)) ^ (50 * d) :=
          pow_le_pow_left₀ (by norm_num) (by linarith) _
        have h3 : c (1 / 2) * (2 : ℝ) ^ (50 * d) ≤ c (1 / 2) * (289 : ℝ) ^ d := by
          calc c (1 / 2) * (2 : ℝ) ^ (50 * d)
              ≤ c (1 / 2) * (2 * ((1 + κ) * ρ)) ^ (50 * d) :=
                mul_le_mul_of_nonneg_left hbig hc0.le
            _ ≤ c 2 := hΦ'.trans hmono
            _ ≤ _ := by linarith
        have h4 : (2 : ℝ) ^ (50 * d) ≤ (289 : ℝ) ^ d := le_of_mul_le_mul_left h3 hc0
        have h5 : (289 : ℝ) ^ d < (2 : ℝ) ^ (50 * d) := by
          rw [pow_mul]
          exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
        linarith
  obtain ⟨ρ, -, -, -, hρn⟩ := key (Fintype.card G + 1)
  simp only [hc] at hρn
  have hle : (bohr Γ (ρ * ν)).card ≤ Fintype.card G := Finset.card_le_univ _
  have : Fintype.card G + 1 ≤ (bohr Γ (ρ * ν)).card := by exact_mod_cast hρn
  omega

/-! ### Part `BohrBasic` -/


/-! ## Basic facts about Bohr sets -/

omit [DecidableEq G] in
theorem bb_mem_bohr {Γ : Finset (AddChar G ℂ)} {ν : ℝ} {x : G} :
    x ∈ bohr Γ ν ↔ ∀ γ ∈ Γ, ‖1 - γ x‖ ≤ ν := by
  simp [bohr]

omit [DecidableEq G] in
theorem bb_zero_mem {Γ : Finset (AddChar G ℂ)} {ν : ℝ} (hν : 0 ≤ ν) : (0 : G) ∈ bohr Γ ν := by
  rw [bb_mem_bohr]
  intro γ _
  simpa [AddChar.map_zero_eq_one] using hν

omit [DecidableEq G] in
theorem bb_norm_one_sub_neg (γ : AddChar G ℂ) (x : G) : ‖1 - γ (-x)‖ = ‖1 - γ x‖ := by
  have h : (1 : ℂ) - starRingEnd ℂ (γ x) = starRingEnd ℂ (1 - γ x) := by simp
  rw [AddChar.map_neg_eq_conj, h, Complex.norm_conj]

omit [DecidableEq G] in
theorem bb_neg_mem {Γ : Finset (AddChar G ℂ)} {ν : ℝ} {x : G} (hx : x ∈ bohr Γ ν) :
    -x ∈ bohr Γ ν := by
  rw [bb_mem_bohr] at hx ⊢
  intro γ hγ
  rw [bb_norm_one_sub_neg]
  exact hx γ hγ

omit [DecidableEq G] in
theorem bb_norm_one_sub_add (γ : AddChar G ℂ) (x y : G) :
    ‖1 - γ (x + y)‖ ≤ ‖1 - γ x‖ + ‖1 - γ y‖ := by
  have h : 1 - γ (x + y) = (1 - γ x) + γ x * (1 - γ y) := by
    rw [AddChar.map_add_eq_mul]; ring
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, AddChar.norm_apply, one_mul]

omit [DecidableEq G] in
theorem bb_add_mem {Γ : Finset (AddChar G ℂ)} {a b : ℝ} {x y : G} (hx : x ∈ bohr Γ a)
    (hy : y ∈ bohr Γ b) : x + y ∈ bohr Γ (a + b) := by
  rw [bb_mem_bohr] at hx hy ⊢
  intro γ hγ
  exact (bb_norm_one_sub_add γ x y).trans (add_le_add (hx γ hγ) (hy γ hγ))

omit [DecidableEq G] in
theorem bb_sub_mem {Γ : Finset (AddChar G ℂ)} {a b : ℝ} {x y : G} (hx : x ∈ bohr Γ a)
    (hy : y ∈ bohr Γ b) : x - y ∈ bohr Γ (a + b) := by
  rw [sub_eq_add_neg]
  exact bb_add_mem hx (bb_neg_mem hy)

omit [DecidableEq G] in
theorem bb_mono {Γ : Finset (AddChar G ℂ)} {a b : ℝ} (hab : a ≤ b) : bohr Γ a ⊆ bohr Γ b := by
  intro x hx
  rw [bb_mem_bohr] at hx ⊢
  intro γ hγ
  exact (hx γ hγ).trans hab

/-! ## L3 -/

/-- L3. A regular Bohr set is almost invariant under a narrow shift. -/
theorem regular_shift (Γ : Finset (AddChar G ℂ)) (ν κ : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hκ : 100 * (Γ.card : ℝ) * κ ≤ 1) (t : G) (ht : t ∈ bohr Γ (κ * ν)) :
    (((bohr Γ ν).filter fun x => x + t ∉ bohr Γ ν).card : ℝ) ≤
      100 * Γ.card * κ * (bohr Γ ν).card := by
  have hsub : bohr Γ ν ⊆ bohr Γ ((1 + κ) * ν) := bb_mono (by nlinarith)
  have hmaps : ∀ x ∈ (bohr Γ ν).filter (fun x => x + t ∉ bohr Γ ν),
      x + t ∈ bohr Γ ((1 + κ) * ν) \ bohr Γ ν := by
    intro x hx
    rw [mem_filter] at hx
    rw [mem_sdiff]
    refine ⟨?_, hx.2⟩
    have := bb_add_mem hx.1 ht
    rwa [show ν + κ * ν = (1 + κ) * ν by ring] at this
  have hcard : ((bohr Γ ν).filter (fun x => x + t ∉ bohr Γ ν)).card ≤
      (bohr Γ ((1 + κ) * ν) \ bohr Γ ν).card :=
    card_le_card_of_injOn (fun x => x + t) (fun x hx => hmaps x hx)
      (fun x _ y _ h => add_right_cancel h)
  have hsd : ((bohr Γ ((1 + κ) * ν) \ bohr Γ ν).card : ℝ) =
      (bohr Γ ((1 + κ) * ν)).card - (bohr Γ ν).card := by
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
  have h1 := hreg κ hκ0 hκ
  calc (((bohr Γ ν).filter fun x => x + t ∉ bohr Γ ν).card : ℝ)
      ≤ ((bohr Γ ((1 + κ) * ν) \ bohr Γ ν).card : ℝ) := by exact_mod_cast hcard
    _ = (bohr Γ ((1 + κ) * ν)).card - (bohr Γ ν).card := hsd
    _ ≤ 100 * Γ.card * κ * (bohr Γ ν).card := by nlinarith

/-! ## L4 -/

theorem bb_sum_card_filter (A B : Finset G) :
    ∑ x : G, (A.filter fun a => a - x ∈ B).card = A.card * B.card := by
  simp_rw [card_filter]
  rw [Finset.sum_comm]
  have h : ∀ a : G, ∑ x : G, (if a - x ∈ B then 1 else 0 : ℕ) = B.card := by
    intro a
    rw [Fintype.sum_equiv (Equiv.subLeft a) (fun x => if a - x ∈ B then 1 else 0)
      (fun y => if y ∈ B then 1 else 0) (fun x => rfl)]
    rw [← card_filter]
    simp
  simp [h]

/-- Double counting: `∑_{x ∈ B⁺} #{a ∈ A : a - x ∈ B'} = |A| |B'|`. -/
theorem bb_sum_card_filter_bohr (Γ : Finset (AddChar G ℂ)) (ν κ : ℝ) (A B : Finset G)
    (hA : A ⊆ bohr Γ ν) (hB : B ⊆ bohr Γ (κ * ν)) :
    ∑ x ∈ bohr Γ ((1 + κ) * ν), ((A.filter fun a => a - x ∈ B).card : ℝ) =
      A.card * B.card := by
  have h := bb_sum_card_filter A B
  rw [Finset.sum_subset (subset_univ _)]
  · exact_mod_cast h
  · intro x _ hx
    simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro a ha hax
    apply hx
    have := bb_sub_mem (hA ha) (hB hax)
    rwa [sub_sub_cancel, show ν + κ * ν = (1 + κ) * ν by ring] at this

omit [AddCommGroup G] [Fintype G] [DecidableEq G] in
theorem bb_sum_lin (s : Finset G) (f g : G → ℝ) (c₁ c₂ m b₁ b₂ S₁ S₂ : ℝ)
    (hf : ∑ x ∈ s, f x = S₁) (hg : ∑ x ∈ s, g x = S₂) :
    ∑ x ∈ s, ((c₁ - f x * m) * b₂ + (c₂ - g x * m) * b₁) =
      s.card * (c₁ * b₂ + c₂ * b₁) - m * b₂ * S₁ - m * b₁ * S₂ := by
  rw [← hf, ← hg, Finset.mul_sum, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- L4. Bourgain's narrowing trick. -/
theorem narrowing (Γ : Finset (AddChar G ℂ)) (ν κ ε : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 400 * (Γ.card : ℝ) * κ ≤ ε)
    (A B₁ B₂ : Finset G) (hA : A ⊆ bohr Γ ν) (hB₁ : B₁ ⊆ bohr Γ (κ * ν))
    (hB₂ : B₂ ⊆ bohr Γ (κ * ν)) (hB₁' : B₁.Nonempty) (hB₂' : B₂.Nonempty) :
    (∃ x, (1 + ε / 2) * A.card * B₁.card ≤
        ((A.filter fun a => a - x ∈ B₁).card : ℝ) * (bohr Γ ν).card) ∨
    (∃ x, (1 + ε / 2) * A.card * B₂.card ≤
        ((A.filter fun a => a - x ∈ B₂).card : ℝ) * (bohr Γ ν).card) ∨
    ∃ x, (1 - ε) * A.card * B₁.card ≤
          ((A.filter fun a => a - x ∈ B₁).card : ℝ) * (bohr Γ ν).card ∧
        (1 - ε) * A.card * B₂.card ≤
          ((A.filter fun a => a - x ∈ B₂).card : ℝ) * (bohr Γ ν).card := by
  -- the trivial case `A = ∅`
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · right; right; exact ⟨0, by simp, by simp⟩
  by_cases hc1 : ∃ x, (1 + ε / 2) * A.card * B₁.card ≤
      ((A.filter fun a => a - x ∈ B₁).card : ℝ) * (bohr Γ ν).card
  · exact Or.inl hc1
  by_cases hc2 : ∃ x, (1 + ε / 2) * A.card * B₂.card ≤
      ((A.filter fun a => a - x ∈ B₂).card : ℝ) * (bohr Γ ν).card
  · exact Or.inr (Or.inl hc2)
  right; right
  push Not at hc1 hc2
  have hdκ : 100 * (Γ.card : ℝ) * κ ≤ 1 := by linarith
  have hdκ0 : 0 ≤ 100 * (Γ.card : ℝ) * κ := by positivity
  have hsub : bohr Γ ν ⊆ bohr Γ ((1 + κ) * ν) := bb_mono (by nlinarith)
  have hreg' := hreg κ hκ0 hdκ
  have hS1 := bb_sum_card_filter_bohr Γ ν κ A B₁ hA hB₁
  have hS2 := bb_sum_card_filter_bohr Γ ν κ A B₂ hA hB₂
  have hne : (bohr Γ ((1 + κ) * ν)).Nonempty := ⟨0, bb_zero_mem (by nlinarith)⟩
  have ha : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hb1 : (0 : ℝ) < B₁.card := by exact_mod_cast hB₁'.card_pos
  have hb2 : (0 : ℝ) < B₂.card := by exact_mod_cast hB₂'.card_pos
  have hm0 : (0 : ℝ) ≤ (bohr Γ ν).card := by positivity
  have hmM : ((bohr Γ ν).card : ℝ) ≤ (bohr Γ ((1 + κ) * ν)).card := by
    exact_mod_cast card_le_card hsub
  -- `|B⁺| ≤ (1 + ε/4) |B|`
  have hM : ((bohr Γ ((1 + κ) * ν)).card : ℝ) ≤ (1 + ε / 4) * (bohr Γ ν).card := by
    refine hreg'.trans (mul_le_mul_of_nonneg_right (by linarith) hm0)
  have key : (2 - ε / 2) * ((bohr Γ ((1 + κ) * ν)).card : ℝ) ≤ 2 * (bohr Γ ν).card := by
    nlinarith [mul_le_mul_of_nonneg_left hM (show (0 : ℝ) ≤ 2 - ε / 2 by linarith),
      sq_nonneg ε]
  have hP : (0 : ℝ) ≤ A.card * B₁.card * B₂.card := by positivity
  have hsum : ∑ x ∈ bohr Γ ((1 + κ) * ν),
      (((1 + ε / 2) * A.card * B₁.card -
          ((A.filter fun a => a - x ∈ B₁).card : ℝ) * (bohr Γ ν).card) * B₂.card +
        ((1 + ε / 2) * A.card * B₂.card -
          ((A.filter fun a => a - x ∈ B₂).card : ℝ) * (bohr Γ ν).card) * B₁.card) ≤
      ∑ x ∈ bohr Γ ((1 + κ) * ν), (3 * ε / 2 * A.card * B₁.card * B₂.card : ℝ) := by
    rw [bb_sum_lin _ _ _ _ _ _ _ _ _ _ hS1 hS2, Finset.sum_const, nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left key hP]
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le hne hsum
  have hu := hc1 x
  have hv := hc2 x
  refine ⟨x, ?_, ?_⟩
  · have h1 : ((1 + ε / 2) * A.card * B₁.card -
        ((A.filter fun a => a - x ∈ B₁).card : ℝ) * (bohr Γ ν).card) * B₂.card <
        (3 * ε / 2 * A.card * B₁.card) * B₂.card := by
      nlinarith [mul_pos (sub_pos.mpr hv) hb1]
    have := lt_of_mul_lt_mul_right h1 hb2.le
    linarith
  · have h1 : ((1 + ε / 2) * A.card * B₂.card -
        ((A.filter fun a => a - x ∈ B₂).card : ℝ) * (bohr Γ ν).card) * B₁.card <
        (3 * ε / 2 * A.card * B₂.card) * B₁.card := by
      nlinarith [mul_pos (sub_pos.mpr hu) hb2]
    have := lt_of_mul_lt_mul_right h1 hb1.le
    linarith

/-! ## L5 -/

omit [DecidableEq G] in
theorem bb_two_mul_nsmul {k : ℕ} (hk : Fintype.card G = 2 * k + 1) (x : G) :
    (k + 1) • (x + x) = x := by
  have h0 : (2 * k + 1) • x = 0 := by rw [← hk]; exact card_nsmul_eq_zero
  calc (k + 1) • (x + x) = (2 * k + 1) • x + x := by
        rw [← two_nsmul, smul_smul, ← succ_nsmul]; congr 1; ring
    _ = x := by rw [h0, zero_add]

/-- L5a. Doubling is injective in a group of odd order. -/
theorem double_injective (hG : Odd (Fintype.card G)) : Function.Injective fun x : G => x + x := by
  obtain ⟨k, hk⟩ := hG
  intro x y h
  have := congrArg (fun z => (k + 1) • z) h
  simpa only [bb_two_mul_nsmul hk] using this

/-- L5b. The dilate `2 · B` of a Bohr set is a Bohr set of the same rank and width. -/
theorem bohr_double (hG : Odd (Fintype.card G)) :
    ∃ φ : AddChar G ℂ → AddChar G ℂ, Function.Injective φ ∧
      ∀ (Γ : Finset (AddChar G ℂ)) (ν : ℝ),
        bohr (Γ.image φ) ν = (bohr Γ ν).image fun x => x + x := by
  obtain ⟨k, hk⟩ := hG
  have hφ : ∀ (γ : AddChar G ℂ) (y : G), (γ ^ (k + 1)) y = γ ((k + 1) • y) := by
    intro γ y
    rw [AddChar.pow_apply, AddChar.map_nsmul_eq_pow]
  have hφ2 : ∀ (γ : AddChar G ℂ) (x : G), (γ ^ (k + 1)) (x + x) = γ x := by
    intro γ x
    rw [hφ, bb_two_mul_nsmul hk]
  refine ⟨fun γ => γ ^ (k + 1), ?_, ?_⟩
  · intro γ γ' h
    ext x
    have := congrArg (fun ψ : AddChar G ℂ => ψ (x + x)) h
    simpa only [hφ2] using this
  · intro Γ ν
    ext y
    simp only [mem_image, bb_mem_bohr, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro hy
      refine ⟨(k + 1) • y, fun γ hγ => ?_, ?_⟩
      · rw [← hφ]; exact hy γ hγ
      · rw [← nsmul_add]; exact bb_two_mul_nsmul hk y
    · rintro ⟨x, hx, rfl⟩ γ hγ
      rw [hφ2]; exact hx γ hγ

/-! ### Part `Positivity` -/


/-! ## Given leaf statements -/


/-! ## Basic Bohr set facts -/

theorem pos_mem_bohr {Γ : Finset (AddChar G ℂ)} {a : ℝ} {x : G} :
    x ∈ bohr Γ a ↔ ∀ γ ∈ Γ, ‖1 - γ x‖ ≤ a := by
  simp [bohr]

theorem pos_bohr_mono (Γ : Finset (AddChar G ℂ)) {a b : ℝ} (hab : a ≤ b) :
    bohr Γ a ⊆ bohr Γ b := by
  intro x hx
  rw [pos_mem_bohr] at hx ⊢
  exact fun γ hγ => (hx γ hγ).trans hab

theorem pos_bohr_add (Γ : Finset (AddChar G ℂ)) {a b : ℝ} {x y : G} (hx : x ∈ bohr Γ a)
    (hy : y ∈ bohr Γ b) : x + y ∈ bohr Γ (a + b) := by
  rw [pos_mem_bohr] at hx hy ⊢
  intro γ hγ
  have h1 : (1 : ℂ) - γ (x + y) = (1 - γ x) + γ x * (1 - γ y) := by
    rw [AddChar.map_add_eq_mul]; ring
  rw [h1]
  calc ‖(1 - γ x) + γ x * (1 - γ y)‖ ≤ ‖1 - γ x‖ + ‖γ x * (1 - γ y)‖ := norm_add_le _ _
    _ = ‖1 - γ x‖ + ‖1 - γ y‖ := by rw [norm_mul, AddChar.norm_apply, one_mul]
    _ ≤ a + b := add_le_add (hx γ hγ) (hy γ hγ)

theorem pos_bohr_neg (Γ : Finset (AddChar G ℂ)) {a : ℝ} {x : G} (hx : x ∈ bohr Γ a) :
    -x ∈ bohr Γ a := by
  rw [pos_mem_bohr] at hx ⊢
  intro γ hγ
  have h1 : (1 : ℂ) - γ (-x) = γ (-x) * (γ x - 1) := by
    rw [mul_sub, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]; ring
  rw [h1, norm_mul, AddChar.norm_apply, one_mul, norm_sub_rev]
  exact hx γ hγ

theorem pos_bohr_sub (Γ : Finset (AddChar G ℂ)) {a b : ℝ} {x y : G} (hx : x ∈ bohr Γ a)
    (hy : y ∈ bohr Γ b) : x - y ∈ bohr Γ (a + b) := by
  rw [sub_eq_add_neg]
  exact pos_bohr_add Γ hx (pos_bohr_neg Γ hy)

/-! ## Sum manipulations -/

theorem pos_sum_shift (F : G → ℝ) (a : G) : ∑ x, F (x + a) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ (fun _ => rfl)

theorem pos_sum_shift_sub (F : G → ℝ) (a : G) : ∑ x, F (x - a) = ∑ x, F x :=
  Fintype.sum_equiv (Equiv.subRight a) _ _ (fun _ => rfl)

theorem pos_sum_ind (A : Finset G) : ∑ x, ind A x = (A.card : ℝ) := by
  simp [ind]

theorem pos_ind_nonneg (A : Finset G) (x : G) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

theorem pos_sum_ind_mul (A : Finset G) (X : G → ℝ) : ∑ a, ind A a * X a = ∑ a ∈ A, X a := by
  simp [ind, Finset.sum_ite_mem]

theorem pos_sum_dconv (f g : G → ℝ) : ∑ x, dconv f g x = (∑ x, f x) * ∑ x, g x := by
  simp only [dconv]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, pos_sum_shift f y]

theorem pos_sum_conv (f g : G → ℝ) : ∑ x, conv f g x = (∑ x, f x) * ∑ x, g x := by
  simp only [conv]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum, pos_sum_shift_sub g y]

theorem pos_conv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ conv f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg _)

theorem pos_dconv_nonneg {f g : G → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : G) :
    0 ≤ dconv f g x :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf _) (hg y)

/-- `∑ₓ (h ∘ h)(x) Q(x) = ∑_{y,y'} h y h y' Q (y - y')`. -/
theorem pos_sum_dconv_mul (h Q : G → ℝ) :
    ∑ x, dconv h h x * Q x = ∑ y, ∑ y', h y * h y' * Q (y - y') := by
  calc ∑ x, dconv h h x * Q x = ∑ x, ∑ y', h (x + y') * h y' * Q x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [dconv, Finset.sum_mul]
    _ = ∑ y', ∑ x, h (x + y') * h y' * Q x := Finset.sum_comm
    _ = ∑ y', ∑ y, h y * h y' * Q (y - y') := by
        refine Finset.sum_congr rfl fun y' _ => ?_
        exact (Fintype.sum_equiv (Equiv.subRight y') _ _ (fun y => by simp)).symm
    _ = ∑ y, ∑ y', h y * h y' * Q (y - y') := Finset.sum_comm

/-- Expanding a product of two sums of products over `z : Fin k → G`. -/
theorem pos_expand (h₁ h₂ : G → ℝ) (F₁ F₂ : G → G → ℝ) (k : ℕ) :
    ∑ z : Fin k → G, (∑ y, h₁ y * ∏ i, F₁ y (z i)) * (∑ y', h₂ y' * ∏ i, F₂ y' (z i)) =
      ∑ y, ∑ y', h₁ y * h₂ y' * (∑ u, F₁ y u * F₂ y' u) ^ k := by
  calc _ = ∑ z : Fin k → G, ∑ y, ∑ y', h₁ y * h₂ y' * ∏ i, (F₁ y (z i) * F₂ y' (z i)) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          rw [Finset.prod_mul_distrib]; ring
    _ = ∑ y, ∑ y', ∑ z : Fin k → G, h₁ y * h₂ y' * ∏ i, (F₁ y (z i) * F₂ y' (z i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_comm]
    _ = _ := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          rw [← Finset.mul_sum, Fintype.sum_pow]

theorem pos_sum_mul_shift (g : G → ℝ) (y y' : G) :
    ∑ u, g (y + u) * g (y' + u) = dconv g g (y - y') := by
  unfold dconv
  exact Fintype.sum_equiv (Equiv.addLeft y') _ _ (fun u => by
    simp only [Equiv.coe_addLeft]
    rw [show y - y' + (y' + u) = y + u by abel])

/-! ## L6a -/

/-- L6a. The physical identity behind spectral positivity. -/
theorem sum_dconv_pow (h g : G → ℝ) (k : ℕ) :
    ∑ x, dconv h h x * dconv g g x ^ k =
      ∑ z : Fin k → G, (∑ y, h y * ∏ i, g (y + z i)) ^ 2 := by
  have hR := pos_expand h h (fun y u => g (y + u)) (fun y u => g (y + u)) k
  simp only at hR
  simp_rw [sq]
  rw [hR, pos_sum_dconv_mul]
  simp_rw [pos_sum_mul_shift]

/-! ## L6b -/

theorem pos_conv_eq_sum (f : G → ℝ) (t y y' : G) :
    conv f f (y - y' + t) = ∑ u, f (y + u) * f (t - (y' + u)) := by
  unfold conv
  exact (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => by
    simp only [Equiv.coe_addLeft]
    rw [show y - y' + t - (y + u) = t - (y' + u) by abel])).symm

theorem pos_dconv_reflect (f : G → ℝ) (t x : G) :
    dconv (fun w => f (t - w)) (fun w => f (t - w)) x = dconv f f x := by
  unfold dconv
  exact Fintype.sum_equiv ((Equiv.addLeft x).trans (Equiv.subLeft t)) _ _ (fun y => by
    simp only [Equiv.trans_apply, Equiv.coe_addLeft, Equiv.subLeft_apply]
    rw [mul_comm, show x + (t - (x + y)) = t - y by abel])

/-- L6b. `‖f ∗ f‖ ≤ ‖f ∘ f‖` in weighted form, by Cauchy–Schwarz. -/
theorem conv_le_dconv (h f : G → ℝ) (k : ℕ) (t : G) :
    ∑ x, dconv h h (x - t) * conv f f x ^ k ≤ ∑ x, dconv h h x * dconv f f x ^ k := by
  -- the left side is `∑_z Φ z Ψ z`
  have hL : ∑ x, dconv h h (x - t) * conv f f x ^ k =
      ∑ z : Fin k → G, (∑ y, h y * ∏ i, f (y + z i)) *
        (∑ y', h y' * ∏ i, (fun w => f (t - w)) (y' + z i)) := by
    rw [pos_expand h h (fun y u => f (y + u)) (fun y' u => (fun w => f (t - w)) (y' + u)) k]
    rw [← pos_sum_shift _ t]
    simp only [add_sub_cancel_right]
    rw [pos_sum_dconv_mul h (fun s => conv f f (s + t) ^ k)]
    simp only [pos_conv_eq_sum]
  -- the two square sums
  have hΦ := sum_dconv_pow h f k
  have hΨ := sum_dconv_pow h (fun w => f (t - w)) k
  simp only [pos_dconv_reflect] at hΨ
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k → G))
    (fun z => ∑ y, h y * ∏ i, f (y + z i))
    (fun z => ∑ y', h y' * ∏ i, (fun w => f (t - w)) (y' + z i))
  rw [← hL, ← hΦ, ← hΨ, ← sq] at hCS
  have hR0 : 0 ≤ ∑ x, dconv h h x * dconv f f x ^ k := by
    rw [hΦ]; exact Finset.sum_nonneg fun z _ => sq_nonneg _
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hCS hR0)

/-! ## L6c, L6d, L6e: the weight -/

/-- L6c. The weight `(1_{B₃} ∗ 1_{B₄}) ∘ (1_{B₃} ∗ 1_{B₄})`: total mass. -/
theorem sum_weight (B₃ B₄ : Finset G) :
    ∑ x, dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x =
      (B₃.card : ℝ) ^ 2 * B₄.card ^ 2 := by
  rw [pos_sum_dconv, pos_sum_conv, pos_sum_ind, pos_sum_ind]; ring

theorem pos_conv_ind_nonneg (B₃ B₄ : Finset G) (x : G) : 0 ≤ conv (ind B₃) (ind B₄) x :=
  pos_conv_nonneg (pos_ind_nonneg B₃) (pos_ind_nonneg B₄) x

/-- L6d. The weight is non-negative. -/
theorem weight_nonneg (B₃ B₄ : Finset G) (x : G) :
    0 ≤ dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x :=
  pos_dconv_nonneg (pos_conv_ind_nonneg B₃ B₄) (pos_conv_ind_nonneg B₃ B₄) x

theorem pos_conv_ind_ne_zero {B₃ B₄ : Finset G} {z : G} (hz : conv (ind B₃) (ind B₄) z ≠ 0) :
    ∃ b₃ ∈ B₃, ∃ b₄ ∈ B₄, z = b₃ + b₄ := by
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  refine ⟨a, ?_, z - a, ?_, by abel⟩
  · by_contra hn; apply ha; simp [ind, hn]
  · by_contra hn; apply ha; simp [ind, hn]

/-- L6e. The weight is supported on `B₃ + B₄ - B₃ - B₄`. -/
theorem weight_support (B₃ B₄ : Finset G) (x : G)
    (hx : dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x ≠ 0) :
    ∃ b₃ ∈ B₃, ∃ b₄ ∈ B₄, ∃ b₃' ∈ B₃, ∃ b₄' ∈ B₄, x = b₃ + b₄ - b₃' - b₄' := by
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨b₃, hb₃, b₄, hb₄, h1⟩ := pos_conv_ind_ne_zero (left_ne_zero_of_mul hy)
  obtain ⟨b₃', hb₃', b₄', hb₄', h2⟩ := pos_conv_ind_ne_zero (right_ne_zero_of_mul hy)
  refine ⟨b₃, hb₃, b₄, hb₄, b₃', hb₃', b₄', hb₄', ?_⟩
  calc x = (x + y) - y := by abel
    _ = b₃ + b₄ - b₃' - b₄' := by rw [h1, h2]; abel

/-! ## L7 -/

/-- L7. From convolution on a regular Bohr set to difference convolution with a narrow weight. -/
theorem conv_to_dconv (Γ : Finset (AddChar G ℂ)) (ν κ : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hκ : 400 * (Γ.card : ℝ) * κ ≤ 1) (B₃ B₄ : Finset G)
    (hB₃ : B₃ ⊆ bohr Γ (κ * ν)) (hB₄ : B₄ ⊆ bohr Γ (κ * ν)) (f : G → ℝ) (p : ℕ) (hp : Even p) :
    (B₃.card : ℝ) ^ 2 * B₄.card ^ 2 * ∑ x ∈ bohr Γ ν, conv f f x ^ p ≤
      2 * (bohr Γ ν).card *
        ∑ x, dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x * dconv f f x ^ p := by
  have hW := sum_weight B₃ B₄
  have hw0 := weight_nonneg B₃ B₄
  have hsupp0 := weight_support B₃ B₄
  have hle := fun t => conv_le_dconv (conv (ind B₃) (ind B₄)) f p t
  obtain ⟨w, hw⟩ : ∃ w : G → ℝ, w = dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) :=
    ⟨_, rfl⟩
  rw [← hw] at hW hw0 hsupp0 hle ⊢
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = ∑ x, w x * dconv f f x ^ p := ⟨_, rfl⟩
  rw [← hR] at hle ⊢
  -- support of the weight
  have hsupp : ∀ s, w s ≠ 0 → s ∈ bohr Γ (4 * κ * ν) := by
    intro s hs
    obtain ⟨b₃, hb₃, b₄, hb₄, b₃', hb₃', b₄', hb₄', rfl⟩ := hsupp0 s hs
    exact pos_bohr_mono Γ (le_of_eq (by ring))
      (pos_bohr_sub Γ (pos_bohr_sub Γ (pos_bohr_add Γ (hB₃ hb₃) (hB₄ hb₄)) (hB₃ hb₃')) (hB₄ hb₄'))
  -- for `x ∈ B` the whole mass of `w (x - ·)` sits on `B⁺`
  have hfull : ∀ x ∈ bohr Γ ν, ∑ t ∈ bohr Γ ((1 + 4 * κ) * ν), w (x - t) = ∑ s, w s := by
    intro x hx
    have h1 : ∑ t ∈ bohr Γ ((1 + 4 * κ) * ν), w (x - t) = ∑ t, w (x - t) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro t _ ht
      by_contra hne
      apply ht
      have h2 := pos_bohr_sub Γ hx (hsupp _ hne)
      rw [sub_sub_cancel] at h2
      exact pos_bohr_mono Γ (le_of_eq (by ring)) h2
    rw [h1]
    exact Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun t => rfl)
  have hpow : ∀ x, 0 ≤ conv f f x ^ p := fun x => hp.pow_nonneg _
  have hR0 : 0 ≤ R := hR ▸ Finset.sum_nonneg fun x _ => mul_nonneg (hw0 x) (hp.pow_nonneg _)
  have hstep1 : (∑ s, w s) * ∑ x ∈ bohr Γ ν, conv f f x ^ p =
      ∑ x ∈ bohr Γ ν, ∑ t ∈ bohr Γ ((1 + 4 * κ) * ν), w (x - t) * conv f f x ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← hfull x hx, Finset.sum_mul]
  have hstep2 : ∑ x ∈ bohr Γ ν, ∑ t ∈ bohr Γ ((1 + 4 * κ) * ν), w (x - t) * conv f f x ^ p ≤
      ∑ t ∈ bohr Γ ((1 + 4 * κ) * ν), ∑ x, w (x - t) * conv f f x ^ p := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun t _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => mul_nonneg (hw0 _) (hpow x))
  have hstep3 : ∑ t ∈ bohr Γ ((1 + 4 * κ) * ν), ∑ x, w (x - t) * conv f f x ^ p ≤
      ((bohr Γ ((1 + 4 * κ) * ν)).card : ℝ) * R := by
    calc _ ≤ ∑ t ∈ bohr Γ ((1 + 4 * κ) * ν), R := Finset.sum_le_sum fun t _ => hle t
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := hreg (4 * κ) (by positivity) (by linarith)
  have hcard2 : ((bohr Γ ((1 + 4 * κ) * ν)).card : ℝ) ≤ 2 * (bohr Γ ν).card := by
    have h3 : (1 + 100 * (Γ.card : ℝ) * (4 * κ)) ≤ 2 := by linarith
    calc _ ≤ _ := hcard
      _ ≤ 2 * (bohr Γ ν).card := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _)
  rw [← hW]
  calc (∑ s, w s) * ∑ x ∈ bohr Γ ν, conv f f x ^ p = _ := hstep1
    _ ≤ _ := hstep2
    _ ≤ _ := hstep3
    _ ≤ 2 * (bohr Γ ν).card * R := mul_le_mul_of_nonneg_right hcard2 hR0

/-! ## L15 -/

theorem pos_sum_conv_ind_mul (B₃ B₄ : Finset G) (Φ : G → ℝ) :
    ∑ z, conv (ind B₃) (ind B₄) z * Φ z = ∑ a ∈ B₃, ∑ b ∈ B₄, Φ (a + b) := by
  calc ∑ z, conv (ind B₃) (ind B₄) z * Φ z
      = ∑ z, ∑ a, ind B₃ a * (ind B₄ (z - a) * Φ z) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [conv, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a, ind B₃ a * ∑ b, ind B₄ b * Φ (a + b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.mul_sum, ← pos_sum_shift _ a]
        simp only [add_sub_cancel_right, add_comm a]
    _ = ∑ a ∈ B₃, ∑ b ∈ B₄, Φ (a + b) := by
        rw [pos_sum_ind_mul]
        exact Finset.sum_congr rfl fun a _ => pos_sum_ind_mul B₄ _

/-- L15. Splitting the weight by averaging. -/
theorem average_split (B₃ B₄ : Finset G) (F : G → ℝ) (p : ℕ) (hB₃ : B₃.Nonempty)
    (hB₄ : B₄.Nonempty) :
    ∃ u : G, ∑ x, dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x * F x ^ p ≤
      B₃.card * B₄.card * ∑ b₃ ∈ B₃, ∑ b₄ ∈ B₄, F (b₃ - b₄ + u) ^ p := by
  have hexp : ∑ x, dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x * F x ^ p =
      ∑ b₄ ∈ B₄, ∑ b₃' ∈ B₃, ∑ b₃ ∈ B₃, ∑ b₄' ∈ B₄, F (b₃ - b₄' + (b₄ - b₃')) ^ p := by
    rw [pos_sum_dconv_mul]
    calc ∑ y, ∑ y', conv (ind B₃) (ind B₄) y * conv (ind B₃) (ind B₄) y' * F (y - y') ^ p
        = ∑ y, conv (ind B₃) (ind B₄) y *
            ∑ y', conv (ind B₃) (ind B₄) y' * F (y - y') ^ p := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y' _ => by ring
      _ = ∑ b₃ ∈ B₃, ∑ b₄ ∈ B₄, ∑ b₃' ∈ B₃, ∑ b₄' ∈ B₄, F (b₃ + b₄ - (b₃' + b₄')) ^ p := by
          rw [pos_sum_conv_ind_mul]
          refine Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun b₄ _ => ?_
          exact pos_sum_conv_ind_mul B₃ B₄ _
      _ = ∑ b₄ ∈ B₄, ∑ b₃ ∈ B₃, ∑ b₃' ∈ B₃, ∑ b₄' ∈ B₄, F (b₃ + b₄ - (b₃' + b₄')) ^ p :=
          Finset.sum_comm
      _ = ∑ b₄ ∈ B₄, ∑ b₃' ∈ B₃, ∑ b₃ ∈ B₃, ∑ b₄' ∈ B₄, F (b₃ + b₄ - (b₃' + b₄')) ^ p := by
          refine Finset.sum_congr rfl fun b₄ _ => ?_
          exact Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun b₄ _ => Finset.sum_congr rfl fun b₃' _ =>
            Finset.sum_congr rfl fun b₃ _ => Finset.sum_congr rfl fun b₄' _ => ?_
          rw [show b₃ + b₄ - (b₃' + b₄') = b₃ - b₄' + (b₄ - b₃') by abel]
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (B₄ ×ˢ B₃)
    (fun q : G × G => ∑ b₃ ∈ B₃, ∑ b₄' ∈ B₄, F (b₃ - b₄' + (q.1 - q.2)) ^ p)
    (hB₄.product hB₃)
  refine ⟨q.1 - q.2, ?_⟩
  rw [hexp]
  calc ∑ b₄ ∈ B₄, ∑ b₃' ∈ B₃, ∑ b₃ ∈ B₃, ∑ b₄' ∈ B₄, F (b₃ - b₄' + (b₄ - b₃')) ^ p
      ≤ ∑ b₄ ∈ B₄, ∑ b₃' ∈ B₃, ∑ b₃ ∈ B₃, ∑ b₄' ∈ B₄, F (b₃ - b₄' + (q.1 - q.2)) ^ p :=
        Finset.sum_le_sum fun b₄ hb₄ => Finset.sum_le_sum fun b₃' hb₃' =>
          hmax (b₄, b₃') (Finset.mem_product.2 ⟨hb₄, hb₃'⟩)
    _ = _ := by
        rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

/-! ### Part `Holder` -/


/-! ## Leaf statements -/


/- ## Helpers for L8 -/

omit [DecidableEq G] in
/-- Bohr sets are symmetric. -/
theorem hl_neg_mem_bohr {Γ : Finset (AddChar G ℂ)} {ν : ℝ} {x : G} (hx : x ∈ bohr Γ ν) :
    -x ∈ bohr Γ ν := by
  simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  intro γ hγ
  have h1 : ‖γ x‖ = 1 := AddChar.norm_apply γ x
  have hne : γ x ≠ 0 := by
    intro h
    rw [h, norm_zero] at h1
    exact zero_ne_one h1
  have : 1 - γ (-x) = (γ x)⁻¹ * (γ x - 1) := by
    rw [AddChar.map_neg_eq_inv, mul_sub, inv_mul_cancel₀ hne, mul_one]
  rw [this, norm_mul, norm_inv, h1, inv_one, one_mul, norm_sub_rev]
  exact hx γ hγ

omit [DecidableEq G] in
/-- Convolution is commutative. -/
theorem hl_conv_comm (f g : G → ℝ) (c : G) : conv f g c = conv g f c := by
  unfold conv
  exact Fintype.sum_equiv (Equiv.subLeft c) _ _ (fun y => by simp [mul_comm])

/-- Convolution of two indicators as a count. -/
theorem hl_conv_ind (S T : Finset G) (c : G) :
    conv (ind S) (ind T) c = ((S.filter fun a => c - a ∈ T).card : ℝ) := by
  simp only [conv, ind, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.sum_boole]
  congr 2
  ext y
  simp

omit [DecidableEq G] in
/-- Bilinear expansion of `f ∗ f` for `f = a - α b`. -/
theorem hl_conv_expand (a b : G → ℝ) (α : ℝ) (c : G) :
    conv (fun x => a x - α * b x) (fun x => a x - α * b x) c =
      conv a a c - α * (conv a b c + conv b a c) + α ^ 2 * conv b b c := by
  unfold conv
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- For `S ⊆ B` and a narrow shift `c`, `1_S ∗ 1_B (c)` is close to `|S|`. -/
theorem hl_conv_bounds (Γ : Finset (AddChar G ℂ)) (ν κ : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hκ1 : 100 * (Γ.card : ℝ) * κ ≤ 1) (S : Finset G) (hS : S ⊆ bohr Γ ν)
    (c : G) (hc : c ∈ bohr Γ (κ * ν)) :
    (S.card : ℝ) - 100 * Γ.card * κ * (bohr Γ ν).card ≤ conv (ind S) (ind (bohr Γ ν)) c ∧
    conv (ind S) (ind (bohr Γ ν)) c ≤ S.card := by
  rw [hl_conv_ind]
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun a => c - a ∈ bohr Γ ν)
  have hinj : (S.filter fun a => ¬ (c - a ∈ bohr Γ ν)).card ≤
      ((bohr Γ ν).filter fun x => x + c ∉ bohr Γ ν).card := by
    apply Finset.card_le_card_of_injOn (fun a => -a)
    · intro a ha
      simp only [Finset.mem_coe, Finset.mem_filter] at ha ⊢
      refine ⟨hl_neg_mem_bohr (hS ha.1), ?_⟩
      rw [neg_add_eq_sub]
      exact ha.2
    · intro a _ b _ h
      exact neg_injective h
  have hrs := regular_shift Γ ν κ hν hreg hκ0 hκ1 c hc
  have hsplit' : (S.card : ℝ) = ((S.filter fun a => c - a ∈ bohr Γ ν).card : ℝ) +
      ((S.filter fun a => ¬ (c - a ∈ bohr Γ ν)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  have hinj' : ((S.filter fun a => ¬ (c - a ∈ bohr Γ ν)).card : ℝ) ≤
      (((bohr Γ ν).filter fun x => x + c ∉ bohr Γ ν).card : ℝ) := by
    exact_mod_cast hinj
  constructor
  · linarith
  · exact_mod_cast Finset.card_filter_le _ _

/-- Pointwise comparison of `1_A ∗ 1_A` with the balanced convolution. -/
theorem hl_point (Γ : Finset (AddChar G ℂ)) (ν κ ε α : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hε : 0 < ε) (A : Finset G) (hA : A ⊆ bohr Γ ν)
    (hα : α * (bohr Γ ν).card = A.card) (hα0 : 0 < α)
    (hκ : 1200 * (Γ.card : ℝ) * κ ≤ ε * α) (hκ1 : 100 * (Γ.card : ℝ) * κ ≤ 1)
    (c : G) (hc : c ∈ bohr Γ (κ * ν)) :
    |conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card -
        conv (fun x => ind A x - α * ind (bohr Γ ν) x)
          (fun x => ind A x - α * ind (bohr Γ ν) x) c|
      ≤ ε / 4 * (α ^ 2 * (bohr Γ ν).card) := by
  rw [hl_conv_expand, hl_conv_comm (ind (bohr Γ ν)) (ind A)]
  obtain ⟨h1, h2⟩ := hl_conv_bounds Γ ν κ hν hreg hκ0 hκ1 A hA c hc
  obtain ⟨h3, h4⟩ := hl_conv_bounds Γ ν κ hν hreg hκ0 hκ1 (bohr Γ ν) (subset_refl _) c hc
  have hAB : (A.card : ℝ) ≤ (bohr Γ ν).card := by exact_mod_cast Finset.card_le_card hA
  have hd : 0 ≤ (Γ.card : ℝ) := by positivity
  have hnA : 0 ≤ (A.card : ℝ) := by positivity
  generalize conv (ind A) (ind (bohr Γ ν)) c = X at *
  generalize conv (ind (bohr Γ ν)) (ind (bohr Γ ν)) c = Y at *
  generalize conv (ind A) (ind A) c = Z
  generalize ((bohr Γ ν).card : ℝ) = nB at *
  generalize (A.card : ℝ) = nA at *
  generalize (Γ.card : ℝ) = d at *
  have hnB : 0 ≤ nB := hnA.trans hAB
  have hαnA : α * nA = α ^ 2 * nB := by rw [← hα]; ring
  have hαle : α * nA ≤ nA := by
    calc α * nA ≤ α * nB := mul_le_mul_of_nonneg_left hAB hα0.le
      _ = nA := hα
  have hk1 : 1200 * d * κ * nA ≤ ε * α * nA := mul_le_mul_of_nonneg_right hκ hnA
  have hk2 : 100 * d * κ * (α * nA) ≤ 100 * d * κ * nA :=
    mul_le_mul_of_nonneg_left hαle (by positivity)
  have p1 : 0 ≤ α * (X - (nA - 100 * d * κ * nB)) := mul_nonneg hα0.le (by linarith)
  have p2 : 0 ≤ α * (nA - X) := mul_nonneg hα0.le (by linarith)
  have p3 : 0 ≤ α ^ 2 * (Y - (nB - 100 * d * κ * nB)) := mul_nonneg (by positivity) (by linarith)
  have p4 : 0 ≤ α ^ 2 * (nB - Y) := mul_nonneg (by positivity) (by linarith)
  have hE1 : α * (100 * d * κ * nB) = 100 * d * κ * nA := by rw [← hα]; ring
  have hE2 : α ^ 2 * (100 * d * κ * nB) = 100 * d * κ * (α * nA) := by rw [← hα]; ring
  have hεα : ε * α * nA = ε * (α ^ 2 * nB) := by rw [← hα]; ring
  have hpos : 0 ≤ ε * (α ^ 2 * nB) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- L8. Hölder lifting relative to a regular Bohr set. -/
theorem holder_lift (Γ : Finset (AddChar G ℂ)) (ν κ ε α : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hε : 0 < ε) (A B' C' : Finset G) (hA : A ⊆ bohr Γ ν)
    (hα : α * (bohr Γ ν).card = A.card) (hα0 : 0 < α)
    (hκ : 1200 * (Γ.card : ℝ) * κ ≤ ε * α) (hκ1 : 100 * (Γ.card : ℝ) * κ ≤ 1)
    (hB' : B' ⊆ bohr Γ (κ * ν)) (hC' : C' ⊆ B') (p : ℕ) (hp : 1 ≤ p)
    (hγ : (2 / 3 : ℝ) ^ p * B'.card ≤ C'.card) :
    |∑ c ∈ C', conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card * C'.card| ≤
        ε * (α ^ 2 * (bohr Γ ν).card * C'.card) ∨
    (B'.card : ℝ) * (ε / 2 * (α ^ 2 * (bohr Γ ν).card)) ^ p ≤
      ∑ c ∈ B', |conv (fun x => ind A x - α * ind (bohr Γ ν) x)
        (fun x => ind A x - α * ind (bohr Γ ν) x) c| ^ p := by
  obtain ⟨f, hf⟩ : ∃ f : G → ℝ, f = fun x => ind A x - α * ind (bohr Γ ν) x := ⟨_, rfl⟩
  rw [← hf]
  have herr : ∀ c ∈ C', |conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card - conv f f c| ≤
      ε / 4 * (α ^ 2 * (bohr Γ ν).card) := fun c hc => by
    rw [hf]
    exact hl_point Γ ν κ ε α hν hreg hκ0 hε A hA hα hα0 hκ hκ1 c (hB' (hC' hc))
  have hM0 : 0 ≤ α ^ 2 * ((bohr Γ ν).card : ℝ) := by positivity
  by_cases hbig : 3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card * C'.card) ≤ |∑ c ∈ C', conv f f c|
  · right
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hnn : ∀ c ∈ B', 0 ≤ |conv f f c| ^ (q + 1) := fun c _ => by positivity
    have hBC : ∑ c ∈ C', |conv f f c| ^ (q + 1) ≤ ∑ c ∈ B', |conv f f c| ^ (q + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg hC' (fun c hc _ => hnn c hc)
    rcases Nat.eq_zero_or_pos C'.card with h0 | hpos
    · have hB0 : (B'.card : ℝ) = 0 := by
        rw [h0, Nat.cast_zero] at hγ
        have h23 : 0 < (2 / 3 : ℝ) ^ (q + 1) := by positivity
        have : (B'.card : ℝ) ≤ 0 := by nlinarith
        exact le_antisymm this (by positivity)
      rw [hB0, zero_mul]
      exact Finset.sum_nonneg hnn
    · have hCpos : (0 : ℝ) < C'.card := by exact_mod_cast hpos
      have hs : 3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card) * C'.card ≤ ∑ c ∈ C', |conv f f c| := by
        calc 3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card) * C'.card
            = 3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card * C'.card) := by ring
          _ ≤ |∑ c ∈ C', conv f f c| := hbig
          _ ≤ ∑ c ∈ C', |conv f f c| := Finset.abs_sum_le_sum_abs _ _
      have hpow := pow_sum_le_card_mul_sum_pow (s := C') (f := fun c => |conv f f c|)
        (fun _ _ => abs_nonneg _) q
      have h1 : (3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card) * C'.card) ^ (q + 1) ≤
          (∑ c ∈ C', |conv f f c|) ^ (q + 1) :=
        pow_le_pow_left₀ (by positivity) hs _
      have h2 : (C'.card : ℝ) ^ q *
          ((3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card)) ^ (q + 1) * C'.card) ≤
          (C'.card : ℝ) ^ q * ∑ c ∈ C', |conv f f c| ^ (q + 1) := by
        calc (C'.card : ℝ) ^ q * ((3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card)) ^ (q + 1) * C'.card)
            = (3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card) * C'.card) ^ (q + 1) := by ring
          _ ≤ _ := h1
          _ ≤ _ := hpow
      have h3 := le_of_mul_le_mul_left h2 (by positivity)
      have h4 : (B'.card : ℝ) * (ε / 2 * (α ^ 2 * (bohr Γ ν).card)) ^ (q + 1) =
          (3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card)) ^ (q + 1) *
            ((2 / 3 : ℝ) ^ (q + 1) * B'.card) := by
        have e : ε / 2 * (α ^ 2 * ((bohr Γ ν).card : ℝ)) =
            3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card) * (2 / 3) := by ring
        rw [e, mul_pow]
        ring
      rw [h4]
      calc (3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card)) ^ (q + 1) *
            ((2 / 3 : ℝ) ^ (q + 1) * B'.card)
          ≤ (3 * ε / 4 * (α ^ 2 * (bohr Γ ν).card)) ^ (q + 1) * C'.card :=
            mul_le_mul_of_nonneg_left hγ (by positivity)
        _ ≤ ∑ c ∈ C', |conv f f c| ^ (q + 1) := h3
        _ ≤ _ := hBC
  · left
    rw [not_le] at hbig
    have hsplit : ∑ c ∈ C', conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card * C'.card =
        ∑ c ∈ C', conv f f c +
          ∑ c ∈ C', (conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card - conv f f c) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum : |∑ c ∈ C', (conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card - conv f f c)| ≤
        C'.card * (ε / 4 * (α ^ 2 * (bohr Γ ν).card)) := by
      calc _ ≤ ∑ c ∈ C', |conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card - conv f f c| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ c ∈ C', ε / 4 * (α ^ 2 * (bohr Γ ν).card) := Finset.sum_le_sum herr
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [hsplit]
    calc _ ≤ |∑ c ∈ C', conv f f c| +
          |∑ c ∈ C', (conv (ind A) (ind A) c - α ^ 2 * (bohr Γ ν).card - conv f f c)| :=
          abs_add_le _ _
      _ ≤ ε * (α ^ 2 * (bohr Γ ν).card * C'.card) := by nlinarith

/-! ### Part `Unbalance` -/


/- ## Unbalancing -/

lemma unb_two_pow_ge (m : ℕ) (hm : 8 ≤ m) : (256 : ℝ) ≤ 2 ^ m := by
  calc (256 : ℝ) = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm

lemma unb_half_pow (ε : ℝ) (hε : 0 < ε) (k : ℕ) (hk : 4 ≤ k) : (ε / 2) ^ k ≤ ε ^ k / 16 := by
  rw [div_pow]
  have h16 : (16 : ℝ) ≤ 2 ^ k := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  exact div_le_div_of_nonneg_left (pow_pos hε k).le (by norm_num) h16

lemma unb_pow_sum_le (m : ℕ) (hm : 2 ≤ m) : (3 / 2 : ℝ) ^ m + (9 / 8) ^ m ≤ 2 ^ m := by
  have h1 : (3 / 2 : ℝ) ^ m = (3 / 4) ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have h2 : (9 / 8 : ℝ) ^ m = (9 / 16) ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  have h3 : (3 / 4 : ℝ) ^ m ≤ (3 / 4) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h4 : (9 / 16 : ℝ) ^ m ≤ (9 / 16) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have h5 : (0 : ℝ) < 2 ^ m := by positivity
  rw [h1, h2]
  nlinarith

omit [AddCommGroup G] [DecidableEq G] in
/-- Step 1: choose `q ∈ {p, p+1}` with a large positive-part moment. -/
lemma unb_choose_q (w g : G → ℝ) (ε : ℝ) (p : ℕ) (hw : ∀ x, 0 ≤ w x)
    (hpos : ∀ k : ℕ, 0 ≤ ∑ x, w x * g x ^ k) (hε : 0 < ε) (hp : 4 ≤ p) (hpe : Even p)
    (hbig : ε ^ p * ∑ x, w x ≤ ∑ x, w x * |g x| ^ p) :
    ∃ q : ℕ, (q = p ∨ q = p + 1) ∧ 4 ≤ q ∧
      ε ^ q * (∑ x, w x) / 8 ≤ ∑ x, if 0 ≤ g x then w x * g x ^ q else 0 := by
  obtain ⟨W, hW⟩ : ∃ W, W = ∑ x, w x := ⟨_, rfl⟩
  rw [← hW] at hbig ⊢
  have hW0 : 0 ≤ W := hW ▸ Finset.sum_nonneg (fun x _ => hw x)
  have hsplit : ∑ x, w x * |g x| ^ p = (∑ x, if 0 ≤ g x then w x * g x ^ p else 0)
      + ∑ x, if g x < 0 then w x * |g x| ^ p else 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : 0 ≤ g x
    · rw [if_pos h, if_neg (not_lt.mpr h), abs_of_nonneg h, add_zero]
    · have h' : g x < 0 := lt_of_not_ge h
      rw [if_neg h, if_pos h', zero_add]
  have hodd : ∑ x, w x * g x ^ (p + 1) = (∑ x, if 0 ≤ g x then w x * g x ^ (p + 1) else 0)
      - ∑ x, if g x < 0 then w x * |g x| ^ (p + 1) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : 0 ≤ g x
    · rw [if_pos h, if_neg (not_lt.mpr h), sub_zero]
    · have h' : g x < 0 := lt_of_not_ge h
      rw [if_neg h, if_pos h', zero_sub, abs_of_neg h', (hpe.add_one).neg_pow, mul_neg, neg_neg]
  have hneg : (ε / 2) * (∑ x, if g x < 0 then w x * |g x| ^ p else 0) ≤
      (ε / 2) * ((ε / 2) ^ p * W) + ∑ x, if g x < 0 then w x * |g x| ^ (p + 1) else 0 := by
    rw [hW, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hwx := hw x
    have hε2 : 0 ≤ ε / 2 := by positivity
    have hpp : 0 ≤ ε / 2 * ((ε / 2) ^ p * w x) := mul_nonneg hε2 (mul_nonneg (by positivity) hwx)
    by_cases h : g x < 0
    · rw [if_pos h, if_pos h]
      have hq0 : 0 ≤ w x * |g x| ^ (p + 1) := mul_nonneg hwx (pow_nonneg (abs_nonneg _) _)
      by_cases h2 : |g x| < ε / 2
      · have h3 : |g x| ^ p ≤ (ε / 2) ^ p := pow_le_pow_left₀ (abs_nonneg _) h2.le p
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hε2 hwx)
        nlinarith
      · push Not at h2
        have h3 : (ε / 2) * |g x| ^ p ≤ |g x| ^ (p + 1) := by
          rw [pow_succ]
          nlinarith [pow_nonneg (abs_nonneg (g x)) p]
        have h4 := mul_le_mul_of_nonneg_left h3 hwx
        nlinarith
    · rw [if_neg h, if_neg h, mul_zero, add_zero]
      exact hpp
  by_cases hcase : ε ^ p * W / 2 ≤ ∑ x, if 0 ≤ g x then w x * g x ^ p else 0
  · refine ⟨p, Or.inl rfl, hp, ?_⟩
    have := mul_nonneg (pow_pos hε p).le hW0
    linarith
  · push Not at hcase
    refine ⟨p + 1, Or.inr rfl, by omega, ?_⟩
    have h1 := unb_half_pow ε hε p hp
    have hN : ε ^ p * W / 2 ≤ ∑ x, if g x < 0 then w x * |g x| ^ p else 0 := by linarith
    have hP := hpos (p + 1)
    rw [hodd] at hP
    rw [pow_succ]
    have h1' : (ε / 2) ^ p * W ≤ ε ^ p * W / 16 := by
      have := mul_le_mul_of_nonneg_right h1 hW0
      linarith
    have h2 : 0 ≤ ε ^ p * ε * W := mul_nonneg (mul_nonneg (pow_pos hε p).le hε.le) hW0
    nlinarith [mul_le_mul_of_nonneg_left hN hε.le, mul_le_mul_of_nonneg_left h1' hε.le]

omit [AddCommGroup G] [DecidableEq G] in
/-- Steps 2–5: from a large positive-part moment of order `q` to the unbalanced bound. -/
lemma unb_main (w g e : G → ℝ) (ε : ℝ) (q n : ℕ) (hw : ∀ x, 0 ≤ w x)
    (he : ∀ x, w x ≠ 0 → |e x| ≤ ε / 8) (hge : ∀ x, w x ≠ 0 → 0 ≤ g x + 1 + e x)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hq : 4 ≤ q) (hn : 8 / ε ≤ (1 + ε / 10) ^ n)
    (hW : 0 < ∑ x, w x)
    (hP : ε ^ q * (∑ x, w x) / 8 ≤ ∑ x, if 0 ≤ g x then w x * g x ^ q else 0) :
    (1 + ε / 4) ^ (2 * q * n) * ∑ x, w x ≤ ∑ x, w x * (g x + 1 + e x) ^ (2 * q * n) := by
  obtain ⟨W, hWdef⟩ : ∃ W, W = ∑ x, w x := ⟨_, rfl⟩
  rw [← hWdef] at hW hP ⊢
  -- Step 2: restrict to `T = {g ≥ ε/2}`.
  have hT : ε ^ q * W / 16 ≤ ∑ x, if ε / 2 ≤ g x then w x * g x ^ q else 0 := by
    have hpt : (∑ x, if 0 ≤ g x then w x * g x ^ q else 0) ≤
        (∑ x, if ε / 2 ≤ g x then w x * g x ^ q else 0) + (ε / 2) ^ q * W := by
      rw [hWdef, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      have hwx := hw x
      by_cases h1 : ε / 2 ≤ g x
      · rw [if_pos (le_trans (by positivity) h1), if_pos h1]
        have : 0 ≤ (ε / 2) ^ q * w x := mul_nonneg (by positivity) hwx
        linarith
      · push Not at h1
        rw [if_neg (not_le.mpr h1), zero_add]
        by_cases h0 : 0 ≤ g x
        · rw [if_pos h0]
          have h2 : g x ^ q ≤ (ε / 2) ^ q := pow_le_pow_left₀ h0 h1.le q
          nlinarith
        · rw [if_neg h0]; exact mul_nonneg (by positivity) hwx
    have h1 := unb_half_pow ε hε q hq
    nlinarith [mul_le_mul_of_nonneg_right h1 hW.le]
  -- Step 3: Cauchy–Schwarz.
  obtain ⟨wT, hwT⟩ : ∃ t, t = ∑ x, if ε / 2 ≤ g x then w x else 0 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ x, w x * g x ^ (2 * q) := ⟨_, rfl⟩
  have hwT0 : 0 ≤ wT := by
    rw [hwT]; refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact hw x
    · exact le_rfl
  have hCS : (∑ x, if ε / 2 ≤ g x then w x * g x ^ q else 0) ^ 2 ≤ wT * M := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (s := Finset.univ)
      (r := fun x => if ε / 2 ≤ g x then w x * g x ^ q else 0)
      (f := fun x => if ε / 2 ≤ g x then w x else 0)
      (g := fun x => if ε / 2 ≤ g x then w x * g x ^ (2 * q) else 0)
      (fun x _ => by
        split_ifs
        · exact hw x
        · exact le_rfl)
      (fun x _ => by
        split_ifs
        · exact mul_nonneg (hw x) ((even_two_mul q).pow_nonneg _)
        · exact le_rfl)
      (fun x _ => by
        split_ifs
        · exact le_of_eq (by rw [pow_mul']; ring)
        · simp)
    refine h.trans ?_
    rw [hwT]
    refine mul_le_mul_of_nonneg_left ?_ (hwT ▸ hwT0)
    rw [hM]
    refine Finset.sum_le_sum fun x _ => ?_
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw x) ((even_two_mul q).pow_nonneg _)
  have hu_even : ∀ x, 0 ≤ (g x + 1 + e x) ^ (2 * q * n) := fun x => by
    rw [mul_assoc]; exact (even_two_mul _).pow_nonneg _
  by_cases hA : M ≤ 4 ^ (2 * q) * W
  · -- Case A: `T` carries a lot of weight.
    have hwT_lb : ε ^ (2 * q) * W ≤ 256 * 4 ^ (2 * q) * wT := by
      have h1 : (ε ^ q * W / 16) ^ 2 ≤ wT * (4 ^ (2 * q) * W) :=
        (pow_le_pow_left₀ (by positivity) hT 2).trans
          (hCS.trans (mul_le_mul_of_nonneg_left hA hwT0))
      rw [pow_mul']
      refine le_of_mul_le_mul_right ?_ hW
      nlinarith [h1]
    have hlow : wT * (1 + 3 * ε / 8) ^ (2 * q * n) ≤
        ∑ x, w x * (g x + 1 + e x) ^ (2 * q * n) := by
      rw [hwT, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : ε / 2 ≤ g x
      · rw [if_pos hx]
        by_cases hw0 : w x = 0
        · simp [hw0]
        · have h1 := abs_le.mp (he x hw0)
          have h2 : 1 + 3 * ε / 8 ≤ g x + 1 + e x := by linarith [h1.1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 _) (hw x)
      · rw [if_neg hx, zero_mul]; exact mul_nonneg (hw x) (hu_even x)
    have hbase : (1 + ε / 4) * (1 + ε / 10) ≤ 1 + 3 * ε / 8 := by nlinarith
    have hpow : (1 + ε / 4) ^ (2 * q * n) * (8 / ε) ^ (2 * q) ≤ (1 + 3 * ε / 8) ^ (2 * q * n) := by
      calc (1 + ε / 4) ^ (2 * q * n) * (8 / ε) ^ (2 * q)
          ≤ (1 + ε / 4) ^ (2 * q * n) * ((1 + ε / 10) ^ n) ^ (2 * q) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _) (by positivity)
        _ = ((1 + ε / 4) * (1 + ε / 10)) ^ (2 * q * n) := by
            rw [mul_pow, ← pow_mul, mul_comm n (2 * q)]
        _ ≤ (1 + 3 * ε / 8) ^ (2 * q * n) := pow_le_pow_left₀ (by positivity) hbase _
    have hkey : ε ^ (2 * q) * (8 / ε) ^ (2 * q) = 4 ^ (2 * q) * 2 ^ (2 * q) := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      field_simp
      norm_num
    have h256 := unb_two_pow_ge (2 * q) (by omega)
    have hX : W ≤ wT * (8 / ε) ^ (2 * q) := by
      have h4 : (0 : ℝ) < 4 ^ (2 * q) := by positivity
      have h3 : 4 ^ (2 * q) * (2 ^ (2 * q) * W) ≤ 4 ^ (2 * q) * (256 * (wT * (8 / ε) ^ (2 * q))) := by
        calc 4 ^ (2 * q) * (2 ^ (2 * q) * W) = ε ^ (2 * q) * W * (8 / ε) ^ (2 * q) := by
              rw [← mul_assoc, ← hkey]; ring
          _ ≤ 256 * 4 ^ (2 * q) * wT * (8 / ε) ^ (2 * q) :=
              mul_le_mul_of_nonneg_right hwT_lb (by positivity)
          _ = _ := by ring
      have h5 := le_of_mul_le_mul_left h3 h4
      nlinarith [mul_le_mul_of_nonneg_right h256 hW.le]
    calc (1 + ε / 4) ^ (2 * q * n) * W ≤ (1 + ε / 4) ^ (2 * q * n) * (wT * (8 / ε) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hX (by positivity)
      _ = wT * ((1 + ε / 4) ^ (2 * q * n) * (8 / ε) ^ (2 * q)) := by ring
      _ ≤ wT * (1 + 3 * ε / 8) ^ (2 * q * n) := mul_le_mul_of_nonneg_left hpow hwT0
      _ ≤ _ := hlow
  · -- Case B: a large `2q`-th moment of `g` forces a large `2q`-th moment of `u`.
    push Not at hA
    obtain ⟨U, hU⟩ : ∃ U, U = ∑ x, w x * (g x + 1 + e x) ^ (2 * q) := ⟨_, rfl⟩
    have hMU : M ≤ 2 ^ (2 * q) * (U + (9 / 8) ^ (2 * q) * W) := by
      have hR : 2 ^ (2 * q) * (U + (9 / 8) ^ (2 * q) * W) = ∑ x, 2 ^ (2 * q) *
          (w x * (g x + 1 + e x) ^ (2 * q) + (9 / 8) ^ (2 * q) * w x) := by
        rw [hU, hWdef, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      rw [hR, hM]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hw0 : w x = 0
      · simp [hw0]
      · have hu := hge x hw0
        have he' := abs_le.mp (he x hw0)
        have hg : |g x| ≤ (g x + 1 + e x) + 9 / 8 :=
          abs_le.mpr ⟨by linarith [he'.1, he'.2], by linarith [he'.1, he'.2]⟩
        have h1 : g x ^ (2 * q) ≤ ((g x + 1 + e x) + 9 / 8) ^ (2 * q) := by
          rw [← (even_two_mul q).pow_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hg _
        have h2 := add_pow_le hu (by norm_num : (0 : ℝ) ≤ 9 / 8) (2 * q)
        have h3 : (2 : ℝ) ^ (2 * q - 1) ≤ 2 ^ (2 * q) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h4 : 0 ≤ (g x + 1 + e x) ^ (2 * q) + (9 / 8) ^ (2 * q) :=
          add_nonneg (pow_nonneg hu _) (by positivity)
        have h5 : g x ^ (2 * q) ≤ 2 ^ (2 * q) * ((g x + 1 + e x) ^ (2 * q) + (9 / 8) ^ (2 * q)) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 h4))
        calc w x * g x ^ (2 * q)
            ≤ w x * (2 ^ (2 * q) * ((g x + 1 + e x) ^ (2 * q) + (9 / 8) ^ (2 * q))) :=
              mul_le_mul_of_nonneg_left h5 (hw x)
          _ = _ := by ring
    have hU_lb : (3 / 2) ^ (2 * q) * W ≤ U := by
      have h := unb_pow_sum_le (2 * q) (by omega)
      have h4 : (4 : ℝ) ^ (2 * q) = 2 ^ (2 * q) * 2 ^ (2 * q) := by rw [← mul_pow]; norm_num
      have h2pos : (0 : ℝ) < 2 ^ (2 * q) := by positivity
      rw [h4] at hA
      have h6 := mul_le_mul_of_nonneg_left h (mul_nonneg h2pos.le hW.le)
      have h7 : 2 ^ (2 * q) * ((3 / 2) ^ (2 * q) * W) ≤ 2 ^ (2 * q) * U := by nlinarith
      exact le_of_mul_le_mul_left h7 h2pos
    have hJ := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun x => w x / W)
      (fun x => (g x + 1 + e x) ^ (2 * q)) (fun x _ => div_nonneg (hw x) hW.le)
      (by rw [← Finset.sum_div, ← hWdef, div_self hW.ne'])
      (fun x _ => (even_two_mul q).pow_nonneg _) n
    have hL : ∑ x, w x / W * (g x + 1 + e x) ^ (2 * q) = U / W := by
      rw [hU, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by ring
    have hR : ∑ x, w x / W * ((g x + 1 + e x) ^ (2 * q)) ^ n =
        (∑ x, w x * (g x + 1 + e x) ^ (2 * q * n)) / W := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun x _ => by rw [← pow_mul]; ring
    rw [hL, hR] at hJ
    have hUW : (3 / 2) ^ (2 * q) ≤ U / W := by rw [le_div_iff₀ hW]; exact hU_lb
    have h5 : ((3 / 2 : ℝ) ^ (2 * q)) ^ n ≤ (U / W) ^ n := pow_le_pow_left₀ (by positivity) hUW n
    have h6 : (1 + ε / 4) ^ (2 * q * n) ≤ ((3 / 2 : ℝ) ^ (2 * q)) ^ n := by
      rw [← pow_mul]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have h7 := h6.trans (h5.trans hJ)
    rwa [le_div_iff₀ hW] at h7

/-- L9. Unbalancing (abstract form). -/
theorem unbalance (w g e : G → ℝ) (ε : ℝ) (p n : ℕ) (hw : ∀ x, 0 ≤ w x)
    (hpos : ∀ k : ℕ, 0 ≤ ∑ x, w x * g x ^ k)
    (he : ∀ x, w x ≠ 0 → |e x| ≤ ε / 8) (hge : ∀ x, w x ≠ 0 → 0 ≤ g x + 1 + e x)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hp : 4 ≤ p) (hpe : Even p) (hn : 8 / ε ≤ (1 + ε / 10) ^ n)
    (hbig : ε ^ p * ∑ x, w x ≤ ∑ x, w x * |g x| ^ p) :
    ∃ q : ℕ, (q = p ∨ q = p + 1) ∧
      (1 + ε / 4) ^ (2 * q * n) * ∑ x, w x ≤ ∑ x, w x * (g x + 1 + e x) ^ (2 * q * n) := by
  rcases (Finset.sum_nonneg (fun x _ => hw x) : 0 ≤ ∑ x, w x).eq_or_lt with hW | hW
  · refine ⟨p, Or.inl rfl, ?_⟩
    have h0 : ∀ x, w x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hw x)).mp hW.symm x (Finset.mem_univ x)
    simp [h0]
  · obtain ⟨q, hq, hq4, hqP⟩ := unb_choose_q w g ε p hw hpos hε hp hpe hbig
    exact ⟨q, hq, unb_main w g e ε q n hw he hge hε hε1 hq4 hn hW hqP⟩

/-! ### Part `Sift` -/


/-! ## Sifting (dependent random choice), Bloom–Sisask Lemma 10 -/

/-- Change of variables in the difference convolution. -/
lemma sf_dconv_eq (A : Finset G) (b₁ b₂ : G) :
    dconv (ind A) (ind A) (b₁ - b₂) = ∑ t, ind A (b₁ - t) * ind A (b₂ - t) := by
  unfold dconv
  refine Fintype.sum_equiv (Equiv.subLeft b₂) _ _ (fun y => ?_)
  rw [Equiv.subLeft_apply, sub_sub_cancel, show b₁ - (b₂ - y) = b₁ - b₂ + y by abel]

omit [Fintype G] in
lemma sf_prod_ind (A : Finset G) (p : ℕ) (b : G) (s : Fin p → G) :
    ∏ j, ind A (b - s j) = if ∀ j, b - s j ∈ A then (1 : ℝ) else 0 := by
  simp only [ind]
  rw [Finset.prod_boole]
  simp

/-- The `p`-th power of `1_A ∘ 1_A` as a sum over `s : Fin p → G`. -/
lemma sf_pow_eq (A : Finset G) (p : ℕ) (b₁ b₂ : G) :
    dconv (ind A) (ind A) (b₁ - b₂) ^ p =
      ∑ s : Fin p → G, (if ∀ j, b₁ - s j ∈ A then (1 : ℝ) else 0) *
        (if ∀ j, b₂ - s j ∈ A then (1 : ℝ) else 0) := by
  rw [sf_dconv_eq, Fintype.sum_pow]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.prod_mul_distrib, sf_prod_ind, sf_prod_ind]

lemma sf_dconv_nonneg (A : Finset G) (x : G) : 0 ≤ dconv (ind A) (ind A) x := by
  unfold dconv ind
  exact Finset.sum_nonneg fun y _ => mul_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

/-- The weighted expansion: `∑ F(b₁-b₂)^p φ(b₁-b₂) = ∑_s ∑_{a₁ ∈ A₁ s} ∑_{a₂ ∈ A₂ s} φ(a₁-a₂)`. -/
lemma sf_weighted (A B₁ B₂ : Finset G) (p : ℕ) (φ : G → ℝ) :
    ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p * φ (b₁ - b₂) =
      ∑ s : Fin p → G, ∑ a₁ ∈ B₁.filter (fun b => ∀ j, b - s j ∈ A),
        ∑ a₂ ∈ B₂.filter (fun b => ∀ j, b - s j ∈ A), φ (a₁ - a₂) := by
  simp_rw [sf_pow_eq, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun b₁ _ => ?_)
  rw [Finset.sum_filter]
  split_ifs <;> simp

/-- Counting `∑_s |Bᵢ ∩ ⋂_j (A + s j)| = |Bᵢ| |A|^p`. -/
lemma sf_card_sum (A B : Finset G) (p : ℕ) :
    ∑ s : Fin p → G, ((B.filter (fun b => ∀ j, b - s j ∈ A)).card : ℝ) =
      B.card * (A.card : ℝ) ^ p := by
  simp_rw [Finset.natCast_card_filter]
  rw [Finset.sum_comm]
  have h : ∀ b : G, ∑ s : Fin p → G, (if ∀ j, b - s j ∈ A then (1 : ℝ) else 0) =
      (A.card : ℝ) ^ p := by
    intro b
    have h1 : ∑ t, ind A (b - t) = (A.card : ℝ) := by
      rw [show (∑ t, ind A (b - t)) = ∑ t, ind A t from
        Fintype.sum_equiv (Equiv.subLeft b) _ _ (fun t => by rw [Equiv.subLeft_apply])]
      simp [ind]
    rw [← h1, Fintype.sum_pow]
    exact Finset.sum_congr rfl fun s _ => (sf_prod_ind A p b s).symm
  simp [h]

/-- `4 K a b ≤ M (a + b)` whenever `4 K² a b < M²` (AM–GM, no square roots). -/
lemma sf_amgm (a b K M : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K) (hM : 0 ≤ M)
    (h : 4 * K ^ 2 * a * b < M ^ 2) : 4 * K * a * b ≤ M * (a + b) := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hv : 0 ≤ M * (a + b) := mul_nonneg hM (add_nonneg ha hb)
  have hu : 0 ≤ 4 * K * a * b := by positivity
  have hsq : (4 * K * a * b) ^ 2 ≤ (M * (a + b)) ^ 2 := by
    have e1 : (4 * K * a * b) ^ 2 = (4 * a * b) * (4 * K ^ 2 * a * b) := by ring
    have e2 : (4 * a * b) * (4 * K ^ 2 * a * b) ≤ (4 * a * b) * M ^ 2 :=
      mul_le_mul_of_nonneg_left h.le (by positivity)
    have e3 : (4 * a * b) * M ^ 2 ≤ (M * (a + b)) ^ 2 := by nlinarith [sq_nonneg (a - b), sq_nonneg M]
    linarith
  exact (pow_le_pow_iff_left₀ hu hv (by norm_num : (2 : ℕ) ≠ 0)).mp hsq

/-- The abstract selection step of dependent random choice. -/
lemma sf_select {ι : Type*} [Fintype ι] (x₁ x₂ Φ : ι → ℝ) (M K c₁ c₂ δ : ℝ)
    (hx₁ : ∀ i, 0 ≤ x₁ i) (hx₂ : ∀ i, 0 ≤ x₂ i) (hK : 0 ≤ K) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hδ : 0 ≤ δ) (hMpos : 0 < M)
    (hM : M = ∑ i, x₁ i * x₂ i) (hs₁ : ∑ i, x₁ i = c₁ * K) (hs₂ : ∑ i, x₂ i = c₂ * K)
    (hΦ : ∑ i, Φ i ≤ δ * M) (hΦ0 : ∀ i, 0 ≤ Φ i) :
    ∃ i, M ^ 2 ≤ 4 * K ^ 2 * c₁ * c₂ * x₁ i * x₂ i ∧ Φ i ≤ 2 * δ * x₁ i * x₂ i := by
  classical
  -- positivity of `c₁ K` and `c₂ K`, hence of `K c₁ c₂`
  have hzero : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 0 → ∀ i, y i = 0 := fun y hy h i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hy i)).mp h i (Finset.mem_univ i)
  have h1 : 0 < c₁ * K := by
    by_contra hneg
    have h0 : ∑ i, x₁ i = 0 := by rw [hs₁]; nlinarith [mul_nonneg hc₁ hK]
    have : M = 0 := by rw [hM]; simp [hzero x₁ hx₁ h0]
    linarith
  have h2 : 0 < c₂ * K := by
    by_contra hneg
    have h0 : ∑ i, x₂ i = 0 := by rw [hs₂]; nlinarith [mul_nonneg hc₂ hK]
    have : M = 0 := by rw [hM]; simp [hzero x₂ hx₂ h0]
    linarith
  have hKc : 0 < K * c₁ * c₂ := by
    have : 0 < (c₁ * K) * (c₂ * K) := mul_pos h1 h2
    have hK' : 0 < K := by
      rcases hK.lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at h1; exact absurd h1 (lt_irrefl 0)
    have : 0 < K * (K * c₁ * c₂) := by nlinarith
    exact pos_of_mul_pos_right this hK
  -- good and bad indices
  obtain ⟨good, hgood⟩ : ∃ good : Finset ι,
      good = Finset.univ.filter (fun i => M ^ 2 ≤ 4 * K ^ 2 * c₁ * c₂ * x₁ i * x₂ i) := ⟨_, rfl⟩
  have hbad_pt : ∀ i ∈ Finset.univ.filter (fun i => ¬ M ^ 2 ≤ 4 * K ^ 2 * c₁ * c₂ * x₁ i * x₂ i),
      4 * K * c₁ * c₂ * (x₁ i * x₂ i) ≤ M * (x₁ i * c₂ + x₂ i * c₁) := by
    intro i hi
    rw [Finset.mem_filter, not_le] at hi
    have := sf_amgm (x₁ i * c₂) (x₂ i * c₁) K M (mul_nonneg (hx₁ i) hc₂)
      (mul_nonneg (hx₂ i) hc₁) hK hMpos.le (by linarith [hi.2])
    linarith
  have hbad : ∑ i ∈ Finset.univ.filter (fun i => ¬ M ^ 2 ≤ 4 * K ^ 2 * c₁ * c₂ * x₁ i * x₂ i),
      x₁ i * x₂ i ≤ M / 2 := by
    have e1 : 4 * K * c₁ * c₂ * ∑ i ∈ Finset.univ.filter
        (fun i => ¬ M ^ 2 ≤ 4 * K ^ 2 * c₁ * c₂ * x₁ i * x₂ i), x₁ i * x₂ i ≤
        ∑ i, M * (x₁ i * c₂ + x₂ i * c₁) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum hbad_pt).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i _ _ => mul_nonneg hMpos.le (add_nonneg (mul_nonneg (hx₁ i) hc₂)
          (mul_nonneg (hx₂ i) hc₁)))
    have e2 : ∑ i, M * (x₁ i * c₂ + x₂ i * c₁) = 2 * M * (K * c₁ * c₂) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hs₁, hs₂]
      ring
    rw [e2] at e1
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun i => M ^ 2 ≤ 4 * K ^ 2 * c₁ * c₂ * x₁ i * x₂ i) (fun i => x₁ i * x₂ i)
  rw [← hgood, ← hM] at hsplit
  have hgsum : M / 2 ≤ ∑ i ∈ good, x₁ i * x₂ i := by linarith
  have hne : good.Nonempty := Finset.nonempty_of_sum_ne_zero
    (by linarith : (0 : ℝ) < ∑ i ∈ good, x₁ i * x₂ i).ne'
  by_contra hcon
  push Not at hcon
  have hlt : ∑ i ∈ good, 2 * δ * (x₁ i * x₂ i) < ∑ i ∈ good, Φ i := by
    refine Finset.sum_lt_sum_of_nonempty hne (fun i hi => ?_)
    rw [hgood, Finset.mem_filter] at hi
    have := hcon i hi.2
    linarith
  have hle : ∑ i ∈ good, Φ i ≤ ∑ i, Φ i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hΦ0 i)
  rw [← Finset.mul_sum] at hlt
  nlinarith

/-- L10. Sifting (dependent random choice). -/
theorem sift (A B₁ B₂ : Finset G) (p : ℕ) (θ δ : ℝ) (hθ : 0 ≤ θ) (hp : 1 ≤ p)
    (hM : 0 < ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p)
    (hδ : θ ^ p * B₁.card * B₂.card ≤
      δ * ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p) :
    ∃ A₁ A₂ : Finset G, A₁ ⊆ B₁ ∧ A₂ ⊆ B₂ ∧
      (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p) ^ 2 ≤
        4 * (A.card : ℝ) ^ (2 * p) * B₁.card * B₂.card * A₁.card * A₂.card ∧
      (((A₁ ×ˢ A₂).filter fun q => dconv (ind A) (ind A) (q.1 - q.2) < θ).card : ℝ) ≤
        2 * δ * A₁.card * A₂.card := by
  classical
  obtain ⟨M, hMdef⟩ : ∃ M, M = ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p :=
    ⟨_, rfl⟩
  rw [← hMdef] at hM hδ ⊢
  -- `M = ∑_s |A₁ s| |A₂ s|`
  have hMs : M = ∑ s : Fin p → G, ((B₁.filter (fun b => ∀ j, b - s j ∈ A)).card : ℝ) *
      (B₂.filter (fun b => ∀ j, b - s j ∈ A)).card := by
    have h := sf_weighted A B₁ B₂ p (fun _ => 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at h
    rw [hMdef, h]
  -- the pairs with `F < θ`, summed over `s`, carry at most `θ^p |B₁| |B₂|`
  have hΦ : ∑ s : Fin p → G, ((((B₁.filter (fun b => ∀ j, b - s j ∈ A)) ×ˢ
      (B₂.filter (fun b => ∀ j, b - s j ∈ A))).filter
        fun q => dconv (ind A) (ind A) (q.1 - q.2) < θ).card : ℝ) ≤
      θ ^ p * B₁.card * B₂.card := by
    have h := sf_weighted A B₁ B₂ p
      (fun x => if dconv (ind A) (ind A) x < θ then (1 : ℝ) else 0)
    have e : ∀ s : Fin p → G, ((((B₁.filter (fun b => ∀ j, b - s j ∈ A)) ×ˢ
        (B₂.filter (fun b => ∀ j, b - s j ∈ A))).filter
          fun q => dconv (ind A) (ind A) (q.1 - q.2) < θ).card : ℝ) =
        ∑ a₁ ∈ B₁.filter (fun b => ∀ j, b - s j ∈ A),
          ∑ a₂ ∈ B₂.filter (fun b => ∀ j, b - s j ∈ A),
            (if dconv (ind A) (ind A) (a₁ - a₂) < θ then (1 : ℝ) else 0) := by
      intro s
      rw [Finset.natCast_card_filter, Finset.sum_product]
    rw [Finset.sum_congr rfl (fun s _ => e s), ← h]
    calc ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p *
          (if dconv (ind A) (ind A) (b₁ - b₂) < θ then (1 : ℝ) else 0)
        ≤ ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, θ ^ p := by
          refine Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ => ?_
          split_ifs with hlt
          · rw [mul_one]
            exact pow_le_pow_left₀ (sf_dconv_nonneg A _) hlt.le p
          · rw [mul_zero]
            positivity
      _ = θ ^ p * B₁.card * B₂.card := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  have hδ0 : 0 ≤ δ := by
    by_contra h
    push Not at h
    have : 0 ≤ θ ^ p * B₁.card * B₂.card := by positivity
    nlinarith
  obtain ⟨s, hs1, hs2⟩ := sf_select (ι := Fin p → G)
    (fun s => ((B₁.filter (fun b => ∀ j, b - s j ∈ A)).card : ℝ))
    (fun s => ((B₂.filter (fun b => ∀ j, b - s j ∈ A)).card : ℝ))
    (fun s => ((((B₁.filter (fun b => ∀ j, b - s j ∈ A)) ×ˢ
      (B₂.filter (fun b => ∀ j, b - s j ∈ A))).filter
        fun q => dconv (ind A) (ind A) (q.1 - q.2) < θ).card : ℝ))
    M ((A.card : ℝ) ^ p) B₁.card B₂.card δ
    (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (by positivity)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hδ0 hM hMs (sf_card_sum A B₁ p)
    (sf_card_sum A B₂ p) (hΦ.trans hδ) (fun _ => Nat.cast_nonneg _)
  refine ⟨_, _, Finset.filter_subset _ _, Finset.filter_subset _ _, ?_, hs2⟩
  rw [show (A.card : ℝ) ^ (2 * p) = ((A.card : ℝ) ^ p) ^ 2 by rw [← pow_mul, mul_comm]]
  exact hs1

/-! ### Part `AlmostPeriodic` -/


/- ## L11. Sampling -/

/-- Exponential moment of one centred, bounded sample. -/
theorem ap_exp_sum_le {ι : Type*} (A : Finset ι) (Y : ι → ℝ) (q lam : ℝ)
    (hsum : ∑ b ∈ A, Y b = 0) (hY : ∀ b ∈ A, |Y b| ≤ 1)
    (hsq : ∑ b ∈ A, Y b ^ 2 ≤ q * A.card) (hlam : |lam| ≤ 1) :
    ∑ b ∈ A, Real.exp (lam * Y b) ≤ A.card * Real.exp (lam ^ 2 * q) := by
  have h1 : ∀ b ∈ A, Real.exp (lam * Y b) ≤ 1 + lam * Y b + lam ^ 2 * Y b ^ 2 := by
    intro b hb
    have habs : |lam * Y b| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ hlam (abs_nonneg _) (hY b hb)
    have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le habs)).2
    have e : (lam * Y b) ^ 2 = lam ^ 2 * Y b ^ 2 := by ring
    linarith
  calc ∑ b ∈ A, Real.exp (lam * Y b)
      ≤ ∑ b ∈ A, (1 + lam * Y b + lam ^ 2 * Y b ^ 2) := Finset.sum_le_sum h1
    _ = A.card + lam * ∑ b ∈ A, Y b + lam ^ 2 * ∑ b ∈ A, Y b ^ 2 := by
        simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ A.card + lam ^ 2 * (q * A.card) := by
        rw [hsum]
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg lam)
        linarith
    _ = A.card * (1 + lam ^ 2 * q) := by ring
    _ ≤ A.card * Real.exp (lam ^ 2 * q) := by
        gcongr
        linarith [Real.add_one_le_exp (lam ^ 2 * q)]

/-- Exponential moment of the sum of `m` independent samples. -/
theorem ap_exp_tuple_le {ι : Type*} (A : Finset ι) (Y : ι → ℝ) (q lam : ℝ) (m : ℕ)
    (hsum : ∑ b ∈ A, Y b = 0) (hY : ∀ b ∈ A, |Y b| ≤ 1)
    (hsq : ∑ b ∈ A, Y b ^ 2 ≤ q * A.card) (hlam : |lam| ≤ 1) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A), Real.exp (lam * ∑ i, Y (a i)) ≤
      (A.card : ℝ) ^ m * Real.exp (m * (lam ^ 2 * q)) := by
  have h1 : ∀ a : Fin m → ι, Real.exp (lam * ∑ i, Y (a i)) = ∏ i, Real.exp (lam * Y (a i)) := by
    intro a; rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [h1]
  rw [← Finset.prod_univ_sum (fun _ : Fin m => A) (fun _ b => Real.exp (lam * Y b))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc (∑ b ∈ A, Real.exp (lam * Y b)) ^ m
      ≤ (A.card * Real.exp (lam ^ 2 * q)) ^ m :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          (ap_exp_sum_le A Y q lam hsum hY hsq hlam) m
    _ = (A.card : ℝ) ^ m * Real.exp (m * (lam ^ 2 * q)) := by
        rw [mul_pow, ← Real.exp_nat_mul]

/-- One Taylor term of `cosh`. -/
theorem ap_pow_le_cosh (z : ℝ) (r : ℕ) (hr : 1 ≤ r) :
    z ^ (2 * r) / (2 * r).factorial ≤ Real.cosh z - 1 := by
  have h := Real.hasSum_cosh z
  have h2 := sum_le_hasSum ({0, r} : Finset ℕ)
    (fun i _ => by rw [pow_mul]; positivity) h
  rw [Finset.sum_pair (by omega)] at h2
  simp at h2
  linarith

/-- Even moments of the sum of `m` samples, through `cosh`. -/
theorem ap_moment_lam {ι : Type*} (A : Finset ι) (Y : ι → ℝ) (q lam : ℝ) (m r : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsum : ∑ b ∈ A, Y b = 0) (hY : ∀ b ∈ A, |Y b| ≤ 1)
    (hsq : ∑ b ∈ A, Y b ^ 2 ≤ q * A.card) (hlam : |lam| ≤ 1) (hr : 1 ≤ r) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A), (lam * ∑ i, Y (a i)) ^ (2 * r) ≤
      (2 * r).factorial * ((A.card : ℝ) ^ m * (m * lam ^ 2 * q * Real.exp (m * lam ^ 2))) := by
  have hfac : (0 : ℝ) < (2 * r).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp := ap_exp_tuple_le A Y q lam m hsum hY hsq hlam
  have hn := ap_exp_tuple_le A Y q (-lam) m hsum hY hsq (by rwa [abs_neg])
  have hcard : ((Fintype.piFinset (fun _ : Fin m => A)).card : ℝ) = (A.card : ℝ) ^ m := by
    rw [Fintype.card_piFinset_const]; push_cast; rfl
  obtain ⟨u, hu⟩ : ∃ u, u = m * (lam ^ 2 * q) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hule : u ≤ m * lam ^ 2 := by
    rw [hu]
    have : lam ^ 2 * q ≤ lam ^ 2 * 1 := mul_le_mul_of_nonneg_left hq1 (sq_nonneg lam)
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith
  have hexp : Real.exp u - 1 ≤ u * Real.exp (m * lam ^ 2) := by
    have h1 : Real.exp u - 1 ≤ u * Real.exp u := by
      have h2 := Real.add_one_le_exp (-u)
      have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos u]
    have h4 : Real.exp u ≤ Real.exp (m * lam ^ 2) := Real.exp_le_exp.mpr hule
    nlinarith [Real.exp_pos u]
  have hsumcosh : ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A),
      (Real.cosh (lam * ∑ i, Y (a i)) - 1) ≤ (A.card : ℝ) ^ m * (Real.exp u - 1) := by
    have e : ∀ a : Fin m → ι, Real.cosh (lam * ∑ i, Y (a i)) - 1 =
        (Real.exp (lam * ∑ i, Y (a i)) + Real.exp (-lam * ∑ i, Y (a i))) / 2 - 1 := by
      intro a; rw [Real.cosh_eq, neg_mul]
    simp_rw [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcard]
    rw [neg_sq, ← hu] at hn
    rw [← hu] at hp
    linarith
  have hterm : ∀ a ∈ Fintype.piFinset (fun _ : Fin m => A),
      (lam * ∑ i, Y (a i)) ^ (2 * r) ≤
        (2 * r).factorial * (Real.cosh (lam * ∑ i, Y (a i)) - 1) := by
    intro a _
    have := ap_pow_le_cosh (lam * ∑ i, Y (a i)) r hr
    rw [div_le_iff₀ hfac] at this
    linarith
  calc ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A), (lam * ∑ i, Y (a i)) ^ (2 * r)
      ≤ ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A),
          (2 * r).factorial * (Real.cosh (lam * ∑ i, Y (a i)) - 1) := Finset.sum_le_sum hterm
    _ = (2 * r).factorial * ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A),
          (Real.cosh (lam * ∑ i, Y (a i)) - 1) := by rw [Finset.mul_sum]
    _ ≤ (2 * r).factorial * ((A.card : ℝ) ^ m * (Real.exp u - 1)) := by gcongr
    _ ≤ (2 * r).factorial * ((A.card : ℝ) ^ m * (u * Real.exp (m * lam ^ 2))) := by gcongr
    _ = _ := by rw [hu]; ring

/-- Even moments of the mean of `m` samples. -/
theorem ap_moment {ι : Type*} (A : Finset ι) (Y : ι → ℝ) (q : ℝ) (m r : ℕ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hsum : ∑ b ∈ A, Y b = 0) (hY : ∀ b ∈ A, |Y b| ≤ 1)
    (hsq : ∑ b ∈ A, Y b ^ 2 ≤ q * A.card) (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A), ((∑ i, Y (a i)) / m) ^ (2 * r) ≤
      r * (12 * r / m) ^ r * q * (A.card : ℝ) ^ m := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hm0 : (0 : ℝ) < m := by
    have : (r : ℝ) ≤ m := by exact_mod_cast hrm
    linarith
  have hrm' : (r : ℝ) / m ≤ 1 := by
    rw [div_le_one hm0]; exact_mod_cast hrm
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = Real.sqrt ((r : ℝ) / m) := ⟨_, rfl⟩
  have hlam2 : lam ^ 2 = (r : ℝ) / m := by
    rw [hlam, Real.sq_sqrt (by positivity)]
  have hlam1 : |lam| ≤ 1 := by
    rw [hlam, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
    exact hrm'
  have hmain := ap_moment_lam A Y q lam m r hq0 hq1 hsum hY hsq hlam1 hr
  have hml : (m : ℝ) * lam ^ 2 = r := by rw [hlam2]; field_simp
  rw [hml] at hmain
  -- rewrite the summand
  have hterm : ∀ a : Fin m → ι, ((∑ i, Y (a i)) / m) ^ (2 * r) =
      (lam * ∑ i, Y (a i)) ^ (2 * r) / ((r : ℝ) * m) ^ r := by
    intro a
    rw [mul_pow, pow_mul lam, hlam2, div_pow, div_pow, pow_mul (m : ℝ), mul_pow]
    field_simp
    ring
  simp_rw [hterm]
  rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
  have hfac : ((2 * r).factorial : ℝ) ≤ (4 * (r : ℝ) ^ 2) ^ r := by
    have h1 : ((2 * r).factorial : ℝ) ≤ ((2 * r : ℕ) : ℝ) ^ (2 * r) := by
      exact_mod_cast Nat.factorial_le_pow (2 * r)
    have h2 : ((2 * r : ℕ) : ℝ) ^ (2 * r) = (4 * (r : ℝ) ^ 2) ^ r := by
      rw [pow_mul]; push_cast; ring
    rw [h2] at h1; exact h1
  have hexp : Real.exp r ≤ 3 ^ r := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le r
  have hA : (0 : ℝ) ≤ (A.card : ℝ) ^ m := by positivity
  calc ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A), (lam * ∑ i, Y (a i)) ^ (2 * r)
      ≤ (2 * r).factorial * ((A.card : ℝ) ^ m * (r * q * Real.exp r)) := hmain
    _ ≤ (4 * (r : ℝ) ^ 2) ^ r * ((A.card : ℝ) ^ m * (r * q * 3 ^ r)) := by gcongr
    _ = r * (12 * r / m) ^ r * q * (A.card : ℝ) ^ m * ((r : ℝ) * m) ^ r := by
        have e1 : ((r : ℝ) ^ 2) ^ r = (r : ℝ) ^ r * (r : ℝ) ^ r := by rw [← mul_pow, sq]
        have e2 : (12 : ℝ) ^ r = 4 ^ r * 3 ^ r := by rw [← mul_pow]; norm_num
        rw [div_pow, mul_pow, mul_pow, mul_pow, e1, e2]
        field_simp

/-- The sum over `x` of the densities `q x`. -/
theorem ap_sum_density (A S : Finset G) (hA : A.Nonempty) :
    ∑ x : G, (∑ b ∈ A, ind S (x - b)) / (A.card : ℝ) = S.card := by
  have hA0 : (A.card : ℝ) ≠ 0 := by
    exact_mod_cast hA.card_pos.ne'
  have h1 : ∀ b : G, ∑ x : G, ind S (x - b) = S.card := by
    intro b
    rw [show (∑ x : G, ind S (x - b)) = ∑ x : G, ind S x from
      Equiv.sum_comp (Equiv.subRight b) (ind S)]
    simp [ind]
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- L11. Sampling bound for indicator functions (replaces Marcinkiewicz–Zygmund). -/
theorem sampling (A S : Finset G) (m r : ℕ) (hA : A.Nonempty) (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A), ∑ x : G,
        ((∑ i, ind S (x - a i)) / m - (∑ b ∈ A, ind S (x - b)) / A.card) ^ (2 * r) ≤
      r * (12 * r / m) ^ r * S.card * (A.card : ℝ) ^ m := by
  have hA0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hm0 : (0 : ℝ) < m := by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have : (r : ℝ) ≤ m := by exact_mod_cast hrm
    linarith
  have hind01 : ∀ y : G, ind S y = 0 ∨ ind S y = 1 := by
    intro y; unfold ind; split_ifs <;> simp
  have key : ∀ x : G, ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A),
      ((∑ i, ind S (x - a i)) / m - (∑ b ∈ A, ind S (x - b)) / A.card) ^ (2 * r) ≤
        r * (12 * r / m) ^ r * ((∑ b ∈ A, ind S (x - b)) / A.card) * (A.card : ℝ) ^ m := by
    intro x
    obtain ⟨q, hq⟩ : ∃ q, q = (∑ b ∈ A, ind S (x - b)) / (A.card : ℝ) := ⟨_, rfl⟩
    rw [← hq]
    have hsumq : ∑ b ∈ A, ind S (x - b) = q * A.card := by
      rw [hq]; field_simp
    have hq0 : 0 ≤ q := by
      rw [hq]
      apply div_nonneg _ hA0.le
      apply Finset.sum_nonneg
      intro b _
      rcases hind01 (x - b) with h | h <;> simp [h]
    have hq1 : q ≤ 1 := by
      rw [hq, div_le_one hA0]
      calc ∑ b ∈ A, ind S (x - b) ≤ ∑ b ∈ A, (1 : ℝ) := by
            apply Finset.sum_le_sum
            intro b _
            rcases hind01 (x - b) with h | h <;> simp [h]
        _ = A.card := by simp
    have hsum : ∑ b ∈ A, (ind S (x - b) - q) = 0 := by
      rw [Finset.sum_sub_distrib, hsumq]; simp; ring
    have hY : ∀ b ∈ A, |ind S (x - b) - q| ≤ 1 := by
      intro b _
      rw [abs_le]
      rcases hind01 (x - b) with h | h <;> rw [h] <;> constructor <;> linarith
    have hsq : ∑ b ∈ A, (ind S (x - b) - q) ^ 2 ≤ q * A.card := by
      have e : ∀ b ∈ A, (ind S (x - b) - q) ^ 2 = (1 - 2 * q) * ind S (x - b) + q ^ 2 := by
        intro b _
        rcases hind01 (x - b) with h | h <;> rw [h] <;> ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, hsumq]
      simp only [Finset.sum_const, nsmul_eq_mul]
      nlinarith [mul_nonneg (sq_nonneg q) hA0.le]
    have h := ap_moment A (fun b => ind S (x - b) - q) q m r hq0 hq1 hsum hY hsq hr hrm
    have e : ∀ a : Fin m → G, (∑ i, ind S (x - a i)) / (m : ℝ) - q =
        (∑ i, (ind S (x - a i) - q)) / m := by
      intro a
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    simp_rw [e]
    exact h
  rw [Finset.sum_comm]
  calc ∑ x : G, ∑ a ∈ Fintype.piFinset (fun _ : Fin m => A),
        ((∑ i, ind S (x - a i)) / m - (∑ b ∈ A, ind S (x - b)) / A.card) ^ (2 * r)
      ≤ ∑ x : G, r * (12 * r / m) ^ r * ((∑ b ∈ A, ind S (x - b)) / A.card) *
          (A.card : ℝ) ^ m := Finset.sum_le_sum fun x _ => key x
    _ = r * (12 * r / m) ^ r * (∑ x : G, (∑ b ∈ A, ind S (x - b)) / (A.card : ℝ)) *
          (A.card : ℝ) ^ m := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [ap_sum_density A S hA]

/- ## L12. Almost-periodicity -/

/-- Markov: at least half of the points are good. -/
theorem ap_good_half {ι : Type*} (P : Finset ι) (F : ι → ℝ) (θ : ℝ) (hF : ∀ a ∈ P, 0 ≤ F a)
    (hθ : 0 ≤ θ) (hsum : ∑ a ∈ P, F a ≤ θ / 2 * P.card) :
    (P.card : ℝ) ≤ 2 * (P.filter fun a => F a ≤ θ).card := by
  have hsplit : ((P.filter fun a => F a ≤ θ).card : ℝ) +
      (P.filter fun a => ¬ F a ≤ θ).card = P.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := P) (fun a => F a ≤ θ)
  rcases (P.filter fun a => ¬ F a ≤ θ).eq_empty_or_nonempty with hB | hB
  · rw [hB] at hsplit
    simp only [Finset.card_empty, Nat.cast_zero, add_zero] at hsplit
    rw [← hsplit]
    linarith [Nat.cast_nonneg (α := ℝ) (P.filter fun a => F a ≤ θ).card]
  · have h1 : ∑ _a ∈ P.filter (fun a => ¬ F a ≤ θ), θ <
        ∑ a ∈ P.filter (fun a => ¬ F a ≤ θ), F a :=
      Finset.sum_lt_sum_of_nonempty hB (fun a ha => not_le.mp (Finset.mem_filter.mp ha).2)
    have h2 : ∑ a ∈ P.filter (fun a => ¬ F a ≤ θ), F a ≤ ∑ a ∈ P, F a :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a ha _ => hF a ha)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h3 : ((P.filter fun a => ¬ F a ≤ θ).card : ℝ) * θ < θ / 2 * P.card := by linarith
    have hθpos : 0 < θ := by
      rcases hθ.lt_or_eq with h | h
      · exact h
      · rw [← h] at h3; simp at h3
    have h4 : ((P.filter fun a => ¬ F a ≤ θ).card : ℝ) < (P.card : ℝ) / 2 := by
      by_contra hcon
      have := mul_le_mul_of_nonneg_right (not_lt.mp hcon) hθpos.le
      linarith
    linarith

/-- Steps 1–3: a common centre `b` and a large set `X` of shifts that keep it good. -/
theorem ap_exists_good (A₂ S Bt : Finset G) (K : ℝ) (m r : ℕ) (hA₂ : A₂.Nonempty)
    (hBt : Bt.Nonempty) (hK : ((A₂ + Bt).card : ℝ) ≤ K * A₂.card) (hr : 1 ≤ r) (hrm : r ≤ m) :
    ∃ (b : Fin m → G) (X : Finset G), X ⊆ Bt ∧ (Bt.card : ℝ) ≤ 2 * K ^ m * X.card ∧
      ∀ t ∈ X, ∑ y : G, ((∑ i, ind S (y + t - b i)) / m -
          (∑ a ∈ A₂, ind S (y - a)) / A₂.card) ^ (2 * r) ≤
        2 * (r * (12 * r / m) ^ r * S.card) := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin m → G) → ℝ, F = fun a => ∑ y : G,
      ((∑ i, ind S (y - a i)) / m - (∑ a' ∈ A₂, ind S (y - a')) / A₂.card) ^ (2 * r) :=
    ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * (r * (12 * r / m) ^ r * S.card) := ⟨_, rfl⟩
  have hθ0 : 0 ≤ θ := by rw [hθ]; positivity
  have hFnn : ∀ a, 0 ≤ F a := by
    intro a; rw [hF]
    exact Finset.sum_nonneg fun y _ => by rw [pow_mul]; positivity
  obtain ⟨P, hP⟩ : ∃ P, P = Fintype.piFinset (fun _ : Fin m => A₂) := ⟨_, rfl⟩
  have hPcard : (P.card : ℝ) = (A₂.card : ℝ) ^ m := by
    rw [hP, Fintype.card_piFinset_const]; push_cast; rfl
  have hsamp : ∑ a ∈ P, F a ≤ θ / 2 * P.card := by
    rw [hPcard, hP, hF, hθ]
    have := sampling A₂ S m r hA₂ hr hrm
    linarith
  obtain ⟨L, hL⟩ : ∃ L, L = P.filter (fun a => F a ≤ θ) := ⟨_, rfl⟩
  have hLhalf : (P.card : ℝ) ≤ 2 * L.card := by
    rw [hL]; exact ap_good_half P F θ (fun a _ => hFnn a) hθ0 hsamp
  -- pigeonhole
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.piFinset (fun _ : Fin m => A₂ + Bt) := ⟨_, rfl⟩
  have hQne : Q.Nonempty := by
    rw [hQ]; exact Fintype.piFinset_nonempty.mpr (fun _ => hA₂.add hBt)
  have hQcard : (Q.card : ℝ) = ((A₂ + Bt).card : ℝ) ^ m := by
    rw [hQ, Fintype.card_piFinset_const]; push_cast; rfl
  have hmaps : Set.MapsTo (fun p : (Fin m → G) × G => fun i => p.1 i + p.2)
      ↑(L ×ˢ Bt) ↑Q := by
    intro p hp
    rw [Finset.mem_coe, Finset.mem_product] at hp
    rw [Finset.mem_coe, hQ, Fintype.mem_piFinset]
    intro i
    have h1 : p.1 ∈ P := by
      have := hp.1; rw [hL] at this; exact (Finset.mem_filter.mp this).1
    rw [hP, Fintype.mem_piFinset] at h1
    exact Finset.add_mem_add (h1 i) hp.2
  have hfib := Finset.card_eq_sum_card_fiberwise hmaps
  obtain ⟨b, -, hb⟩ : ∃ b ∈ Q, (L ×ˢ Bt).card ≤
      Q.card * ((L ×ˢ Bt).filter fun p => (fun i => p.1 i + p.2) = b).card := by
    apply Finset.exists_le_of_sum_le hQne
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum, ← hfib]
  obtain ⟨X, hX⟩ : ∃ X, X = Bt.filter (fun t => (fun i => b i - t) ∈ L) := ⟨_, rfl⟩
  have hfibX : ((L ×ˢ Bt).filter fun p => (fun i => p.1 i + p.2) = b).card ≤ X.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.2)
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hpL, hpB⟩, hpb⟩ := hp
      rw [Finset.mem_coe, hX, Finset.mem_filter]
      refine ⟨hpB, ?_⟩
      have : (fun i => b i - p.2) = p.1 := by
        funext i; rw [← hpb]; simp
      rw [this]; exact hpL
    · intro p hp p' hp' hpp
      rw [Finset.mem_coe, Finset.mem_filter] at hp hp'
      have e1 : p.1 = fun i => b i - p.2 := by
        funext i; rw [← hp.2]; simp
      have e2 : p'.1 = fun i => b i - p'.2 := by
        funext i; rw [← hp'.2]; simp
      simp only at hpp
      apply Prod.ext
      · rw [e1, e2, hpp]
      · exact hpp
  refine ⟨b, X, ?_, ?_, ?_⟩
  · rw [hX]; exact Finset.filter_subset _ _
  · have h1 : ((L.card : ℝ)) * Bt.card ≤ Q.card * X.card := by
      have : (L ×ˢ Bt).card ≤ Q.card * X.card :=
        hb.trans (Nat.mul_le_mul_left _ hfibX)
      rw [Finset.card_product] at this
      exact_mod_cast this
    have hA₂0 : (0 : ℝ) < (A₂.card : ℝ) ^ m := by
      have : (0 : ℝ) < A₂.card := by exact_mod_cast hA₂.card_pos
      positivity
    have h2 : (Q.card : ℝ) ≤ K ^ m * (A₂.card : ℝ) ^ m := by
      rw [hQcard, ← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hK m
    have h3 : (Q.card : ℝ) * X.card ≤ K ^ m * (A₂.card : ℝ) ^ m * X.card :=
      mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
    have h4 : (P.card : ℝ) * Bt.card ≤ 2 * L.card * Bt.card :=
      mul_le_mul_of_nonneg_right hLhalf (Nat.cast_nonneg _)
    rw [hPcard] at h4
    have h5 : (A₂.card : ℝ) ^ m * Bt.card ≤ (A₂.card : ℝ) ^ m * (2 * K ^ m * X.card) := by
      linarith
    exact le_of_mul_le_mul_left h5 hA₂0
  · intro t ht
    rw [hX, Finset.mem_filter] at ht
    have h1 := ht.2
    rw [hL, Finset.mem_filter] at h1
    have h2 := h1.2
    rw [hF, hθ] at h2
    simp only [sub_sub_eq_add_sub] at h2
    exact h2

omit [DecidableEq G] in
/-- Step 4: two good shifts of the same centre differ by an almost-period of `g`. -/
theorem ap_triangle (g β : G → ℝ) (t t' : G) (r : ℕ) (θ : ℝ) (hr : 1 ≤ r)
    (ht : ∑ y : G, (β (y + t) - g y) ^ (2 * r) ≤ θ)
    (ht' : ∑ y : G, (β (y + t') - g y) ^ (2 * r) ≤ θ) :
    ∑ y : G, (g (y + t - t') - g y) ^ (2 * r) ≤ 2 ^ (2 * r) * θ := by
  have hev : Even (2 * r) := even_two_mul r
  have h1 : ∀ y : G, (g (y + t - t') - g y) ^ (2 * r) ≤
      2 ^ (2 * r - 1) *
        ((g (y + t - t') - β (y + t)) ^ (2 * r) + (β (y + t) - g y) ^ (2 * r)) := by
    intro y
    have := hev.add_pow_le (a := g (y + t - t') - β (y + t)) (b := β (y + t) - g y)
    rwa [sub_add_sub_cancel] at this
  have h2 : ∑ y : G, (g (y + t - t') - β (y + t)) ^ (2 * r) =
      ∑ z : G, (β (z + t') - g z) ^ (2 * r) := by
    rw [← Equiv.sum_comp (Equiv.addRight (t - t')) (fun z => (β (z + t') - g z) ^ (2 * r))]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Equiv.coe_addRight]
    rw [← hev.neg_pow, neg_sub]
    have e1 : y + (t - t') + t' = y + t := by abel
    have e2 : y + (t - t') = y + t - t' := by abel
    rw [e1, e2]
  obtain ⟨n, hn⟩ : ∃ n, 2 * r = n + 1 := ⟨2 * r - 1, by omega⟩
  calc ∑ y : G, (g (y + t - t') - g y) ^ (2 * r)
      ≤ ∑ y : G, 2 ^ (2 * r - 1) *
          ((g (y + t - t') - β (y + t)) ^ (2 * r) + (β (y + t) - g y) ^ (2 * r)) :=
        Finset.sum_le_sum fun y _ => h1 y
    _ = 2 ^ (2 * r - 1) * (∑ y : G, (g (y + t - t') - β (y + t)) ^ (2 * r) +
          ∑ y : G, (β (y + t) - g y) ^ (2 * r)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ (2 * r - 1) * (θ + θ) := by
        rw [h2]; gcongr
    _ = 2 ^ (2 * r) * θ := by
        rw [hn, Nat.add_sub_cancel]; ring

/-- Power mean inequality for an even exponent `n + 1`. -/
theorem ap_pow_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) (n : ℕ) (hn : Even (n + 1)) :
    (∑ i ∈ s, f i) ^ (n + 1) ≤ (s.card : ℝ) ^ n * ∑ i ∈ s, f i ^ (n + 1) := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs; simp
  have hc : (0 : ℝ) < (s.card : ℝ) ^ n := by
    have : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    positivity
  have h1 := pow_sum_div_card_le_sum_pow (s := s) (f := fun i => |f i|)
    (fun i _ => abs_nonneg _) n
  rw [div_le_iff₀ hc] at h1
  simp only [hn.pow_abs] at h1
  calc (∑ i ∈ s, f i) ^ (n + 1) = |∑ i ∈ s, f i| ^ (n + 1) := (hn.pow_abs _).symm
    _ ≤ (∑ i ∈ s, |f i|) ^ (n + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) _
    _ ≤ (∑ i ∈ s, f i ^ (n + 1)) * (s.card : ℝ) ^ n := h1
    _ = _ := mul_comm _ _

/-- `2 r ≤ 4 ^ r`. -/
theorem ap_two_mul_le_four_pow (r : ℕ) : (2 * r : ℝ) ≤ 4 ^ r := by
  have h : 2 * r ≤ 4 ^ r := by
    induction r with
    | zero => simp
    | succ k ih =>
      have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ]; omega
  exact_mod_cast h

/-- Steps 4–5: two good shifts of the same centre give an `L^∞` almost-period. -/
theorem ap_shift_bound (A₁ A₂ S : Finset G) (ε₁ : ℝ) (m r : ℕ) (b : Fin m → G) (t t' : G)
    (hA₂ : A₂.Nonempty) (hS : (S.card : ℝ) ≤ 4 ^ r * A₁.card) (hr : 1 ≤ r) (hε₁ : 0 < ε₁)
    (hm0 : 0 < m) (hm : 768 * (r : ℝ) ≤ ε₁ ^ 2 * m)
    (ht : ∑ y : G, ((∑ i, ind S (y + t - b i)) / m -
        (∑ a ∈ A₂, ind S (y - a)) / A₂.card) ^ (2 * r) ≤ 2 * (r * (12 * r / m) ^ r * S.card))
    (ht' : ∑ y : G, ((∑ i, ind S (y + t' - b i)) / m -
        (∑ a ∈ A₂, ind S (y - a)) / A₂.card) ^ (2 * r) ≤ 2 * (r * (12 * r / m) ^ r * S.card))
    (x : G) :
    |(∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x + t - t')) -
        ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x)| ≤ ε₁ * A₁.card * A₂.card := by
  have hA₂0 : (A₂.card : ℝ) ≠ 0 := by exact_mod_cast hA₂.card_pos.ne'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨g, hg⟩ : ∃ g : G → ℝ, g = fun y => (∑ a ∈ A₂, ind S (y - a)) / (A₂.card : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : G → ℝ, β = fun y => (∑ i, ind S (y - b i)) / (m : ℝ) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 2 * (r * (12 * r / m) ^ r * S.card) := ⟨_, rfl⟩
  rw [← hθ] at ht ht'
  have ht1 : ∑ y : G, (β (y + t) - g y) ^ (2 * r) ≤ θ := by rw [hβ, hg]; exact ht
  have ht1' : ∑ y : G, (β (y + t') - g y) ^ (2 * r) ≤ θ := by rw [hβ, hg]; exact ht'
  have htri := ap_triangle g β t t' r θ hr ht1 ht1'
  -- the double sum in terms of `g`
  have hΨ : ∀ z : G, ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + z) =
      A₂.card * ∑ a₁ ∈ A₁, g (a₁ + z) := by
    intro z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a₁ _
    rw [hg]
    simp only
    rw [mul_div_cancel₀ _ hA₂0]
    apply Finset.sum_congr rfl
    intro a₂ _
    congr 1; abel
  have hD : (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x + t - t')) -
      ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x) =
      A₂.card * ∑ a₁ ∈ A₁, (g (a₁ + x + t - t') - g (a₁ + x)) := by
    have e1 : ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x + t - t') =
        ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + (x + t - t')) := by
      apply Finset.sum_congr rfl; intro a₁ _
      apply Finset.sum_congr rfl; intro a₂ _
      congr 1; abel
    rw [e1, hΨ, hΨ, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro a₁ _
    congr 2; abel
  obtain ⟨n, hn⟩ : ∃ n, 2 * r = n + 1 := ⟨2 * r - 1, by omega⟩
  have hev : Even (n + 1) := by rw [← hn]; exact even_two_mul r
  -- power mean, then extend the sum to all of `G`
  have hpm : (∑ a₁ ∈ A₁, (g (a₁ + x + t - t') - g (a₁ + x))) ^ (n + 1) ≤
      (A₁.card : ℝ) ^ n * (2 ^ (2 * r) * θ) := by
    have h1 := ap_pow_sum_le A₁ (fun a₁ => g (a₁ + x + t - t') - g (a₁ + x)) n hev
    have h2 : ∑ a₁ ∈ A₁, (g (a₁ + x + t - t') - g (a₁ + x)) ^ (n + 1) ≤
        ∑ y : G, (g (y + t - t') - g y) ^ (2 * r) := by
      rw [← Equiv.sum_comp (Equiv.addRight x) (fun y => (g (y + t - t') - g y) ^ (2 * r))]
      simp only [Equiv.coe_addRight, hn]
      exact Finset.sum_le_univ_sum_of_nonneg (fun a₁ => hev.pow_nonneg _)
    calc _ ≤ (A₁.card : ℝ) ^ n * ∑ a₁ ∈ A₁, (g (a₁ + x + t - t') - g (a₁ + x)) ^ (n + 1) := h1
      _ ≤ (A₁.card : ℝ) ^ n * (2 ^ (2 * r) * θ) := by
          gcongr
          exact h2.trans htri
  -- the numerical part
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (12 * r / m) ^ r := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨f, hf⟩ : ∃ f : ℝ, f = 4 ^ r := ⟨_, rfl⟩
  have hf0 : 0 < f := by rw [hf]; positivity
  have h2f : (2 : ℝ) ^ (2 * r) = f := by rw [hf, pow_mul]; norm_num
  have h2r : (2 * r : ℝ) ≤ f := by rw [hf]; exact ap_two_mul_le_four_pow r
  have hfc : f * f * f * c ≤ ε₁ ^ (2 * r) := by
    have e : f * f * f * c = (768 * r / m) ^ r := by
      rw [hf, hc, ← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    rw [e, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [div_le_iff₀ hmR]; exact hm
  rw [← hf] at hS
  rw [← hc] at hθ
  have hA₁0 : (0 : ℝ) ≤ A₁.card := Nat.cast_nonneg _
  have hθle : θ ≤ f * c * (f * A₁.card) := by
    rw [hθ]
    calc 2 * (r * c * S.card) = (2 * r) * c * S.card := by ring
      _ ≤ f * c * (f * A₁.card) := by gcongr
  have hpow : ((A₂.card : ℝ) * ∑ a₁ ∈ A₁, (g (a₁ + x + t - t') - g (a₁ + x))) ^ (2 * r) ≤
      (ε₁ * A₁.card * A₂.card) ^ (2 * r) := by
    have hA₂p : (0 : ℝ) ≤ (A₂.card : ℝ) ^ (n + 1) := by positivity
    have hA₁p : (0 : ℝ) ≤ (A₁.card : ℝ) ^ n := by positivity
    rw [hn, mul_pow]
    calc (A₂.card : ℝ) ^ (n + 1) *
          (∑ a₁ ∈ A₁, (g (a₁ + x + t - t') - g (a₁ + x))) ^ (n + 1)
        ≤ (A₂.card : ℝ) ^ (n + 1) * ((A₁.card : ℝ) ^ n * (2 ^ (2 * r) * θ)) := by gcongr
      _ ≤ (A₂.card : ℝ) ^ (n + 1) * ((A₁.card : ℝ) ^ n * (f * (f * c * (f * A₁.card)))) := by
          rw [h2f]; gcongr
      _ = (A₂.card : ℝ) ^ (n + 1) * (A₁.card : ℝ) ^ (n + 1) * (f * f * f * c) := by ring
      _ ≤ (A₂.card : ℝ) ^ (n + 1) * (A₁.card : ℝ) ^ (n + 1) * ε₁ ^ (2 * r) := by gcongr
      _ = (ε₁ * A₁.card * A₂.card) ^ (n + 1) := by rw [hn]; ring
  rw [hD]
  have hev2 : Even (2 * r) := even_two_mul r
  rw [← hev2.pow_abs] at hpow
  exact le_of_pow_le_pow_left₀ (by omega) (by positivity) hpow

/-- L12. Croot–Sisask almost-periodicity, `L^∞` form for indicator functions. -/
theorem almost_periodic (A₁ A₂ S Bt : Finset G) (K ε₁ : ℝ) (m r : ℕ) (hA₂ : A₂.Nonempty)
    (hBt : Bt.Nonempty) (hK : ((A₂ + Bt).card : ℝ) ≤ K * A₂.card)
    (hS : (S.card : ℝ) ≤ 4 ^ r * A₁.card) (hr : 1 ≤ r) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1)
    (hm : 768 * (r : ℝ) ≤ ε₁ ^ 2 * m) :
    ∃ X : Finset G, X ⊆ Bt ∧ (Bt.card : ℝ) ≤ 2 * K ^ m * X.card ∧
      ∀ t ∈ X, ∀ t' ∈ X, ∀ x : G,
        |(∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x + t - t')) -
            ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x)| ≤ ε₁ * A₁.card * A₂.card := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hε2 : ε₁ ^ 2 ≤ 1 := by nlinarith
  have hrm : r ≤ m := by
    have h1 : ε₁ ^ 2 * m ≤ 1 * m := mul_le_mul_of_nonneg_right hε2 hmR
    have : (r : ℝ) ≤ m := by linarith
    exact_mod_cast this
  have hm0 : 0 < m := by omega
  obtain ⟨b, X, hXB, hcard, hgood⟩ := ap_exists_good A₂ S Bt K m r hA₂ hBt hK hr hrm
  refine ⟨X, hXB, hcard, fun t ht t' ht' x => ?_⟩
  exact ap_shift_bound A₁ A₂ S ε₁ m r b t t' hA₂ hS hr hε₁ hm0 hm (hgood t ht) (hgood t' ht') x

/-! ### Part `LocalChangPoly` -/

/- ## Helpers kept from the first version of L13 -/

theorem lc_mem_bohr {Γ : Finset (AddChar G ℂ)} {ν : ℝ} {x : G} :
    x ∈ bohr Γ ν ↔ ∀ γ ∈ Γ, ‖1 - γ x‖ ≤ ν := by
  simp [bohr]

theorem lc_zero_mem_bohr (Γ : Finset (AddChar G ℂ)) {ν : ℝ} (hν : 0 ≤ ν) :
    (0 : G) ∈ bohr Γ ν := by
  rw [lc_mem_bohr]
  intro γ _
  simpa [AddChar.map_zero_eq_one] using hν

theorem lc_norm_one_sub_conj (z : ℂ) : ‖1 - (starRingEnd ℂ) z‖ = ‖1 - z‖ := by
  have h : 1 - (starRingEnd ℂ) z = (starRingEnd ℂ) (1 - z) := by simp
  rw [h, Complex.norm_conj]

theorem lc_neg_mem_bohr {Γ : Finset (AddChar G ℂ)} {ν : ℝ} {t : G} (ht : t ∈ bohr Γ ν) :
    -t ∈ bohr Γ ν := by
  rw [lc_mem_bohr] at ht ⊢
  intro γ hγ
  rw [AddChar.map_neg_eq_conj, lc_norm_one_sub_conj]
  exact ht γ hγ

/-- A multiplicative unimodular function with large sum over `B` is nearly invariant under a shift
which nearly preserves `B`. -/
theorem lc_shift (ψ : G → ℂ) (hmul : ∀ x t, ψ (x + t) = ψ x * ψ t) (hn : ∀ x, ‖ψ x‖ ≤ 1)
    (B : Finset G) (t : G) :
    ‖ψ t - 1‖ * ‖∑ x ∈ B, ψ x‖ ≤
      ((B.filter fun x => x + t ∉ B).card : ℝ) + ((B.filter fun x => x + -t ∉ B).card : ℝ) := by
  have h1 : (ψ t - 1) * ∑ x ∈ B, ψ x = ∑ x ∈ B, ψ (x + t) - ∑ x ∈ B, ψ x := by
    simp only [hmul, ← Finset.sum_mul]; ring
  have h2 : ∑ x ∈ B, ψ (x + t) = ∑ x ∈ B.filter (fun x => x + t ∈ B), ψ (x + t) +
      ∑ x ∈ B.filter (fun x => x + t ∉ B), ψ (x + t) :=
    (Finset.sum_filter_add_sum_filter_not B _ _).symm
  have h3 : ∑ x ∈ B, ψ x = ∑ x ∈ B.filter (fun x => x + -t ∈ B), ψ x +
      ∑ x ∈ B.filter (fun x => x + -t ∉ B), ψ x :=
    (Finset.sum_filter_add_sum_filter_not B _ _).symm
  have h4 : ∑ x ∈ B.filter (fun x => x + t ∈ B), ψ (x + t) =
      ∑ x ∈ B.filter (fun x => x + -t ∈ B), ψ x := by
    refine Finset.sum_nbij' (fun x => x + t) (fun x => x + -t) ?_ ?_ ?_ ?_ ?_
    · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.2, by simpa using ha.1⟩
    · intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.2, by simpa using ha.1⟩
    · intro a _; simp
    · intro a _; simp
    · intro a _; rfl
  have h5 : ∀ a b c : ℂ, a + b - (a + c) = b - c := by intros; ring
  rw [← norm_mul, h1, h2, h3, h4, h5]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le_of_le _ (fun b _ => hn (b + t))).trans ?_
    simp
  · refine (norm_sum_le_of_le _ (fun b _ => hn b)).trans ?_
    simp

/-- Convexity of `exp`: `exp (t y) ≤ cosh t + y sinh t` for `|y| ≤ 1`. -/
theorem lc_exp_le (t y : ℝ) (hy : |y| ≤ 1) :
    Real.exp (t * y) ≤ Real.cosh t + Real.sinh t * y := by
  have hy' := abs_le.mp hy
  have h := convexOn_exp.2 (Set.mem_univ t) (Set.mem_univ (-t))
    (by linarith : (0 : ℝ) ≤ (1 + y) / 2) (by linarith : (0 : ℝ) ≤ (1 - y) / 2) (by ring)
  simp only [smul_eq_mul] at h
  have h2 : (1 + y) / 2 * t + (1 - y) / 2 * -t = t * y := by ring
  rw [h2] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  calc Real.exp (t * y) ≤ (1 + y) / 2 * Real.exp t + (1 - y) / 2 * Real.exp (-t) := h
    _ = (Real.exp t + Real.exp (-t)) / 2 + (Real.exp t - Real.exp (-t)) / 2 * y := by ring

/-- Every complex number can be rotated onto the non-negative real axis. -/
theorem lc_exists_unit (z : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · have hz' : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    refine ⟨(starRingEnd ℂ) z / ‖z‖, ?_, ?_⟩
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm]
      exact div_self (norm_ne_zero_iff.mpr hz)
    · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hz']
      ring


/- ## Helpers for L13' (prefix `lp_`) -/

/-- The Riesz product `∏_{l ∈ Λ} (1 + Re (ω l · l x))` (real valued, never expanded). -/
def lp_rz (ω : AddChar G ℂ → ℂ) (Λ : Finset (AddChar G ℂ)) (x : G) : ℝ :=
  ∏ l ∈ Λ, (1 + (ω l * l x).re)

theorem lp_re_le (ω : AddChar G ℂ → ℂ) (l : AddChar G ℂ) (hl : ‖ω l‖ ≤ 1 / 2) (x : G) :
    |(ω l * l x).re| ≤ 1 / 2 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, AddChar.norm_apply, mul_one]
  exact hl

theorem lp_factor_ge (ω : AddChar G ℂ → ℂ) (l : AddChar G ℂ) (hl : ‖ω l‖ ≤ 1 / 2) (x : G) :
    1 / 2 ≤ 1 + (ω l * l x).re := by
  have := abs_le.mp (lp_re_le ω l hl x)
  linarith

theorem lp_rz_pos (ω : AddChar G ℂ → ℂ) (Λ : Finset (AddChar G ℂ))
    (hω : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2) (x : G) : 0 < lp_rz ω Λ x := by
  unfold lp_rz
  exact Finset.prod_pos fun l hl => by linarith [lp_factor_ge ω l (hω l hl) x]

theorem lp_rz_empty (ω : AddChar G ℂ → ℂ) (x : G) : lp_rz ω ∅ x = 1 := by
  simp [lp_rz]

theorem lp_rz_insert (ω : AddChar G ℂ → ℂ) (Λ : Finset (AddChar G ℂ)) (γ : AddChar G ℂ)
    (hγ : γ ∉ Λ) (x : G) :
    lp_rz ω (insert γ Λ) x = lp_rz ω Λ x * (1 + (ω γ * γ x).re) := by
  unfold lp_rz
  rw [Finset.prod_insert hγ, mul_comm]

/-- One factor of the Riesz product moves by at most `a` times itself under a shift `t` with
`‖1 - l t‖ ≤ a`. -/
theorem lp_factor_shift (ω : AddChar G ℂ → ℂ) (l : AddChar G ℂ) (hl : ‖ω l‖ ≤ 1 / 2) (a : ℝ)
    (t : G) (ht : ‖1 - l t‖ ≤ a) (y : G) :
    |(1 + (ω l * l (y + t)).re) - (1 + (ω l * l y).re)| ≤ a * (1 + (ω l * l y).re) := by
  have h1 : (1 + (ω l * l (y + t)).re) - (1 + (ω l * l y).re) = (ω l * l y * (l t - 1)).re := by
    have h2 : ω l * l (y + t) = ω l * l y + ω l * l y * (l t - 1) := by
      rw [AddChar.map_add_eq_mul]; ring
    rw [h2, Complex.add_re]; ring
  have ha : 0 ≤ a := (norm_nonneg _).trans ht
  have h3 : |(ω l * l y * (l t - 1)).re| ≤ 1 / 2 * a := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, AddChar.norm_apply, mul_one, norm_sub_rev]
    exact mul_le_mul hl ht (norm_nonneg _) (by norm_num)
  have h4 := lp_factor_ge ω l hl y
  rw [h1]
  nlinarith

theorem lp_rz_shift_two (ω : AddChar G ℂ → ℂ) (Λ : Finset (AddChar G ℂ))
    (hω : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2) (a : ℝ) (ha1 : a ≤ 1) (t : G)
    (ht : ∀ l ∈ Λ, ‖1 - l t‖ ≤ a) (y : G) :
    (1 - a) ^ Λ.card * lp_rz ω Λ y ≤ lp_rz ω Λ (y + t) ∧
      lp_rz ω Λ (y + t) ≤ (1 + a) ^ Λ.card * lp_rz ω Λ y := by
  unfold lp_rz
  rw [← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  constructor
  · refine Finset.prod_le_prod (fun l hl => ?_) (fun l hl => ?_)
    · exact mul_nonneg (by linarith) (by linarith [lp_factor_ge ω l (hω l hl) y])
    · have := abs_le.mp (lp_factor_shift ω l (hω l hl) a t (ht l hl) y)
      linarith
  · refine Finset.prod_le_prod (fun l hl => ?_) (fun l hl => ?_)
    · linarith [lp_factor_ge ω l (hω l hl) (y + t)]
    · have := abs_le.mp (lp_factor_shift ω l (hω l hl) a t (ht l hl) y)
      linarith

/-- C.2: multiplicative near-invariance of the Riesz product under a narrow shift. -/
theorem lp_rz_shift (ω : AddChar G ℂ → ℂ) (Λ : Finset (AddChar G ℂ))
    (hω : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hka : (Λ.card : ℝ) * a ≤ 1 / 2) (t : G) (ht : ∀ l ∈ Λ, ‖1 - l t‖ ≤ a) (y : G) :
    |lp_rz ω Λ (y + t) - lp_rz ω Λ y| ≤ 2 * Λ.card * a * lp_rz ω Λ y := by
  obtain ⟨h1, h2⟩ := lp_rz_shift_two ω Λ hω a ha1 t ht y
  have hp := lp_rz_pos ω Λ hω y
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = Λ.card := ⟨_, rfl⟩
  rw [← hk] at h1 h2 hka ⊢
  have hY : 1 + (k : ℝ) * (-a) ≤ (1 + -a) ^ k := one_add_mul_le_pow (by linarith) k
  have hXY : (1 + a) ^ k * (1 - a) ^ k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by nlinarith) (by nlinarith)
  have hX0 : 0 ≤ (1 + a) ^ k := pow_nonneg (by linarith) k
  have hX : (1 + a) ^ k ≤ 1 + 2 * k * a := by
    have hY' : 1 - k * a ≤ (1 - a) ^ k := by
      have : (1 : ℝ) + -a = 1 - a := by ring
      rw [this] at hY; linarith
    have hka0 : 0 ≤ (k : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha0
    nlinarith
  have hY'' : 1 - k * a ≤ (1 - a) ^ k := by
    have : (1 : ℝ) + -a = 1 - a := by ring
    rw [this] at hY; linarith
  have hka0 : 0 ≤ (k : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha0
  rw [abs_le]
  constructor <;> nlinarith

theorem lp_shift_sum_eq (f : G → ℝ) (B' : Finset G) (t : G) :
    ∑ y ∈ B', f (y + t) = ∑ x ∈ B'.image (· + t), f x := by
  rw [Finset.sum_image]
  intro x _ y _ h
  simpa using h

/-- C.1, lower half. -/
theorem lp_shift_sum_ge (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (A B' : Finset G) (t : G)
    (h : ∀ x ∈ A, x - t ∈ B') : ∑ x ∈ A, f x ≤ ∑ y ∈ B', f (y + t) := by
  rw [lp_shift_sum_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hf x)
  rw [Finset.mem_image]
  exact ⟨x - t, h x hx, by simp⟩

/-- C.1, upper half. -/
theorem lp_shift_sum_le (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (A B' : Finset G) (t : G)
    (h : ∀ y ∈ B', y + t ∈ A) : ∑ y ∈ B', f (y + t) ≤ ∑ x ∈ A, f x := by
  rw [lp_shift_sum_eq]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) (fun x _ _ => hf x)
  rw [Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact h y hy

/-- C.1 combined with the annihilation inequality: `δ ∑ p(y+t) ≤ ∑ p(y+t) Re(ω γ γ(y+t))`. -/
theorem lp_C_one (Bj Bj1 B' : Finset G) (Λ : Finset (AddChar G ℂ)) (γ : AddChar G ℂ)
    (ω : AddChar G ℂ → ℂ) (hω : ∀ l ∈ insert γ Λ, ‖ω l‖ ≤ 1 / 2) (δ : ℝ) (hδ : 0 ≤ δ) (t : G)
    (h1 : ∀ x ∈ Bj, x - t ∈ B') (h2 : ∀ y ∈ B', y + t ∈ Bj1)
    (hann : (1 + δ) * ∑ x ∈ Bj1, lp_rz ω Λ x ≤
      ∑ x ∈ Bj, lp_rz ω Λ x * (1 + (ω γ * γ x).re)) :
    δ * ∑ y ∈ B', lp_rz ω Λ (y + t) ≤
      ∑ y ∈ B', lp_rz ω Λ (y + t) * (ω γ * γ (y + t)).re := by
  have hωΛ : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2 := fun l hl => hω l (Finset.mem_insert_of_mem hl)
  have hωγ : ‖ω γ‖ ≤ 1 / 2 := hω γ (Finset.mem_insert_self _ _)
  have hp : ∀ x, 0 ≤ lp_rz ω Λ x := fun x => (lp_rz_pos ω Λ hωΛ x).le
  have hq : ∀ x, 0 ≤ lp_rz ω Λ x * (1 + (ω γ * γ x).re) := fun x =>
    mul_nonneg (hp x) (by linarith [lp_factor_ge ω γ hωγ x])
  have hA := lp_shift_sum_ge _ hq Bj B' t h1
  have hB := lp_shift_sum_le _ hp Bj1 B' t h2
  have hsplit : ∑ y ∈ B', lp_rz ω Λ (y + t) * (1 + (ω γ * γ (y + t)).re) =
      ∑ y ∈ B', lp_rz ω Λ (y + t) + ∑ y ∈ B', lp_rz ω Λ (y + t) * (ω γ * γ (y + t)).re := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have h3 : (1 + δ) * ∑ y ∈ B', lp_rz ω Λ (y + t) ≤ (1 + δ) * ∑ x ∈ Bj1, lp_rz ω Λ x :=
    mul_le_mul_of_nonneg_left hB (by linarith)
  linarith

/-- Step C at one shift `t`. -/
theorem lp_C_point (Bj Bj1 B' : Finset G) (Λ : Finset (AddChar G ℂ)) (γ : AddChar G ℂ)
    (ω : AddChar G ℂ → ℂ) (hω : ∀ l ∈ insert γ Λ, ‖ω l‖ ≤ 1 / 2) (δ ε : ℝ) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (t : G) (h1 : ∀ x ∈ Bj, x - t ∈ B') (h2 : ∀ y ∈ B', y + t ∈ Bj1)
    (hinv : ∀ y, |lp_rz ω Λ (y + t) - lp_rz ω Λ y| ≤ ε * lp_rz ω Λ y)
    (hann : (1 + δ) * ∑ x ∈ Bj1, lp_rz ω Λ x ≤
      ∑ x ∈ Bj, lp_rz ω Λ x * (1 + (ω γ * γ x).re)) :
    (δ * (1 - ε) - ε / 2) * ∑ y ∈ B', lp_rz ω Λ y ≤
      (ω γ * γ t * ∑ y ∈ B', ((lp_rz ω Λ y : ℝ) : ℂ) * γ y).re := by
  have hωΛ : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2 := fun l hl => hω l (Finset.mem_insert_of_mem hl)
  have hωγ : ‖ω γ‖ ≤ 1 / 2 := hω γ (Finset.mem_insert_self _ _)
  have hC1 := lp_C_one Bj Bj1 B' Λ γ ω hω δ hδ t h1 h2 hann
  have hre : (ω γ * γ t * ∑ y ∈ B', ((lp_rz ω Λ y : ℝ) : ℂ) * γ y).re =
      ∑ y ∈ B', lp_rz ω Λ y * (ω γ * γ (y + t)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ω γ * γ t * (((lp_rz ω Λ y : ℝ) : ℂ) * γ y) =
        ((lp_rz ω Λ y : ℝ) : ℂ) * (ω γ * γ (y + t)) := by
      rw [AddChar.map_add_eq_mul]; ring
    rw [this, Complex.re_ofReal_mul]
  have hSr : ∑ y ∈ B', lp_rz ω Λ (y + t) * (ω γ * γ (y + t)).re ≤
      ∑ y ∈ B', lp_rz ω Λ y * (ω γ * γ (y + t)).re + ε / 2 * ∑ y ∈ B', lp_rz ω Λ y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    have hr := lp_re_le ω γ hωγ (y + t)
    have hd := hinv y
    have h4 : (lp_rz ω Λ (y + t) - lp_rz ω Λ y) * (ω γ * γ (y + t)).re ≤
        ε * lp_rz ω Λ y * (1 / 2) := by
      calc (lp_rz ω Λ (y + t) - lp_rz ω Λ y) * (ω γ * γ (y + t)).re
          ≤ |(lp_rz ω Λ (y + t) - lp_rz ω Λ y) * (ω γ * γ (y + t)).re| := le_abs_self _
        _ = |lp_rz ω Λ (y + t) - lp_rz ω Λ y| * |(ω γ * γ (y + t)).re| := abs_mul _ _
        _ ≤ ε * lp_rz ω Λ y * (1 / 2) :=
          mul_le_mul hd hr (abs_nonneg _) (mul_nonneg hε (lp_rz_pos ω Λ hωΛ y).le)
    nlinarith
  have hSp : (1 - ε) * ∑ y ∈ B', lp_rz ω Λ y ≤ ∑ y ∈ B', lp_rz ω Λ (y + t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have := abs_le.mp (hinv y)
    linarith
  rw [hre]
  have h5 : δ * ((1 - ε) * ∑ y ∈ B', lp_rz ω Λ y) ≤ δ * ∑ y ∈ B', lp_rz ω Λ (y + t) :=
    mul_le_mul_of_nonneg_left hSp hδ
  nlinarith

/-- Step C (general sets): a large Fourier coefficient of `γ` on `T`. -/
theorem lp_stepC (Bj Bj1 B' T : Finset G) (Λ : Finset (AddChar G ℂ)) (γ : AddChar G ℂ)
    (ω : AddChar G ℂ → ℂ) (hω : ∀ l ∈ insert γ Λ, ‖ω l‖ ≤ 1 / 2) (δ ε : ℝ) (hδ : 0 ≤ δ)
    (hε : 0 ≤ ε) (h1 : ∀ t ∈ T, ∀ x ∈ Bj, x - t ∈ B') (h2 : ∀ t ∈ T, ∀ y ∈ B', y + t ∈ Bj1)
    (hinv : ∀ t ∈ T, ∀ y, |lp_rz ω Λ (y + t) - lp_rz ω Λ y| ≤ ε * lp_rz ω Λ y)
    (hB' : B'.Nonempty)
    (hann : (1 + δ) * ∑ x ∈ Bj1, lp_rz ω Λ x ≤
      ∑ x ∈ Bj, lp_rz ω Λ x * (1 + (ω γ * γ x).re)) :
    (T.card : ℝ) * (2 * δ * (1 - ε) - ε) ≤ ‖∑ t ∈ T, γ t‖ := by
  have hωΛ : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2 := fun l hl => hω l (Finset.mem_insert_of_mem hl)
  have hωγ : ‖ω γ‖ ≤ 1 / 2 := hω γ (Finset.mem_insert_self _ _)
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ y ∈ B', lp_rz ω Λ y := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℂ, Z = ∑ y ∈ B', ((lp_rz ω Λ y : ℝ) : ℂ) * γ y := ⟨_, rfl⟩
  have hPpos : 0 < P := hP ▸ Finset.sum_pos (fun y _ => lp_rz_pos ω Λ hωΛ y) hB'
  have hZP : ‖Z‖ ≤ P := by
    rw [hZ, hP]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
    rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (lp_rz_pos ω Λ hωΛ y).le]
  have hpt : ∀ t ∈ T, (δ * (1 - ε) - ε / 2) * P ≤ (ω γ * γ t * Z).re := fun t ht => by
    rw [hP, hZ]
    exact lp_C_point Bj Bj1 B' Λ γ ω hω δ ε hδ hε t (h1 t ht) (h2 t ht) (hinv t ht) hann
  have hsum := Finset.card_nsmul_le_sum T _ _ hpt
  rw [nsmul_eq_mul, ← Complex.re_sum] at hsum
  have h3 : ∑ t ∈ T, ω γ * γ t * Z = ω γ * Z * ∑ t ∈ T, γ t := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h3] at hsum
  have h4 : (ω γ * Z * ∑ t ∈ T, γ t).re ≤ 1 / 2 * P * ‖∑ t ∈ T, γ t‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hωγ hZP (norm_nonneg _) (by norm_num))
      (norm_nonneg _)
  have h5 : ((T.card : ℝ) * (2 * δ * (1 - ε) - ε)) * P ≤ ‖∑ t ∈ T, γ t‖ * P := by
    nlinarith
  exact le_of_mul_le_mul_right h5 hPpos

/-- Step D: a large Fourier coefficient on a regular Bohr set forces near-invariance of `γ`
on a narrower Bohr set. -/
theorem lp_stepD (Γ' : Finset (AddChar G ℂ)) (νT κ δ : ℝ) (hνT : 0 ≤ νT) (hreg : Regular Γ' νT)
    (hκ0 : 0 ≤ κ) (hκ : 100 * (Γ'.card : ℝ) * κ ≤ 1) (γ : AddChar G ℂ)
    (hlarge : δ * (bohr Γ' νT).card ≤ ‖∑ t ∈ bohr Γ' νT, γ t‖) (s : G)
    (hs : s ∈ bohr Γ' (κ * νT)) :
    δ * ‖1 - γ s‖ ≤ 200 * Γ'.card * κ := by
  have h := lc_shift (fun x => γ x) (fun x t => AddChar.map_add_eq_mul γ x t)
    (fun x => (AddChar.norm_apply γ x).le) (bohr Γ' νT) s
  have h1 := regular_shift Γ' νT κ hνT hreg hκ0 hκ s hs
  have h2 := regular_shift Γ' νT κ hνT hreg hκ0 hκ (-s) (lc_neg_mem_bohr hs)
  have hT : (0 : ℝ) < (bohr Γ' νT).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨0, bb_zero_mem hνT⟩
  rw [norm_sub_rev] at h
  have h3 : ‖1 - γ s‖ * ‖∑ x ∈ bohr Γ' νT, γ x‖ ≤ 200 * Γ'.card * κ * (bohr Γ' νT).card := by
    linarith
  have h4 : ‖1 - γ s‖ * (δ * (bohr Γ' νT).card) ≤ ‖1 - γ s‖ * ‖∑ x ∈ bohr Γ' νT, γ x‖ :=
    mul_le_mul_of_nonneg_left hlarge (norm_nonneg _)
  have h5 : (δ * ‖1 - γ s‖) * (bohr Γ' νT).card ≤ (200 * Γ'.card * κ) * (bohr Γ' νT).card := by
    nlinarith
  exact le_of_mul_le_mul_right h5 hT

/-- `tanh (1/2) ≤ 1/2`. -/
theorem lp_tanh_half : Real.sinh (1 / 2) / Real.cosh (1 / 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]; norm_num
  have h3 := Real.exp_one_lt_d9
  have h4 := Real.exp_pos (1 / 2)
  have h5 := Real.exp_pos (-(1 / 2))
  have h6 : Real.exp (1 / 2) ≤ 3 * Real.exp (-(1 / 2)) := by nlinarith
  linarith

/-- Step A: a set of `M` large-spectrum characters whose Riesz products all have mass at most
`2 |B|` on `B` cannot exist. -/
theorem lp_stepA (B X : Finset G) (hXB : X ⊆ B) (hX : X.Nonempty) (τ : ℝ) (hτ : 0 < τ)
    (hXτ : τ * B.card ≤ X.card) (M : ℕ) (hM : 8 * Real.log (2 / τ) < M)
    (Λ : Finset (AddChar G ℂ)) (hΛ : ∀ γ ∈ Λ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖)
    (hscard : Λ.card = M)
    (hbd : ∀ ω : AddChar G ℂ → ℂ, (∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2) →
      ∑ x ∈ B, lp_rz ω Λ x ≤ 2 * B.card) : False := by
  have hBpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr (hX.mono hXB)
  choose cf hcf1 hcf2 using fun γ : AddChar G ℂ => lc_exists_unit (∑ x ∈ X, γ x)
  obtain ⟨g, hg⟩ : ∃ g : G → ℝ, g = fun x => ∑ i ∈ Λ, (cf i * i x).re := ⟨_, rfl⟩
  -- the sum of `g` over `X` is large
  have hgsum : (M : ℝ) * X.card / 2 ≤ ∑ x ∈ X, g x := by
    rw [hg]
    simp only
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ Λ, (X.card : ℝ) / 2 ≤ ∑ x ∈ X, (cf i * i x).re := by
      intro i hi
      rw [← Complex.re_sum, ← Finset.mul_sum, hcf2 i, Complex.ofReal_re]
      exact hΛ i hi
    have h2 := Finset.card_nsmul_le_sum Λ _ _ h1
    rw [nsmul_eq_mul, hscard] at h2
    linarith
  -- upper bound for the exponential sum over `B`, from the Riesz product
  have hup : ∑ x ∈ B, Real.exp (g x / 2) ≤ 2 * Real.exp (1 / 8) ^ M * B.card := by
    have hC : 0 < Real.cosh (1 / 2) := Real.cosh_pos _
    have hS : 0 ≤ Real.sinh (1 / 2) := Real.sinh_nonneg_iff.mpr (by norm_num)
    obtain ⟨th, hth⟩ : ∃ th : ℝ, th = Real.sinh (1 / 2) / Real.cosh (1 / 2) := ⟨_, rfl⟩
    have hth0 : 0 ≤ th := hth ▸ div_nonneg hS hC.le
    have hth1 : th ≤ 1 / 2 := hth ▸ lp_tanh_half
    have hthC : th * Real.cosh (1 / 2) = Real.sinh (1 / 2) := by
      rw [hth]; field_simp
    have hω : ∀ l ∈ Λ, ‖((th : ℝ) : ℂ) * cf l‖ ≤ 1 / 2 := by
      intro l _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hth0, hcf1 l, mul_one]
      exact hth1
    have hpt : ∀ x, Real.exp (g x / 2) ≤
        ∏ i ∈ Λ, (Real.sinh (1 / 2) * (cf i * i x).re + Real.cosh (1 / 2)) := by
      intro x
      rw [hg]
      simp only
      rw [Finset.sum_div, Real.exp_sum]
      refine Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le) fun i _ => ?_
      have hre : |(cf i * i x).re| ≤ 1 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, hcf1 i, AddChar.norm_apply, mul_one]
      have h1 := lc_exp_le (1 / 2) _ hre
      have h2 : (cf i * i x).re / 2 = 1 / 2 * (cf i * i x).re := by ring
      rw [h2]
      linarith
    have hprod : ∀ x, ∏ i ∈ Λ, (Real.sinh (1 / 2) * (cf i * i x).re + Real.cosh (1 / 2)) =
        Real.cosh (1 / 2) ^ M * lp_rz (fun l => ((th : ℝ) : ℂ) * cf l) Λ x := by
      intro x
      unfold lp_rz
      rw [← hscard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_assoc, Complex.re_ofReal_mul, ← hthC]
      ring
    have hCE : Real.cosh (1 / 2) ≤ Real.exp (1 / 8) := by
      have := Real.cosh_le_exp_half_sq (1 / 2)
      norm_num at this ⊢
      exact this
    have h3 : Real.cosh (1 / 2) ^ M ≤ Real.exp (1 / 8) ^ M := pow_le_pow_left₀ hC.le hCE M
    have h4 := hbd _ hω
    calc ∑ x ∈ B, Real.exp (g x / 2)
        ≤ ∑ x ∈ B, Real.cosh (1 / 2) ^ M * lp_rz (fun l => ((th : ℝ) : ℂ) * cf l) Λ x :=
          Finset.sum_le_sum fun x _ => (hpt x).trans (hprod x).le
      _ = Real.cosh (1 / 2) ^ M * ∑ x ∈ B, lp_rz (fun l => ((th : ℝ) : ℂ) * cf l) Λ x := by
          rw [Finset.mul_sum]
      _ ≤ Real.cosh (1 / 2) ^ M * (2 * B.card) :=
          mul_le_mul_of_nonneg_left h4 (pow_nonneg hC.le _)
      _ ≤ Real.exp (1 / 8) ^ M * (2 * B.card) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 2 * Real.exp (1 / 8) ^ M * B.card := by ring
  -- lower bound for the exponential sum, from convexity
  have hlow : Real.exp (1 / 8) ^ M * (Real.exp (1 / 8) ^ M * X.card) ≤
      ∑ x ∈ B, Real.exp (g x / 2) := by
    have h1 : ∑ x ∈ X, Real.exp (g x / 2) ≤ ∑ x ∈ B, Real.exp (g x / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hXB fun _ _ _ => (Real.exp_pos _).le
    have h2 : ∀ x, Real.exp ((M : ℝ) / 4) * (g x / 2 - M / 4 + 1) ≤ Real.exp (g x / 2) := by
      intro x
      have h := Real.add_one_le_exp (g x / 2 - M / 4)
      calc Real.exp ((M : ℝ) / 4) * (g x / 2 - M / 4 + 1)
          ≤ Real.exp ((M : ℝ) / 4) * Real.exp (g x / 2 - M / 4) :=
            mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
        _ = Real.exp (g x / 2) := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp ((M : ℝ) / 4) * X.card ≤ ∑ x ∈ X, Real.exp (g x / 2) := by
      calc Real.exp ((M : ℝ) / 4) * X.card
          ≤ ∑ x ∈ X, Real.exp ((M : ℝ) / 4) * (g x / 2 - M / 4 + 1) := by
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div]
            simp only [Finset.sum_const, nsmul_eq_mul]
            linarith
        _ ≤ _ := Finset.sum_le_sum fun x _ => h2 x
    have h4 : Real.exp ((M : ℝ) / 4) = Real.exp (1 / 8) ^ M * Real.exp (1 / 8) ^ M := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
    rw [← mul_assoc, ← h4]
    linarith
  -- conclusion
  have hE : 0 < Real.exp (1 / 8) ^ M := by positivity
  have h1 : Real.exp (1 / 8) ^ M * X.card ≤ 2 * B.card := by
    refine le_of_mul_le_mul_left ?_ hE
    calc Real.exp (1 / 8) ^ M * (Real.exp (1 / 8) ^ M * X.card)
        ≤ 2 * Real.exp (1 / 8) ^ M * B.card := hlow.trans hup
      _ = Real.exp (1 / 8) ^ M * (2 * B.card) := by ring
  have h2 : Real.exp (1 / 8) ^ M * τ ≤ 2 := by
    refine le_of_mul_le_mul_right ?_ hBpos
    calc Real.exp (1 / 8) ^ M * τ * B.card = Real.exp (1 / 8) ^ M * (τ * B.card) := by ring
      _ ≤ Real.exp (1 / 8) ^ M * X.card := mul_le_mul_of_nonneg_left hXτ hE.le
      _ ≤ 2 * B.card := h1
  have h3 : Real.exp ((M : ℝ) / 8) ≤ 2 / τ := by
    rw [le_div_iff₀ hτ]
    have h4 : Real.exp ((M : ℝ) / 8) = Real.exp (1 / 8) ^ M := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [h4]; exact h2
  have h5 := Real.log_le_log (Real.exp_pos _) h3
  rw [Real.log_exp] at h5
  linarith

/-- The invariant of the chain: Riesz products over `Λ` gain at most `(1+δ)^i` along the tower. -/
def lp_Inv (Bt : ℕ → Finset G) (δ : ℝ) (M i : ℕ) (Λ : Finset (AddChar G ℂ)) : Prop :=
  ∀ ω : AddChar G ℂ → ℂ, (∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2) → ∀ j : ℕ, j + i ≤ M →
    ∑ x ∈ Bt j, lp_rz ω Λ x ≤ (1 + δ) ^ i * (Bt (j + i)).card

/-- `γ` is annihilated by `Λ`: adding `γ` to the Riesz product beats the tower growth once. -/
def lp_Ann (Bt : ℕ → Finset G) (δ : ℝ) (M : ℕ) (Λ : Finset (AddChar G ℂ))
    (γ : AddChar G ℂ) : Prop :=
  ∃ ω : AddChar G ℂ → ℂ, (∀ l ∈ insert γ Λ, ‖ω l‖ ≤ 1 / 2) ∧ ∃ j : ℕ, j < M ∧
    (1 + δ) * ∑ x ∈ Bt (j + 1), lp_rz ω Λ x ≤ ∑ x ∈ Bt j, lp_rz ω Λ x * (1 + (ω γ * γ x).re)

/-- Step B: the chain. -/
theorem lp_chain (Bt : ℕ → Finset G) (δ : ℝ) (hδ : 0 ≤ δ) (M : ℕ) (P : AddChar G ℂ → Prop)
    (hA : ∀ Λ : Finset (AddChar G ℂ), (∀ l ∈ Λ, P l) → Λ.card = M → lp_Inv Bt δ M M Λ → False) :
    ∃ Λ : Finset (AddChar G ℂ), (∀ l ∈ Λ, P l) ∧ Λ.card < M ∧
      ∀ γ, P γ → γ ∉ Λ → lp_Ann Bt δ M Λ γ := by
  by_contra hcon
  push Not at hcon
  have key : ∀ i : ℕ, i ≤ M →
      ∃ Λ : Finset (AddChar G ℂ), (∀ l ∈ Λ, P l) ∧ Λ.card = i ∧ lp_Inv Bt δ M i Λ := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨∅, by simp, by simp, ?_⟩
      intro ω _ j _
      simp [lp_rz_empty]
    | succ i ih =>
      intro hi
      obtain ⟨Λ, hP, hc, hinv⟩ := ih (by omega)
      obtain ⟨γ, hγP, hγΛ, hnot⟩ := hcon Λ hP (by omega)
      refine ⟨insert γ Λ, ?_, ?_, ?_⟩
      · intro l hl
        rcases Finset.mem_insert.mp hl with h | h
        · exact h ▸ hγP
        · exact hP l h
      · rw [Finset.card_insert_of_notMem hγΛ, hc]
      · intro ω hω j hj
        have hωΛ : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2 := fun l hl => hω l (Finset.mem_insert_of_mem hl)
        have h1 : ∑ x ∈ Bt j, lp_rz ω (insert γ Λ) x =
            ∑ x ∈ Bt j, lp_rz ω Λ x * (1 + (ω γ * γ x).re) :=
          Finset.sum_congr rfl fun x _ => lp_rz_insert ω Λ γ hγΛ x
        have h2 : ∑ x ∈ Bt j, lp_rz ω Λ x * (1 + (ω γ * γ x).re) <
            (1 + δ) * ∑ x ∈ Bt (j + 1), lp_rz ω Λ x :=
          lt_of_not_ge fun h => hnot ⟨ω, hω, j, by omega, h⟩
        have h3 := hinv ω hωΛ (j + 1) (by omega)
        have h4 : j + 1 + i = j + (i + 1) := by omega
        rw [h4] at h3
        rw [h1, pow_succ]
        calc ∑ x ∈ Bt j, lp_rz ω Λ x * (1 + (ω γ * γ x).re)
            ≤ (1 + δ) * ∑ x ∈ Bt (j + 1), lp_rz ω Λ x := h2.le
          _ ≤ (1 + δ) * ((1 + δ) ^ i * (Bt (j + (i + 1))).card) :=
            mul_le_mul_of_nonneg_left h3 (by linarith)
          _ = (1 + δ) ^ i * (1 + δ) * (Bt (j + (i + 1))).card := by ring
  obtain ⟨Λ, hP, hc, hinv⟩ := key M le_rfl
  exact hA Λ hP hc hinv

/-- `(1 + 1/(4M))^M ≤ 4/3`. -/
theorem lp_pow_le (M : ℕ) (hM : 1 ≤ M) : (1 + 1 / (4 * (M : ℝ))) ^ M ≤ 4 / 3 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : 1 + 1 / (4 * (M : ℝ)) ≤ Real.exp (1 / (4 * M)) := by
    have := Real.add_one_le_exp (1 / (4 * (M : ℝ))); linarith
  have h2 : (1 + 1 / (4 * (M : ℝ))) ^ M ≤ Real.exp (1 / (4 * M)) ^ M :=
    pow_le_pow_left₀ (by positivity) h1 M
  have h3 : Real.exp (1 / (4 * (M : ℝ))) ^ M = Real.exp (1 / 4) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  have h4 := Real.add_one_le_exp (-(1 / 4 : ℝ))
  have h5 : Real.exp (1 / 4) * Real.exp (-(1 / 4)) = 1 := by rw [← Real.exp_add]; norm_num
  have h6 := Real.exp_pos (1 / 4)
  rw [h3] at h2
  nlinarith

/-- From the invariant at `i = M` and the regularity of `B`: every Riesz product over `Λ` has mass at
most `2 |B|` on `B`. -/
theorem lp_inv_bound (Γ : Finset (AddChar G ℂ)) (ν η δ : ℝ) (D M : ℕ) (hν : 0 < ν)
    (hreg : Regular Γ ν) (hΓ : Γ.card ≤ D) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hη : η = 1 / (200 * D * M)) (hδ : δ = 1 / (4 * M)) (Λ : Finset (AddChar G ℂ))
    (hinv : lp_Inv (fun j : ℕ => bohr Γ ((1 + (j : ℝ) * η) * ν)) δ M M Λ) :
    ∀ ω : AddChar G ℂ → ℂ, (∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2) →
      ∑ x ∈ bohr Γ ν, lp_rz ω Λ x ≤ 2 * (bohr Γ ν).card := by
  intro ω hω
  have h := hinv ω hω 0 (by omega)
  simp only [Nat.cast_zero, zero_mul, add_zero, one_mul, zero_add] at h
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hΓ' : (Γ.card : ℝ) ≤ D := by exact_mod_cast hΓ
  have hκ0 : 0 ≤ (M : ℝ) * η := by rw [hη]; positivity
  have hκ1 : 100 * (Γ.card : ℝ) * (M * η) ≤ 1 / 2 := by
    have e : 100 * (Γ.card : ℝ) * (M * η) = Γ.card / (2 * D) := by
      rw [hη]; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)]
    linarith
  have h2 := hreg (M * η) hκ0 (by linarith)
  have h3 : (1 + δ) ^ M ≤ 4 / 3 := hδ ▸ lp_pow_le M hM
  have hB0 : (0 : ℝ) ≤ (bohr Γ ν).card := Nat.cast_nonneg _
  have h4 : ((bohr Γ ((1 + M * η) * ν)).card : ℝ) ≤ 3 / 2 * (bohr Γ ν).card := by nlinarith
  have h5 : (0 : ℝ) ≤ (bohr Γ ((1 + M * η) * ν)).card := Nat.cast_nonneg _
  calc ∑ x ∈ bohr Γ ν, lp_rz ω Λ x ≤ (1 + δ) ^ M * (bohr Γ ((1 + M * η) * ν)).card := h
    _ ≤ 4 / 3 * (3 / 2 * (bohr Γ ν).card) := mul_le_mul h3 h4 h5 (by norm_num)
    _ = 2 * (bohr Γ ν).card := by ring

theorem lp_bohr_union_left {Γ Λ : Finset (AddChar G ℂ)} {ν : ℝ} {t : G}
    (ht : t ∈ bohr (Γ ∪ Λ) ν) : t ∈ bohr Γ ν := by
  rw [bb_mem_bohr] at ht ⊢
  exact fun γ hγ => ht γ (Finset.mem_union_left _ hγ)

theorem lp_bohr_union_right {Γ Λ : Finset (AddChar G ℂ)} {ν : ℝ} {t : G}
    (ht : t ∈ bohr (Γ ∪ Λ) ν) : ∀ l ∈ Λ, ‖1 - l t‖ ≤ ν :=
  fun l hl => (bb_mem_bohr.mp ht) l (Finset.mem_union_right _ hl)

/-- Step C on Bohr sets: an annihilated `γ` has a large Fourier coefficient on the narrow Bohr set
`bohr (Γ ∪ Λ) νT`. -/
theorem lp_ann_large (Γ Λ : Finset (AddChar G ℂ)) (ν η νT : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (hη : 0 ≤ η) (hν : 0 < ν) (hνT0 : 0 ≤ νT) (hνT1 : νT ≤ η / 2 * ν)
    (hνT2 : νT ≤ 1 / (24 * (M : ℝ) ^ 2)) (hΛ : Λ.card ≤ M) (γ : AddChar G ℂ)
    (hann : lp_Ann (fun j : ℕ => bohr Γ ((1 + (j : ℝ) * η) * ν)) (1 / (4 * M)) M Λ γ) :
    1 / (4 * (M : ℝ)) * (bohr (Γ ∪ Λ) νT).card ≤ ‖∑ t ∈ bohr (Γ ∪ Λ) νT, γ t‖ := by
  obtain ⟨ω, hω, j, _, hineq⟩ := hann
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hΛ' : (Λ.card : ℝ) ≤ M := by exact_mod_cast hΛ
  have hωΛ : ∀ l ∈ Λ, ‖ω l‖ ≤ 1 / 2 := fun l hl => hω l (Finset.mem_insert_of_mem hl)
  have hT : ∀ t ∈ bohr (Γ ∪ Λ) νT, t ∈ bohr Γ (η / 2 * ν) := fun t ht =>
    bb_mono hνT1 (lp_bohr_union_left ht)
  have hkν : (Λ.card : ℝ) * νT ≤ 1 / (24 * M) := by
    have e : (M : ℝ) * (1 / (24 * (M : ℝ) ^ 2)) = 1 / (24 * M) := by field_simp
    rw [← e]
    exact mul_le_mul hΛ' hνT2 hνT0 (Nat.cast_nonneg _)
  have hνT1' : νT ≤ 1 := by
    refine hνT2.trans ?_
    rw [div_le_one (by positivity)]
    nlinarith
  have h24 : 1 / (24 * (M : ℝ)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hinv : ∀ t ∈ bohr (Γ ∪ Λ) νT, ∀ y,
      |lp_rz ω Λ (y + t) - lp_rz ω Λ y| ≤ 1 / (12 * M) * lp_rz ω Λ y := by
    intro t ht y
    refine (lp_rz_shift ω Λ hωΛ νT hνT0 hνT1' (hkν.trans h24) t
      (lp_bohr_union_right ht) y).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (lp_rz_pos ω Λ hωΛ y).le
    have e : (1 : ℝ) / (12 * M) = 2 * (1 / (24 * M)) := by field_simp; ring
    rw [e, mul_assoc]
    linarith
  have hc := lp_stepC (bohr Γ ((1 + (j : ℝ) * η) * ν))
    (bohr Γ ((1 + ((j + 1 : ℕ) : ℝ) * η) * ν))
    (bohr Γ ((1 + (j : ℝ) * η) * ν + η / 2 * ν)) (bohr (Γ ∪ Λ) νT) Λ γ ω hω
    (1 / (4 * M)) (1 / (12 * M)) (by positivity) (by positivity)
    (fun t ht x hx => bb_sub_mem hx (hT t ht))
    (fun t ht y hy => bb_mono (le_of_eq (by push_cast; ring)) (bb_add_mem hy (hT t ht)))
    hinv ⟨0, bb_zero_mem (by have := Nat.cast_nonneg (α := ℝ) j; positivity)⟩ hineq
  have key : 2 * (1 / (4 * (M : ℝ))) * (1 - 1 / (12 * M)) - 1 / (12 * M) - 1 / (4 * M) =
      (4 * M - 1) / (24 * M ^ 2) := by
    field_simp; ring
  have hkey : 0 ≤ (4 * (M : ℝ) - 1) / (24 * M ^ 2) := div_nonneg (by linarith) (by positivity)
  have h1 : 1 / (4 * (M : ℝ)) * (bohr (Γ ∪ Λ) νT).card ≤
      ((bohr (Γ ∪ Λ) νT).card : ℝ) * (2 * (1 / (4 * M)) * (1 - 1 / (12 * M)) - 1 / (12 * M)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  exact h1.trans hc

/-- Width arithmetic for the assembly. -/
theorem lp_width_lower (ν ν₁ ρ₁ ρ₂ ν₀ κ : ℝ) (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hν : 0 < ν)
    (hν₁ : 0 < ν₁) (hρ₁ : 1 / 2 ≤ ρ₁) (hρ₂ : 1 / 2 ≤ ρ₂)
    (hν₀ : ν / (400 * (D : ℝ) * (M : ℝ) ^ 2) ≤ ν₀)
    (hκ : ν₁ / (1600 * (D : ℝ) * (M : ℝ) ^ 2) ≤ κ) :
    ν₁ / (2560000 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) * ν ≤ ρ₂ * (κ * (ρ₁ * ν₀)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ν₁ / (2560000 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) * ν =
      1 / 2 * (ν₁ / (1600 * (D : ℝ) * (M : ℝ) ^ 2) * (1 / 2 * (ν / (400 * (D : ℝ) * (M : ℝ) ^ 2)))) := by
    field_simp; ring
  rw [e]
  have a0 : 0 ≤ ν / (400 * (D : ℝ) * (M : ℝ) ^ 2) := div_nonneg hν.le (by positivity)
  have b0 : 0 ≤ ν₁ / (1600 * (D : ℝ) * (M : ℝ) ^ 2) := div_nonneg hν₁.le (by positivity)
  exact mul_le_mul hρ₂ (mul_le_mul hκ (mul_le_mul hρ₁ hν₀ a0 (by linarith))
    (mul_nonneg (by norm_num) a0) (b0.trans hκ)) (mul_nonneg b0 (mul_nonneg (by norm_num) a0))
    (by linarith)

/-- Width arithmetic: the first regularisation width is not too small. -/
theorem lp_nu0_ge (ν η νL : ℝ) (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hν : 0 < ν) (hν2 : ν ≤ 2)
    (hη : η = 1 / (200 * D * M)) (hνL : νL = 1 / (24 * (M : ℝ) ^ 2)) :
    ν / (400 * (D : ℝ) * (M : ℝ) ^ 2) ≤ min (η / 2 * ν) νL := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  refine le_min ?_ ?_
  · have e : η / 2 * ν = ν / (400 * D * M) := by rw [hη]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_left hν.le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hM' (by positivity : (0 : ℝ) ≤ 400 * D * M)])
  · rw [hνL, div_le_div_iff₀ (by positivity) (by positivity)]
    have hM2 : (0 : ℝ) < (M : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hν2 hM2.le, mul_le_mul_of_nonneg_right hD' hM2.le]

/-- Width arithmetic: `κ'' ≥ ν₁ / (1600 D M²)`. -/
theorem lp_kappa_ge (ν₁ : ℝ) (D M : ℕ) (hD : 1 ≤ D) (hM : 1 ≤ M) (hν₁ : 0 < ν₁) :
    ν₁ / (1600 * (D : ℝ) * (M : ℝ) ^ 2) ≤ ν₁ / (800 * M * (D + M)) := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hDM : (D : ℝ) + M ≤ 2 * D * M := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hD') (sub_nonneg.mpr hM')]
  exact div_le_div_of_nonneg_left hν₁.le (by positivity) (by nlinarith)

/-- L13'. Chang's lemma relative to a regular Bohr set, with polynomial loss in the width:
the large spectrum of a dense subset `X` of a regular Bohr set `bohr Γ ν` is annihilated, up to `ν₁`,
by a regular Bohr set of rank less than `|Γ| + M` and width at least `ν₁ ν / (2560000 D² M⁴)`. -/
theorem local_chang_poly (Γ : Finset (AddChar G ℂ)) (ν ν₁ τ : ℝ) (D M : ℕ) (hν : 0 < ν)
    (hν2 : ν ≤ 2) (hreg : Regular Γ ν) (hΓ : Γ.card ≤ D) (hD : 1 ≤ D) (X : Finset G)
    (hX : X ⊆ bohr Γ ν) (hτ : 0 < τ) (hXτ : τ * (bohr Γ ν).card ≤ X.card)
    (hM : 8 * Real.log (2 / τ) < M) (hν₁0 : 0 < ν₁) (hν₁ : ν₁ ≤ 1) :
    ∃ (Λ : Finset (AddChar G ℂ)) (ν₅ : ℝ), Λ.card < M ∧
      ν₁ / (2560000 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) * ν ≤ ν₅ ∧ ν₅ ≤ ν ∧ Regular (Γ ∪ Λ) ν₅ ∧
      ∀ γ : AddChar G ℂ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖ →
        ∀ t ∈ bohr (Γ ∪ Λ) ν₅, ‖1 - γ t‖ ≤ ν₁ := by
  -- basic facts
  have h0B : (0 : G) ∈ bohr Γ ν := bb_zero_mem hν.le
  have hBpos : (0 : ℝ) < (bohr Γ ν).card := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0B⟩
  have hXpos : (0 : ℝ) < X.card := lt_of_lt_of_le (mul_pos hτ hBpos) hXτ
  have hXne : X.Nonempty := Finset.card_pos.mp (by exact_mod_cast hXpos)
  have hXB : (X.card : ℝ) ≤ (bohr Γ ν).card := by exact_mod_cast Finset.card_le_card hX
  have hτ1 : τ ≤ 1 :=
    le_of_mul_le_mul_right (by linarith : τ * (bohr Γ ν).card ≤ 1 * (bohr Γ ν).card) hBpos
  have hlog : 0 < Real.log (2 / τ) := Real.log_pos (by rw [lt_div_iff₀ hτ]; linarith)
  have hM0 : (0 : ℝ) < M := by linarith
  have hM1 : 1 ≤ M := by
    have : 0 < M := by exact_mod_cast hM0
    omega
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  -- the chain
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = 1 / (200 * D * M) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by linarith) hM'
  obtain ⟨Λ, -, hΛcard, hAnn⟩ := lp_chain (fun j : ℕ => bohr Γ ((1 + (j : ℝ) * η) * ν))
    (1 / (4 * M)) (by positivity) M (fun γ => (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖)
    (fun Λ hP hc hinv => lp_stepA (bohr Γ ν) X hX hXne τ hτ hXτ M hM Λ hP hc
      (lp_inv_bound Γ ν η (1 / (4 * M)) D M hν hreg hΓ hD hM1 hη rfl Λ hinv))
  -- the widths
  obtain ⟨νL, hνL⟩ : ∃ x : ℝ, x = 1 / (24 * (M : ℝ) ^ 2) := ⟨_, rfl⟩
  have hνL0 : 0 < νL := by rw [hνL]; positivity
  have hνL1 : νL ≤ 1 := by
    rw [hνL, div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hM')
  obtain ⟨ν₀, hν₀⟩ : ∃ x : ℝ, x = min (η / 2 * ν) νL := ⟨_, rfl⟩
  have hν₀0 : 0 < ν₀ := by rw [hν₀]; exact lt_min (by positivity) hνL0
  have hν₀a : ν₀ ≤ η / 2 * ν := hν₀ ▸ min_le_left _ _
  have hν₀b : ν₀ ≤ νL := hν₀ ▸ min_le_right _ _
  obtain ⟨ρ₁, hρ₁a, hρ₁b, hreg1⟩ := exists_regular (Γ ∪ Λ) ν₀ hν₀0
  obtain ⟨νT, hνT⟩ : ∃ x : ℝ, x = ρ₁ * ν₀ := ⟨_, rfl⟩
  rw [← hνT] at hreg1
  have hνT0 : 0 < νT := by rw [hνT]; exact mul_pos (by linarith) hν₀0
  have hνTν₀ : νT ≤ ν₀ := by rw [hνT]; exact mul_le_of_le_one_left hν₀0.le hρ₁b
  have hDMpos : (0 : ℝ) < D + M := by positivity
  obtain ⟨κ, hκ⟩ : ∃ x : ℝ, x = ν₁ / (800 * M * (D + M)) := ⟨_, rfl⟩
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ ν₁ := by
    rw [hκ]
    refine div_le_self hν₁0.le ?_
    exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hκDM : ((D : ℝ) + M) * κ = ν₁ / (800 * M) := by
    rw [hκ]; field_simp
  obtain ⟨ρ₂, hρ₂a, hρ₂b, hreg2⟩ := exists_regular (Γ ∪ Λ) (κ * νT) (mul_pos hκ0 hνT0)
  have h5le : ρ₂ * (κ * νT) ≤ κ * νT :=
    mul_le_of_le_one_left (mul_pos hκ0 hνT0).le hρ₂b
  refine ⟨Λ, ρ₂ * (κ * νT), hΛcard, ?_, ?_, hreg2, ?_⟩
  · -- lower bound on the width
    have hν₀ge : ν / (400 * (D : ℝ) * (M : ℝ) ^ 2) ≤ ν₀ :=
      hν₀ ▸ lp_nu0_ge ν η νL D M hD hM1 hν hν2 hη hνL
    have hκge : ν₁ / (1600 * (D : ℝ) * (M : ℝ) ^ 2) ≤ κ := hκ ▸ lp_kappa_ge ν₁ D M hD hM1 hν₁0
    have h := lp_width_lower ν ν₁ ρ₁ ρ₂ ν₀ κ D M hD hM1 hν hν₁0 hρ₁a hρ₂a hν₀ge hκge
    rw [hνT]
    exact h
  · -- upper bound on the width
    have hκle1 : κ ≤ 1 := hκ1.trans hν₁
    have h1 : κ * νT ≤ νT := mul_le_of_le_one_left hνT0.le hκle1
    have h2 : η / 2 * ν ≤ ν := mul_le_of_le_one_left hν.le (by linarith)
    linarith
  · -- annihilation of the large spectrum
    intro γ hγ t ht
    have ht' : t ∈ bohr (Γ ∪ Λ) (κ * νT) := bb_mono h5le ht
    by_cases hγΛ : γ ∈ Λ
    · have h1 := (bb_mem_bohr.mp ht') γ (Finset.mem_union_right _ hγΛ)
      have h2 : κ * νT ≤ κ := mul_le_of_le_one_right hκ0.le (by linarith)
      linarith
    · have hlarge := lp_ann_large Γ Λ ν η νT M hM1 hη0.le hν hνT0.le (by linarith)
        (by rw [← hνL]; linarith) hΛcard.le γ (hAnn γ hγ hγΛ)
      have hcardU : ((Γ ∪ Λ).card : ℝ) ≤ D + M := by
        have : (Γ ∪ Λ).card ≤ D + M := (Finset.card_union_le Γ Λ).trans (by omega)
        exact_mod_cast this
      have h100 : 100 * ((Γ ∪ Λ).card : ℝ) * κ ≤ 100 * ((D : ℝ) + M) * κ :=
        mul_le_mul_of_nonneg_right (by linarith) hκ0.le
      have hκU : 100 * ((Γ ∪ Λ).card : ℝ) * κ ≤ 1 := by
        refine h100.trans ?_
        rw [mul_assoc, hκDM]
        rw [show (100 : ℝ) * (ν₁ / (800 * M)) = ν₁ / (8 * M) by field_simp; ring,
          div_le_one (by positivity)]
        linarith
      have hd := lp_stepD (Γ ∪ Λ) νT κ (1 / (4 * M)) hνT0.le hreg1 hκ0.le hκU γ hlarge t ht'
      have h1 : 200 * ((Γ ∪ Λ).card : ℝ) * κ ≤ 1 / (4 * M) * ν₁ := by
        calc 200 * ((Γ ∪ Λ).card : ℝ) * κ ≤ 200 * ((D : ℝ) + M) * κ :=
              mul_le_mul_of_nonneg_right (by linarith) hκ0.le
          _ = 1 / (4 * M) * ν₁ := by rw [mul_assoc, hκDM]; field_simp; ring
      have h2 : 1 / (4 * (M : ℝ)) * ‖1 - γ t‖ ≤ 1 / (4 * M) * ν₁ := hd.trans h1
      exact le_of_mul_le_mul_left h2 (by positivity)

/-! ### Part `Bootstrap` -/


/-! ## Helpers for L14 -/

theorem bs_ind_nonneg (A : Finset G) (x : G) : 0 ≤ ind A x := by
  unfold ind; split_ifs <;> norm_num

theorem bs_dconv_nonneg (A : Finset G) (x : G) : 0 ≤ dconv (ind A) (ind A) x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (bs_ind_nonneg _ _) (bs_ind_nonneg _ _)

/-- Characters turn finite sums into products. -/
theorem bs_map_sum {ι : Type*} (γ : AddChar G ℂ) (s : Finset ι) (f : ι → G) :
    γ (∑ i ∈ s, f i) = ∏ i ∈ s, γ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, AddChar.map_add_eq_mul, ih]

/-- Normalised orthogonality. -/
theorem bs_orth (u : G) :
    (1 / (Fintype.card G : ℂ)) * ∑ γ : AddChar G ℂ, γ u = if u = 0 then 1 else 0 := by
  rw [AddChar.sum_apply_eq_ite]
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  split_ifs <;> simp [hN]

/-- `‖∑_{a∈A} γ (f a)‖ ≤ |A|`. -/
theorem bs_norm_sum_le (γ : AddChar G ℂ) (A : Finset G) (f : G → G) :
    ‖∑ a ∈ A, γ (f a)‖ ≤ A.card := by
  calc ‖∑ a ∈ A, γ (f a)‖ ≤ ∑ a ∈ A, ‖γ (f a)‖ := norm_sum_le _ _
    _ = A.card := by simp [AddChar.norm_apply]

/-- `‖∑_{a∈A} γ a‖ ≤ |A|`. -/
theorem bs_norm_hat_le (γ : AddChar G ℂ) (A : Finset G) :
    ‖∑ a ∈ A, γ a‖ ≤ A.card :=
  bs_norm_sum_le γ A id

/-- `dconv 1_A 1_A` as a double sum over `A`. -/
theorem bs_dconv_eq (A : Finset G) (y : G) :
    dconv (ind A) (ind A) y = ∑ a ∈ A, ∑ a' ∈ A, if y + a - a' = 0 then (1 : ℝ) else 0 := by
  have h1 : ∀ a, (∑ a' ∈ A, if y + a - a' = 0 then (1 : ℝ) else 0) = ind A (y + a) := by
    intro a
    simp_rw [sub_eq_zero]
    rw [Finset.sum_ite_eq]
    rfl
  simp_rw [h1]
  unfold dconv
  have h2 : ∀ y', ind A (y + y') * ind A y' = if y' ∈ A then ind A (y + y') else 0 := by
    intro y'
    unfold ind
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Fourier formula for `dconv 1_A 1_A`. -/
theorem bs_dconv_fourier (A : Finset G) (y : G) :
    ((dconv (ind A) (ind A) y : ℝ) : ℂ) =
      (1 / (Fintype.card G : ℂ)) * ∑ γ : AddChar G ℂ,
        γ y * ((‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) := by
  have hQ : ∀ γ : AddChar G ℂ, γ y * ((‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ A, ∑ a' ∈ A, γ (y + a - a') := by
    intro γ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      AddChar.map_neg_eq_conj, mul_assoc]
  simp_rw [hQ]
  rw [Finset.sum_comm, Finset.mul_sum, bs_dconv_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [bs_orth]
  split_ifs <;> simp

/-- Parseval for an indicator function. -/
theorem bs_parseval (A : Finset G) :
    ∑ γ : AddChar G ℂ, ‖∑ a ∈ A, γ a‖ ^ 2 = (Fintype.card G : ℝ) * A.card := by
  have h := bs_dconv_fourier A 0
  have h0 : dconv (ind A) (ind A) 0 = A.card := by
    rw [bs_dconv_eq]
    simp [sub_eq_zero]
  simp only [AddChar.map_zero_eq_one, one_mul, h0] at h
  have hN : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h2 : ((∑ γ : AddChar G ℂ, ‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) =
      ((Fintype.card G * A.card : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    push_cast at h ⊢
    rw [h]
    field_simp
  exact_mod_cast h2

/-- The sum over `T` factorises. -/
theorem bs_sum_pi (γ : AddChar G ℂ) (X : Finset G) (k : ℕ) :
    ∑ T ∈ Fintype.piFinset (fun _ : Fin k => X ×ˢ X), γ (∑ i, ((T i).1 - (T i).2)) =
      ((‖∑ x ∈ X, γ x‖ ^ 2 : ℝ) : ℂ) ^ k := by
  simp_rw [bs_map_sum]
  rw [← Finset.prod_univ_sum (fun _ : Fin k => X ×ˢ X) (fun _ p => γ (p.1 - p.2)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  rw [Finset.sum_product, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => ?_
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

/-- The norm of the `(T, a₁, a₂)` character sum. -/
theorem bs_norm_R (γ : AddChar G ℂ) (X A₁ A₂ : Finset G) (k : ℕ) :
    ‖∑ p ∈ Fintype.piFinset (fun _ : Fin k => X ×ˢ X) ×ˢ (A₁ ×ˢ A₂),
        γ (p.2.1 - p.2.2 + ∑ i, ((p.1 i).1 - (p.1 i).2))‖ ≤
      (‖∑ x ∈ X, γ x‖ ^ 2) ^ k * (A₁.card * A₂.card) := by
  have hfac : ∑ p ∈ Fintype.piFinset (fun _ : Fin k => X ×ˢ X) ×ˢ (A₁ ×ˢ A₂),
        γ (p.2.1 - p.2.2 + ∑ i, ((p.1 i).1 - (p.1 i).2)) =
      (∑ T ∈ Fintype.piFinset (fun _ : Fin k => X ×ˢ X), γ (∑ i, ((T i).1 - (T i).2))) *
        ((∑ a₁ ∈ A₁, γ a₁) * ∑ a₂ ∈ A₂, γ (-a₂)) := by
    rw [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  rw [hfac, bs_sum_pi, norm_mul, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have h1 := bs_norm_hat_le γ A₁
  have h2 := bs_norm_sum_le γ A₂ Neg.neg
  gcongr

/-- Fourier expansion of a sum of translates of `dconv 1_A 1_A`. -/
theorem bs_sum_fourier {ι : Type*} (A : Finset G) (s : Finset ι) (W : ι → G) (x : G) :
    ((∑ i ∈ s, dconv (ind A) (ind A) (x + W i) : ℝ) : ℂ) =
      (1 / (Fintype.card G : ℂ)) * ∑ γ : AddChar G ℂ,
        γ x * (((‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) * ∑ i ∈ s, γ (W i)) := by
  rw [Complex.ofReal_sum]
  simp_rw [bs_dconv_fourier, AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Averaging: `∑_{x∈B₅} F (x + w) ≤ |A| · max_z #{a ∈ A : a - z ∈ B₅}`. -/
theorem bs_avg (A B₅ : Finset G) (M : ℝ)
    (hM : ∀ z : G, ((A.filter fun a => a - z ∈ B₅).card : ℝ) ≤ M) (w : G) :
    ∑ x ∈ B₅, dconv (ind A) (ind A) (x + w) ≤ A.card * M := by
  have key : ∀ z : G, ∑ x ∈ B₅, ind A (x + z) = ((A.filter fun a => a - z ∈ B₅).card : ℝ) := by
    intro z
    have h1 : ∑ x ∈ B₅, ind A (x + z) = ((B₅.filter fun x => x + z ∈ A).card : ℝ) := by
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [h1]
    congr 1
    apply Finset.card_nbij' (fun x => x + z) (fun a => a - z)
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨hx.2, by simpa using hx.1⟩
    · intro a ha
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at ha ⊢
      exact ⟨ha.2, by simpa using ha.1⟩
    · intro x _
      simp
    · intro a _
      simp
  unfold dconv
  rw [Finset.sum_comm]
  calc ∑ y, ∑ x ∈ B₅, ind A (x + w + y) * ind A y
        = ∑ y, ind A y * ∑ x ∈ B₅, ind A (x + (w + y)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [add_assoc, mul_comm]
    _ ≤ ∑ y, ind A y * M :=
          Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_left ((key _).le.trans (hM _)) (bs_ind_nonneg _ _)
    _ = A.card * M := by
          rw [← Finset.sum_mul]
          congr 1
          simp [ind]

/-- Iterating the almost-period bound `k` times. -/
theorem bs_psi_iter (A₁ A₂ S X : Finset G) (ε₁ : ℝ)
    (hAP : ∀ t ∈ X, ∀ t' ∈ X, ∀ x : G,
        |(∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x + t - t')) -
            ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x)| ≤ ε₁ * A₁.card * A₂.card)
    (k : ℕ) (T : Fin k → G × G) (hT : ∀ i, T i ∈ X ×ˢ X) :
    (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂)) - k * ε₁ * A₁.card * A₂.card ≤
      ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + ∑ i, ((T i).1 - (T i).2)) := by
  have step : ∀ t ∈ X, ∀ t' ∈ X, ∀ x : G,
      (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x)) - ε₁ * A₁.card * A₂.card ≤
        ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + ((t - t') + x)) := by
    intro t ht t' ht' x
    have h := (abs_le.mp (hAP t ht t' ht' x)).1
    have e : ∀ a₁ a₂ : G, a₁ - a₂ + ((t - t') + x) = a₁ - a₂ + x + t - t' :=
      fun _ _ => by abel
    simp only [e]
    linarith
  have gen : ∀ s : Finset (Fin k),
      (∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂)) - s.card * ε₁ * A₁.card * A₂.card ≤
        ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + ∑ i ∈ s, ((T i).1 - (T i).2)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
      have hTj := Finset.mem_product.mp (hT j)
      have := step (T j).1 hTj.1 (T j).2 hTj.2 (∑ i ∈ s, ((T i).1 - (T i).2))
      push_cast
      linarith
  simpa using gen Finset.univ

/-- The elementary two-case bound behind step 3. -/
theorem bs_term_bound (u w ν₁ c : ℝ) (k : ℕ) (hu2 : u ≤ 2) (hw : 0 ≤ w)
    (hwc : w ≤ c) (hν₁ : 0 ≤ ν₁) (hspec : c / 2 ≤ w → u ≤ ν₁) :
    u * (w ^ 2) ^ k ≤ (ν₁ + 2 / 4 ^ k) * c ^ (2 * k) := by
  have hc : 0 ≤ c := hw.trans hwc
  have hck : 0 ≤ c ^ (2 * k) := by positivity
  have h4 : 0 ≤ 2 / (4 : ℝ) ^ k * c ^ (2 * k) := by positivity
  by_cases h : c / 2 ≤ w
  · have hu' := hspec h
    have hv : (w ^ 2) ^ k ≤ c ^ (2 * k) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hw hwc 2) k
    calc u * (w ^ 2) ^ k ≤ ν₁ * c ^ (2 * k) := mul_le_mul hu' hv (by positivity) hν₁
      _ ≤ (ν₁ + 2 / 4 ^ k) * c ^ (2 * k) := by rw [add_mul]; linarith
  · push Not at h
    have hv : (w ^ 2) ^ k ≤ c ^ (2 * k) / 4 ^ k := by
      have e : c ^ (2 * k) / (4 : ℝ) ^ k = (c ^ 2 / 4) ^ k := by
        rw [div_pow, pow_mul]
      rw [e]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
    calc u * (w ^ 2) ^ k ≤ 2 * (c ^ (2 * k) / 4 ^ k) :=
          mul_le_mul hu2 hv (by positivity) (by norm_num)
      _ = 2 / 4 ^ k * c ^ (2 * k) := by ring
      _ ≤ (ν₁ + 2 / 4 ^ k) * c ^ (2 * k) := by
          rw [add_mul]; linarith [mul_nonneg hν₁ hck]

/-! ## The bootstrapping step -/

/-- L14. Bootstrapping: almost-periods plus spectral control give a density increment. -/
theorem bootstrap (A A₁ A₂ S X B₅ : Finset G) (θ δ₀ ε₁ ν₁ : ℝ) (k : ℕ) (hθ : 0 ≤ θ)
    (hS : ∀ x ∈ S, θ ≤ dconv (ind A) (ind A) x) (hX : X.Nonempty) (hB₅ : B₅.Nonempty)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (h0 : (1 - δ₀) * A₁.card * A₂.card ≤ ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂))
    (hAP : ∀ t ∈ X, ∀ t' ∈ X, ∀ x : G,
        |(∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x + t - t')) -
            ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + x)| ≤ ε₁ * A₁.card * A₂.card)
    (hν₁ : 0 ≤ ν₁)
    (hspec : ∀ γ : AddChar G ℂ, (X.card : ℝ) / 2 ≤ ‖∑ x ∈ X, γ x‖ →
        ∀ t ∈ B₅, ‖1 - γ t‖ ≤ ν₁) :
    ∃ z : G, (B₅.card : ℝ) * (θ * (1 - δ₀ - k * ε₁) - A.card * (ν₁ + 2 / 4 ^ k)) ≤
      A.card * ((A.filter fun a => a - z ∈ B₅).card : ℝ) := by
  -- the maximiser
  obtain ⟨z, -, hz⟩ := Finset.exists_max_image univ
    (fun z => ((A.filter fun a => a - z ∈ B₅).card : ℝ)) univ_nonempty
  refine ⟨z, ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ((A.filter fun a => a - z ∈ B₅).card : ℝ) := ⟨_, rfl⟩
  rw [← hMdef]
  have hM : ∀ z' : G, ((A.filter fun a => a - z' ∈ B₅).card : ℝ) ≤ M :=
    fun z' => hMdef ▸ hz z' (mem_univ _)
  -- the index set, the shifts, and `H`
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Finset (Fin k → G × G),
      𝒯 = Fintype.piFinset (fun _ : Fin k => X ×ˢ X) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : (Fin k → G × G) × (G × G) → G,
      W = fun p => p.2.1 - p.2.2 + ∑ i, ((p.1 i).1 - (p.1 i).2) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : G → ℝ,
      H = fun x => ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), dconv (ind A) (ind A) (x + W p) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (X.card : ℝ) ^ (2 * k) * A₁.card * A₂.card := ⟨_, rfl⟩
  have h𝒯card : (𝒯.card : ℝ) = (X.card : ℝ) ^ (2 * k) := by
    rw [h𝒯, Fintype.card_piFinset]
    simp [card_product, pow_mul, sq]
  have hcard : ((𝒯 ×ˢ (A₁ ×ˢ A₂)).card : ℝ) = P := by
    rw [card_product, card_product, hP]
    push_cast
    rw [h𝒯card]
    ring
  have hPpos : 0 < P := by
    rw [hP]
    have := hX.card_pos
    have := hA₁.card_pos
    have := hA₂.card_pos
    positivity
  -- Step 1: `H 0` is large
  have hH0 : P * (θ * (1 - δ₀ - k * ε₁)) ≤ H 0 := by
    have hF : ∀ y, θ * ind S y ≤ dconv (ind A) (ind A) y := by
      intro y
      by_cases hy : y ∈ S
      · rw [show ind S y = 1 from if_pos hy, mul_one]; exact hS y hy
      · rw [show ind S y = 0 from if_neg hy, mul_zero]; exact bs_dconv_nonneg A y
    have hΨ : ∀ T ∈ 𝒯, (1 - δ₀ - k * ε₁) * A₁.card * A₂.card ≤
        ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + ∑ i, ((T i).1 - (T i).2)) := by
      intro T hT
      rw [h𝒯, Fintype.mem_piFinset] at hT
      have := bs_psi_iter A₁ A₂ S X ε₁ hAP k T hT
      linarith
    have hsum1 : ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), ind S (W p) =
        ∑ T ∈ 𝒯, ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + ∑ i, ((T i).1 - (T i).2)) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun T _ => ?_
      rw [Finset.sum_product]
      simp only [hW]
    have hsum2 : (𝒯.card : ℝ) * ((1 - δ₀ - k * ε₁) * A₁.card * A₂.card) ≤
        ∑ T ∈ 𝒯, ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂ + ∑ i, ((T i).1 - (T i).2)) := by
      have := Finset.card_nsmul_le_sum 𝒯 _ _ hΨ
      simpa [nsmul_eq_mul] using this
    have hP' : P = (𝒯.card : ℝ) * A₁.card * A₂.card := by rw [hP, h𝒯card]
    calc P * (θ * (1 - δ₀ - k * ε₁))
          = θ * ((𝒯.card : ℝ) * ((1 - δ₀ - k * ε₁) * A₁.card * A₂.card)) := by
            rw [hP']; ring
      _ ≤ θ * ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), ind S (W p) := by
          rw [hsum1]; exact mul_le_mul_of_nonneg_left hsum2 hθ
      _ = ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), θ * ind S (W p) := Finset.mul_sum _ _ _
      _ ≤ H 0 := by
          rw [hH]
          exact Finset.sum_le_sum fun p _ => by simpa using hF (W p)
  -- Step 3: `H` barely moves on `B₅`
  have hHx : ∀ x ∈ B₅, H 0 - P * (A.card * (ν₁ + 2 / 4 ^ k)) ≤ H x := by
    intro x hx
    have hN0 : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hHC : ∀ y, ((H y : ℝ) : ℂ) = (1 / (Fintype.card G : ℂ)) * ∑ γ : AddChar G ℂ,
        γ y * (((‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) * ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), γ (W p)) := by
      intro y
      rw [hH]
      exact bs_sum_fourier A _ W y
    have hdiff : ((H x - H 0 : ℝ) : ℂ) = (1 / (Fintype.card G : ℂ)) * ∑ γ : AddChar G ℂ,
        (γ x - 1) * (((‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) * ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), γ (W p)) := by
      rw [Complex.ofReal_sub, hHC x, hHC 0, ← mul_sub, ← Finset.sum_sub_distrib]
      simp only [AddChar.map_zero_eq_one, sub_mul, one_mul]
    have hbound : ∀ γ : AddChar G ℂ, ‖(γ x - 1) * (((‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) *
        ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), γ (W p))‖ ≤ (ν₁ + 2 / 4 ^ k) * P * ‖∑ a ∈ A, γ a‖ ^ 2 := by
      intro γ
      have hR : ‖∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), γ (W p)‖ ≤
          (‖∑ x ∈ X, γ x‖ ^ 2) ^ k * (A₁.card * A₂.card) := by
        rw [h𝒯, hW]; exact bs_norm_R γ X A₁ A₂ k
      have hu2 : ‖γ x - 1‖ ≤ 2 := by
        calc ‖γ x - 1‖ ≤ ‖γ x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [AddChar.norm_apply, norm_one]; norm_num
      have ht := bs_term_bound ‖γ x - 1‖ ‖∑ x ∈ X, γ x‖ ν₁ X.card k hu2 (norm_nonneg _)
        (bs_norm_hat_le γ X) hν₁ (fun h => by rw [norm_sub_rev]; exact hspec γ h x hx)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖γ x - 1‖ * (‖∑ a ∈ A, γ a‖ ^ 2 * ‖∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), γ (W p)‖)
            ≤ ‖γ x - 1‖ * (‖∑ a ∈ A, γ a‖ ^ 2 *
                ((‖∑ x ∈ X, γ x‖ ^ 2) ^ k * (A₁.card * A₂.card))) := by gcongr
        _ = (‖γ x - 1‖ * (‖∑ x ∈ X, γ x‖ ^ 2) ^ k) *
              (‖∑ a ∈ A, γ a‖ ^ 2 * (A₁.card * A₂.card)) := by ring
        _ ≤ ((ν₁ + 2 / 4 ^ k) * (X.card : ℝ) ^ (2 * k)) *
              (‖∑ a ∈ A, γ a‖ ^ 2 * (A₁.card * A₂.card)) := by gcongr
        _ = (ν₁ + 2 / 4 ^ k) * P * ‖∑ a ∈ A, γ a‖ ^ 2 := by rw [hP]; ring
    have habs : |H x - H 0| ≤ P * (A.card * (ν₁ + 2 / 4 ^ k)) := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff, norm_mul]
      have h1N : ‖(1 / (Fintype.card G : ℂ))‖ = 1 / (Fintype.card G : ℝ) := by simp
      rw [h1N]
      calc 1 / (Fintype.card G : ℝ) * ‖∑ γ : AddChar G ℂ, (γ x - 1) *
              (((‖∑ a ∈ A, γ a‖ ^ 2 : ℝ) : ℂ) * ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), γ (W p))‖
            ≤ 1 / (Fintype.card G : ℝ) *
                ∑ γ : AddChar G ℂ, (ν₁ + 2 / 4 ^ k) * P * ‖∑ a ∈ A, γ a‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                ((norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => hbound γ))
                (by positivity)
        _ = 1 / (Fintype.card G : ℝ) *
              ((ν₁ + 2 / 4 ^ k) * P * ((Fintype.card G : ℝ) * A.card)) := by
              rw [← Finset.mul_sum, bs_parseval]
        _ = (1 / (Fintype.card G : ℝ) * (Fintype.card G : ℝ)) *
              (P * (A.card * (ν₁ + 2 / 4 ^ k))) := by ring
        _ = P * (A.card * (ν₁ + 2 / 4 ^ k)) := by rw [one_div_mul_cancel hN0, one_mul]
    have := (abs_le.mp habs).1
    linarith
  -- Step 4: averaging
  have hsum : ∑ x ∈ B₅, H x ≤ P * (A.card * M) := by
    rw [hH]
    dsimp only
    rw [Finset.sum_comm]
    calc ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), ∑ x ∈ B₅, dconv (ind A) (ind A) (x + W p)
          ≤ ∑ p ∈ 𝒯 ×ˢ (A₁ ×ˢ A₂), (A.card * M : ℝ) :=
            Finset.sum_le_sum fun p _ => bs_avg A B₅ M hM (W p)
      _ = P * (A.card * M) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hlow : (B₅.card : ℝ) * (H 0 - P * (A.card * (ν₁ + 2 / 4 ^ k))) ≤ ∑ x ∈ B₅, H x := by
    have := Finset.card_nsmul_le_sum B₅ H _ hHx
    simpa [nsmul_eq_mul] using this
  have hB : (0 : ℝ) ≤ B₅.card := by positivity
  have key : P * (B₅.card * (θ * (1 - δ₀ - k * ε₁) - A.card * (ν₁ + 2 / 4 ^ k))) ≤
      P * (A.card * M) := by
    have h1 : (B₅.card : ℝ) * (P * (θ * (1 - δ₀ - k * ε₁)) - P * (A.card * (ν₁ + 2 / 4 ^ k))) ≤
        B₅.card * (H 0 - P * (A.card * (ν₁ + 2 / 4 ^ k))) :=
      mul_le_mul_of_nonneg_left (by linarith) hB
    calc P * (B₅.card * (θ * (1 - δ₀ - k * ε₁) - A.card * (ν₁ + 2 / 4 ^ k)))
          = (B₅.card : ℝ) * (P * (θ * (1 - δ₀ - k * ε₁)) -
              P * (A.card * (ν₁ + 2 / 4 ^ k))) := by ring
      _ ≤ _ := h1
      _ ≤ _ := hlow
      _ ≤ _ := hsum
  exact le_of_mul_le_mul_left key hPpos

/-! ### Part `Balance` -/
/- ## L8b: the balancing identity -/

/-- `dconv` of two indicators counts a filter. -/
theorem bal_dconv_ind (S T : Finset G) (x : G) :
    dconv (ind T) (ind S) x = ((S.filter fun y => y + x ∈ T).card : ℝ) := by
  simp only [dconv, ind, mul_ite, mul_one, mul_zero]
  rw [Finset.card_filter, Nat.cast_sum, ← Finset.sum_subset (Finset.subset_univ S) ?_]
  · refine Finset.sum_congr rfl fun y hy => ?_
    simp [hy, add_comm]
  · intro y _ hy
    simp [hy]

omit [DecidableEq G] in
/-- Swapping the two arguments of `dconv` negates the point. -/
theorem bal_dconv_swap (f g : G → ℝ) (x : G) : dconv f g x = dconv g f (-x) := by
  unfold dconv
  exact Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => by
    simp only [Equiv.coe_addLeft, neg_add_cancel_left]
    ring

/-- Bilinear expansion of `dconv` of `ind A - α ind B` with itself. -/
theorem bal_expand (A B : Finset G) (α : ℝ) (x : G) :
    dconv (fun y => ind A y - α * ind B y) (fun y => ind A y - α * ind B y) x =
      dconv (ind A) (ind A) x - α * dconv (ind A) (ind B) x - α * dconv (ind B) (ind A) x +
        α ^ 2 * dconv (ind B) (ind B) x := by
  simp only [dconv, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- For `S ⊆ bohr Γ ν` and a narrow shift `t`, almost all of `S` stays in `bohr Γ ν`. -/
theorem bal_shift (Γ : Finset (AddChar G ℂ)) (ν κ : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hκ1 : 100 * (Γ.card : ℝ) * κ ≤ 1) (S : Finset G) (hS : S ⊆ bohr Γ ν)
    (t : G) (ht : t ∈ bohr Γ (κ * ν)) :
    (S.card : ℝ) - 100 * Γ.card * κ * (bohr Γ ν).card ≤
        ((S.filter fun y => y + t ∈ bohr Γ ν).card : ℝ) ∧
      ((S.filter fun y => y + t ∈ bohr Γ ν).card : ℝ) ≤ S.card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun y => y + t ∈ bohr Γ ν)
  have hbad : (S.filter fun y => ¬ (y + t ∈ bohr Γ ν)) ⊆
      (bohr Γ ν).filter fun y => y + t ∉ bohr Γ ν :=
    Finset.filter_subset_filter _ hS
  have h1 := regular_shift Γ ν κ hν hreg hκ0 hκ1 t ht
  have h2 : ((S.filter fun y => ¬ (y + t ∈ bohr Γ ν)).card : ℝ) ≤
      (((bohr Γ ν).filter fun y => y + t ∉ bohr Γ ν).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hbad
  have h3 : ((S.filter fun y => y + t ∈ bohr Γ ν).card : ℝ) +
      ((S.filter fun y => ¬ (y + t ∈ bohr Γ ν)).card : ℝ) = S.card := by
    exact_mod_cast hsplit
  constructor
  · linarith
  · exact_mod_cast Finset.card_filter_le _ _

/-- L8b. Balancing identity for the difference convolution on a regular Bohr set. -/
theorem dconv_balance (Γ : Finset (AddChar G ℂ)) (ν κ α : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hκ0 : 0 ≤ κ) (hκ1 : 100 * (Γ.card : ℝ) * κ ≤ 1) (A : Finset G) (hA : A ⊆ bohr Γ ν)
    (hα : α * (bohr Γ ν).card = A.card) (hα0 : 0 ≤ α) (x : G) (hx : x ∈ bohr Γ (κ * ν)) :
    |dconv (ind A) (ind A) x - dconv (fun y => ind A y - α * ind (bohr Γ ν) y)
        (fun y => ind A y - α * ind (bohr Γ ν) y) x - α ^ 2 * (bohr Γ ν).card| ≤
      200 * α * Γ.card * κ * (bohr Γ ν).card := by
  have hxn : -x ∈ bohr Γ (κ * ν) := bb_neg_mem hx
  have e1 : dconv (ind A) (ind (bohr Γ ν)) x =
      ((A.filter fun y => y + -x ∈ bohr Γ ν).card : ℝ) := by
    rw [bal_dconv_swap, bal_dconv_ind]
  have e2 : dconv (ind (bohr Γ ν)) (ind A) x =
      ((A.filter fun y => y + x ∈ bohr Γ ν).card : ℝ) := bal_dconv_ind _ _ _
  have e3 : dconv (ind (bohr Γ ν)) (ind (bohr Γ ν)) x =
      (((bohr Γ ν).filter fun y => y + x ∈ bohr Γ ν).card : ℝ) := bal_dconv_ind _ _ _
  obtain ⟨l1, u1⟩ := bal_shift Γ ν κ hν hreg hκ0 hκ1 A hA (-x) hxn
  obtain ⟨l2, u2⟩ := bal_shift Γ ν κ hν hreg hκ0 hκ1 A hA x hx
  obtain ⟨l3, u3⟩ := bal_shift Γ ν κ hν hreg hκ0 hκ1 _ (subset_refl _) x hx
  have hb : 0 < ((bohr Γ ν).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨0, bb_zero_mem hν⟩
  have hAB : (A.card : ℝ) ≤ (bohr Γ ν).card := by exact_mod_cast Finset.card_le_card hA
  have hd : (0 : ℝ) ≤ Γ.card := Nat.cast_nonneg _
  rw [bal_expand, e1, e2, e3]
  generalize ((A.filter fun y => y + -x ∈ bohr Γ ν).card : ℝ) = c₁ at *
  generalize ((A.filter fun y => y + x ∈ bohr Γ ν).card : ℝ) = c₂ at *
  generalize (((bohr Γ ν).filter fun y => y + x ∈ bohr Γ ν).card : ℝ) = c₃ at *
  generalize dconv (ind A) (ind A) x = c₀
  generalize ((bohr Γ ν).card : ℝ) = b at *
  generalize (A.card : ℝ) = a at *
  generalize (Γ.card : ℝ) = d at *
  subst hα
  have hα1 : α ≤ 1 := by
    by_contra h
    nlinarith [not_le.mp h]
  obtain ⟨E, hE⟩ : ∃ E, E = 100 * d * κ * b := ⟨_, rfl⟩
  rw [← hE] at l1 l2 l3
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have m1 := mul_le_mul_of_nonneg_left l1 hα0
  have m2 := mul_le_mul_of_nonneg_left l2 hα0
  have m3 := mul_le_mul_of_nonneg_left u3 (sq_nonneg α)
  have n1 := mul_le_mul_of_nonneg_left u1 hα0
  have n2 := mul_le_mul_of_nonneg_left u2 hα0
  have n3 := mul_le_mul_of_nonneg_left l3 (sq_nonneg α)
  have hαE : α ^ 2 * E ≤ α * E := by nlinarith
  have hαE0 : 0 ≤ α * E := mul_nonneg hα0 hE0
  have hR : 200 * α * d * κ * b = 2 * (α * E) := by rw [hE]; ring
  rw [hR, abs_le]
  constructor
  · nlinarith
  · nlinarith

/-! ## Parameters of one step, as functions of `ℓ ≥ log (2 / α)` -/

/-- Upper bound for the exponent `p'` after unbalancing. -/
def Pp (ℓ : ℕ) : ℕ := 100000 * ℓ
/-- The moment `2r` of the almost-periodicity step. -/
def rp (ℓ : ℕ) : ℕ := 2 * Pp ℓ * ℓ + 2
/-- The number of convolution powers in the bootstrapping. -/
def kp (ℓ : ℕ) : ℕ := ℓ + 5
/-- The number of samples in the almost-periodicity step. -/
def mp (ℓ : ℕ) : ℕ := 768 * rp ℓ * (512 * kp ℓ) ^ 2
/-- The rank increase of one step. -/
def Mp (ℓ : ℕ) : ℕ := 8 * (2 + mp ℓ * (3 + 2 * Pp ℓ * ℓ)) + 1
/-- The number of steps. -/
def Jp (ℓ : ℕ) : ℕ := 4096 * ℓ
/-- The bound for the rank over the whole iteration. -/
def Dp (ℓ : ℕ) : ℕ := Jp ℓ * Mp ℓ + 1
/-- The width factor of the local Chang step: polynomial in the rank bound `D` and in `Mp ℓ`. -/
def Wp (ℓ D : ℕ) : ℝ := 3200 * (D : ℝ) * (Mp ℓ : ℝ) ^ 4
/-- The factor by which one step narrows the width. -/
def rhoStar (ℓ D : ℕ) (α₀ : ℝ) : ℝ :=
  α₀ ^ 2 / (17179869184000000000000000 * (D : ℝ) ^ 6 * Wp ℓ D)

theorem one_le_Wp (ℓ D : ℕ) (hD : 1 ≤ D) : 1 ≤ Wp ℓ D := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hM : (1 : ℝ) ≤ Mp ℓ := by
    have : 1 ≤ Mp ℓ := by unfold Mp; omega
    exact_mod_cast this
  have hM4 : (1 : ℝ) ≤ (Mp ℓ : ℝ) ^ 4 := one_le_pow₀ hM
  have h := mul_le_mul hD' hM4 (by norm_num) (by linarith)
  unfold Wp
  nlinarith

theorem Wp_pos (ℓ D : ℕ) (hD : 1 ≤ D) : 0 < Wp ℓ D := lt_of_lt_of_le one_pos (one_le_Wp ℓ D hD)

/-! ## Small helpers -/

theorem threeAPFree_image_sub (A : Finset G) (hfree : ThreeAPFree (A : Set G)) (x : G) :
    ThreeAPFree ((A.image fun a => a - x : Finset G) : Set G) := by
  intro a ha b hb c hc habc
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb hc
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  have h1 : a' + c' = (a' - x) + (c' - x) + (x + x) := by abel
  have h2 : a' + c' = b' + b' := by rw [h1, habc]; abel
  rw [hfree ha' hb' hc' h2]

theorem km_zero_mem_bohr (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (hν : 0 ≤ ν) : (0 : G) ∈ bohr Γ ν := by
  simp only [bohr, Finset.mem_filter, Finset.mem_univ, true_and]
  intro γ _
  simpa using hν

theorem km_card_bohr_pos (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (hν : 0 ≤ ν) :
    0 < ((bohr Γ ν).card : ℝ) := by
  exact_mod_cast Finset.card_pos.2 ⟨0, km_zero_mem_bohr Γ ν hν⟩

/-! ## The step, in four stages

Notation in the comments: `B = bohr Γ ν`, `μ = α² |B|`, `f = 1_A - α 1_B`, `F = 1_A ∘ 1_A`,
`w = (1_{B₃} ∗ 1_{B₄}) ∘ (1_{B₃} ∗ 1_{B₄})`. -/

/-! ### Part `Lift` -/
/-- In a 3AP-free set, `a + a` has exactly one representation as a sum of two elements. -/
theorem lf_conv_double (A : Finset G) (hfree : ThreeAPFree (A : Set G)) (a : G) (ha : a ∈ A) :
    conv (ind A) (ind A) (a + a) = 1 := by
  unfold conv
  rw [Finset.sum_eq_single a]
  · simp [ind, ha]
  · intro y _ hy
    by_cases h1 : y ∈ A
    · by_cases h2 : a + a - y ∈ A
      · exfalso
        apply hy
        exact hfree (Finset.mem_coe.2 h1) (Finset.mem_coe.2 ha) (Finset.mem_coe.2 h2) (by abel)
      · simp [ind, h2]
    · simp [ind, h1]
  · intro h
    exact absurd (Finset.mem_univ a) h

/-- Summing over the doubles of `A₂ ⊆ A` counts `A₂`. -/
theorem lf_sum_double (hG : Odd (Fintype.card G)) (A A₂ : Finset G)
    (hfree : ThreeAPFree (A : Set G)) (hA₂ : A₂ ⊆ A) :
    ∑ c ∈ A₂.image (fun x => x + x), conv (ind A) (ind A) c = A₂.card := by
  rw [Finset.sum_image (fun x _ y _ h => double_injective hG h)]
  rw [Finset.sum_congr rfl (fun a ha => lf_conv_double A hfree a (hA₂ ha))]
  simp

/-- Stage A: Hölder lifting plus 3AP-freeness. Either `A` is tiny (`α² |B| ≤ 2`) or `f ∗ f` has a large
`p`-th moment on `2 · B₂`. -/
theorem km_lift (hG : Odd (Fintype.card G)) (Γ : Finset (AddChar G ℂ)) (ν κ α : ℝ) (hν : 0 ≤ ν)
    (hreg : Regular Γ ν) (hκ0 : 0 ≤ κ) (A A₂ B₂ : Finset G) (hA : A ⊆ bohr Γ ν)
    (hfree : ThreeAPFree (A : Set G)) (hα : α * (bohr Γ ν).card = A.card) (hα0 : 0 < α)
    (hκ : 2400 * (Γ.card : ℝ) * κ ≤ α) (hA₂ : A₂ ⊆ A) (hA₂B : A₂ ⊆ B₂) (hA₂ne : A₂.Nonempty)
    (hB₂ : (B₂.image (fun x => x + x)) ⊆ bohr Γ (κ * ν)) (p : ℕ) (hp : 1 ≤ p) (hpe : Even p)
    (hγ : (2 / 3 : ℝ) ^ p * B₂.card ≤ A₂.card) :
    (A.card : ℝ) ^ 2 ≤ 2 * (bohr Γ ν).card ∨
    (B₂.card : ℝ) * (α ^ 2 * (bohr Γ ν).card / 4) ^ p ≤
      ∑ c ∈ B₂.image (fun x => x + x), conv (fun x => ind A x - α * ind (bohr Γ ν) x)
        (fun x => ind A x - α * ind (bohr Γ ν) x) c ^ p := by
  have hBpos : (0 : ℝ) < (bohr Γ ν).card := by
    exact_mod_cast Finset.card_pos.2 ⟨0, bb_zero_mem hν⟩
  have hAle : (A.card : ℝ) ≤ (bohr Γ ν).card := by exact_mod_cast Finset.card_le_card hA
  have hα1 : α ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  have hd : (0 : ℝ) ≤ Γ.card * κ := mul_nonneg (Nat.cast_nonneg _) hκ0
  have hinj := double_injective hG
  have hcardB : (B₂.image (fun x => x + x)).card = B₂.card :=
    Finset.card_image_of_injective _ hinj
  have hcardC : (A₂.image (fun x => x + x)).card = A₂.card :=
    Finset.card_image_of_injective _ hinj
  have hC' : A₂.image (fun x => x + x) ⊆ B₂.image (fun x => x + x) :=
    Finset.image_subset_image hA₂B
  have hT := lf_sum_double hG A A₂ hfree hA₂
  have hA₂pos : (0 : ℝ) < A₂.card := by exact_mod_cast Finset.card_pos.2 hA₂ne
  rcases holder_lift Γ ν κ (1 / 2) α hν hreg hκ0 (by norm_num) A (B₂.image (fun x => x + x))
      (A₂.image (fun x => x + x)) hA hα hα0 (by linarith) (by linarith) hB₂ hC' p hp
      (by rw [hcardB, hcardC]; exact hγ) with h | h
  · left
    rw [hT, hcardC] at h
    have h1 := (abs_le.1 h).1
    have h2 : α ^ 2 * (bohr Γ ν).card ≤ 2 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_lt_mul_of_pos_right hc hA₂pos]
    rw [← hα]
    nlinarith [mul_le_mul_of_nonneg_right h2 hBpos.le]
  · right
    rw [hcardB] at h
    have e : (1 / 2 : ℝ) / 2 * (α ^ 2 * (bohr Γ ν).card) = α ^ 2 * (bohr Γ ν).card / 4 := by ring
    rw [e] at h
    refine h.trans (le_of_eq ?_)
    exact Finset.sum_congr rfl (fun c _ => hpe.pow_abs _)

/-! ### Part `Unbal` -/
/- ## Helpers for `km_unbal` -/

omit [AddCommGroup G] [Fintype G] in
theorem ub_ind_nonneg (A : Finset G) (x : G) : 0 ≤ ind A x := by
  unfold ind
  split_ifs <;> norm_num

theorem ub_dconv_ind_nonneg (A : Finset G) (x : G) : 0 ≤ dconv (ind A) (ind A) x := by
  unfold dconv
  exact Finset.sum_nonneg fun y _ => mul_nonneg (ub_ind_nonneg A _) (ub_ind_nonneg A _)

omit [DecidableEq G] in
theorem ub_card_bohr_pos (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (hν : 0 ≤ ν) :
    0 < ((bohr Γ ν).card : ℝ) := by
  exact_mod_cast Finset.card_pos.2 ⟨0, bb_zero_mem hν⟩

omit [DecidableEq G] in
theorem ub_alpha_le_one (Γ : Finset (AddChar G ℂ)) (ν α : ℝ) (hν : 0 ≤ ν) (A : Finset G)
    (hA : A ⊆ bohr Γ ν) (hα : α * (bohr Γ ν).card = A.card) : α ≤ 1 := by
  have hB := ub_card_bohr_pos Γ ν hν
  have hAB : (A.card : ℝ) ≤ (bohr Γ ν).card := by exact_mod_cast Finset.card_le_card hA
  by_contra h
  rw [not_le] at h
  have : ((bohr Γ ν).card : ℝ) < α * (bohr Γ ν).card := by nlinarith
  linarith

/-- Step 1 arithmetic: from `conv_to_dconv` and the lifted moment to the `(1/8)^p` bound. -/
theorem ub_step1 (W S Bc T μ : ℝ) (p : ℕ) (hp : 1 ≤ p) (hW : 0 ≤ W) (hBc : 0 < Bc) (hμ : 0 ≤ μ)
    (hconv : W * T ≤ 2 * Bc * S) (hlift : Bc * (μ / 4) ^ p ≤ T) :
    (1 / 8 : ℝ) ^ p * W * μ ^ p ≤ S := by
  have h0 : W * (Bc * (μ / 4) ^ p) ≤ W * T := mul_le_mul_of_nonneg_left hlift hW
  have h1 : Bc * (W * (μ / 4) ^ p) ≤ Bc * (2 * S) := by nlinarith
  have h2 : W * (μ / 4) ^ p ≤ 2 * S := le_of_mul_le_mul_left h1 hBc
  have h4 : (μ / 4) ^ p = (1 / 4 : ℝ) ^ p * μ ^ p := by
    rw [← mul_pow]; ring_nf
  have h5 : (1 / 4 : ℝ) ^ p = 2 ^ p * (1 / 8) ^ p := by
    rw [← mul_pow]; norm_num
  have h6 : (2 : ℝ) ≤ 2 ^ p := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hp
  have h7 : 0 ≤ (1 / 8 : ℝ) ^ p * W * μ ^ p := by positivity
  have h8 : 2 * ((1 / 8 : ℝ) ^ p * W * μ ^ p) ≤ W * (μ / 4) ^ p := by
    rw [h4, h5]
    have : 2 * ((1 / 8 : ℝ) ^ p * W * μ ^ p) ≤ 2 ^ p * ((1 / 8 : ℝ) ^ p * W * μ ^ p) :=
      mul_le_mul_of_nonneg_right h6 h7
    calc 2 * ((1 / 8 : ℝ) ^ p * W * μ ^ p) ≤ 2 ^ p * ((1 / 8 : ℝ) ^ p * W * μ ^ p) := this
      _ = W * (2 ^ p * (1 / 8) ^ p * μ ^ p) := by ring
  linarith

/-- Stage B: from the lifted moment of `f ∗ f` to an unbalanced moment of `F = 1_A ∘ 1_A` against the
weight `w`. -/
theorem km_unbal (Γ Γ' : Finset (AddChar G ℂ)) (ν ν' κ κ' α : ℝ) (hν : 0 ≤ ν) (hreg : Regular Γ ν)
    (hν' : 0 ≤ ν') (hreg' : Regular Γ' ν') (hκ0 : 0 ≤ κ) (hκ'0 : 0 ≤ κ') (A : Finset G)
    (hA : A ⊆ bohr Γ ν) (hα : α * (bohr Γ ν).card = A.card) (hα0 : 0 < α)
    (hκ : 12800 * (Γ.card : ℝ) * κ ≤ α) (hκ' : 400 * (Γ'.card : ℝ) * κ' ≤ 1) (B₃ B₄ : Finset G)
    (hB₃ : B₃ ⊆ bohr Γ' (κ' * ν')) (hB₄ : B₄ ⊆ bohr Γ' (κ' * ν'))
    (hsupp : ∀ b₃ ∈ B₃, ∀ b₄ ∈ B₄, ∀ b₃' ∈ B₃, ∀ b₄' ∈ B₄, b₃ + b₄ - b₃' - b₄' ∈ bohr Γ (κ * ν))
    (p n : ℕ) (hp : 4 ≤ p) (hpe : Even p) (hn : (64 : ℝ) ≤ (1 + 1 / 80) ^ n)
    (hlift : ((bohr Γ' ν').card : ℝ) * (α ^ 2 * (bohr Γ ν).card / 4) ^ p ≤
      ∑ c ∈ bohr Γ' ν', conv (fun x => ind A x - α * ind (bohr Γ ν) x)
        (fun x => ind A x - α * ind (bohr Γ ν) x) c ^ p) :
    ∃ q : ℕ, (q = p ∨ q = p + 1) ∧
      (33 / 32 * (α ^ 2 * (bohr Γ ν).card)) ^ (2 * q * n) * ((B₃.card : ℝ) ^ 2 * B₄.card ^ 2) ≤
        ∑ x, dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x *
          dconv (ind A) (ind A) x ^ (2 * q * n) := by
  -- basic facts
  have hBpos : 0 < ((bohr Γ ν).card : ℝ) := ub_card_bohr_pos Γ ν hν
  have hB'pos : 0 < ((bohr Γ' ν').card : ℝ) := ub_card_bohr_pos Γ' ν' hν'
  have hα1 : α ≤ 1 := ub_alpha_le_one Γ ν α hν A hA hα
  have hΓκ : 0 ≤ (Γ.card : ℝ) * κ := mul_nonneg (Nat.cast_nonneg _) hκ0
  have hκ1 : 100 * (Γ.card : ℝ) * κ ≤ 1 := by nlinarith
  -- abbreviations
  obtain ⟨f, hf⟩ : ∃ f : G → ℝ, f = fun x => ind A x - α * ind (bohr Γ ν) x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : G → ℝ,
      w = dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = α ^ 2 * (bohr Γ ν).card := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (B₃.card : ℝ) ^ 2 * B₄.card ^ 2 := ⟨_, rfl⟩
  have hμpos : 0 < μ := by rw [hμ]; positivity
  rw [← hf, ← hμ] at hlift
  rw [← hμ, ← hW, ← hw]
  have hsumw : ∑ x, w x = W := by rw [hw, hW]; exact sum_weight B₃ B₄
  have hw0 : ∀ x, 0 ≤ w x := by intro x; rw [hw]; exact weight_nonneg B₃ B₄ x
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  -- step 1
  have hconv := conv_to_dconv Γ' ν' κ' hν' hreg' hκ'0 hκ' B₃ B₄ hB₃ hB₄ f p hpe
  rw [← hW, ← hw] at hconv
  have hstep1 : (1 / 8 : ℝ) ^ p * W * μ ^ p ≤ ∑ x, w x * dconv f f x ^ p :=
    ub_step1 W _ _ _ μ p (by omega) hW0 hB'pos hμpos.le hconv hlift
  -- step 2: the hypotheses of `unbalance`
  have hpos : ∀ k : ℕ, 0 ≤ ∑ x, w x * (dconv f f x / μ) ^ k := by
    intro k
    have hs := sum_dconv_pow (conv (ind B₃) (ind B₄)) f k
    rw [← hw] at hs
    have h0 : 0 ≤ ∑ x, w x * dconv f f x ^ k := by
      rw [hs]; exact Finset.sum_nonneg fun z _ => sq_nonneg _
    have h1 : ∑ x, w x * (dconv f f x / μ) ^ k = (∑ x, w x * dconv f f x ^ k) / μ ^ k := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [div_pow, mul_div_assoc]
    rw [h1]
    exact div_nonneg h0 (pow_pos hμpos k).le
  have he : ∀ x, w x ≠ 0 →
      |(dconv (ind A) (ind A) x - dconv f f x - μ) / μ| ≤ 1 / 8 / 8 := by
    intro x hx
    rw [hw] at hx
    obtain ⟨b₃, hb₃, b₄, hb₄, b₃', hb₃', b₄', hb₄', hxe⟩ := weight_support B₃ B₄ x hx
    have hxB : x ∈ bohr Γ (κ * ν) := by rw [hxe]; exact hsupp b₃ hb₃ b₄ hb₄ b₃' hb₃' b₄' hb₄'
    have hbal := dconv_balance Γ ν κ α hν hreg hκ0 hκ1 A hA hα hα0.le x hxB
    rw [← hf, ← hμ] at hbal
    rw [abs_div, abs_of_pos hμpos, div_le_iff₀ hμpos]
    have h1 : 200 * α * (Γ.card : ℝ) * κ * (bohr Γ ν).card ≤ 1 / 8 / 8 * μ := by
      rw [hμ]
      have h2 := mul_le_mul_of_nonneg_left hκ (le_of_lt (mul_pos hα0 hBpos))
      nlinarith
    linarith
  have hid : ∀ x, dconv f f x / μ + 1 + (dconv (ind A) (ind A) x - dconv f f x - μ) / μ =
      dconv (ind A) (ind A) x / μ := by
    intro x
    field_simp
    ring
  have hge : ∀ x, w x ≠ 0 →
      0 ≤ dconv f f x / μ + 1 + (dconv (ind A) (ind A) x - dconv f f x - μ) / μ := by
    intro x _
    rw [hid x]
    exact div_nonneg (ub_dconv_ind_nonneg A x) hμpos.le
  have hn' : 8 / (1 / 8 : ℝ) ≤ (1 + 1 / 8 / 10) ^ n := by
    have e1 : (8 : ℝ) / (1 / 8) = 64 := by norm_num
    have e2 : (1 : ℝ) + 1 / 8 / 10 = 1 + 1 / 80 := by norm_num
    rw [e1, e2]
    exact hn
  have hbig : (1 / 8 : ℝ) ^ p * ∑ x, w x ≤ ∑ x, w x * |dconv f f x / μ| ^ p := by
    have h1 : ∑ x, w x * |dconv f f x / μ| ^ p = (∑ x, w x * dconv f f x ^ p) / μ ^ p := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hpe.pow_abs, div_pow, mul_div_assoc]
    rw [h1, hsumw, le_div_iff₀ (pow_pos hμpos p)]
    exact hstep1
  obtain ⟨q, hq, hineq⟩ := unbalance w (fun x => dconv f f x / μ)
    (fun x => (dconv (ind A) (ind A) x - dconv f f x - μ) / μ) (1 / 8) p n hw0 hpos he hge
    (by norm_num) (by norm_num) hp hpe hn' hbig
  refine ⟨q, hq, ?_⟩
  -- step 3
  have hsum : ∑ x, w x * (dconv f f x / μ + 1 +
      (dconv (ind A) (ind A) x - dconv f f x - μ) / μ) ^ (2 * q * n) =
      (∑ x, w x * dconv (ind A) (ind A) x ^ (2 * q * n)) / μ ^ (2 * q * n) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hid x, div_pow, mul_div_assoc]
  rw [hsum, hsumw, le_div_iff₀ (pow_pos hμpos _)] at hineq
  have e3 : (1 : ℝ) + 1 / 8 / 4 = 33 / 32 := by norm_num
  rw [e3] at hineq
  calc (33 / 32 * μ) ^ (2 * q * n) * W = (33 / 32 : ℝ) ^ (2 * q * n) * W * μ ^ (2 * q * n) := by
        rw [mul_pow]; ring
    _ ≤ _ := hineq

/-! ### Part `SiftStage` -/
/- ## Stage C: sifting -/

/-- Stage C: sifting. A large moment of `F` against `w` gives dense `A₁ ⊆ B₃`, `A₂ ⊆ B₄ - u` on whose
difference set `F` is almost always at least `(65/64) μ`. -/
theorem km_sift (A B₃ B₄ : Finset G) (μ : ℝ) (hμ : 0 < μ) (p : ℕ) (hp : 1 ≤ p) (hB₃ : B₃.Nonempty)
    (hB₄ : B₄.Nonempty)
    (hmom : (33 / 32 * μ) ^ p * ((B₃.card : ℝ) ^ 2 * B₄.card ^ 2) ≤
      ∑ x, dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x * dconv (ind A) (ind A) x ^ p) :
    ∃ (u : G) (A₁ A₂ : Finset G), A₁ ⊆ B₃ ∧ A₂ ⊆ B₄.image (fun b => b - u) ∧
      (B₃.card : ℝ) * B₄.card * μ ^ (2 * p) ≤ 4 * (A.card : ℝ) ^ (2 * p) * A₁.card * A₂.card ∧
      (((A₁ ×ˢ A₂).filter fun q => dconv (ind A) (ind A) (q.1 - q.2) < 65 / 64 * μ).card : ℝ) ≤
        2 * (65 / 66 : ℝ) ^ p * A₁.card * A₂.card := by
  -- the moment `M₀` after averaging
  obtain ⟨u, hu⟩ := average_split B₃ B₄ (dconv (ind A) (ind A)) p hB₃ hB₄
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ,
      M₀ = ∑ b₃ ∈ B₃, ∑ b₄ ∈ B₄, dconv (ind A) (ind A) (b₃ - b₄ + u) ^ p := ⟨_, rfl⟩
  rw [← hM₀] at hu
  have h3 : (0 : ℝ) < B₃.card := by exact_mod_cast hB₃.card_pos
  have h4 : (0 : ℝ) < B₄.card := by exact_mod_cast hB₄.card_pos
  have h34 : (0 : ℝ) < (B₃.card : ℝ) * B₄.card := mul_pos h3 h4
  have hc0 : (0 : ℝ) < (33 / 32 * μ) ^ p := pow_pos (by positivity) p
  -- `(33/32 μ)^p |B₃| |B₄| ≤ M₀`
  have hlow : (33 / 32 * μ) ^ p * ((B₃.card : ℝ) * B₄.card) ≤ M₀ := by
    have h1 : (33 / 32 * μ) ^ p * ((B₃.card : ℝ) * B₄.card) * ((B₃.card : ℝ) * B₄.card) ≤
        M₀ * ((B₃.card : ℝ) * B₄.card) := by
      have := hmom.trans hu
      nlinarith
    exact le_of_mul_le_mul_right h1 h34
  have hM₀pos : 0 < M₀ := lt_of_lt_of_le (mul_pos hc0 h34) hlow
  -- the shifted set `B₂ = B₄ - u`
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : Finset G, B₂ = B₄.image (fun b => b - u) := ⟨_, rfl⟩
  have hinj : Function.Injective (fun b : G => b - u) := sub_left_injective
  have hB₂card : B₂.card = B₄.card := by
    rw [hB₂]; exact Finset.card_image_of_injective _ hinj
  have hsum : ∑ b₁ ∈ B₃, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p = M₀ := by
    rw [hM₀]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    rw [hB₂, Finset.sum_image fun x _ y _ h => hinj h]
    refine Finset.sum_congr rfl fun b₄ _ => ?_
    congr 2
    abel
  -- apply `sift`
  have hθ : (0 : ℝ) ≤ 65 / 64 * μ := by positivity
  have hθeq : (65 / 64 * μ) ^ p = (65 / 66 : ℝ) ^ p * (33 / 32 * μ) ^ p := by
    rw [← mul_pow]; congr 1; ring
  have hδ : (65 / 64 * μ) ^ p * B₃.card * B₂.card ≤
      (65 / 66 : ℝ) ^ p * ∑ b₁ ∈ B₃, ∑ b₂ ∈ B₂, dconv (ind A) (ind A) (b₁ - b₂) ^ p := by
    rw [hsum, hB₂card, hθeq, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  obtain ⟨A₁, A₂, hA₁, hA₂, hbig, hbad⟩ :=
    sift A B₃ B₂ p (65 / 64 * μ) ((65 / 66 : ℝ) ^ p) hθ hp (hsum ▸ hM₀pos) hδ
  rw [hsum, hB₂card] at hbig
  refine ⟨u, A₁, A₂, hA₁, hB₂ ▸ hA₂, ?_, hbad⟩
  -- the density bound
  have hμp : μ ^ p * ((B₃.card : ℝ) * B₄.card) ≤ M₀ := by
    refine le_trans ?_ hlow
    refine mul_le_mul_of_nonneg_right ?_ h34.le
    exact pow_le_pow_left₀ hμ.le (by linarith) p
  have hsq : (μ ^ p * ((B₃.card : ℝ) * B₄.card)) ^ 2 ≤ M₀ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hμp 2
  have key : ((B₃.card : ℝ) * B₄.card * μ ^ (2 * p)) * ((B₃.card : ℝ) * B₄.card) ≤
      (4 * (A.card : ℝ) ^ (2 * p) * A₁.card * A₂.card) * ((B₃.card : ℝ) * B₄.card) := by
    have e1 : ((B₃.card : ℝ) * B₄.card * μ ^ (2 * p)) * ((B₃.card : ℝ) * B₄.card) =
        (μ ^ p * ((B₃.card : ℝ) * B₄.card)) ^ 2 := by rw [pow_mul']; ring
    have e2 : (4 * (A.card : ℝ) ^ (2 * p) * A₁.card * A₂.card) * ((B₃.card : ℝ) * B₄.card) =
        4 * (A.card : ℝ) ^ (2 * p) * B₃.card * B₄.card * A₁.card * A₂.card := by ring
    rw [e1, e2]
    exact hsq.trans hbig
  exact le_of_mul_le_mul_right key h34

/-! ### Part `Boot` -/
/- ## Helpers for `km_boot` -/

omit [Fintype G] in
/-- Step 1: the good pairs, counted through the indicator of the good differences. -/
theorem bt_good_sum (A₁ A₂ : Finset G) (F : G → ℝ) (θ : ℝ) :
    ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind ((A₁ - A₂).filter (fun x => θ ≤ F x)) (a₁ - a₂) =
      (A₁.card : ℝ) * A₂.card - (((A₁ ×ˢ A₂).filter fun q => F (q.1 - q.2) < θ).card : ℝ) := by
  rw [← Finset.sum_product' (f := fun a₁ a₂ =>
    ind ((A₁ - A₂).filter (fun x => θ ≤ F x)) (a₁ - a₂))]
  have h : ∀ q ∈ A₁ ×ˢ A₂, ind ((A₁ - A₂).filter (fun x => θ ≤ F x)) (q.1 - q.2) =
      1 - (if F (q.1 - q.2) < θ then (1 : ℝ) else 0) := by
    intro q hq
    rw [Finset.mem_product] at hq
    have hmem : q.1 - q.2 ∈ A₁ - A₂ := Finset.sub_mem_sub hq.1 hq.2
    unfold ind
    by_cases hθ : F (q.1 - q.2) < θ
    · simp [hθ, not_le.2 hθ]
    · simp [hθ, hmem, not_lt.1 hθ]
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_boole]
  simp [Finset.card_product]

/-- Stage D: almost-periodicity, local Chang and bootstrapping. From dense `A₁`, `A₂` with small sumsets
on whose difference set `F ≥ θ` almost always, a density increment of `A` on a translate of a Bohr set
of rank at most `|Γ'| + M`. -/
theorem km_boot (Γ' : Finset (AddChar G ℂ)) (νt ν_c θ K : ℝ) (D k r m M : ℕ) (hνt : 0 < νt)
    (hνt2 : νt ≤ 2) (hregt : Regular Γ' νt) (hΓ' : Γ'.card ≤ D) (hD : 1 ≤ D) (hν_c : 0 < ν_c)
    (hν_c1 : ν_c ≤ 1) (hθ : 0 ≤ θ) (hk : 1 ≤ k) (hr : 1 ≤ r) (hm : 768 * r * (512 * k) ^ 2 ≤ m)
    (hK1 : 1 ≤ K) (hM : 8 * (2 + (m : ℝ) * Real.log K) < M) (A A₁ A₂ : Finset G)
    (hA₁ : A₁.Nonempty) (hA₂ : A₂.Nonempty)
    (hK : ((A₂ + bohr Γ' νt).card : ℝ) ≤ K * A₂.card)
    (hS : ((A₁ - A₂).card : ℝ) ≤ 4 ^ r * A₁.card)
    (hbad : (((A₁ ×ˢ A₂).filter fun q => dconv (ind A) (ind A) (q.1 - q.2) < θ).card : ℝ) ≤
      1 / 512 * A₁.card * A₂.card) :
    ∃ (Λ : Finset (AddChar G ℂ)) (ν₅ : ℝ) (z : G), Λ.card < M ∧
      ν_c / (800 * D * (3200 * D * (M : ℝ) ^ 4)) * νt ≤ ν₅ ∧ ν₅ ≤ νt ∧ Regular (Γ' ∪ Λ) ν₅ ∧
      ((bohr (Γ' ∪ Λ) ν₅).card : ℝ) * (θ * (1 - 1 / 256) - A.card * (ν_c + 2 / 4 ^ k)) ≤
        A.card * ((A.filter fun a => a - z ∈ bohr (Γ' ∪ Λ) ν₅).card : ℝ) := by
  -- basic parameters
  have hDpos : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hK0 : 0 < K := by linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hM1 : (1 : ℝ) ≤ M := by
    have : 0 ≤ (m : ℝ) * Real.log K := mul_nonneg (Nat.cast_nonneg _) hlogK
    linarith
  obtain ⟨Bt, hBt⟩ : ∃ Bt : Finset G, Bt = bohr Γ' νt := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : G → ℝ, F = dconv (ind A) (ind A) := ⟨_, rfl⟩
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = 1 / (512 * k) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / (2 * K ^ m) := ⟨_, rfl⟩
  obtain ⟨S, hSdef⟩ : ∃ S : Finset G, S = (A₁ - A₂).filter (fun x => θ ≤ F x) := ⟨_, rfl⟩
  -- Step 1: the set of good differences
  have hBtne : Bt.Nonempty := ⟨0, hBt ▸ bb_zero_mem hνt.le⟩
  have hScard : (S.card : ℝ) ≤ 4 ^ r * A₁.card := by
    have h1 : S.card ≤ (A₁ - A₂).card := by rw [hSdef]; exact Finset.card_filter_le _ _
    calc (S.card : ℝ) ≤ (A₁ - A₂).card := by exact_mod_cast h1
      _ ≤ _ := hS
  have hSF : ∀ x ∈ S, θ ≤ dconv (ind A) (ind A) x := by
    intro x hx
    rw [hSdef, Finset.mem_filter] at hx
    rw [← hF]
    exact hx.2
  have h0 : (1 - 1 / 512) * (A₁.card : ℝ) * A₂.card ≤
      ∑ a₁ ∈ A₁, ∑ a₂ ∈ A₂, ind S (a₁ - a₂) := by
    rw [hSdef, bt_good_sum, hF]
    linarith
  -- Step 2: almost periodicity
  have hε₁pos : 0 < ε₁ := by rw [hε₁]; positivity
  have hε₁le : ε₁ ≤ 1 := by
    rw [hε₁, div_le_one (by positivity)]
    linarith
  have hm' : 768 * (r : ℝ) ≤ ε₁ ^ 2 * m := by
    have hmR : (768 * (r : ℝ) * (512 * k) ^ 2 : ℝ) ≤ m := by exact_mod_cast hm
    have hk0 : (0 : ℝ) < (512 * k) ^ 2 := by positivity
    rw [hε₁, show (1 / (512 * (k : ℝ))) ^ 2 * m = m / (512 * k) ^ 2 by ring,
      le_div_iff₀ hk0]
    exact hmR
  obtain ⟨X, hXBt, hXcard, hAP⟩ := almost_periodic A₁ A₂ S Bt K ε₁ m r hA₂ hBtne
    (hBt ▸ hK) hScard hr hε₁pos hε₁le hm'
  -- Step 3: local Chang
  have hKm : 0 < K ^ m := pow_pos hK0 m
  have hτpos : 0 < τ := by rw [hτ]; positivity
  have hXτ : τ * (bohr Γ' νt).card ≤ X.card := by
    rw [← hBt, hτ]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have hlog4 : Real.log 4 < 2 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have := Real.log_two_lt_d9
    linarith
  have hM' : 8 * Real.log (2 / τ) < M := by
    have h2τ : 2 / τ = 4 * K ^ m := by
      rw [hτ]
      field_simp
      ring
    rw [h2τ, Real.log_mul (by norm_num) hKm.ne', Real.log_pow]
    linarith
  obtain ⟨Λ, ν₅, hΛ, hν₅lo', hν₅t, hreg5, hspec⟩ := local_chang_poly Γ' νt ν_c τ D M hνt hνt2
    hregt hΓ' hD X (hBt ▸ hXBt) hτpos hXτ hM' hν_c hν_c1
  have hν₅lo : ν_c / (800 * D * (3200 * D * (M : ℝ) ^ 4)) * νt ≤ ν₅ := by
    have e : ν_c / (800 * D * (3200 * D * (M : ℝ) ^ 4)) =
        ν_c / (2560000 * (D : ℝ) ^ 2 * (M : ℝ) ^ 4) := by
      congr 1
      ring
    rw [e]
    exact hν₅lo'
  have hν₅0 : 0 ≤ ν₅ :=
    le_trans (mul_nonneg (div_nonneg hν_c.le (by positivity)) hνt.le) hν₅lo'
  -- Step 5: bootstrapping
  have hXne : X.Nonempty := by
    rw [← Finset.card_pos]
    have hBtpos : (0 : ℝ) < Bt.card := by exact_mod_cast Finset.card_pos.2 hBtne
    have : (0 : ℝ) < X.card := by
      by_contra hc
      have hX0 : (X.card : ℝ) = 0 := le_antisymm (not_lt.1 hc) (Nat.cast_nonneg _)
      rw [hX0, mul_zero] at hXcard
      linarith
    exact_mod_cast this
  have hB₅ne : (bohr (Γ' ∪ Λ) ν₅).Nonempty := ⟨0, bb_zero_mem hν₅0⟩
  obtain ⟨z, hz⟩ := bootstrap A A₁ A₂ S X (bohr (Γ' ∪ Λ) ν₅) θ (1 / 512) ε₁ ν_c k
    hθ hSF hXne hB₅ne hA₁ hA₂ h0 hAP hν_c.le hspec
  have hkε : (1 : ℝ) - 1 / 512 - k * ε₁ = 1 - 1 / 256 := by
    rw [hε₁]
    field_simp
    ring
  rw [hkε] at hz
  exact ⟨Λ, ν₅, z, hΛ, hν₅lo, hν₅t, hreg5, hz⟩

/-! ### Part `Core` -/
/- ## Numeric helpers -/

theorem co_exp_neg_le (ℓ : ℕ) (α₀ : ℝ) (hα₀ : 0 < α₀) (h : 2 / α₀ ≤ Real.exp ℓ) :
    Real.exp (-(ℓ : ℝ)) ≤ α₀ / 2 := by
  rw [Real.exp_neg]
  have h2 : (0 : ℝ) < 2 / α₀ := by positivity
  calc (Real.exp ℓ)⁻¹ ≤ (2 / α₀)⁻¹ := inv_anti₀ h2 h
    _ = α₀ / 2 := inv_div 2 α₀

theorem co_two_thirds (ℓ : ℕ) : (2 / 3 : ℝ) ^ (4 * ℓ) ≤ Real.exp (-(ℓ : ℝ)) := by
  have h1 : (16 / 81 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have h2 : Real.exp (-(ℓ : ℝ)) = Real.exp (-1) ^ ℓ := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [h2, pow_mul]
  calc ((2 / 3 : ℝ) ^ 4) ^ ℓ = (16 / 81 : ℝ) ^ ℓ := by norm_num
    _ ≤ Real.exp (-1) ^ ℓ := pow_le_pow_left₀ (by norm_num) h1 ℓ

theorem co_exp_le_four_pow (n : ℕ) : Real.exp n ≤ 4 ^ n := by
  have h : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9
    linarith
  calc Real.exp n = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]; simp
    _ ≤ 4 ^ n := by gcongr

theorem co_bern64 : (64 : ℝ) ≤ (1 + 1 / 80) ^ 10000 := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 80 by norm_num) 10000
  have h2 : (64 : ℝ) ≤ 1 + ((10000 : ℕ) : ℝ) * (1 / 80) := by norm_num
  exact h2.trans h

theorem co_65_66 (p : ℕ) (hp : 80000 ≤ p) : (65 / 66 : ℝ) ^ p ≤ 1 / 1024 := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 65 by norm_num) p
  have hp' : (80000 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (1024 : ℝ) ≤ (1 + 1 / 65 : ℝ) ^ p := by linarith
  have h2 : (65 / 66 : ℝ) ^ p * (1 + 1 / 65 : ℝ) ^ p = 1 := by
    rw [← mul_pow]
    norm_num
  have h3 : (0 : ℝ) ≤ (65 / 66 : ℝ) ^ p := by positivity
  nlinarith

theorem co_small (c D x : ℝ) (hc : 1 ≤ c) (hD : 1 ≤ D) (hx : 0 ≤ x) : 1 / (c * D) * x ≤ x := by
  have h1 : 1 / (c * D) ≤ 1 := by
    rw [div_le_one (by nlinarith)]
    nlinarith
  exact mul_le_of_le_one_left hx h1

theorem co_kappa_le (a b d D α₀ α₁ : ℝ) (hD : 1 ≤ D) (hd0 : 0 ≤ d) (hd : d ≤ D) (hα₀ : 0 < α₀)
    (hα₁ : α₀ / 2 ≤ α₁) (hb : 0 < b) (hab : 2 * a ≤ b) :
    a * d * (α₀ / (b * D)) ≤ α₁ := by
  have hD0 : 0 < D := by linarith
  have h1 : d / D ≤ 1 := (div_le_one hD0).2 hd
  have h2 : a / b ≤ 1 / 2 := by
    rw [div_le_iff₀ hb]
    linarith
  have h3 : a * d * (α₀ / (b * D)) = (a / b) * (d / D) * α₀ := by
    field_simp
  rw [h3]
  have h4 : 0 ≤ d / D := div_nonneg hd0 hD0.le
  have h5 : (a / b) * (d / D) ≤ 1 / 2 * 1 := mul_le_mul h2 h1 h4 (by norm_num)
  nlinarith

/- ## Block 0: doubling -/

theorem co_card_dbl (hG : Odd (Fintype.card G)) (φ : AddChar G ℂ → AddChar G ℂ)
    (hφ : ∀ (Γ : Finset (AddChar G ℂ)) (ν : ℝ),
      bohr (Γ.image φ) ν = (bohr Γ ν).image fun x => x + x)
    (Γ : Finset (AddChar G ℂ)) (ν : ℝ) : (bohr (Γ.image φ) ν).card = (bohr Γ ν).card := by
  rw [hφ, Finset.card_image_of_injective _ (double_injective hG)]

theorem co_regular_dbl (hG : Odd (Fintype.card G)) (φ : AddChar G ℂ → AddChar G ℂ)
    (hφi : Function.Injective φ)
    (hφ : ∀ (Γ : Finset (AddChar G ℂ)) (ν : ℝ),
      bohr (Γ.image φ) ν = (bohr Γ ν).image fun x => x + x)
    (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (h : Regular Γ ν) : Regular (Γ.image φ) ν := by
  intro κ hκ0 hκ
  rw [Finset.card_image_of_injective _ hφi] at hκ ⊢
  rw [co_card_dbl hG φ hφ, co_card_dbl hG φ hφ]
  exact h κ hκ0 hκ

theorem co_dbl_sub (φ : AddChar G ℂ → AddChar G ℂ)
    (hφ : ∀ (Γ : Finset (AddChar G ℂ)) (ν : ℝ),
      bohr (Γ.image φ) ν = (bohr Γ ν).image fun x => x + x)
    (Γ : Finset (AddChar G ℂ)) (ν : ℝ) : bohr (Γ.image φ) ν ⊆ bohr Γ (2 * ν) := by
  intro x hx
  rw [hφ] at hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  rw [two_mul]
  exact bb_add_mem hy hy

/- ## Block 1: widths -/

theorem co_width (Γ' : Finset (AddChar G ℂ)) (c ν : ℝ) (hc : 0 < c) (hν : 0 < ν) :
    ∃ ν' : ℝ, 0 < ν' ∧ c / 2 * ν ≤ ν' ∧ ν' ≤ c * ν ∧ Regular Γ' ν' := by
  have hcν : 0 < c * ν := mul_pos hc hν
  obtain ⟨ρ, hρl, hρu, hreg⟩ := exists_regular Γ' (c * ν) hcν
  refine ⟨ρ * (c * ν), mul_pos (by linarith) hcν, ?_, ?_, hreg⟩
  · nlinarith
  · nlinarith

/- ## Blocks 2 and 3: stages A and B -/

theorem co_AB (hG : Odd (Fintype.card G)) (φ : AddChar G ℂ → AddChar G ℂ)
    (hφi : Function.Injective φ)
    (hφ : ∀ (Γ : Finset (AddChar G ℂ)) (ν : ℝ),
      bohr (Γ.image φ) ν = (bohr Γ ν).image fun x => x + x)
    (ℓ D : ℕ) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (α₀ : ℝ) (hα₀ : 0 < α₀)
    (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ) (Γ : Finset (AddChar G ℂ)) (hΓ : Γ.card ≤ D)
    (ν₁ ν₂ ν₃ ν₄ : ℝ) (hν₁ : 0 < ν₁) (hreg₁ : Regular Γ ν₁) (hν₂ : 0 < ν₂)
    (hν₂' : ν₂ ≤ α₀ / (400000 * D) * ν₁) (hreg₂ : Regular Γ ν₂)
    (hν₃ : ν₃ ≤ 1 / (400 * D) * ν₂) (hν₄ : ν₄ ≤ ν₃)
    (A : Finset G) (hA : A ⊆ bohr Γ ν₁) (hfree : ThreeAPFree (A : Set G)) (α₁ : ℝ)
    (hα₁ : α₁ * (bohr Γ ν₁).card = A.card) (hα₁lo : α₀ / 2 ≤ α₁)
    (hdens₂ : α₀ / 2 * (bohr Γ ν₂).card ≤ ((A.filter fun a => a ∈ bohr Γ ν₂).card : ℝ)) :
    (A.card : ℝ) ^ 2 ≤ 2 * (bohr Γ ν₁).card ∨
    ∃ q : ℕ, (q = 4 * ℓ ∨ q = 4 * ℓ + 1) ∧
      (33 / 32 * (α₁ ^ 2 * (bohr Γ ν₁).card)) ^ (2 * q * 10000) *
          (((bohr (Γ.image φ) ν₃).card : ℝ) ^ 2 * (bohr (Γ.image φ) ν₄).card ^ 2) ≤
        ∑ x, dconv (conv (ind (bohr (Γ.image φ) ν₃)) (ind (bohr (Γ.image φ) ν₄)))
            (conv (ind (bohr (Γ.image φ) ν₃)) (ind (bohr (Γ.image φ) ν₄))) x *
          dconv (ind A) (ind A) x ^ (2 * q * 10000) := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith
  have hd0 : (0 : ℝ) ≤ (Γ.card : ℝ) := Nat.cast_nonneg _
  have hdD : (Γ.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hΓ
  have hα₁pos : 0 < α₁ := by linarith
  have hB₂pos : (0 : ℝ) < ((bohr Γ ν₂).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨0, bb_zero_mem hν₂.le⟩
  have hν₃₂ : ν₃ ≤ ν₂ := hν₃.trans (co_small 400 D ν₂ (by norm_num) hDR hν₂.le)
  -- stage A
  have hA₂pos : (0 : ℝ) < ((A.filter fun a => a ∈ bohr Γ ν₂).card : ℝ) :=
    lt_of_lt_of_le (mul_pos (half_pos hα₀) hB₂pos) hdens₂
  have hA₂ne : (A.filter fun a => a ∈ bohr Γ ν₂).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast hA₂pos)
  have h23 : (2 / 3 : ℝ) ^ (4 * ℓ) ≤ α₀ / 2 :=
    (co_two_thirds ℓ).trans (co_exp_neg_le ℓ α₀ hα₀ hα₀ℓ)
  have hγ : (2 / 3 : ℝ) ^ (4 * ℓ) * (bohr Γ ν₂).card ≤
      ((A.filter fun a => a ∈ bohr Γ ν₂).card : ℝ) :=
    (mul_le_mul_of_nonneg_right h23 hB₂pos.le).trans hdens₂
  have hκA : 2400 * (Γ.card : ℝ) * (α₀ / (200000 * D)) ≤ α₁ :=
    co_kappa_le 2400 200000 _ _ α₀ α₁ hDR hd0 hdD hα₀ hα₁lo (by norm_num) (by norm_num)
  have hB₂sub : ((bohr Γ ν₂).image fun x => x + x) ⊆ bohr Γ (α₀ / (200000 * D) * ν₁) := by
    rw [← hφ Γ ν₂]
    refine (co_dbl_sub φ hφ Γ ν₂).trans (bb_mono ?_)
    have h2 : 2 * (α₀ / (400000 * D) * ν₁) = α₀ / (200000 * D) * ν₁ := by
      field_simp
      ring
    linarith
  rcases km_lift hG Γ ν₁ (α₀ / (200000 * D)) α₁ hν₁.le hreg₁ (by positivity) A
      (A.filter fun a => a ∈ bohr Γ ν₂) (bohr Γ ν₂) hA hfree hα₁ hα₁pos hκA
      (Finset.filter_subset _ _) (fun x hx => (Finset.mem_filter.1 hx).2) hA₂ne hB₂sub (4 * ℓ)
      (by omega) ⟨2 * ℓ, by ring⟩ hγ with hl | hlift
  · exact Or.inl hl
  right
  rw [← hφ Γ ν₂, ← co_card_dbl hG φ hφ Γ ν₂] at hlift
  -- stage B
  have hκB : 12800 * (Γ.card : ℝ) * (α₀ / (50000 * D)) ≤ α₁ :=
    co_kappa_le 12800 50000 _ _ α₀ α₁ hDR hd0 hdD hα₀ hα₁lo (by norm_num) (by norm_num)
  have hκ' : 400 * ((Γ.image φ).card : ℝ) * (1 / (400 * D)) ≤ 1 := by
    rw [Finset.card_image_of_injective _ hφi]
    have h1 : 400 * (Γ.card : ℝ) * (1 / (400 * D)) = Γ.card / D := by
      field_simp
    rw [h1]
    exact (div_le_one hD0).2 hdD
  have hsupp : ∀ b₃ ∈ bohr (Γ.image φ) ν₃, ∀ b₄ ∈ bohr (Γ.image φ) ν₄,
      ∀ b₃' ∈ bohr (Γ.image φ) ν₃, ∀ b₄' ∈ bohr (Γ.image φ) ν₄,
        b₃ + b₄ - b₃' - b₄' ∈ bohr Γ (α₀ / (50000 * D) * ν₁) := by
    intro b₃ h₃ b₄ h₄ b₃' h₃' b₄' h₄'
    have h := co_dbl_sub φ hφ Γ _ (bb_sub_mem (bb_sub_mem (bb_add_mem h₃ h₄) h₃') h₄')
    refine bb_mono ?_ h
    have h2 : 8 * (α₀ / (400000 * D) * ν₁) = α₀ / (50000 * D) * ν₁ := by
      field_simp
      ring
    linarith
  exact km_unbal Γ (Γ.image φ) ν₁ ν₂ (α₀ / (50000 * D)) (1 / (400 * D)) α₁ hν₁.le hreg₁ hν₂.le
    (co_regular_dbl hG φ hφi hφ Γ ν₂ hreg₂) (by positivity) (by positivity) A hA hα₁ hα₁pos hκB
    hκ' (bohr (Γ.image φ) ν₃) (bohr (Γ.image φ) ν₄) (bb_mono hν₃) (bb_mono (hν₄.trans hν₃))
    hsupp (4 * ℓ) 10000 (by omega) ⟨2 * ℓ, by ring⟩ co_bern64 hlift

/- ## Block 4: stage C -/

theorem co_C (A B₃ B₄ : Finset G) (μ α₀ α₁ : ℝ) (P p : ℕ) (hα₀ : 0 < α₀) (hα₀2 : α₀ / 2 ≤ 1)
    (hα₁ : α₀ / 2 ≤ α₁) (hμ : μ = α₁ * A.card) (hA : A.Nonempty) (hp : 80000 ≤ p)
    (hpP : p ≤ P) (hB₃ : B₃.Nonempty) (hB₄ : B₄.Nonempty)
    (hmom : (33 / 32 * μ) ^ p * ((B₃.card : ℝ) ^ 2 * B₄.card ^ 2) ≤
      ∑ x, dconv (conv (ind B₃) (ind B₄)) (conv (ind B₃) (ind B₄)) x *
        dconv (ind A) (ind A) x ^ p) :
    ∃ (u : G) (A₁ A₂ : Finset G), A₁ ⊆ B₃ ∧ A₂ ⊆ B₄.image (fun b => b - u) ∧ A₁.Nonempty ∧
      A₂.Nonempty ∧ (α₀ / 2) ^ (2 * P) / 4 * B₃.card ≤ A₁.card ∧
      (α₀ / 2) ^ (2 * P) / 4 * B₄.card ≤ A₂.card ∧
      (((A₁ ×ˢ A₂).filter fun q => dconv (ind A) (ind A) (q.1 - q.2) < 65 / 64 * μ).card : ℝ) ≤
        1 / 512 * A₁.card * A₂.card := by
  have hApos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have hα₁pos : 0 < α₁ := by linarith
  have hμpos : 0 < μ := by rw [hμ]; exact mul_pos hα₁pos hApos
  obtain ⟨u, A₁, A₂, hA₁, hA₂, hsize, hbad⟩ :=
    km_sift A B₃ B₄ μ hμpos p (by omega) hB₃ hB₄ hmom
  have hb3 : (0 : ℝ) < (B₃.card : ℝ) := by exact_mod_cast hB₃.card_pos
  have hb4 : (0 : ℝ) < (B₄.card : ℝ) := by exact_mod_cast hB₄.card_pos
  have hc1 : (A₁.card : ℝ) ≤ (B₃.card : ℝ) := by exact_mod_cast Finset.card_le_card hA₁
  have hc2 : (A₂.card : ℝ) ≤ (B₄.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hA₂).trans Finset.card_image_le
  have ha1 : (0 : ℝ) ≤ (A₁.card : ℝ) := Nat.cast_nonneg _
  have ha2 : (0 : ℝ) ≤ (A₂.card : ℝ) := Nat.cast_nonneg _
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (α₀ / 2) ^ (2 * P) / 4 := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσ]; positivity
  have hpow : (α₀ / 2) ^ (2 * P) ≤ α₁ ^ (2 * p) :=
    calc (α₀ / 2) ^ (2 * P) ≤ (α₀ / 2) ^ (2 * p) :=
          pow_le_pow_of_le_one (by positivity) hα₀2 (by omega)
      _ ≤ α₁ ^ (2 * p) := pow_le_pow_left₀ (by positivity) hα₁ _
  have hprod : σ * ((B₃.card : ℝ) * B₄.card) ≤ (A₁.card : ℝ) * A₂.card := by
    have hApow : (0 : ℝ) < (A.card : ℝ) ^ (2 * p) := by positivity
    rw [hμ, mul_pow] at hsize
    have h1 : ((B₃.card : ℝ) * B₄.card * α₁ ^ (2 * p)) * (A.card : ℝ) ^ (2 * p) ≤
        (4 * ((A₁.card : ℝ) * A₂.card)) * (A.card : ℝ) ^ (2 * p) := by
      calc ((B₃.card : ℝ) * B₄.card * α₁ ^ (2 * p)) * (A.card : ℝ) ^ (2 * p)
          = (B₃.card : ℝ) * B₄.card * (α₁ ^ (2 * p) * (A.card : ℝ) ^ (2 * p)) := by ring
        _ ≤ 4 * (A.card : ℝ) ^ (2 * p) * A₁.card * A₂.card := hsize
        _ = (4 * ((A₁.card : ℝ) * A₂.card)) * (A.card : ℝ) ^ (2 * p) := by ring
    have h2 := le_of_mul_le_mul_right h1 hApow
    have h3 : (B₃.card : ℝ) * B₄.card * (α₀ / 2) ^ (2 * P) ≤
        (B₃.card : ℝ) * B₄.card * α₁ ^ (2 * p) :=
      mul_le_mul_of_nonneg_left hpow (mul_pos hb3 hb4).le
    rw [hσ]
    linarith
  have hA₁σ : σ * B₃.card ≤ A₁.card := by
    have h1 : (A₁.card : ℝ) * A₂.card ≤ (A₁.card : ℝ) * B₄.card :=
      mul_le_mul_of_nonneg_left hc2 ha1
    have h2 : (σ * B₃.card) * B₄.card ≤ (A₁.card : ℝ) * B₄.card := by linarith
    exact le_of_mul_le_mul_right h2 hb4
  have hA₂σ : σ * B₄.card ≤ A₂.card := by
    have h1 : (A₁.card : ℝ) * A₂.card ≤ (B₃.card : ℝ) * A₂.card :=
      mul_le_mul_of_nonneg_right hc1 ha2
    have h2 : (σ * B₄.card) * B₃.card ≤ (A₂.card : ℝ) * B₃.card := by linarith
    exact le_of_mul_le_mul_right h2 hb3
  have hA₁ne : A₁.Nonempty := by
    have h1 : (0 : ℝ) < (A₁.card : ℝ) := lt_of_lt_of_le (mul_pos hσpos hb3) hA₁σ
    exact Finset.card_pos.1 (by exact_mod_cast h1)
  have hA₂ne : A₂.Nonempty := by
    have h1 : (0 : ℝ) < (A₂.card : ℝ) := lt_of_lt_of_le (mul_pos hσpos hb4) hA₂σ
    exact Finset.card_pos.1 (by exact_mod_cast h1)
  have h65 := co_65_66 p hp
  refine ⟨u, A₁, A₂, hA₁, hA₂, hA₁ne, hA₂ne, by rw [← hσ]; exact hA₁σ,
    by rw [← hσ]; exact hA₂σ, ?_⟩
  have h4 : 2 * (65 / 66 : ℝ) ^ p * A₁.card * A₂.card ≤ 2 * (1 / 1024) * A₁.card * A₂.card := by
    have h5 : (65 / 66 : ℝ) ^ p * ((A₁.card : ℝ) * A₂.card) ≤
        1 / 1024 * ((A₁.card : ℝ) * A₂.card) :=
      mul_le_mul_of_nonneg_right h65 (mul_nonneg ha1 ha2)
    linarith
  linarith

/- ## Block 5: stage D -/

theorem co_K_bounds (ℓ : ℕ) (α₀ : ℝ) (hα₀ : 0 < α₀) (hα₀2 : α₀ / 2 ≤ 1)
    (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ) :
    1 ≤ 2 / ((α₀ / 2) ^ (2 * Pp ℓ) / 4) ∧
    Real.log (2 / ((α₀ / 2) ^ (2 * Pp ℓ) / 4)) ≤ 3 + 2 * (Pp ℓ : ℝ) * ℓ ∧
    2 / ((α₀ / 2) ^ (2 * Pp ℓ) / 4) ≤ 4 ^ rp ℓ := by
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = Pp ℓ := ⟨_, rfl⟩
  have hrp : rp ℓ = 2 * P * ℓ + 2 := by rw [hP]; rfl
  rw [hrp, ← hP]
  have hpos : (0 : ℝ) < (α₀ / 2) ^ (2 * P) := by positivity
  have hle1 : (α₀ / 2) ^ (2 * P) ≤ 1 := pow_le_one₀ (by positivity) hα₀2
  have hK : 2 / ((α₀ / 2) ^ (2 * P) / 4) = 8 * (2 / α₀) ^ (2 * P) := by
    rw [div_pow, div_pow]
    field_simp
    ring
  have hE : (2 / α₀) ^ (2 * P) ≤ Real.exp ((2 * P * ℓ : ℕ) : ℝ) := by
    calc (2 / α₀) ^ (2 * P) ≤ Real.exp ℓ ^ (2 * P) := pow_le_pow_left₀ (by positivity) hα₀ℓ _
      _ = Real.exp ((2 * P * ℓ : ℕ) : ℝ) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have hEpos : 0 < Real.exp ((2 * P * ℓ : ℕ) : ℝ) := Real.exp_pos _
  have hKpos : (0 : ℝ) < 2 / ((α₀ / 2) ^ (2 * P) / 4) := by positivity
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [h3]
    nlinarith [mul_le_mul h1 h1 (by norm_num) (by linarith : (0 : ℝ) ≤ Real.exp 1)]
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [Real.log_le_iff_le_exp hKpos, hK]
    have h1 : Real.exp (3 + 2 * (P : ℝ) * ℓ) = Real.exp 3 * Real.exp ((2 * P * ℓ : ℕ) : ℝ) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h1]
    calc 8 * (2 / α₀) ^ (2 * P) ≤ 8 * Real.exp ((2 * P * ℓ : ℕ) : ℝ) := by linarith
      _ ≤ Real.exp 3 * Real.exp ((2 * P * ℓ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h8 hEpos.le
  · rw [hK]
    have h4 := co_exp_le_four_pow (2 * P * ℓ)
    have h5 : (4 : ℝ) ^ (2 * P * ℓ + 2) = 16 * 4 ^ (2 * P * ℓ) := by
      rw [pow_add]
      norm_num
      ring
    rw [h5]
    have h6 : (0 : ℝ) ≤ 4 ^ (2 * P * ℓ) := by positivity
    linarith

omit [DecidableEq G] in
theorem co_card_bohr_add (Γ' : Finset (AddChar G ℂ)) (D : ℕ) (hD : 1 ≤ D) (hΓ' : Γ'.card ≤ D)
    (ν ν' : ℝ) (hreg : Regular Γ' ν) (hν' : ν' ≤ 1 / (100 * D) * ν) :
    ((bohr Γ' (ν + ν')).card : ℝ) ≤ 2 * (bohr Γ' ν).card := by
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith
  have hdD : (Γ'.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hΓ'
  have hκ0 : (0 : ℝ) ≤ 1 / (100 * D) := by positivity
  have hκ : 100 * (Γ'.card : ℝ) * (1 / (100 * D)) ≤ 1 := by
    have h1 : 100 * (Γ'.card : ℝ) * (1 / (100 * D)) = Γ'.card / D := by
      field_simp
    rw [h1]
    exact (div_le_one hD0).2 hdD
  have h := hreg _ hκ0 hκ
  have hsub : bohr Γ' (ν + ν') ⊆ bohr Γ' ((1 + 1 / (100 * D)) * ν) := by
    refine bb_mono ?_
    have h1 : (1 + 1 / (100 * (D : ℝ))) * ν = ν + 1 / (100 * D) * ν := by ring
    linarith
  have hc : ((bohr Γ' (ν + ν')).card : ℝ) ≤ ((bohr Γ' ((1 + 1 / (100 * D)) * ν)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hb : (0 : ℝ) ≤ ((bohr Γ' ν).card : ℝ) := Nat.cast_nonneg _
  calc ((bohr Γ' (ν + ν')).card : ℝ) ≤ ((bohr Γ' ((1 + 1 / (100 * D)) * ν)).card : ℝ) := hc
    _ ≤ (1 + 100 * Γ'.card * (1 / (100 * D))) * (bohr Γ' ν).card := h
    _ ≤ 2 * (bohr Γ' ν).card := mul_le_mul_of_nonneg_right (by linarith) hb

theorem co_D (Γ' : Finset (AddChar G ℂ)) (ℓ D : ℕ) (hD : 1 ≤ D) (hΓ' : Γ'.card ≤ D) (α₀ : ℝ)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ / 2 ≤ 1) (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ) (ν₃ ν₄ νt : ℝ)
    (hνt : 0 < νt) (hνt2 : νt ≤ 2) (hregt : Regular Γ' νt) (hreg₃ : Regular Γ' ν₃)
    (hreg₄ : Regular Γ' ν₄) (hν₄₃ : ν₄ ≤ 1 / (100 * D) * ν₃) (hνt₄ : νt ≤ 1 / (100 * D) * ν₄)
    (θ : ℝ) (hθ : 0 ≤ θ) (A A₁ A₂ : Finset G) (u : G) (hA₁ : A₁ ⊆ bohr Γ' ν₃)
    (hA₂ : A₂ ⊆ (bohr Γ' ν₄).image (fun b => b - u)) (hA₁ne : A₁.Nonempty) (hA₂ne : A₂.Nonempty)
    (hσ₁ : (α₀ / 2) ^ (2 * Pp ℓ) / 4 * (bohr Γ' ν₃).card ≤ A₁.card)
    (hσ₂ : (α₀ / 2) ^ (2 * Pp ℓ) / 4 * (bohr Γ' ν₄).card ≤ A₂.card)
    (hbad : (((A₁ ×ˢ A₂).filter fun q => dconv (ind A) (ind A) (q.1 - q.2) < θ).card : ℝ) ≤
      1 / 512 * A₁.card * A₂.card) :
    ∃ (Λ : Finset (AddChar G ℂ)) (ν₅ : ℝ) (z : G), Λ.card < Mp ℓ ∧
      α₀ / 1024 / (800 * D * Wp ℓ D) * νt ≤ ν₅ ∧ ν₅ ≤ νt ∧ Regular (Γ' ∪ Λ) ν₅ ∧
      ((bohr (Γ' ∪ Λ) ν₅).card : ℝ) *
          (θ * (1 - 1 / 256) - A.card * (α₀ / 1024 + 2 / 4 ^ kp ℓ)) ≤
        A.card * ((A.filter fun a => a - z ∈ bohr (Γ' ∪ Λ) ν₅).card : ℝ) := by
  obtain ⟨hK1, hlogK, hK4⟩ := co_K_bounds ℓ α₀ hα₀ hα₀2 hα₀ℓ
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (α₀ / 2) ^ (2 * Pp ℓ) / 4 := ⟨_, rfl⟩
  rw [← hσ] at hσ₁ hσ₂ hK1 hlogK hK4
  have hσpos : 0 < σ := by rw [hσ]; positivity
  have ha1 : (0 : ℝ) < (A₁.card : ℝ) := by exact_mod_cast hA₁ne.card_pos
  have hKsum : ((A₂ + bohr Γ' νt).card : ℝ) ≤ 2 / σ * A₂.card := by
    have hcard : (A₂ + bohr Γ' νt).card ≤ (bohr Γ' (ν₄ + νt)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x + u) ?_ ?_
      · intro x hx
        obtain ⟨a, ha, t, ht, rfl⟩ := Finset.mem_add.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hA₂ ha)
        have h1 : b - u + t + u = b + t := by abel
        show b - u + t + u ∈ bohr Γ' (ν₄ + νt)
        rw [h1]
        exact bb_add_mem hb ht
      · intro x _ y _ h
        exact add_right_cancel h
    have h2 := co_card_bohr_add Γ' D hD hΓ' ν₄ νt hreg₄ hνt₄
    have h3 : ((bohr Γ' ν₄).card : ℝ) ≤ A₂.card / σ := by
      rw [le_div_iff₀ hσpos]
      linarith
    calc ((A₂ + bohr Γ' νt).card : ℝ) ≤ ((bohr Γ' (ν₄ + νt)).card : ℝ) := by
          exact_mod_cast hcard
      _ ≤ 2 * (bohr Γ' ν₄).card := h2
      _ ≤ 2 * (A₂.card / σ) := by linarith
      _ = 2 / σ * A₂.card := by ring
  have hS : ((A₁ - A₂).card : ℝ) ≤ 4 ^ rp ℓ * A₁.card := by
    have hcard : (A₁ - A₂).card ≤ (bohr Γ' (ν₃ + ν₄)).card := by
      refine Finset.card_le_card_of_injOn (fun x => x - u) ?_ ?_
      · intro x hx
        obtain ⟨a, ha, a', ha', rfl⟩ := Finset.mem_sub.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hA₂ ha')
        have h1 : a - (b - u) - u = a - b := by abel
        show a - (b - u) - u ∈ bohr Γ' (ν₃ + ν₄)
        rw [h1]
        exact bb_sub_mem (hA₁ ha) hb
      · intro x _ y _ h
        exact sub_left_injective h
    have h2 := co_card_bohr_add Γ' D hD hΓ' ν₃ ν₄ hreg₃ hν₄₃
    have h3 : ((bohr Γ' ν₃).card : ℝ) ≤ A₁.card / σ := by
      rw [le_div_iff₀ hσpos]
      linarith
    calc ((A₁ - A₂).card : ℝ) ≤ ((bohr Γ' (ν₃ + ν₄)).card : ℝ) := by exact_mod_cast hcard
      _ ≤ 2 * (bohr Γ' ν₃).card := h2
      _ ≤ 2 * (A₁.card / σ) := by linarith
      _ = 2 / σ * A₁.card := by ring
      _ ≤ 4 ^ rp ℓ * A₁.card := mul_le_mul_of_nonneg_right hK4 ha1.le
  have hM : 8 * (2 + (mp ℓ : ℝ) * Real.log (2 / σ)) < (Mp ℓ : ℝ) := by
    have hMp : (Mp ℓ : ℝ) = 8 * (2 + (mp ℓ : ℝ) * (3 + 2 * (Pp ℓ : ℝ) * ℓ)) + 1 := by
      unfold Mp
      push_cast
      ring
    rw [hMp]
    have h1 : (mp ℓ : ℝ) * Real.log (2 / σ) ≤ (mp ℓ : ℝ) * (3 + 2 * (Pp ℓ : ℝ) * ℓ) :=
      mul_le_mul_of_nonneg_left hlogK (Nat.cast_nonneg _)
    linarith
  have hνc : (0 : ℝ) < α₀ / 1024 := by positivity
  have hνc1 : α₀ / 1024 ≤ 1 := by linarith
  have hk : 1 ≤ kp ℓ := by unfold kp; omega
  have hr : 1 ≤ rp ℓ := by unfold rp; omega
  have hm : 768 * rp ℓ * (512 * kp ℓ) ^ 2 ≤ mp ℓ := by unfold mp; exact le_rfl
  unfold Wp
  exact km_boot Γ' νt (α₀ / 1024) θ (2 / σ) D (kp ℓ) (rp ℓ) (mp ℓ) (Mp ℓ) hνt hνt2 hregt hΓ' hD
    hνc hνc1 hθ hk hr hm hK1 hM A A₁ A₂ hA₁ne hA₂ne hKsum hS hbad

/- ## Block 6: conclusion -/

theorem co_width_final (α₀ D M2 ν₂ ν₃ ν₄ νt ν₅ : ℝ) (hα₀ : 0 < α₀) (hD : 1 ≤ D) (hM2 : 0 < M2)
    (h3 : 1 / (400 * D) / 2 * ν₂ ≤ ν₃) (h4 : 1 / (100 * D) / 2 * ν₃ ≤ ν₄)
    (ht : 1 / (100 * D) / 2 * ν₄ ≤ νt) (h5 : α₀ / 1024 / (800 * D * M2) * νt ≤ ν₅) :
    α₀ / (26214400000000 * D ^ 4 * M2) * ν₂ ≤ ν₅ := by
  have hD0 : 0 < D := by linarith
  have hc : 0 < α₀ / 1024 / (800 * D * M2) := by positivity
  have hd : 0 < 1 / (100 * D) / 2 := by positivity
  have h6 : 1 / (100 * D) / 2 * (1 / (100 * D) / 2 * (1 / (400 * D) / 2 * ν₂)) ≤ νt :=
    calc 1 / (100 * D) / 2 * (1 / (100 * D) / 2 * (1 / (400 * D) / 2 * ν₂))
        ≤ 1 / (100 * D) / 2 * (1 / (100 * D) / 2 * ν₃) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hd.le) hd.le
      _ ≤ 1 / (100 * D) / 2 * ν₄ := mul_le_mul_of_nonneg_left h4 hd.le
      _ ≤ νt := ht
  calc α₀ / (26214400000000 * D ^ 4 * M2) * ν₂
      = α₀ / 1024 / (800 * D * M2) *
          (1 / (100 * D) / 2 * (1 / (100 * D) / 2 * (1 / (400 * D) / 2 * ν₂))) := by
        field_simp
        ring
    _ ≤ α₀ / 1024 / (800 * D * M2) * νt := mul_le_mul_of_nonneg_left h6 hc.le
    _ ≤ ν₅ := h5

theorem co_four_pow (ℓ : ℕ) (α₀ α₁ : ℝ) (hα₀ : 0 < α₀) (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ)
    (hα₁ : α₀ / 2 ≤ α₁) : (2 : ℝ) / 4 ^ kp ℓ ≤ α₁ / 512 := by
  have h1 : 2 / α₀ ≤ (4 : ℝ) ^ ℓ := hα₀ℓ.trans (co_exp_le_four_pow ℓ)
  have h2 : 2 ≤ (4 : ℝ) ^ ℓ * α₀ := (div_le_iff₀ hα₀).1 h1
  have h4 : (0 : ℝ) < 4 ^ ℓ := by positivity
  have hk : (4 : ℝ) ^ kp ℓ = 4 ^ ℓ * 1024 := by
    unfold kp
    rw [pow_add]
    norm_num
  rw [hk, div_le_iff₀ (by positivity)]
  have h3 : (4 : ℝ) ^ ℓ * (α₀ / 2) ≤ 4 ^ ℓ * α₁ := mul_le_mul_of_nonneg_left hα₁ h4.le
  nlinarith

theorem co_increment (a b₁ b₅ N α₀ α₁ θ c : ℝ) (ha : 0 < a) (hb₁ : 0 < b₁) (hb₅ : 0 ≤ b₅)
    (hα : α₁ * b₁ = a) (hα₀ : 0 < α₀) (hα₁ : α₀ / 2 ≤ α₁) (hθ : θ = 65 / 64 * (α₁ ^ 2 * b₁))
    (hc : c ≤ α₁ / 512)
    (h : b₅ * (θ * (1 - 1 / 256) - a * (α₀ / 1024 + c)) ≤ a * N) :
    (1 + 1 / 256) * a * b₅ ≤ N * b₁ := by
  have hα₁pos : 0 < α₁ := by linarith
  have hθ' : θ = 65 / 64 * (α₁ * a) := by
    rw [hθ, ← hα]
    ring
  have hp : 0 < α₁ * a := mul_pos hα₁pos ha
  have hc' : a * c ≤ a * (α₁ / 512) := mul_le_mul_of_nonneg_left hc ha.le
  have hα' : a * (α₀ / 2) ≤ a * α₁ := mul_le_mul_of_nonneg_left hα₁ ha.le
  have h1 : (1 + 1 / 256) * (α₁ * a) ≤ θ * (1 - 1 / 256) - a * (α₀ / 1024 + c) := by
    rw [hθ']
    linarith
  have h2 : b₅ * ((1 + 1 / 256) * (α₁ * a)) ≤ a * N :=
    (mul_le_mul_of_nonneg_left h1 hb₅).trans h
  have h3 : a * (b₅ * (1 + 1 / 256) * α₁) ≤ a * N := by linarith
  have h4 := le_of_mul_le_mul_left h3 ha
  calc (1 + 1 / 256) * a * b₅ = (b₅ * (1 + 1 / 256) * α₁) * b₁ := by
        rw [← hα]
        ring
    _ ≤ N * b₁ := mul_le_mul_of_nonneg_right h4 hb₁.le

/-- **The core of the step**, after narrowing: `A` has density at least `α₀/2` on two nested regular Bohr
sets of the same rank. Either `A` is tiny or there is a density increment by a factor `1 + 1/256`. -/
theorem km_core (hG : Odd (Fintype.card G)) (ℓ D : ℕ) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (α₀ : ℝ)
    (hα₀ : 0 < α₀) (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ) (Γ : Finset (AddChar G ℂ)) (hΓ : Γ.card ≤ D)
    (ν₁ ν₂ : ℝ) (hν₁ : 0 < ν₁) (hν₁2 : ν₁ ≤ 2) (hreg₁ : Regular Γ ν₁) (hν₂ : 0 < ν₂)
    (hν₂' : ν₂ ≤ α₀ / (400000 * D) * ν₁) (hreg₂ : Regular Γ ν₂) (A : Finset G)
    (hA : A ⊆ bohr Γ ν₁) (hfree : ThreeAPFree (A : Set G))
    (hdens₁ : α₀ / 2 * (bohr Γ ν₁).card ≤ A.card)
    (hdens₂ : α₀ / 2 * (bohr Γ ν₂).card ≤ ((A.filter fun a => a ∈ bohr Γ ν₂).card : ℝ)) :
    (A.card : ℝ) ^ 2 ≤ 2 * (bohr Γ ν₁).card ∨
    ∃ (Γ' : Finset (AddChar G ℂ)) (ν' : ℝ) (z : G), Γ'.card ≤ Γ.card + Mp ℓ ∧
      α₀ / (26214400000000 * (D : ℝ) ^ 4 * Wp ℓ D) * ν₂ ≤ ν' ∧ ν' ≤ ν₂ ∧ Regular Γ' ν' ∧
      (1 + 1 / 256) * A.card * (bohr Γ' ν').card ≤
        ((A.filter fun a => a - z ∈ bohr Γ' ν').card : ℝ) * (bohr Γ ν₁).card := by
  obtain ⟨φ, hφi, hφ⟩ := bohr_double hG
  have hDR : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hD0 : (0 : ℝ) < (D : ℝ) := by linarith
  have hB₁pos : (0 : ℝ) < ((bohr Γ ν₁).card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 ⟨0, bb_zero_mem hν₁.le⟩
  have hApos : (0 : ℝ) < (A.card : ℝ) :=
    lt_of_lt_of_le (mul_pos (half_pos hα₀) hB₁pos) hdens₁
  have hAne : A.Nonempty := Finset.card_pos.1 (by exact_mod_cast hApos)
  have hAle : (A.card : ℝ) ≤ ((bohr Γ ν₁).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hA
  have hα₀2 : α₀ / 2 ≤ 1 := by
    by_contra h
    rw [not_le] at h
    nlinarith
  obtain ⟨α₁, hα₁def⟩ : ∃ α₁ : ℝ, α₁ = A.card / (bohr Γ ν₁).card := ⟨_, rfl⟩
  have hα₁ : α₁ * (bohr Γ ν₁).card = A.card := by
    rw [hα₁def]
    exact div_mul_cancel₀ _ hB₁pos.ne'
  have hα₁lo : α₀ / 2 ≤ α₁ := by
    rw [hα₁def, le_div_iff₀ hB₁pos]
    exact hdens₁
  have hα₁pos : 0 < α₁ := by linarith
  -- widths
  obtain ⟨ν₃, hν₃pos, hν₃l, hν₃u, hreg₃⟩ :=
    co_width (Γ.image φ) (1 / (400 * (D : ℝ))) ν₂ (by positivity) hν₂
  obtain ⟨ν₄, hν₄pos, hν₄l, hν₄u, hreg₄⟩ :=
    co_width (Γ.image φ) (1 / (100 * (D : ℝ))) ν₃ (by positivity) hν₃pos
  obtain ⟨νt, hνtpos, hνtl, hνtu, hregt⟩ :=
    co_width (Γ.image φ) (1 / (100 * (D : ℝ))) ν₄ (by positivity) hν₄pos
  have hν₂₁ : ν₂ ≤ ν₁ := by
    have h1 : α₀ / (400000 * (D : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    exact hν₂'.trans (mul_le_of_le_one_left hν₁.le h1)
  have hν₃₂ : ν₃ ≤ ν₂ := hν₃u.trans (co_small 400 D ν₂ (by norm_num) hDR hν₂.le)
  have hν₄₃ : ν₄ ≤ ν₃ := hν₄u.trans (co_small 100 D ν₃ (by norm_num) hDR hν₃pos.le)
  have hνt₄ : νt ≤ ν₄ := hνtu.trans (co_small 100 D ν₄ (by norm_num) hDR hν₄pos.le)
  -- stages A and B
  rcases co_AB hG φ hφi hφ ℓ D hℓ hD α₀ hα₀ hα₀ℓ Γ hΓ ν₁ ν₂ ν₃ ν₄ hν₁ hreg₁ hν₂ hν₂' hreg₂ hν₃u
      hν₄₃ A hA hfree α₁ hα₁ hα₁lo hdens₂ with hl | ⟨q, hq, hmom⟩
  · exact Or.inl hl
  right
  have hp1 : 80000 ≤ 2 * q * 10000 := by
    rcases hq with rfl | rfl <;> omega
  have hp2 : 2 * q * 10000 ≤ Pp ℓ := by
    unfold Pp
    rcases hq with rfl | rfl <;> omega
  have hμ : α₁ ^ 2 * ((bohr Γ ν₁).card : ℝ) = α₁ * A.card := by
    rw [← hα₁]
    ring
  -- stage C
  obtain ⟨u, A₁, A₂, hA₁, hA₂, hA₁ne, hA₂ne, hσ₁, hσ₂, hbad⟩ :=
    co_C A (bohr (Γ.image φ) ν₃) (bohr (Γ.image φ) ν₄) (α₁ ^ 2 * ((bohr Γ ν₁).card : ℝ)) α₀ α₁
      (Pp ℓ) (2 * q * 10000) hα₀ hα₀2 hα₁lo hμ hAne hp1 hp2 ⟨0, bb_zero_mem hν₃pos.le⟩
      ⟨0, bb_zero_mem hν₄pos.le⟩ hmom
  -- stage D
  have hθ : (0 : ℝ) ≤ 65 / 64 * (α₁ ^ 2 * ((bohr Γ ν₁).card : ℝ)) := by positivity
  have hνt2 : νt ≤ 2 := by linarith
  obtain ⟨Λ, ν₅, z, hΛ, hν₅l, hν₅u, hreg₅, hinc⟩ :=
    co_D (Γ.image φ) ℓ D hD (Finset.card_image_le.trans hΓ) α₀ hα₀ hα₀2 hα₀ℓ ν₃ ν₄ νt hνtpos
      hνt2 hregt hreg₃ hreg₄ hν₄u hνtu _ hθ A A₁ A₂ u hA₁ hA₂ hA₁ne hA₂ne hσ₁ hσ₂ hbad
  refine ⟨Γ.image φ ∪ Λ, ν₅, z, ?_, ?_, by linarith, hreg₅, ?_⟩
  · calc (Γ.image φ ∪ Λ).card ≤ (Γ.image φ).card + Λ.card := Finset.card_union_le _ _
      _ ≤ Γ.card + Mp ℓ := Nat.add_le_add Finset.card_image_le hΛ.le
  · exact co_width_final α₀ D (Wp ℓ D) ν₂ ν₃ ν₄ νt ν₅ hα₀ hDR (Wp_pos ℓ D hD) hν₃l hν₄l hνtl
      hν₅l
  · exact co_increment _ _ _ _ α₀ α₁ _ _ hApos hB₁pos (Nat.cast_nonneg _) hα₁ hα₀ hα₁lo rfl
      (co_four_pow ℓ α₀ α₁ hα₀ hα₀ℓ hα₁lo) hinc

/-! ### Part `Step` -/
/-! ## One density-increment step -/

omit [DecidableEq G] in
/-- With no frequencies, the Bohr set is the whole group. -/
theorem st_bohr_empty (R : ℝ) : bohr (∅ : Finset (AddChar G ℂ)) R = univ := by
  ext x
  simp [bohr]

/-- The width loss of one step: `rhoStar ℓ D α₀ * ν ≤ α₀ ν / (800000 · 819200 · D²)`. -/
theorem st_rho_le (ℓ D : ℕ) (hD : 1 ≤ D) (α₀ ν : ℝ) (hα₀ : 0 < α₀) (hα₀1 : α₀ ≤ 1) (hν : 0 < ν) :
    rhoStar ℓ D α₀ * ν ≤ α₀ * ν / (800000 * 819200 * (D : ℝ) ^ 2) := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have h2M : (1 : ℝ) ≤ Wp ℓ D := one_le_Wp ℓ D hD
  have hD26 : (D : ℝ) ^ 2 ≤ (D : ℝ) ^ 6 := pow_le_pow_right₀ hDr (by norm_num)
  have hD2 : (0 : ℝ) < (D : ℝ) ^ 2 := by positivity
  unfold rhoStar
  rw [div_mul_eq_mul_div]
  apply div_le_div₀ (by positivity) _ (by positivity) _
  · have : α₀ ^ 2 ≤ α₀ := by nlinarith
    exact mul_le_mul_of_nonneg_right this hν.le
  · calc (800000 * 819200 * (D : ℝ) ^ 2) ≤ 17179869184000000000000000 * (D : ℝ) ^ 6 := by
          nlinarith
      _ = 17179869184000000000000000 * (D : ℝ) ^ 6 * 1 := by ring
      _ ≤ 17179869184000000000000000 * (D : ℝ) ^ 6 * Wp ℓ D := by gcongr

/-- Density transfer: `α₀ |B| ≤ |A|` and `(1 - 1/1024) |A| |B₁| ≤ f |B|` give `(α₀/2) |B₁| ≤ f`. -/
theorem st_dens (α₀ a B B₁ f : ℝ) (hα₀ : 0 < α₀) (hB : 0 < B) (hB₁ : 0 ≤ B₁)
    (hdens : α₀ * B ≤ a) (h : (1 - 1 / 1024) * a * B₁ ≤ f * B) : α₀ / 2 * B₁ ≤ f := by
  apply le_of_mul_le_mul_right _ hB
  have h1 : (1 - 1 / 1024) * (α₀ * B) * B₁ ≤ (1 - 1 / 1024) * a * B₁ := by gcongr
  have h2 : 0 ≤ α₀ * B * B₁ := by positivity
  calc α₀ / 2 * B₁ * B = 1 / 2 * (α₀ * B * B₁) := by ring
    _ ≤ (1 - 1 / 1024) * (α₀ * B) * B₁ := by linarith
    _ ≤ f * B := h1.trans h

/-- The stop case: `((α₀/2) |B₁|)² ≤ |A'|² ≤ 2 |B₁|` gives `α₀² |B₁| ≤ 8`. -/
theorem st_sq (α₀ b c : ℝ) (hb : 0 < b) (hα₀ : 0 < α₀) (h1 : α₀ / 2 * b ≤ c)
    (h2 : c ^ 2 ≤ 2 * b) : α₀ ^ 2 * b ≤ 8 := by
  have h3 : (α₀ / 2 * b) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  apply le_of_mul_le_mul_right _ hb
  calc α₀ ^ 2 * b * b = 4 * (α₀ / 2 * b) ^ 2 := by ring
    _ ≤ 4 * (2 * b) := by linarith
    _ = 8 * b := by ring

/-- The stop case: covering the whole group by translates of `bohr Γ ν₁`. -/
theorem st_small (Γ : Finset (AddChar G ℂ)) (D n : ℕ) (hΓ : Γ.card ≤ D) (ν₁ α₀ : ℝ)
    (hν₁ : 0 < ν₁) (h₂ : 2 < (n : ℝ) * (ν₁ / 2)) (hsq : α₀ ^ 2 * (bohr Γ ν₁).card ≤ 8) :
    (Fintype.card G : ℝ) * α₀ ^ 2 ≤ 8 * (n : ℝ) ^ (2 * D) := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h
      simp at h₂
      linarith
    · exact h
  have hcov := bohr_cover (∅ : Finset (AddChar G ℂ)) Γ 0 ν₁ 1 n hν₁
    (by push_cast; linarith) h₂
  rw [st_bohr_empty, Finset.empty_union, Finset.card_empty, mul_zero, pow_zero, one_mul,
    Finset.card_univ] at hcov
  have hpow : (n : ℝ) ^ (2 * Γ.card) ≤ (n : ℝ) ^ (2 * D) :=
    pow_le_pow_right₀ (by exact_mod_cast hn1) (by omega)
  calc (Fintype.card G : ℝ) * α₀ ^ 2
      ≤ (n : ℝ) ^ (2 * Γ.card) * (bohr Γ ν₁).card * α₀ ^ 2 := by gcongr
    _ ≤ (n : ℝ) ^ (2 * D) * (bohr Γ ν₁).card * α₀ ^ 2 := by gcongr
    _ = (n : ℝ) ^ (2 * D) * (α₀ ^ 2 * (bohr Γ ν₁).card) := by ring
    _ ≤ (n : ℝ) ^ (2 * D) * 8 := by gcongr
    _ = 8 * (n : ℝ) ^ (2 * D) := by ring

/-- The increment of `A'` on `B₁` transfers to `A` on `B`, losing `(1 - 1/1024)`. -/
theorem st_inc (a A' B B₁ B' f' f : ℝ) (ha : 0 ≤ a) (hB : 0 < B) (hB₁ : 0 < B₁) (hB' : 0 ≤ B')
    (hA'big : (1 - 1 / 1024) * a * B₁ ≤ A' * B)
    (hinc : (1 + 1 / 256) * A' * B' ≤ f' * B₁) (hf : f' ≤ f) :
    (1 + 1 / 2048) * a * B' ≤ f * B := by
  have key : (1 + 1 / 2048 : ℝ) ≤ (1 + 1 / 256) * (1 - 1 / 1024) := by norm_num
  apply le_of_mul_le_mul_right _ hB₁
  calc (1 + 1 / 2048) * a * B' * B₁ = (1 + 1 / 2048) * (a * B₁ * B') := by ring
    _ ≤ ((1 + 1 / 256) * (1 - 1 / 1024)) * (a * B₁ * B') :=
        mul_le_mul_of_nonneg_right key (by positivity)
    _ = (1 + 1 / 256) * ((1 - 1 / 1024) * a * B₁) * B' := by ring
    _ ≤ (1 + 1 / 256) * (A' * B) * B' := by gcongr
    _ = ((1 + 1 / 256) * A' * B') * B := by ring
    _ ≤ (f' * B₁) * B := mul_le_mul_of_nonneg_right hinc hB.le
    _ ≤ (f * B₁) * B := by gcongr
    _ = f * B * B₁ := by ring

/-- The width after `km_core`: `rhoStar ℓ D α₀ · ν ≤ ν'`. -/
theorem st_width (ℓ D : ℕ) (hD : 1 ≤ D) (α₀ ν ν₂ ν' : ℝ) (hα₀ : 0 < α₀)
    (hν₂lo : α₀ * ν / (800000 * 819200 * (D : ℝ) ^ 2) ≤ ν₂)
    (hν'lo : α₀ / (26214400000000 * (D : ℝ) ^ 4 * Wp ℓ D) * ν₂ ≤ ν') :
    rhoStar ℓ D α₀ * ν ≤ ν' := by
  have hDpos : (0 : ℝ) < D := by
    have : (1 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  have hW : (0 : ℝ) < Wp ℓ D := Wp_pos ℓ D hD
  have hWne : Wp ℓ D ≠ 0 := hW.ne'
  calc rhoStar ℓ D α₀ * ν
      = α₀ / (26214400000000 * (D : ℝ) ^ 4 * Wp ℓ D) *
          (α₀ * ν / (800000 * 819200 * (D : ℝ) ^ 2)) := by
        unfold rhoStar
        field_simp
        ring
    _ ≤ α₀ / (26214400000000 * (D : ℝ) ^ 4 * Wp ℓ D) * ν₂ := by gcongr
    _ ≤ ν' := hν'lo

omit [Fintype G] in
/-- Counting the shifted filter: `#{a' ∈ A' : a' - z ∈ S} ≤ #{a ∈ A : a - (x + z) ∈ S}`. -/
theorem st_card_shift (A S T : Finset G) (x z : G) :
    (((A.filter fun a => a - x ∈ T).image fun a => a - x).filter fun a => a - z ∈ S).card ≤
      (A.filter fun a => a - (x + z) ∈ S).card := by
  rw [Finset.filter_image]
  refine Finset.card_image_le.trans (Finset.card_le_card ?_)
  intro a ha
  simp only [Finset.mem_filter] at ha ⊢
  refine ⟨ha.1.1, ?_⟩
  have h1 : a - (x + z) = a - x - z := by abel
  rw [h1]
  exact ha.2

/-- **One density-increment step.** -/
theorem km_step (hG : Odd (Fintype.card G)) (ℓ D n : ℕ) (hℓ : 1 ≤ ℓ) (hD : 1 ≤ D) (α₀ : ℝ)
    (hα₀ : 0 < α₀) (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ) (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (hν : 0 < ν)
    (hν2 : ν ≤ 2) (hΓ : Γ.card ≤ D) (hreg : Regular Γ ν)
    (hn : 8 < (n : ℝ) * (ν / (409600 * D))) (A : Finset G) (hA : A ⊆ bohr Γ ν)
    (hfree : ThreeAPFree (A : Set G)) (hdens : α₀ * (bohr Γ ν).card ≤ A.card) :
    (Fintype.card G : ℝ) * α₀ ^ 2 ≤ 8 * (n : ℝ) ^ (2 * D) ∨
    ∃ (Γ' : Finset (AddChar G ℂ)) (ν' : ℝ) (x : G), Γ'.card ≤ Γ.card + Mp ℓ ∧
      rhoStar ℓ D α₀ * ν ≤ ν' ∧ ν' ≤ ν ∧ Regular Γ' ν' ∧
      (1 + 1 / 2048) * A.card * (bohr Γ' ν').card ≤
        ((A.filter fun a => a - x ∈ bohr Γ' ν').card : ℝ) * (bohr Γ ν).card := by
  -- basic facts
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have hd : (Γ.card : ℝ) ≤ D := by exact_mod_cast hΓ
  have hBpos : 0 < ((bohr Γ ν).card : ℝ) := km_card_bohr_pos Γ ν hν.le
  have hAB : (A.card : ℝ) ≤ (bohr Γ ν).card := by exact_mod_cast Finset.card_le_card hA
  have hα₀1 : α₀ ≤ 1 := by
    by_contra h
    have : 1 * ((bohr Γ ν).card : ℝ) < α₀ * (bohr Γ ν).card :=
      mul_lt_mul_of_pos_right (not_le.mp h) hBpos
    linarith
  -- the first regular Bohr set `B₁ = bohr Γ ν₁`
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = 1 / (409600 * (D : ℝ)) := ⟨_, rfl⟩
  have hκ₁pos : 0 < κ₁ := by rw [hκ₁]; positivity
  have hκ₁1 : κ₁ ≤ 1 := by
    rw [hκ₁, div_le_one (by positivity)]
    linarith
  have hκ₁ν : 0 < κ₁ * ν := mul_pos hκ₁pos hν
  obtain ⟨ρ₁, hρ₁lo, hρ₁hi, hreg₁⟩ := exists_regular Γ (κ₁ * ν) hκ₁ν
  obtain ⟨ν₁, hν₁def⟩ : ∃ ν₁ : ℝ, ν₁ = ρ₁ * (κ₁ * ν) := ⟨_, rfl⟩
  rw [← hν₁def] at hreg₁
  have hν₁pos : 0 < ν₁ := by rw [hν₁def]; exact mul_pos (by linarith) hκ₁ν
  have hν₁le : ν₁ ≤ κ₁ * ν := by rw [hν₁def]; exact mul_le_of_le_one_left hκ₁ν.le hρ₁hi
  have hν₁ν : ν₁ ≤ ν := hν₁le.trans (mul_le_of_le_one_left hν.le hκ₁1)
  have hν₁lo : ν / (819200 * D) ≤ ν₁ := by
    have e : ν / (819200 * D) = 1 / 2 * (κ₁ * ν) := by
      rw [hκ₁]
      field_simp
      ring
    rw [e, hν₁def]
    exact mul_le_mul_of_nonneg_right hρ₁lo hκ₁ν.le
  -- the second regular Bohr set `B₂ = bohr Γ ν₂`
  obtain ⟨κ₂, hκ₂⟩ : ∃ κ₂ : ℝ, κ₂ = α₀ / (400000 * (D : ℝ)) := ⟨_, rfl⟩
  have hκ₂pos : 0 < κ₂ := by rw [hκ₂]; positivity
  have hκ₂1 : κ₂ ≤ 1 := by
    rw [hκ₂, div_le_one (by positivity)]
    linarith
  have hκ₂ν : 0 < κ₂ * ν₁ := mul_pos hκ₂pos hν₁pos
  obtain ⟨ρ₂, hρ₂lo, hρ₂hi, hreg₂⟩ := exists_regular Γ (κ₂ * ν₁) hκ₂ν
  obtain ⟨ν₂, hν₂def⟩ : ∃ ν₂ : ℝ, ν₂ = ρ₂ * (κ₂ * ν₁) := ⟨_, rfl⟩
  rw [← hν₂def] at hreg₂
  have hν₂pos : 0 < ν₂ := by rw [hν₂def]; exact mul_pos (by linarith) hκ₂ν
  have hν₂le : ν₂ ≤ κ₂ * ν₁ := by rw [hν₂def]; exact mul_le_of_le_one_left hκ₂ν.le hρ₂hi
  have hν₂ν₁ : ν₂ ≤ ν₁ := hν₂le.trans (mul_le_of_le_one_left hν₁pos.le hκ₂1)
  have hν₂lo : α₀ * ν / (800000 * 819200 * (D : ℝ) ^ 2) ≤ ν₂ := by
    have e : α₀ * ν / (800000 * 819200 * (D : ℝ) ^ 2) = 1 / 2 * (κ₂ * (ν / (819200 * D))) := by
      rw [hκ₂]
      field_simp
      ring
    rw [e, hν₂def]
    apply mul_le_mul hρ₂lo (mul_le_mul_of_nonneg_left hν₁lo hκ₂pos.le) (by positivity)
    linarith
  have hrho : rhoStar ℓ D α₀ * ν ≤ ν₂ := (st_rho_le ℓ D hD α₀ ν hα₀ hα₀1 hν).trans hν₂lo
  -- narrowing
  have hB₁sub : bohr Γ ν₁ ⊆ bohr Γ (κ₁ * ν) := bb_mono hν₁le
  have hB₂sub : bohr Γ ν₂ ⊆ bohr Γ (κ₁ * ν) := bb_mono (hν₂ν₁.trans hν₁le)
  have hB₂B₁ : bohr Γ ν₂ ⊆ bohr Γ ν₁ := bb_mono hν₂ν₁
  have hB₁ne : (bohr Γ ν₁).Nonempty := ⟨0, km_zero_mem_bohr Γ ν₁ hν₁pos.le⟩
  have hB₂ne : (bohr Γ ν₂).Nonempty := ⟨0, km_zero_mem_bohr Γ ν₂ hν₂pos.le⟩
  have hB₁pos : 0 < ((bohr Γ ν₁).card : ℝ) := km_card_bohr_pos Γ ν₁ hν₁pos.le
  have hκnar : 400 * (Γ.card : ℝ) * κ₁ ≤ 1 / 1024 := by
    rw [hκ₁, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have e2048 : (1 : ℝ) + 1 / 1024 / 2 = 1 + 1 / 2048 := by norm_num
  rcases narrowing Γ ν κ₁ (1 / 1024) hν.le hreg hκ₁pos.le (by norm_num) (by norm_num) hκnar A
    (bohr Γ ν₁) (bohr Γ ν₂) hA hB₁sub hB₂sub hB₁ne hB₂ne with ⟨x, hx⟩ | ⟨x, hx⟩ | ⟨x, hx₁, hx₂⟩
  · -- increment on `B₁`
    rw [e2048] at hx
    exact Or.inr ⟨Γ, ν₁, x, by omega, hrho.trans hν₂ν₁, hν₁ν, hreg₁, hx⟩
  · -- increment on `B₂`
    rw [e2048] at hx
    exact Or.inr ⟨Γ, ν₂, x, by omega, hrho, hν₂ν₁.trans hν₁ν, hreg₂, hx⟩
  -- `A` is dense on `x + B₁` and on `x + B₂`: pass to `A' = (A ∩ (x + B₁)) - x ⊆ B₁`
  obtain ⟨A', hA'def⟩ : ∃ A' : Finset G,
      A' = (A.filter fun a => a - x ∈ bohr Γ ν₁).image fun a => a - x := ⟨_, rfl⟩
  have hA'sub : A' ⊆ bohr Γ ν₁ := by
    rw [hA'def]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 ha).2
  have hA'card : A'.card = (A.filter fun a => a - x ∈ bohr Γ ν₁).card := by
    rw [hA'def]
    exact Finset.card_image_of_injective _ sub_left_injective
  have hA'free : ThreeAPFree (A' : Set G) := by
    rw [hA'def]
    exact threeAPFree_image_sub _
      (hfree.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) x
  have hA'big : (1 - 1 / 1024) * A.card * (bohr Γ ν₁).card ≤ (A'.card : ℝ) * (bohr Γ ν).card := by
    rw [hA'card]
    exact hx₁
  have hdens₁ : α₀ / 2 * (bohr Γ ν₁).card ≤ A'.card :=
    st_dens α₀ _ _ _ _ hα₀ hBpos (Nat.cast_nonneg _) hdens hA'big
  have hfilt₂ : ((A.filter fun a => a - x ∈ bohr Γ ν₂).card : ℝ) ≤
      ((A'.filter fun a => a ∈ bohr Γ ν₂).card : ℝ) := by
    have hsub : ((A.filter fun a => a - x ∈ bohr Γ ν₂).image fun a => a - x) ⊆
        A'.filter fun a => a ∈ bohr Γ ν₂ := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨?_, ha.2⟩
      rw [hA'def]
      exact Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨ha.1, hB₂B₁ ha.2⟩, rfl⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ sub_left_injective] at h2
    exact_mod_cast h2
  have hdens₂ : α₀ / 2 * (bohr Γ ν₂).card ≤ ((A'.filter fun a => a ∈ bohr Γ ν₂).card : ℝ) :=
    (st_dens α₀ _ _ _ _ hα₀ hBpos (Nat.cast_nonneg _) hdens hx₂).trans hfilt₂
  have hν₂' : ν₂ ≤ α₀ / (400000 * D) * ν₁ := by rw [← hκ₂]; exact hν₂le
  rcases km_core hG ℓ D hℓ hD α₀ hα₀ hα₀ℓ Γ hΓ ν₁ ν₂ hν₁pos (by linarith) hreg₁ hν₂pos hν₂'
    hreg₂ A' hA'sub hA'free hdens₁ hdens₂ with hstop | ⟨Γ', ν', z, hΓ', hν'lo, hν'hi, hreg', hinc⟩
  · -- `A'` is tiny relative to `B₁`, so the group is small
    left
    have hsq : α₀ ^ 2 * (bohr Γ ν₁).card ≤ 8 := st_sq α₀ _ _ hB₁pos hα₀ hdens₁ hstop
    have h₂ : 2 < (n : ℝ) * (ν₁ / 2) := by
      have e : ν / (409600 * D) = 2 * (ν / (819200 * D)) := by
        field_simp
        ring
      have h3 : (n : ℝ) * (ν / (819200 * D)) ≤ n * ν₁ :=
        mul_le_mul_of_nonneg_left hν₁lo (Nat.cast_nonneg n)
      rw [e] at hn
      linarith
    exact st_small Γ D n hΓ ν₁ α₀ hν₁pos h₂ hsq
  · -- the increment for `A'` on `z + B'` is one for `A` on `x + z + B'`
    right
    refine ⟨Γ', ν', x + z, hΓ', st_width ℓ D hD α₀ ν ν₂ ν' hα₀ hν₂lo hν'lo,
      hν'hi.trans (hν₂ν₁.trans hν₁ν), hreg', ?_⟩
    have hsub : ((A'.filter fun a => a - z ∈ bohr Γ' ν').card : ℝ) ≤
        ((A.filter fun a => a - (x + z) ∈ bohr Γ' ν').card : ℝ) := by
      rw [hA'def]
      exact_mod_cast st_card_shift A (bohr Γ' ν') (bohr Γ ν₁) x z
    exact st_inc _ _ _ _ _ _ _ (Nat.cast_nonneg _) hBpos hB₁pos (Nat.cast_nonneg _) hA'big hinc
      hsub

/-! ## The iteration -/

theorem km_exp_le_four_pow (ℓ : ℕ) : Real.exp ℓ ≤ 4 ^ ℓ := by
  have h : Real.exp 1 ≤ 4 := by
    have := Real.exp_one_lt_d9
    linarith
  calc Real.exp ℓ = Real.exp 1 ^ ℓ := by rw [← Real.exp_nat_mul]; simp
    _ ≤ 4 ^ ℓ := by gcongr

theorem km_two_le_pow : (2 : ℝ) ≤ (1 + 1 / 2048 : ℝ) ^ 2048 := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 2048 by norm_num) 2048
  have h2 : (1 : ℝ) + ((2048 : ℕ) : ℝ) * (1 / 2048) = 2 := by norm_num
  rw [h2] at h
  exact h

theorem km_four_pow_le (ℓ : ℕ) : (4 : ℝ) ^ ℓ ≤ (1 + 1 / 2048 : ℝ) ^ Jp ℓ := by
  have hJ : Jp ℓ = 2048 * (2 * ℓ) := by unfold Jp; ring
  rw [hJ, pow_mul]
  calc (4 : ℝ) ^ ℓ = (2 : ℝ) ^ (2 * ℓ) := by rw [pow_mul]; norm_num
    _ ≤ ((1 + 1 / 2048 : ℝ) ^ 2048) ^ (2 * ℓ) :=
        pow_le_pow_left₀ (by norm_num) km_two_le_pow _

/-- One step of the iteration, in the form used by the induction. -/
theorem km_iter_succ (hG : Odd (Fintype.card G)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (α₀ : ℝ) (hα₀pos : 0 < α₀)
    (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ) (A : Finset G) (hfree : ThreeAPFree (A : Set G)) (n : ℕ) (ρ : ℝ)
    (hρdef : ρ = rhoStar ℓ (Dp ℓ) α₀) (hρpos : 0 < ρ) (hρle : ρ ≤ 1)
    (hn : 8 * 409600 * (Dp ℓ : ℝ) < n * (2 * ρ ^ Jp ℓ)) (j : ℕ) (hj : j ≤ Jp ℓ)
    (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (x : G) (hΓ : Γ.card ≤ j * Mp ℓ) (hν : 2 * ρ ^ j ≤ ν)
    (hν2 : ν ≤ 2) (hreg : Regular Γ ν)
    (hd : (1 + 1 / 2048 : ℝ) ^ j * α₀ * (bohr Γ ν).card ≤
      ((A.filter fun a => a - x ∈ bohr Γ ν).card : ℝ)) :
    (Fintype.card G : ℝ) * α₀ ^ 2 ≤ 8 * (n : ℝ) ^ (2 * Dp ℓ) ∨
      ∃ (Γ' : Finset (AddChar G ℂ)) (ν' : ℝ) (x' : G), Γ'.card ≤ (j + 1) * Mp ℓ ∧
        2 * ρ ^ (j + 1) ≤ ν' ∧ ν' ≤ 2 ∧ Regular Γ' ν' ∧
        (1 + 1 / 2048 : ℝ) ^ (j + 1) * α₀ * (bohr Γ' ν').card ≤
          ((A.filter fun a => a - x' ∈ bohr Γ' ν').card : ℝ) := by
  have hDpos : 1 ≤ Dp ℓ := by unfold Dp; omega
  obtain ⟨Aj, hAjdef⟩ : ∃ Aj : Finset G,
      Aj = (A.filter fun a => a - x ∈ bohr Γ ν).image fun a => a - x := ⟨_, rfl⟩
  have hAjsub : Aj ⊆ bohr Γ ν := by
    rw [hAjdef]
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact (Finset.mem_filter.1 ha).2
  have hAjcard : Aj.card = (A.filter fun a => a - x ∈ bohr Γ ν).card := by
    rw [hAjdef]
    exact Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  have hAjfree : ThreeAPFree (Aj : Set G) := by
    rw [hAjdef]
    exact threeAPFree_image_sub _
      (hfree.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))) x
  have hνpos : 0 < ν := by
    have := pow_pos hρpos j
    linarith
  have hBpos : 0 < ((bohr Γ ν).card : ℝ) := km_card_bohr_pos Γ ν hνpos.le
  have hone : (1 : ℝ) ≤ (1 + 1 / 2048 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hdj : (1 + 1 / 2048 : ℝ) ^ j * α₀ * (bohr Γ ν).card ≤ (Aj.card : ℝ) := by
    rw [hAjcard]; exact hd
  have hdensj : α₀ * (bohr Γ ν).card ≤ (Aj.card : ℝ) := by
    have h0 : 0 ≤ α₀ * ((bohr Γ ν).card : ℝ) := mul_nonneg hα₀pos.le hBpos.le
    calc α₀ * ((bohr Γ ν).card : ℝ) = 1 * (α₀ * (bohr Γ ν).card) := (one_mul _).symm
      _ ≤ (1 + 1 / 2048 : ℝ) ^ j * (α₀ * (bohr Γ ν).card) := mul_le_mul_of_nonneg_right hone h0
      _ = (1 + 1 / 2048 : ℝ) ^ j * α₀ * (bohr Γ ν).card := by ring
      _ ≤ (Aj.card : ℝ) := hdj
  have hρJ : ρ ^ Jp ℓ ≤ ρ ^ j := pow_le_pow_of_le_one hρpos.le hρle hj
  have hDR : (0 : ℝ) < 409600 * (Dp ℓ : ℝ) := by
    have : (1 : ℝ) ≤ (Dp ℓ : ℝ) := by exact_mod_cast hDpos
    linarith
  have hnj : 8 < (n : ℝ) * (ν / (409600 * (Dp ℓ : ℝ))) := by
    rw [← mul_div_assoc, lt_div_iff₀ hDR]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) * (2 * ρ ^ Jp ℓ) ≤ n * ν := by
      apply mul_le_mul_of_nonneg_left _ hn0
      linarith
    linarith
  have hΓD : Γ.card ≤ Dp ℓ := by
    have h1 : j * Mp ℓ ≤ Jp ℓ * Mp ℓ := Nat.mul_le_mul_right _ hj
    unfold Dp
    omega
  rcases km_step hG ℓ (Dp ℓ) n hℓ hDpos α₀ hα₀pos hα₀ℓ Γ ν hνpos hν2 hΓD hreg hnj Aj hAjsub
    hAjfree hdensj with hstop | ⟨Γ', ν', x', hΓ', hν', hν'2, hreg', hinc⟩
  · exact Or.inl hstop
  · right
    refine ⟨Γ', ν', x + x', ?_, ?_, by linarith, hreg', ?_⟩
    · calc Γ'.card ≤ Γ.card + Mp ℓ := hΓ'
        _ ≤ j * Mp ℓ + Mp ℓ := by omega
        _ = (j + 1) * Mp ℓ := by ring
    · rw [← hρdef] at hν'
      calc 2 * ρ ^ (j + 1) = ρ * (2 * ρ ^ j) := by ring
        _ ≤ ρ * ν := mul_le_mul_of_nonneg_left hν hρpos.le
        _ ≤ ν' := hν'
    · have hsub : (Aj.filter fun a => a - x' ∈ bohr Γ' ν').card ≤
          (A.filter fun a => a - (x + x') ∈ bohr Γ' ν').card := by
        rw [hAjdef, Finset.filter_image]
        refine Finset.card_image_le.trans (Finset.card_le_card ?_)
        intro a ha
        simp only [Finset.mem_filter] at ha ⊢
        refine ⟨ha.1.1, ?_⟩
        have h1 : a - (x + x') = a - x - x' := by abel
        rw [h1]
        exact ha.2
      have hsub' : ((Aj.filter fun a => a - x' ∈ bohr Γ' ν').card : ℝ) ≤
          ((A.filter fun a => a - (x + x') ∈ bohr Γ' ν').card : ℝ) := by exact_mod_cast hsub
      have hB'0 : (0 : ℝ) ≤ ((bohr Γ' ν').card : ℝ) := Nat.cast_nonneg _
      apply le_of_mul_le_mul_right _ hBpos
      calc (1 + 1 / 2048 : ℝ) ^ (j + 1) * α₀ * (bohr Γ' ν').card * (bohr Γ ν).card
          = (1 + 1 / 2048) * ((1 + 1 / 2048 : ℝ) ^ j * α₀ * (bohr Γ ν).card) *
              (bohr Γ' ν').card := by ring
        _ ≤ (1 + 1 / 2048) * (Aj.card : ℝ) * (bohr Γ' ν').card := by gcongr
        _ ≤ ((Aj.filter fun a => a - x' ∈ bohr Γ' ν').card : ℝ) * (bohr Γ ν).card := hinc
        _ ≤ ((A.filter fun a => a - (x + x') ∈ bohr Γ' ν').card : ℝ) * (bohr Γ ν).card :=
            mul_le_mul_of_nonneg_right hsub' hBpos.le

/-- The induction: after `j` steps either the group is small or there is a Bohr set of rank at most
`j * Mp ℓ` on a translate of which `A` has density at least `(1 + 1/2048)^j α₀`. -/
theorem km_iter (hG : Odd (Fintype.card G)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (α₀ : ℝ) (hα₀pos : 0 < α₀)
    (hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ) (A : Finset G) (hfree : ThreeAPFree (A : Set G))
    (hdens : α₀ * Fintype.card G ≤ A.card) (n : ℕ) (ρ : ℝ)
    (hρdef : ρ = rhoStar ℓ (Dp ℓ) α₀) (hρpos : 0 < ρ) (hρle : ρ ≤ 1)
    (hn : 8 * 409600 * (Dp ℓ : ℝ) < n * (2 * ρ ^ Jp ℓ)) (j : ℕ) (hj : j ≤ Jp ℓ + 1) :
    (Fintype.card G : ℝ) * α₀ ^ 2 ≤ 8 * (n : ℝ) ^ (2 * Dp ℓ) ∨
      ∃ (Γ : Finset (AddChar G ℂ)) (ν : ℝ) (x : G), Γ.card ≤ j * Mp ℓ ∧ 2 * ρ ^ j ≤ ν ∧ ν ≤ 2 ∧
        Regular Γ ν ∧ (1 + 1 / 2048 : ℝ) ^ j * α₀ * (bohr Γ ν).card ≤
          ((A.filter fun a => a - x ∈ bohr Γ ν).card : ℝ) := by
  induction j with
  | zero =>
    right
    refine ⟨∅, 2, 0, by simp, by simp, le_refl _, ?_, ?_⟩
    · intro κ _ _
      simp [bohr]
    · simpa [bohr] using hdens
  | succ j ih =>
    rcases ih (by omega) with hstop | ⟨Γ, ν, x, hΓ, hν, hν2, hreg, hd⟩
    · exact Or.inl hstop
    · exact km_iter_succ hG ℓ hℓ α₀ hα₀pos hα₀ℓ A hfree n ρ hρdef hρpos hρle hn j (by omega) Γ ν x
        hΓ hν hν2 hreg hd

/-- **The iteration.** A 3AP-free set of density at least `2 e^{-ℓ}` in a group of odd order forces the
group to be small. -/
theorem km_group (hG : Odd (Fintype.card G)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (A : Finset G)
    (hfree : ThreeAPFree (A : Set G))
    (hdens : 2 * Real.exp (-(ℓ : ℝ)) * Fintype.card G ≤ A.card) (n : ℕ)
    (hn : 8 * 409600 * (Dp ℓ : ℝ) <
      n * (2 * rhoStar ℓ (Dp ℓ) (2 * Real.exp (-(ℓ : ℝ))) ^ Jp ℓ)) :
    (Fintype.card G : ℝ) * (2 * Real.exp (-(ℓ : ℝ))) ^ 2 ≤ 8 * (n : ℝ) ^ (2 * Dp ℓ) := by
  obtain ⟨α₀, hα₀def⟩ : ∃ α₀ : ℝ, α₀ = 2 * Real.exp (-(ℓ : ℝ)) := ⟨_, rfl⟩
  rw [← hα₀def] at hdens hn ⊢
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = rhoStar ℓ (Dp ℓ) α₀ := ⟨_, rfl⟩
  rw [← hρdef] at hn
  have hα₀pos : 0 < α₀ := by rw [hα₀def]; positivity
  have hexp : Real.exp (-(ℓ : ℝ)) ≤ 1 / 2 := by
    have h1 : Real.exp (-(ℓ : ℝ)) ≤ Real.exp (-1) := by
      apply Real.exp_le_exp.2
      have : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      linarith
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      have := Real.add_one_le_exp (1 : ℝ)
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    linarith
  have hα₀le : α₀ ≤ 1 := by rw [hα₀def]; linarith
  have hee : Real.exp (ℓ : ℝ) * Real.exp (-(ℓ : ℝ)) = 1 := by rw [← Real.exp_add]; simp
  have hα₀ℓ : 2 / α₀ ≤ Real.exp ℓ := by
    rw [div_le_iff₀ hα₀pos, hα₀def]
    linarith
  have hDpos : 1 ≤ Dp ℓ := by unfold Dp; omega
  have hden : (1 : ℝ) ≤ 17179869184000000000000000 * (Dp ℓ : ℝ) ^ 6 * Wp ℓ (Dp ℓ) := by
    have h1 : (1 : ℝ) ≤ (Dp ℓ : ℝ) := by exact_mod_cast hDpos
    have h2 : (1 : ℝ) ≤ (Dp ℓ : ℝ) ^ 6 := one_le_pow₀ h1
    have h3 : (1 : ℝ) ≤ Wp ℓ (Dp ℓ) := one_le_Wp ℓ (Dp ℓ) hDpos
    have h4 : (1 : ℝ) ≤ 17179869184000000000000000 * (Dp ℓ : ℝ) ^ 6 := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 17179869184000000000000000 * (Dp ℓ : ℝ) ^ 6 * Wp ℓ (Dp ℓ) :=
          mul_le_mul h4 h3 (by norm_num) (by linarith)
  have hρpos : 0 < ρ := by
    rw [hρdef]; unfold rhoStar
    apply div_pos (by positivity) (by linarith)
  have hρle : ρ ≤ 1 := by
    rw [hρdef]; unfold rhoStar
    rw [div_le_one (by linarith)]
    have : α₀ ^ 2 ≤ 1 := pow_le_one₀ hα₀pos.le hα₀le
    linarith
  rcases km_iter hG ℓ hℓ α₀ hα₀pos hα₀ℓ A hfree hdens n ρ hρdef hρpos hρle hn (Jp ℓ + 1) le_rfl
    with hstop | ⟨Γ, ν, x, hΓ, hν, hν2, hreg, hd⟩
  · exact hstop
  · exfalso
    have hνpos : 0 < ν := by
      have := pow_pos hρpos (Jp ℓ + 1)
      linarith
    have hBpos : 0 < ((bohr Γ ν).card : ℝ) := km_card_bohr_pos Γ ν hνpos.le
    have hle : ((A.filter fun a => a - x ∈ bohr Γ ν).card : ℝ) ≤ (bohr Γ ν).card := by
      have : (A.filter fun a => a - x ∈ bohr Γ ν).card ≤ (bohr Γ ν).card := by
        apply Finset.card_le_card_of_injOn (fun a => a - x)
        · intro a ha
          exact (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).2
        · intro a _ b _ h
          simpa using h
      exact_mod_cast this
    have hq : (1 + 1 / 2048 : ℝ) ^ (Jp ℓ + 1) * α₀ * (bohr Γ ν).card ≤ 1 * (bohr Γ ν).card := by
      rw [one_mul]; exact le_trans hd hle
    have h1 : (1 + 1 / 2048 : ℝ) ^ (Jp ℓ + 1) * α₀ ≤ 1 := le_of_mul_le_mul_right hq hBpos
    have h3 := km_four_pow_le ℓ
    have h4 : (1 + 1 / 2048 : ℝ) ^ Jp ℓ ≤ (1 + 1 / 2048 : ℝ) ^ (Jp ℓ + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    have h6 := km_exp_le_four_pow ℓ
    have h8 : 0 < Real.exp (-(ℓ : ℝ)) := Real.exp_pos _
    have h9 : Real.exp (ℓ : ℝ) * Real.exp (-(ℓ : ℝ)) ≤ 4 ^ ℓ * Real.exp (-(ℓ : ℝ)) :=
      mul_le_mul_of_nonneg_right h6 h8.le
    have h5 : (2 : ℝ) ≤ 4 ^ ℓ * α₀ := by
      rw [hα₀def]
      linarith
    have h7 : (4 : ℝ) ^ ℓ * α₀ ≤ (1 + 1 / 2048 : ℝ) ^ (Jp ℓ + 1) * α₀ :=
      mul_le_mul_of_nonneg_right (h3.trans h4) hα₀pos.le
    linarith

/-! ## The final arithmetic -/

/-- `1 / rhoStar ≤ 2 ^ Ep ℓ`. -/
def Ep (ℓ : ℕ) : ℕ := 961 + 76 * ℓ
/-- The final bound is `|G| ≤ 2 ^ Qp ℓ`. -/
def Qp (ℓ : ℕ) : ℕ := 3 + 3 * ℓ + 2 * Dp ℓ * (105 + 7 * ℓ + Ep ℓ * Jp ℓ)

/-! ### Part `Arith` -/
/-! ## The final arithmetic -/

lemma ar_pow_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i j : ℕ} (hij : i ≤ j) : ℓ ^ i ≤ ℓ ^ j :=
  Nat.pow_le_pow_right hℓ hij

lemma ar_rp_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : rp ℓ ≤ 200002 * ℓ ^ 2 := by
  have h1 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
  unfold rp Pp
  calc 2 * (100000 * ℓ) * ℓ + 2 = 200000 * ℓ ^ 2 + 2 := by ring
    _ ≤ 200000 * ℓ ^ 2 + 2 * ℓ ^ 2 := by omega
    _ = 200002 * ℓ ^ 2 := by ring

lemma ar_kp_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : kp ℓ ≤ 6 * ℓ := by
  unfold kp; omega

lemma ar_mp_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : mp ℓ ≤ 1449565957914624 * ℓ ^ 4 := by
  unfold mp
  calc 768 * rp ℓ * (512 * kp ℓ) ^ 2 ≤ 768 * (200002 * ℓ ^ 2) * (512 * (6 * ℓ)) ^ 2 := by
        gcongr
        · exact ar_rp_le ℓ hℓ
        · exact ar_kp_le ℓ hℓ
    _ = 1449565957914624 * ℓ ^ 4 := by ring

lemma ar_Mp_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Mp ℓ ≤ 2319340322246388350993 * ℓ ^ 6 := by
  have h1 : 1 ≤ ℓ ^ 6 := Nat.one_le_pow _ _ hℓ
  have h2 : 3 + 2 * Pp ℓ * ℓ ≤ 200003 * ℓ ^ 2 := by
    have : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
    unfold Pp
    calc 3 + 2 * (100000 * ℓ) * ℓ = 200000 * ℓ ^ 2 + 3 := by ring
      _ ≤ 200000 * ℓ ^ 2 + 3 * ℓ ^ 2 := by omega
      _ = 200003 * ℓ ^ 2 := by ring
  unfold Mp
  calc 8 * (2 + mp ℓ * (3 + 2 * Pp ℓ * ℓ)) + 1
      ≤ 8 * (2 + 1449565957914624 * ℓ ^ 4 * (200003 * ℓ ^ 2)) + 1 := by
        gcongr
        exact ar_mp_le ℓ hℓ
    _ = 17 + 2319340322246388350976 * ℓ ^ 6 := by ring
    _ ≤ 17 * ℓ ^ 6 + 2319340322246388350976 * ℓ ^ 6 := by omega
    _ = 2319340322246388350993 * ℓ ^ 6 := by ring

lemma ar_Dp_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Dp ℓ ≤ 9500017959921206685667329 * ℓ ^ 7 := by
  have h1 : 1 ≤ ℓ ^ 7 := Nat.one_le_pow _ _ hℓ
  unfold Dp Jp
  calc 4096 * ℓ * Mp ℓ + 1 ≤ 4096 * ℓ * (2319340322246388350993 * ℓ ^ 6) + 1 := by
        gcongr
        exact ar_Mp_le ℓ hℓ
    _ = 9500017959921206685667328 * ℓ ^ 7 + 1 := by ring
    _ ≤ 9500017959921206685667328 * ℓ ^ 7 + ℓ ^ 7 := by omega
    _ = 9500017959921206685667329 * ℓ ^ 7 := by ring

theorem Qp_le (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Qp ℓ ≤ 10 ^ 32 * ℓ ^ 9 := by
  have h9 : 1 ≤ ℓ ^ 9 := Nat.one_le_pow _ _ hℓ
  have h19 : ℓ ≤ ℓ ^ 9 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 9 := ar_pow_le hℓ (by norm_num)
  have h2 : 1 ≤ ℓ ^ 2 := Nat.one_le_pow _ _ hℓ
  have h12 : ℓ ≤ ℓ ^ 2 := by
    calc ℓ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ 2 := ar_pow_le hℓ (by norm_num)
  have hD := ar_Dp_le ℓ hℓ
  have hin : 105 + 7 * ℓ + (961 + 76 * ℓ) * (4096 * ℓ) ≤ 4247664 * ℓ ^ 2 := by
    have e : 105 + 7 * ℓ + (961 + 76 * ℓ) * (4096 * ℓ) = 105 + 3936263 * ℓ + 311296 * ℓ ^ 2 := by ring
    rw [e]
    omega
  unfold Qp Ep Jp
  calc 3 + 3 * ℓ + 2 * Dp ℓ * (105 + 7 * ℓ + (961 + 76 * ℓ) * (4096 * ℓ))
      ≤ 3 * ℓ ^ 9 + 3 * ℓ ^ 9 + 2 * (9500017959921206685667329 * ℓ ^ 7) * (4247664 * ℓ ^ 2) := by
        gcongr
        omega
    _ = 80705768575421504950536858738918 * ℓ ^ 9 := by ring
    _ ≤ 10 ^ 32 * ℓ ^ 9 := by gcongr; norm_num

/-- `exp(ℓ)² ≤ 8^ℓ = 2^(3ℓ)`. -/
lemma ar_exp_sq_le (ℓ : ℕ) : Real.exp (ℓ : ℝ) ^ 2 ≤ 2 ^ (3 * ℓ) := by
  have h1 : Real.exp 1 ^ 2 ≤ 8 := by
    have := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith
  calc Real.exp (ℓ : ℝ) ^ 2 = (Real.exp 1 ^ ℓ) ^ 2 := by
        rw [← Real.exp_nat_mul (1 : ℝ) ℓ, mul_one]
    _ = (Real.exp 1 ^ 2) ^ ℓ := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ 8 ^ ℓ := by gcongr
    _ = 2 ^ (3 * ℓ) := by rw [pow_mul]; norm_num

/-- `1 ≤ α₀² 2^(3ℓ)` for `α₀ = 2 exp(-ℓ)`. -/
lemma ar_one_le (ℓ : ℕ) : 1 ≤ (2 * Real.exp (-(ℓ : ℝ))) ^ 2 * 2 ^ (3 * ℓ) := by
  have hee : Real.exp (-(ℓ : ℝ)) * Real.exp (ℓ : ℝ) = 1 := by rw [← Real.exp_add]; simp
  have h := ar_exp_sq_le ℓ
  have hsq : (2 * Real.exp (-(ℓ : ℝ))) ^ 2 * Real.exp (ℓ : ℝ) ^ 2 = 4 := by
    calc (2 * Real.exp (-(ℓ : ℝ))) ^ 2 * Real.exp (ℓ : ℝ) ^ 2
        = 4 * (Real.exp (-(ℓ : ℝ)) * Real.exp (ℓ : ℝ)) ^ 2 := by ring
      _ = 4 := by rw [hee]; norm_num
  have hpos : 0 ≤ (2 * Real.exp (-(ℓ : ℝ))) ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left h hpos
  linarith

/-- `Dp ℓ ≤ 2^(83 + 7ℓ)`: the logarithm of the rank bound is linear in `ℓ`. -/
lemma ar_Dp_two (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Dp ℓ ≤ 2 ^ (83 + 7 * ℓ) := by
  have h := ar_Dp_le ℓ hℓ
  have h2 : ℓ ≤ 2 ^ ℓ := (Nat.lt_two_pow_self (n := ℓ)).le
  calc Dp ℓ ≤ 9500017959921206685667329 * ℓ ^ 7 := h
    _ ≤ 2 ^ 83 * (2 ^ ℓ) ^ 7 := by
        gcongr
        norm_num
    _ = 2 ^ (83 + 7 * ℓ) := by ring

/-- `Mp ℓ ≤ 2^(71 + 6ℓ)`. -/
lemma ar_Mp_two (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : Mp ℓ ≤ 2 ^ (71 + 6 * ℓ) := by
  have h := ar_Mp_le ℓ hℓ
  have h2 : ℓ ≤ 2 ^ ℓ := (Nat.lt_two_pow_self (n := ℓ)).le
  calc Mp ℓ ≤ 2319340322246388350993 * ℓ ^ 6 := h
    _ ≤ 2 ^ 71 * (2 ^ ℓ) ^ 6 := by
        gcongr
        norm_num
    _ = 2 ^ (71 + 6 * ℓ) := by ring

/-- `(1/2)^E ≤ ρ`, i.e. `1 / rhoStar ≤ 2 ^ Ep ℓ`, with `Ep ℓ` linear in `ℓ`. -/
lemma ar_rho_ge (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (1 / 2 : ℝ) ^ Ep ℓ ≤ rhoStar ℓ (Dp ℓ) (2 * Real.exp (-(ℓ : ℝ))) := by
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : ℝ, α₀ = 2 * Real.exp (-(ℓ : ℝ)) := ⟨_, rfl⟩
  rw [← hα₀]
  have h1 : 1 ≤ α₀ ^ 2 * 2 ^ (3 * ℓ) := by rw [hα₀]; exact ar_one_le ℓ
  have hc0 : (17179869184000000000000000 : ℝ) ≤ 2 ^ 84 := by norm_num
  have hc1 : (3200 : ℝ) ≤ 2 ^ 12 := by norm_num
  have hDpos : 1 ≤ Dp ℓ := by unfold Dp; omega
  have hD : (Dp ℓ : ℝ) ≤ 2 ^ (83 + 7 * ℓ) := by exact_mod_cast ar_Dp_two ℓ hℓ
  have hM : (Mp ℓ : ℝ) ≤ 2 ^ (71 + 6 * ℓ) := by exact_mod_cast ar_Mp_two ℓ hℓ
  have hD0 : (0 : ℝ) ≤ Dp ℓ := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ Mp ℓ := Nat.cast_nonneg _
  have hE : (2 : ℝ) ^ Ep ℓ = 2 ^ 84 * (2 ^ (83 + 7 * ℓ)) ^ 6 *
      (2 ^ 12 * 2 ^ (83 + 7 * ℓ) * (2 ^ (71 + 6 * ℓ)) ^ 4) * 2 ^ (3 * ℓ) := by
    have e : Ep ℓ = 84 + (83 + 7 * ℓ) * 6 + (12 + (83 + 7 * ℓ) + (71 + 6 * ℓ) * 4) + 3 * ℓ := by
      unfold Ep
      ring
    rw [e, pow_add (2 : ℝ) (84 + (83 + 7 * ℓ) * 6 + (12 + (83 + 7 * ℓ) + (71 + 6 * ℓ) * 4)) (3 * ℓ),
      pow_add (2 : ℝ) (84 + (83 + 7 * ℓ) * 6) _, pow_add (2 : ℝ) 84 _,
      pow_add (2 : ℝ) (12 + (83 + 7 * ℓ)) _, pow_add (2 : ℝ) 12 (83 + 7 * ℓ),
      pow_mul (2 : ℝ) (83 + 7 * ℓ) 6, pow_mul (2 : ℝ) (71 + 6 * ℓ) 4]
  have hW : 0 < Wp ℓ (Dp ℓ) := Wp_pos ℓ (Dp ℓ) hDpos
  have hden : 0 < (17179869184000000000000000 : ℝ) * (Dp ℓ : ℝ) ^ 6 * Wp ℓ (Dp ℓ) := by
    have : (0 : ℝ) < Dp ℓ := by exact_mod_cast hDpos
    positivity
  unfold rhoStar
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) hden, one_mul, hE]
  unfold Wp
  calc (17179869184000000000000000 : ℝ) * (Dp ℓ : ℝ) ^ 6 * (3200 * (Dp ℓ : ℝ) * (Mp ℓ : ℝ) ^ 4)
      ≤ 2 ^ 84 * (2 ^ (83 + 7 * ℓ)) ^ 6 * (2 ^ 12 * 2 ^ (83 + 7 * ℓ) * (2 ^ (71 + 6 * ℓ)) ^ 4) := by
        gcongr
    _ ≤ 2 ^ 84 * (2 ^ (83 + 7 * ℓ)) ^ 6 * (2 ^ 12 * 2 ^ (83 + 7 * ℓ) * (2 ^ (71 + 6 * ℓ)) ^ 4) *
          (α₀ ^ 2 * 2 ^ (3 * ℓ)) := le_mul_of_one_le_right (by positivity) h1
    _ = α₀ ^ 2 * (2 ^ 84 * (2 ^ (83 + 7 * ℓ)) ^ 6 *
          (2 ^ 12 * 2 ^ (83 + 7 * ℓ) * (2 ^ (71 + 6 * ℓ)) ^ 4) * 2 ^ (3 * ℓ)) := by ring

/-- The hypothesis `hn` of `km_group` for `n = 2^(105 + 7ℓ + E J)`. -/
lemma ar_hn (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    8 * 409600 * (Dp ℓ : ℝ) <
      ((2 ^ (105 + 7 * ℓ + Ep ℓ * Jp ℓ) : ℕ) : ℝ) *
        (2 * rhoStar ℓ (Dp ℓ) (2 * Real.exp (-(ℓ : ℝ))) ^ Jp ℓ) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = rhoStar ℓ (Dp ℓ) (2 * Real.exp (-(ℓ : ℝ))) := ⟨_, rfl⟩
  rw [← hρ]
  have hρge : (1 / 2 : ℝ) ^ Ep ℓ ≤ ρ := by rw [hρ]; exact ar_rho_ge ℓ hℓ
  have hρJ : (1 / 2 : ℝ) ^ (Ep ℓ * Jp ℓ) ≤ ρ ^ Jp ℓ := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hρge _
  have hD : (Dp ℓ : ℝ) ≤ 2 ^ (83 + 7 * ℓ) := by exact_mod_cast ar_Dp_two ℓ hℓ
  have hhalf : (2 : ℝ) ^ (Ep ℓ * Jp ℓ) * (1 / 2) ^ (Ep ℓ * Jp ℓ) = 1 := by
    rw [← mul_pow]; norm_num
  have hpos : (0 : ℝ) < 2 ^ (105 + 7 * ℓ + Ep ℓ * Jp ℓ) := by positivity
  have h2D : (0 : ℝ) < 2 ^ (83 + 7 * ℓ) := by positivity
  push_cast
  calc 8 * 409600 * (Dp ℓ : ℝ) < 2 ^ 23 * 2 ^ (83 + 7 * ℓ) := by nlinarith
    _ = 2 ^ (105 + 7 * ℓ + Ep ℓ * Jp ℓ) * (2 * (1 / 2) ^ (Ep ℓ * Jp ℓ)) := by
        rw [pow_add (2 : ℝ) (105 + 7 * ℓ) (Ep ℓ * Jp ℓ)]
        calc (2 : ℝ) ^ 23 * 2 ^ (83 + 7 * ℓ)
            = 2 ^ (105 + 7 * ℓ) * 2 * ((2 : ℝ) ^ (Ep ℓ * Jp ℓ) * (1 / 2) ^ (Ep ℓ * Jp ℓ)) := by
              rw [hhalf]; ring
          _ = _ := by ring
    _ ≤ 2 ^ (105 + 7 * ℓ + Ep ℓ * Jp ℓ) * (2 * ρ ^ Jp ℓ) := by gcongr

/-- A 3AP-free set of density at least `2 e^{-ℓ}` in a group of odd order: `|G| ≤ 2 ^ Qp ℓ`. -/
theorem km_card_le (hG : Odd (Fintype.card G)) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (A : Finset G)
    (hfree : ThreeAPFree (A : Set G))
    (hdens : 2 * Real.exp (-(ℓ : ℝ)) * Fintype.card G ≤ A.card) :
    (Fintype.card G : ℝ) ≤ 2 ^ Qp ℓ := by
  have hgrp := km_group hG ℓ hℓ A hfree hdens _ (ar_hn ℓ hℓ)
  have h1 := ar_one_le ℓ
  have hQ : Qp ℓ = 3 + 3 * ℓ + (105 + 7 * ℓ + Ep ℓ * Jp ℓ) * (2 * Dp ℓ) := by unfold Qp; ring
  have hG0 : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ 2 ^ (3 * ℓ) := by positivity
  calc (Fintype.card G : ℝ)
      ≤ Fintype.card G * ((2 * Real.exp (-(ℓ : ℝ))) ^ 2 * 2 ^ (3 * ℓ)) :=
        le_mul_of_one_le_right hG0 h1
    _ = Fintype.card G * (2 * Real.exp (-(ℓ : ℝ))) ^ 2 * 2 ^ (3 * ℓ) := by ring
    _ ≤ 8 * (((2 ^ (105 + 7 * ℓ + Ep ℓ * Jp ℓ) : ℕ) : ℝ)) ^ (2 * Dp ℓ) * 2 ^ (3 * ℓ) := by
        gcongr
    _ = 2 ^ Qp ℓ := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, hQ, pow_add, pow_add]
        ring


/-! ### Part `Final` -/
/- ## The final arithmetic: from `km_card_le` to the bound for `r 3 N` -/

/-- The real-analytic core: if `a ≥ 1` elements form a set of density `2 e^{-ℓ}` only in groups of
size at most `2 ^ Qp ℓ`, then `a ≤ 6 N exp (-c (log N)^β)`. -/
theorem fin_real (N : ℕ) (hN : 2 ≤ N) (a : ℕ) (ha1 : 1 ≤ a) (haM : a ≤ 2 * N + 1)
    (hM : ∀ ℓ : ℕ, 1 ≤ ℓ → 2 * Real.exp (-(ℓ : ℝ)) * ((2 * N + 1 : ℕ) : ℝ) ≤ a →
      ((2 * N + 1 : ℕ) : ℝ) ≤ 2 ^ Qp ℓ) :
    (a : ℝ) ≤ 6 * N * Real.exp (-(1 / (10 ^ 32 * 3 ^ 9 : ℝ) ^ ((9 : ℕ) : ℝ)⁻¹) *
      (Real.log N) ^ ((9 : ℕ) : ℝ)⁻¹) := by
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = ((2 * N + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMdef] at hM
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hMN : M = 2 * N + 1 := by rw [hMdef]; push_cast; ring
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have haMr : (a : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast haM
  have hMpos : 0 < M := by linarith
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = a / M := ⟨_, rfl⟩
  have hαpos : 0 < α := by rw [hα]; positivity
  have hαle : α ≤ 1 := by rw [hα, div_le_one hMpos]; exact haMr
  have haα : (a : ℝ) = α * M := by rw [hα]; field_simp
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 / α) := ⟨_, rfl⟩
  have h2α : 2 ≤ 2 / α := by rw [le_div_iff₀ hαpos]; linarith
  have hLhalf : 1 / 2 ≤ L := by
    rw [hL]
    have h1 := Real.log_le_log (by norm_num) h2α
    have h2 := Real.log_two_gt_d9
    linarith
  have hexpL : Real.exp (-L) = α / 2 := by
    rw [hL, Real.exp_neg, Real.exp_log (by positivity)]
    field_simp
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ℓ = ⌈L⌉₊ := ⟨_, rfl⟩
  have hLℓ : L ≤ ℓ := by rw [hℓ]; exact Nat.le_ceil L
  have hℓL : (ℓ : ℝ) < L + 1 := by rw [hℓ]; exact Nat.ceil_lt_add_one (by linarith)
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact Nat.ceil_pos.2 (by linarith)
  have hdens : 2 * Real.exp (-(ℓ : ℝ)) * M ≤ a := by
    have h1 : Real.exp (-(ℓ : ℝ)) ≤ Real.exp (-L) := Real.exp_le_exp.2 (by linarith)
    have h2 : 2 * Real.exp (-(ℓ : ℝ)) * M ≤ 2 * Real.exp (-L) * M := by gcongr
    rw [hexpL] at h2
    rw [haα]
    linarith
  have hM2 := hM ℓ hℓ1 hdens
  have hQ : (Qp ℓ : ℝ) ≤ 10 ^ 32 * (ℓ : ℝ) ^ 9 := by exact_mod_cast Qp_le ℓ hℓ1
  have hlogM : Real.log M ≤ 10 ^ 32 * (ℓ : ℝ) ^ 9 := by
    have h1 : Real.log M ≤ Real.log (2 ^ Qp ℓ) := Real.log_le_log hMpos hM2
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h3 : (0 : ℝ) ≤ Qp ℓ := Nat.cast_nonneg _
    nlinarith
  have hℓ3L : (ℓ : ℝ) ≤ 3 * L := by linarith
  have hlogN : Real.log N ≤ Real.log M := Real.log_le_log (by linarith) (by linarith)
  have hlogN0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 10 ^ 32 * 3 ^ 9 := ⟨_, rfl⟩
  have hKpos : 0 < K := by rw [hK]; norm_num
  have hkey : Real.log N ≤ K * L ^ 9 := by
    calc Real.log N ≤ 10 ^ 32 * (ℓ : ℝ) ^ 9 := hlogN.trans hlogM
      _ ≤ 10 ^ 32 * (3 * L) ^ 9 := by gcongr
      _ = K * L ^ 9 := by rw [hK]; ring
  have hβ : (Real.log N / K) ^ ((9 : ℕ) : ℝ)⁻¹ ≤ L := by
    have h1 : Real.log N / K ≤ L ^ 9 := by rw [div_le_iff₀ hKpos]; linarith
    calc (Real.log N / K) ^ ((9 : ℕ) : ℝ)⁻¹ ≤ (L ^ 9) ^ ((9 : ℕ) : ℝ)⁻¹ :=
          Real.rpow_le_rpow (div_nonneg hlogN0 hKpos.le) h1 (by positivity)
      _ = L := Real.pow_rpow_inv_natCast (by linarith) (by norm_num)
  rw [Real.div_rpow hlogN0 hKpos.le] at hβ
  rw [← hK]
  have hcL : 1 / K ^ ((9 : ℕ) : ℝ)⁻¹ * Real.log N ^ ((9 : ℕ) : ℝ)⁻¹ ≤ L := by
    rw [one_div_mul_eq_div]
    exact hβ
  have hneg : -(1 / K ^ ((9 : ℕ) : ℝ)⁻¹) * Real.log N ^ ((9 : ℕ) : ℝ)⁻¹ =
      -(1 / K ^ ((9 : ℕ) : ℝ)⁻¹ * Real.log N ^ ((9 : ℕ) : ℝ)⁻¹) := by ring
  have hexp : Real.exp (-L) ≤
      Real.exp (-(1 / K ^ ((9 : ℕ) : ℝ)⁻¹) * Real.log N ^ ((9 : ℕ) : ℝ)⁻¹) := by
    rw [hneg]
    exact Real.exp_le_exp.2 (by linarith)
  calc (a : ℝ) = α * M := haα
    _ = α * (2 * N + 1) := by rw [hMN]
    _ ≤ 3 * N * α := by nlinarith
    _ = 6 * N * Real.exp (-L) := by rw [hexpL]; ring
    _ ≤ 6 * N * Real.exp (-(1 / K ^ ((9 : ℕ) : ℝ)⁻¹) * Real.log N ^ ((9 : ℕ) : ℝ)⁻¹) := by
        gcongr

/-- **The bound of Kelley–Meka type with the exponent of Bloom and Sisask**:
`r_3(N) ≤ C N exp (-c (log N)^(1/9))` for all `N ≥ 2`. -/
theorem kelley_meka_ninth : ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ N ≥ 2,
    (Erdos142.r 3 N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ ((1 : ℝ) / 9)) := by
  have e9 : (1 : ℝ) / 9 = ((9 : ℕ) : ℝ)⁻¹ := by norm_num
  rw [e9]
  refine ⟨6, by norm_num, 1 / (10 ^ 32 * 3 ^ 9 : ℝ) ^ ((9 : ℕ) : ℝ)⁻¹, by positivity, ?_⟩
  intro N hN
  rcases Nat.eq_zero_or_pos (Erdos142.r 3 N) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    positivity
  · have hR := r_three_le_addRothNumber_zmod N (2 * N + 1) (by omega)
    obtain ⟨A, -, hAcard, hAfree⟩ :=
      addRothNumber_spec (Finset.univ : Finset (ZMod (2 * N + 1)))
    have hAM : A.card ≤ 2 * N + 1 := by
      have := Finset.card_le_univ A
      rwa [ZMod.card] at this
    have hRA : Erdos142.r 3 N ≤ A.card := by rw [hAcard]; exact hR
    have hG : Odd (Fintype.card (ZMod (2 * N + 1))) := by
      rw [ZMod.card]; exact odd_two_mul_add_one N
    have key := fin_real N hN A.card (by omega) hAM (fun ℓ hℓ hd => by
      have := km_card_le hG ℓ hℓ A hAfree (by rw [ZMod.card]; exact hd)
      rwa [ZMod.card] at this)
    calc (Erdos142.r 3 N : ℝ) ≤ A.card := by exact_mod_cast hRA
      _ ≤ _ := key

/-- **Kelley–Meka bound for `r_3(N)`** in the form of the lane goal; the exponent is `β = 1/9`
(`kelley_meka_ninth`). -/
theorem kelley_meka : ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∃ β > (0 : ℝ), ∀ N ≥ 2,
    (Erdos142.r 3 N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ β) := by
  obtain ⟨C, hC, c, hc, h⟩ := kelley_meka_ninth
  exact ⟨C, hC, c, hc, 1 / 9, by norm_num, h⟩

/-! ### Part `LittleO` -/
/-- `L · exp(-c L^β) → 0` as `L → ∞`, for `c, β > 0`. -/
theorem lo_tendsto_mul_exp (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    Filter.Tendsto (fun L : ℝ => L * Real.exp (-c * L ^ β)) Filter.atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero β⁻¹ c hc).comp (tendsto_rpow_atTop hβ)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with L hL
  simp only [Function.comp]
  rw [Real.rpow_rpow_inv hL hβ.ne']

/-- `log N · exp(-c (log N)^β) → 0` along the naturals. -/
theorem lo_tendsto_nat (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    Filter.Tendsto (fun N : ℕ => Real.log N * Real.exp (-c * (Real.log N) ^ β))
      Filter.atTop (nhds 0) :=
  (lo_tendsto_mul_exp c β hc hβ).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- The case `k = 3` of `Erdos142.erdos_142.variants.lower` in the Erdős 142 file: `r_3(N) = o(N / log N)`. -/
theorem r_three_isLittleO :
    (fun N => (Erdos142.r 3 N : ℝ)) =o[Filter.atTop] (fun N : ℕ => N / (N : ℝ).log) := by
  obtain ⟨C, hC, c, hc, β, hβ, hKM⟩ := kelley_meka
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have hev := (lo_tendsto_nat c β hc hβ).eventually (gt_mem_nhds (div_pos hε hC))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with N hN hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hNnn : (0 : ℝ) ≤ N := by linarith
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (div_nonneg hNnn hlog.le)]
  have hb := hKM N hN2
  have hprod : C * (Real.log N * Real.exp (-c * (Real.log N) ^ β)) ≤ ε := by
    have := (lt_div_iff₀' hC).mp hN
    linarith
  calc (Erdos142.r 3 N : ℝ) ≤ C * N * Real.exp (-c * (Real.log N) ^ β) := hb
    _ ≤ ε * (N / Real.log N) := by
      rw [mul_div_assoc', le_div_iff₀ hlog]
      nlinarith [mul_le_mul_of_nonneg_left hprod hNnn]

end

end KM

/-! ### Part `LogPower`: `r_3(N) ≤ N / (log N)^s` for every real `s` and all large `N` (new in this file) -/

namespace KM

/-- `L^s · exp(-c L^β) → 0` as `L → ∞`, for `c, β > 0` and every real `s`. -/
theorem lp_tendsto_rpow_mul_exp (s c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    Filter.Tendsto (fun L : ℝ => L ^ s * Real.exp (-c * L ^ β)) Filter.atTop (nhds 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s * β⁻¹) c hc).comp
    (tendsto_rpow_atTop hβ)
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with L hL
  have e : β * (s * β⁻¹) = s := by
    field_simp
  simp only [Function.comp]
  rw [← Real.rpow_mul hL, e]

/-- `r_3(N) · (log N)^s ≤ N` for all large `N`, from `kelley_meka_ninth`. -/
theorem lp_r_three_mul_log_rpow (s : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, (Erdos142.r 3 N : ℝ) * Real.log (N : ℝ) ^ s ≤ (N : ℝ) := by
  obtain ⟨C, hC, c, hc, hKM⟩ := kelley_meka_ninth
  have hev := ((lp_tendsto_rpow_mul_exp s c (1 / 9) hc (by norm_num)).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (gt_mem_nhds (div_pos one_pos hC))
  filter_upwards [hev, Filter.eventually_ge_atTop 2] with N hN hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hNnn : (0 : ℝ) ≤ N := by linarith
  have hb := hKM N hN2
  simp only [Function.comp] at hN
  have hLs : 0 < Real.log N ^ s := Real.rpow_pos_of_pos hlog s
  have hprod : C * (Real.log N ^ s * Real.exp (-c * (Real.log N) ^ ((1 : ℝ) / 9))) ≤ 1 := by
    have := (lt_div_iff₀' hC).mp hN
    linarith
  calc (Erdos142.r 3 N : ℝ) * Real.log N ^ s
      ≤ (C * N * Real.exp (-c * (Real.log N) ^ ((1 : ℝ) / 9))) * Real.log N ^ s :=
        mul_le_mul_of_nonneg_right hb hLs.le
    _ = N * (C * (Real.log N ^ s * Real.exp (-c * (Real.log N) ^ ((1 : ℝ) / 9)))) := by ring
    _ ≤ N * 1 := mul_le_mul_of_nonneg_left hprod hNnn
    _ = N := mul_one _

/-- `r_3(N) ≤ N / (log N)^s` for all large `N`. -/
theorem lp_r_three_le_div (s : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, (Erdos142.r 3 N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ s := by
  filter_upwards [lp_r_three_mul_log_rpow s, Filter.eventually_ge_atTop 2] with N hN hN2
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog s)]
  exact hN

/-- `2 r_3(N) ≤ N / (log N)^s` for all large `N`. -/
theorem lp_two_r_three_le_div (s : ℝ) :
    ∀ᶠ N : ℕ in Filter.atTop, 2 * (Erdos142.r 3 N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ s := by
  have hlog2 : ∀ᶠ N : ℕ in Filter.atTop, (2 : ℝ) ≤ Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [lp_r_three_mul_log_rpow (s + 1), hlog2] with N hN hL
  have hlog : 0 < Real.log N := by linarith
  have hLs : 0 < Real.log N ^ s := Real.rpow_pos_of_pos hlog s
  rw [Real.rpow_add_one hlog.ne'] at hN
  rw [le_div_iff₀ hLs]
  have hr : (0 : ℝ) ≤ (Erdos142.r 3 N : ℝ) := Nat.cast_nonneg _
  have h1 : (Erdos142.r 3 N : ℝ) * Real.log N ^ s * 2 ≤
      (Erdos142.r 3 N : ℝ) * Real.log N ^ s * Real.log N :=
    mul_le_mul_of_nonneg_left hL (mul_nonneg hr hLs.le)
  nlinarith

/-- A `3`-AP-free subset of `{1, …, N}` has at most `r_3(N)` elements (with the literal `3`). -/
theorem lp_card_le_r_three {N : ℕ} (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hfree : (A : Set ℕ).IsAPOfLengthFree 3) : (A.card : ℝ) ≤ (Erdos142.r 3 N : ℝ) := by
  have h' : (A : Set ℕ).IsAPOfLengthFree ((3 : ℕ) : ℕ∞) := hfree
  exact_mod_cast card_le_r A hA h'

/-- Along `N = 2 ^ (t m)` with `t m → ∞`: `t m · r_3(2^(t m)) / 2^(t m) → 0`. -/
theorem lp_seq (t : ℕ → ℕ) (ht : Filter.Tendsto t Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun m : ℕ => (t m : ℝ) * ((Erdos142.r 3 (2 ^ t m) : ℝ) / (2 : ℝ) ^ t m))
      Filter.atTop (nhds 0) := by
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h2 : Filter.Tendsto (fun m : ℕ => 2 ^ t m) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2)).comp ht
  have ev := h2.eventually (lp_r_three_mul_log_rpow 2)
  have ev1 : ∀ᶠ m in Filter.atTop, 1 ≤ t m := ht.eventually_ge_atTop 1
  have hg : Filter.Tendsto (fun m : ℕ => (Real.log 2 ^ 2)⁻¹ / (t m : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat ((Real.log 2 ^ 2)⁻¹)).comp ht
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => by positivity) ?_ hg
  filter_upwards [ev, ev1] with m hm hm1
  have hT : (0 : ℝ) < (t m : ℝ) := by exact_mod_cast hm1
  have hP : (0 : ℝ) < (2 : ℝ) ^ t m := by positivity
  rw [Real.rpow_two] at hm
  push_cast at hm
  rw [Real.log_pow] at hm
  rw [← mul_div_assoc, div_le_div_iff₀ hP hT]
  have e : (t m : ℝ) * (Erdos142.r 3 (2 ^ t m) : ℝ) * (t m : ℝ) =
      (Real.log 2 ^ 2)⁻¹ * ((Erdos142.r 3 (2 ^ t m) : ℝ) * ((t m : ℝ) * Real.log 2) ^ 2) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hm (inv_nonneg.2 (sq_nonneg _))

end KM

/-! ### Part `Harmonic`: the reciprocals of a set without three-term progressions have a bounded sum
(new in this file) -/

namespace KM

/-- The dyadic majorant: `2` on the first `N₀` blocks, `2 / ((j + 1) log 2)^2` on all blocks. -/
noncomputable def hsB (N₀ : ℕ) (j : ℕ) : ℝ :=
  (if j < N₀ then 2 else 0) + 2 / Real.log 2 ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)

theorem hsB_summable (N₀ : ℕ) : Summable (hsB N₀) := by
  have h1 : Summable (fun j : ℕ => if j < N₀ then (2 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := Finset.range N₀)
      (fun j hj => if_neg (fun h => hj (Finset.mem_range.2 h)))
  have h2 : Summable (fun j : ℕ => 2 / Real.log 2 ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  exact h1.add h2

theorem hsB_nonneg (N₀ j : ℕ) : 0 ≤ hsB N₀ j := by
  unfold hsB
  have h1 : (0 : ℝ) ≤ if j < N₀ then (2 : ℝ) else 0 := by
    split_ifs <;> norm_num
  have h2 : (0 : ℝ) ≤ 2 / Real.log 2 ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
  linarith

/-- The block `{x ∈ S : 2^j ≤ x < 2^(j+1)}` contributes at most `|block| / 2^j`. -/
theorem hs_block (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) (j : ℕ) :
    ∑ x ∈ S.filter (fun x => Nat.log 2 x = j), (x : ℝ)⁻¹
      ≤ ((S.filter (fun x => Nat.log 2 x = j)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ := by
  calc ∑ x ∈ S.filter (fun x => Nat.log 2 x = j), (x : ℝ)⁻¹
      ≤ ∑ _x ∈ S.filter (fun x => Nat.log 2 x = j), ((2 : ℝ) ^ j)⁻¹ := by
        refine Finset.sum_le_sum (fun x hx => ?_)
        obtain ⟨hxS, hxj⟩ := Finset.mem_filter.1 hx
        have h0 : x ≠ 0 := (hpos x hxS).ne'
        have h1 : 2 ^ j ≤ x := by
          have := Nat.pow_log_le_self 2 h0
          rwa [hxj] at this
        have h2 : ((2 : ℝ) ^ j) ≤ (x : ℝ) := by exact_mod_cast h1
        exact inv_anti₀ (by positivity) h2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem hs_block_sub (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x) (j : ℕ) :
    S.filter (fun x => Nat.log 2 x = j) ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
  intro x hx
  obtain ⟨hxS, hxj⟩ := Finset.mem_filter.1 hx
  have h1 : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self one_lt_two x
  rw [hxj] at h1
  exact Finset.mem_Icc.2 ⟨hpos x hxS, h1.le⟩

/-- It suffices to exclude progressions separately within each dyadic block. -/
theorem dyadic_mass : ∃ C : ℝ, ∀ S : Finset ℕ, (∀ x ∈ S, 0 < x) →
    (∀ j : ℕ, ((S.filter (fun x => Nat.log 2 x = j) : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) →
    ∑ x ∈ S, (x : ℝ)⁻¹ ≤ C := by
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (lp_r_three_mul_log_rpow 2)
  have hL : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨∑' j, hsB N₀ j, fun S hpos hfree => ?_⟩
  have key := Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image (Nat.log 2)) (g := Nat.log 2)
    (fun x hx => Finset.mem_image_of_mem _ hx) (fun x : ℕ => (x : ℝ)⁻¹)
  rw [← key]
  refine le_trans (Finset.sum_le_sum (fun j _ => ?_))
    ((hsB_summable N₀).sum_le_tsum _ (fun j _ => hsB_nonneg N₀ j))
  have hsub := hs_block_sub S hpos j
  have hblk := hs_block S hpos j
  have hP : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  have hJ : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hcard1 : ((S.filter (fun x => Nat.log 2 x = j)).card : ℝ) ≤ 2 * (2 : ℝ) ^ j := by
    have h := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel, pow_succ] at h
    have h' : ((S.filter (fun x => Nat.log 2 x = j)).card : ℝ) ≤ ((2 ^ j * 2 : ℕ) : ℝ) :=
      Nat.cast_le.2 h
    push_cast at h'
    linarith
  unfold hsB
  by_cases hj : j < N₀
  · rw [if_pos hj]
    have h2 : (0 : ℝ) ≤ 2 / Real.log 2 ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have h3 : ((S.filter (fun x => Nat.log 2 x = j)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ ≤ 2 := by
      calc ((S.filter (fun x => Nat.log 2 x = j)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹
          ≤ (2 * (2 : ℝ) ^ j) * ((2 : ℝ) ^ j)⁻¹ :=
            mul_le_mul_of_nonneg_right hcard1 (inv_nonneg.2 hP.le)
        _ = 2 := by field_simp
    linarith
  · rw [if_neg hj, zero_add]
    have hfree' := hfree j
    have hcard2 := lp_card_le_r_three _ hsub hfree'
    have hbig : N₀ ≤ 2 ^ (j + 1) := by
      have h1 : j + 1 < 2 ^ (j + 1) := Nat.lt_two_pow_self
      omega
    have hN := hN₀ (2 ^ (j + 1)) hbig
    rw [Real.rpow_two] at hN
    push_cast at hN
    rw [Real.log_pow, pow_succ] at hN
    have e : 2 / Real.log 2 ^ 2 * (1 / ((j + 1 : ℕ) : ℝ) ^ 2)
        = 2 / (((j + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by
      field_simp
    rw [e, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_right hblk (by positivity)) ?_
    calc ((S.filter (fun x => Nat.log 2 x = j)).card : ℝ) * ((2 : ℝ) ^ j)⁻¹ *
          (((j + 1 : ℕ) : ℝ) * Real.log 2) ^ 2
        ≤ (Erdos142.r 3 (2 ^ (j + 1)) : ℝ) * ((2 : ℝ) ^ j)⁻¹ *
          (((j + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard2 ?_) (by positivity)
          exact inv_nonneg.2 hP.le
      _ = ((Erdos142.r 3 (2 ^ (j + 1)) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2) ^ 2) *
          ((2 : ℝ) ^ j)⁻¹ := by ring
      _ ≤ ((2 : ℝ) ^ j * 2) * ((2 : ℝ) ^ j)⁻¹ :=
          mul_le_mul_of_nonneg_right hN (inv_nonneg.2 hP.le)
      _ = 2 := by field_simp

end KM

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H1_R1_H2_R2.H1 := by
  obtain ⟨C, hC⟩ := KM.dyadic_mass
  refine ⟨C + C, ?_⟩
  intro P hP S hS hno
  have hpos (x : ℕ) (hx : x ∈ S) : 0 < x := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (hS hx)
    exact lt_of_le_of_lt (Nat.zero_le _) (hP.1 p hp).1
  let low (x : ℕ) := 2 * x < 3 * 2 ^ Nat.log 2 x
  have piece (Q : ℕ → Prop) [DecidablePred Q]
      (same : ∀ a z, Q a → Q z → (low a ↔ low z)) :
      ∑ x ∈ S.filter Q, (x : ℝ)⁻¹ ≤ C := by
    apply hC _ (fun x hx => hpos x (Finset.mem_filter.mp hx).1)
    intro j
    apply (KM.isAPOfLengthFree_iff (k := 3) (by decide) _).2
    intro a d hd h
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    simp only [zero_mul, add_zero, one_mul, Finset.mem_coe, Finset.mem_filter] at h0 h1 h2
    have ha := Nat.pow_log_le_self 2 (hpos a h0.1.1).ne'
    have hz : a + 2 * d < 2 ^ (Nat.log 2 (a + 2 * d)).succ :=
      Nat.lt_pow_succ_log_self one_lt_two (a + 2 * d)
    have he := same a (a + 2 * d) h0.1.2 h2.1.2
    unfold low at he
    rw [h0.2, h2.2] at he
    rw [h0.2] at ha
    rw [h2.2, pow_succ] at hz
    refine hno ⟨a, d, hd, by omega, ?_⟩
    intro x hx
    change x ∈ ({a, a+d, a+2*d} : Finset ℕ) at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h0.1.1
    · exact h1.1.1
    · exact h2.1.1
  classical
  rw [← Finset.sum_filter_add_sum_filter_not S low (fun x : ℕ => (x : ℝ)⁻¹)]
  exact add_le_add (piece low (fun _ _ ha hz => iff_of_true ha hz))
    (piece (fun x => ¬ low x) (fun _ _ ha hz => iff_of_false ha hz))
