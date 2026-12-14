-- Generalized extremal-exponent/product-support argument reused from zdm/zgx.
import OMAReductions.R_mo_513417_R1_H2_R1
import Mathlib

-- Reduction mo-513417.R1.H2.R1.H2.R1 of step mo-513417.R1.H2.R1.H2
-- Credit: @MBimrose

/-!
The step asks that the twisted 4x4 determinant is never a single monomial for parity-constrained
`f : Fin 4 -> F_2[Z^3]` with odd total support `11 <= n <= 20`.

This reduction removes the degenerate end of the step.  `H1` is the case in which at most one of
the four slices `f 0, ..., f 3` is nonzero: then column `j` of `M f` has its only nonzero entry in
row `j ^^^ k` for the one nonzero slice `k`, so the determinant is (up to sign) the product of the
four twists of that slice, and `single_slice_card_ne_one` shows it has at least two terms.  That
case is proved here (`h1_proof`), so the step follows from `H2` alone (`main_of_h2`); `H2` is the
remaining case of at least two nonzero slices and is the open part.

The number of nonzero slices is written `sum i, min 1 (card (support (f i)))`: it counts a nonzero
slice as one and a zero slice as zero, and unlike a `Finset.filter` it needs no decidability.
-/

noncomputable section

namespace OMA.R_mo_513417_R1_H2_R1_H2_R1
/-- The Laurent polynomial ring `F_2[Z^3]`. -/
private abbrev HR : Type := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)

/-- The sign twist of the reduction. -/
private def D (i : Fin 4) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun k => if i = 0 ∨ i.val = k.val + 1 then x k else -x k

/-- The parity class table of the reduction. -/
private def B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]

/-- `D i` as an additive endomorphism. -/
private def Dadd (i : Fin 4) : (Fin 3 → ℤ) →+ (Fin 3 → ℤ) where
  toFun := D i
  map_zero' := by funext k; simp [D]
  map_add' := by
    intro x y; funext k
    by_cases h : i = 0 ∨ i.val = k.val + 1 <;> simp [D, h, add_comm]

/-- The twisted image map `mapDomain (D i)` as a ring homomorphism. -/
private def MA (i : Fin 4) : HR →+* HR := AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (Dadd i)

/-- The matrix of the reduction. -/
private def M (f : Fin 4 → HR) : Matrix (Fin 4) (Fin 4) HR :=
  Matrix.of (fun i j => AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))

/-- The total support size of the four slices. -/
private def nf (f : Fin 4 → HR) : ℕ := ∑ i, (f i).coeff.support.card

/-! ### The twist API -/

lemma MA_apply (i : Fin 4) (x : HR) : MA i x = AddMonoidAlgebra.mapDomain (D i) x := rfl

lemma D_invol (i : Fin 4) (x : Fin 3 → ℤ) : D i (D i x) = x := by
  funext k
  by_cases h : i = 0 ∨ i.val = k.val + 1 <;> simp [D, h]

lemma D_inj (i : Fin 4) : Function.Injective (D i) := by
  intro a b hab
  have h := congrArg (D i) hab
  rwa [D_invol, D_invol] at h

/-- Coefficient formula for the twisted image. -/
lemma coeff_MA (i : Fin 4) (x : HR) (e : Fin 3 → ℤ) :
    (MA i x).coeff e = x.coeff (D i e) := by
  have hcoe : (MA i x).coeff = Finsupp.mapDomain (D i) x.coeff := rfl
  rw [hcoe]
  have h := Finsupp.mapDomain_apply (D_inj i) x.coeff (D i e)
  rwa [D_invol] at h

lemma MA_eq_zero_iff (i : Fin 4) (x : HR) : MA i x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hc : ∀ e, x.coeff e = 0 := by
      intro e
      have h1 : (MA i x).coeff (D i e) = 0 := by rw [h]; rfl
      rwa [coeff_MA, D_invol] at h1
    exact AddMonoidAlgebra.coeff_injective (Finsupp.ext hc)
  · intro h; rw [h, map_zero]

lemma MA_ne_zero_iff (i : Fin 4) (x : HR) : MA i x ≠ 0 ↔ x ≠ 0 := by
  exact not_congr (MA_eq_zero_iff i x)

/-- The twisted image never shrinks the support. -/
lemma support_card_MA (i : Fin 4) (x : HR) :
    x.coeff.support.card ≤ (MA i x).coeff.support.card := by
  apply Finset.card_le_card_of_injOn (f := D i) (s := x.coeff.support)
    (t := (MA i x).coeff.support)
  · intro a ha
    simp only [Finset.mem_coe, Finsupp.mem_support_iff] at ha ⊢
    rw [coeff_MA, D_invol]
    exact ha
  · intro a _ b _ hab
    exact D_inj i hab

/-- `(-1 : HR) = 1`, i.e. the coefficient ring has characteristic two. -/
lemma neg_one_eq_one : (-1 : HR) = 1 := by
  ext e
  by_cases h : e = 0 <;> simp [h, AddMonoidAlgebra.one_def]

/-- Unit scalars are invisible in the coefficient ring. -/
lemma units_smul_eq_self (u : ℤˣ) (y : HR) : u • y = y := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · rw [Units.smul_def, show ((-1 : ℤˣ) : ℤ) = -1 from rfl, neg_one_smul,
      show -y = (-1 : HR) * y from (neg_one_mul y).symm, neg_one_eq_one, one_mul]

/-- Signs are invisible in the coefficient ring. -/
lemma sign_cast_eq_one (σ : Equiv.Perm (Fin 4)) : ((σ.sign : ℤ) : HR) = 1 := by
  rcases Int.units_eq_one_or σ.sign with h | h
  · simp [h]
  · rw [h]; push_cast; exact neg_one_eq_one

/-- The four twists sum to zero on exponents: this is why a single-monomial slice has the
monomial determinant `X^0`. -/
lemma sum_D_eq_zero (e : Fin 3 → ℤ) : ∑ i : Fin 4, D i e = 0 := by
  funext k
  fin_cases k <;> simp [Fin.sum_univ_succ, D, two_mul]

/-! ### Extremal exponents and the product-support lemma -/

/-- The lexicographic additive homomorphism used to pick extreme exponents. -/
private def lexHom : (Fin 3 → ℤ) →+ Lex (Fin 3 → ℤ) where
  toFun x := toLex x
  map_zero' := rfl
  map_add' := fun _ _ => rfl

lemma lexHom_inj : Function.Injective lexHom := fun _ _ h => toLex.injective h

/-- Multiplication never cancels the extreme exponents of the factors. -/
lemma extreme_mem_mul {L : Type} [AddCommGroup L] [LinearOrder L] [IsOrderedAddMonoid L]
    [AddLeftStrictMono L] [AddRightStrictMono L]
    (φ : (Fin 3 → ℤ) →+ L) (hφ : Function.Injective φ)
    {a b : HR} {x y : Fin 3 → ℤ}
    (hx : x ∈ a.coeff.support) (hy : y ∈ b.coeff.support)
    (hxa : ∀ z ∈ a.coeff.support, φ z ≤ φ x)
    (hyb : ∀ z ∈ b.coeff.support, φ z ≤ φ y) :
    x + y ∈ (a * b).coeff.support := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single y, if_pos rfl]
    · exact mul_ne_zero (Finsupp.mem_support_iff.mp hx) (Finsupp.mem_support_iff.mp hy)
    · intro y' _ hne
      exact if_neg fun h => hne (add_left_cancel h)
    · exact fun h => (h hy).elim
  · intro x' hx' hne
    refine Finset.sum_eq_zero fun y' hy' => if_neg ?_
    intro h
    have hlt : φ x' < φ x := (hxa x' hx').lt_of_ne fun hc => hne (hφ hc)
    have hh : φ x' + φ y' < φ x + φ y := add_lt_add_of_lt_of_le hlt (hyb y' hy')
    exact hh.ne (by simpa only [map_add] using congrArg φ h)
  · exact fun h => (h hx).elim

/-- **A product of nonzero Laurent polynomials with a non-monomial factor is non-monomial.** -/
theorem card_support_mul_ge_two {a b : HR} (ha : 2 ≤ a.coeff.support.card)
    (hb : b ≠ 0) : 2 ≤ (a * b).coeff.support.card := by
  classical
  have hane : a.coeff.support.Nonempty := Finset.card_pos.mp (by omega)
  have hbne : b.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hb (AddMonoidAlgebra.coeff_injective h)
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image a.coeff.support lexHom hane
  obtain ⟨x', hx', hxmin⟩ := Finset.exists_min_image a.coeff.support lexHom hane
  obtain ⟨y, hy, hymax⟩ := Finset.exists_max_image b.coeff.support lexHom hbne
  obtain ⟨y', hy', hymin⟩ := Finset.exists_min_image b.coeff.support lexHom hbne
  have hxt : x ≠ x' := by
    rintro rfl
    have hall : ∀ u ∈ a.coeff.support, u = x := fun u hu =>
      lexHom_inj (le_antisymm (hxmax u hu) (hxmin u hu))
    have h1 : a.coeff.support.card ≤ 1 :=
      Finset.card_le_one.mpr fun u hu v hv => by rw [hall u hu, hall v hv]
    omega
  have htop : x + y ∈ (a * b).coeff.support :=
    extreme_mem_mul lexHom lexHom_inj hx hy hxmax hymax
  have hbot : x' + y' ∈ (a * b).coeff.support :=
    extreme_mem_mul (-lexHom) (fun _ _ h => lexHom_inj (neg_injective h)) hx' hy'
      (fun z hz => neg_le_neg (hxmin z hz)) (fun z hz => neg_le_neg (hymin z hz))
  have hlt : lexHom x' + lexHom y' < lexHom x + lexHom y :=
    add_lt_add_of_lt_of_le
      (lt_of_le_of_ne (hxmin x hx) fun hc => hxt (lexHom_inj hc).symm)
      (hymin y hy)
  have hne : x + y ≠ x' + y' := by
    intro h
    rw [← map_add, ← map_add, h] at hlt
    exact (lt_irrefl _) hlt
  exact Finset.one_lt_card.mpr ⟨x + y, htop, x' + y', hbot, hne⟩

/-- The finset version of `card_support_mul_ge_two`. -/
theorem prod_support_card_ge_two {ι : Type*} (s : Finset ι) (g : ι → HR)
    (hne : ∀ i ∈ s, g i ≠ 0) (hbig : ∃ i ∈ s, 2 ≤ (g i).coeff.support.card) :
    2 ≤ (∏ i ∈ s, g i).coeff.support.card := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hbig (by simp)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hne_a : g a ≠ 0 := hne a (Finset.mem_insert_self _ _)
    have hne_s : ∀ i ∈ s, g i ≠ 0 := fun i hi => hne i (Finset.mem_insert_of_mem hi)
    have hprod : (∏ i ∈ s, g i) ≠ 0 := Finset.prod_ne_zero_iff.mpr hne_s
    by_cases hbig_a : 2 ≤ (g a).coeff.support.card
    · exact card_support_mul_ge_two hbig_a hprod
    · have hbig_s : ∃ i ∈ s, 2 ≤ (g i).coeff.support.card := by
        obtain ⟨i, hi, h⟩ := hbig
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact absurd h hbig_a
        · exact ⟨i, hi, h⟩
      have hs := ih hne_s hbig_s
      rw [mul_comm]
      exact card_support_mul_ge_two hs hne_a

/-! ### The determinant expansion -/

/-- The determinant as a sum over permutations, in the row-index form. -/
lemma det_eq_sum (f : Fin 4 → HR) :
    (M f).det = ∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ •
      ∏ i : Fin 4, AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ σ i)) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  rfl

/-! ### The single-slice case -/

lemma xor_left_cancel (i j : Fin 4) : i ^^^ (i ^^^ j) = j := by revert i j; decide

lemma xor_right_cancel (i j : Fin 4) : (i ^^^ j) ^^^ j = i := by revert i j; decide

lemma xor_eq_iff (i j k : Fin 4) : (i ^^^ j = k) ↔ (j = i ^^^ k) := by revert i j k; decide

/-- The permutation `i ↦ i ^^^ k`. -/
private def xorPerm (k : Fin 4) : Equiv.Perm (Fin 4) where
  toFun i := i ^^^ k
  invFun i := i ^^^ k
  left_inv i := xor_right_cancel i k
  right_inv i := xor_right_cancel i k

/-- With only one nonzero slice the determinant is a single product of its four twists. -/
theorem det_of_single_slice (f : Fin 4 → HR) (k : Fin 4) (hzero : ∀ j, j ≠ k → f j = 0) :
    (M f).det = ∏ i : Fin 4, MA i (f k) := by
  classical
  rw [det_eq_sum, Finset.sum_eq_single (xorPerm k)]
  · rw [units_smul_eq_self]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← MA_apply]
    show AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ (xorPerm k) i)) =
      AddMonoidAlgebra.mapDomain (D i) (f k)
    rw [show i ^^^ (xorPerm k) i = k from xor_left_cancel i k]
  · intro σ _ hσ
    have hne : ∃ i, σ i ≠ i ^^^ k := by
      by_contra hall
      refine hσ (Equiv.ext fun i => ?_)
      show σ i = i ^^^ k
      simpa using not_not.mp (not_exists.mp hall i)
    obtain ⟨i, hi⟩ := hne
    have hk : i ^^^ σ i ≠ k := fun h => hi ((xor_eq_iff i (σ i) k).mp h)
    have hprod : (∏ i : Fin 4, AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ σ i))) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [← MA_apply, hzero _ hk, map_zero]
    rw [hprod, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ (xorPerm k)) h

/-- **Single-slice odd case:** if at most one slice is nonzero and the total support is at
least two, the determinant is not a monomial.  (No parity hypothesis and no upper bound on `n`
is needed; the odd hypothesis only matches the reduction's case split.) -/
theorem single_slice_card_ne_one (f : Fin 4 → HR) (k : Fin 4)
    (hzero : ∀ j, j ≠ k → f j = 0) (hn : 2 ≤ nf f) :
    (M f).det.coeff.support.card ≠ 1 := by
  classical
  rw [det_of_single_slice f k hzero]
  have hcard : (f k).coeff.support.card = nf f := by
    show (f k).coeff.support.card = ∑ i, (f i).coeff.support.card
    rw [Finset.sum_eq_single k]
    · intro j _ hj; rw [hzero j hj]; simp
    · exact fun h => absurd (Finset.mem_univ k) h
  have hfk : f k ≠ 0 := by
    intro h
    rw [h] at hcard
    simp at hcard
    omega
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin 4)), MA i (f k) ≠ 0 :=
    fun i _ => (MA_ne_zero_iff i (f k)).mpr hfk
  have hbig : ∃ i ∈ (Finset.univ : Finset (Fin 4)), 2 ≤ (MA i (f k)).coeff.support.card :=
    ⟨k, Finset.mem_univ k, by have := support_card_MA k (f k); omega⟩
  have h2 := prod_support_card_ge_two Finset.univ (fun i => MA i (f k)) hne hbig
  omega

/-- The `Odd`-hypothesis form of the single-slice case, matching the reduction's case split. -/
theorem single_slice_odd_card_ne_one (f : Fin 4 → HR) (k : Fin 4)
    (hzero : ∀ j, j ≠ k → f j = 0) (hn : 2 ≤ nf f) (_hodd : Odd (nf f)) :
    (M f).det.coeff.support.card ≠ 1 :=
  single_slice_card_ne_one f k hzero hn

/-! ### The two halves -/

/-- At most one nonzero slice: the determinant is never a single monomial. -/
def H1 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    11 ≤ ∑ i, (f i).coeff.support.card →
    (∑ i, (f i).coeff.support.card) ≤ 20 →
    (∑ i, min 1 (f i).coeff.support.card) ≤ 1 →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

/-- At least two nonzero slices, odd total support: the determinant is never a single monomial. -/
def H2 : Prop :=
  let R := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)
  let D := fun (i : Fin 4) (x : Fin 3 → ℤ) (k : Fin 3) ↦
    if i = 0 ∨ i.val = k.val + 1 then x k else -x k
  let B : Fin 4 → Fin 3 → ℤ := ![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]]
  ∀ f : Fin 4 → R,
    (∀ i x, x ∈ (f i).coeff.support → ∀ k, x k % 2 = B i k) →
    Odd (∑ i, (f i).coeff.support.card) →
    11 ≤ ∑ i, (f i).coeff.support.card →
    (∑ i, (f i).coeff.support.card) ≤ 20 →
    2 ≤ (∑ i, min 1 (f i).coeff.support.card) →
    let M := Matrix.of (fun i j ↦ AddMonoidAlgebra.mapDomain (D i) (f (i ^^^ j)))
    M.det.coeff.support.card ≠ 1

/-! ### `H1` is proved -/

private lemma slice_term_eq_one (f : Fin 4 → HR) (i : Fin 4) (hi : f i ≠ 0) :
    min 1 (f i).coeff.support.card = 1 := by
  have hpos : 0 < (f i).coeff.support.card :=
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr
      (fun h => hi (AddMonoidAlgebra.coeff_injective h)))
  omega

private lemma at_most_one_slice (f : Fin 4 → HR)
    (h : (∑ i, min 1 (f i).coeff.support.card) ≤ 1) :
    ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j := by
  classical
  intro i j hi hj
  by_contra hne
  have hpair : (∑ x ∈ ({i, j} : Finset (Fin 4)), min 1 (f x).coeff.support.card) = 2 := by
    rw [Finset.sum_pair hne, slice_term_eq_one f i hi, slice_term_eq_one f j hj]
  have hmono : (∑ x ∈ ({i, j} : Finset (Fin 4)), min 1 (f x).coeff.support.card)
      ≤ ∑ x, min 1 (f x).coeff.support.card :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun x _ _ => Nat.zero_le _)
  omega

theorem h1_proof : H1 := by
  dsimp only [H1]
  intro f hpar h11 h20 hcard
  classical
  have honly := at_most_one_slice f (by simpa using hcard)
  obtain ⟨k, hk⟩ : ∃ k, f k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i, (f i).coeff.support.card = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [hall i]
    omega
  have hother : ∀ j, j ≠ k → f j = 0 := by
    intro j hj
    by_contra hjne
    exact hj (honly j k hjne hk)
  have hn : 2 ≤ nf f := by
    show 2 ≤ ∑ i, (f i).coeff.support.card
    omega
  exact single_slice_card_ne_one f k hother hn

theorem main : H1 → H2 → OMA.R_mo_513417_R1_H2_R1.H2 := by
  intro h1 h2 f hpar
  dsimp only
  intro hodd h11 h20
  rcases Nat.lt_or_ge (∑ i, min 1 (f i).coeff.support.card) 2 with h | h
  · exact h1 f hpar h11 h20 (by omega)
  · exact h2 f hpar hodd h11 h20 h

/-- The step follows from `H2` alone: `H1` is discharged above. -/
theorem main_of_h2 : H2 → OMA.R_mo_513417_R1_H2_R1.H2 := fun h2 => main h1_proof h2

end OMA.R_mo_513417_R1_H2_R1_H2_R1
