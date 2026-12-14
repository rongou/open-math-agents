import OMAStatements.S_mo_321346
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2

-- Crux: for each universe u, let k be ULift.{u} ℚ with the lifted number field structure.
-- There exist v : NumberField.FinitePlace k and r : v.maximalIdeal.adicCompletion k
-- such that r ^ 2 = -1.

namespace Counterexample

open Polynomial

private theorem padicRoot [Fact (Nat.Prime 5)] : ∃ x : ℚ_[5], x ^ 2 = -1 := by
  have h : ‖(5 : ℤ_[5])‖ < 1 := by
    apply (PadicInt.norm_lt_one_iff_dvd _).2
    exact dvd_refl _
  have h4 : ‖(4 : ℤ_[5])‖ = 1 := by
    refine le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt ?_)
    intro hlt
    have hd := (PadicInt.norm_lt_one_iff_dvd _).1 hlt
    have hd1 : (5 : ℤ_[5]) ∣ 1 := by
      convert dvd_sub (dvd_refl (5 : ℤ_[5])) hd using 1 <;> norm_num
    exact (not_lt_of_ge (by simp : (1 : ℝ) ≤ ‖(1 : ℤ_[5])‖))
      ((PadicInt.norm_lt_one_iff_dvd _).2 hd1)
  have hb : ‖aeval (2 : ℤ_[5]) (X ^ 2 + C (1 : ℤ_[5]))‖ <
      ‖aeval (2 : ℤ_[5]) (derivative (X ^ 2 + C (1 : ℤ_[5])))‖ ^ 2 := by
    simp only [map_add, map_pow, aeval_X, aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, derivative_add, derivative_C, add_zero, derivative_pow,
      derivative_X, mul_one, map_mul, map_natCast]
    have hn : (2 : ℤ_[5]) ^ 2 + 1 = 5 := by norm_num
    have hd : ((2 : ℕ) : ℤ_[5]) * 2 ^ (2 - 1) = 4 := by norm_num
    rw [hn, hd, h4, one_pow]
    exact h
  obtain ⟨x, hx, -⟩ := hensels_lemma hb
  simp at hx
  have hx2 : x ^ 2 = -1 := eq_neg_of_add_eq_zero_left hx
  refine ⟨x, ?_⟩
  exact (map_pow (PadicInt.Coe.ringHom (p := 5)) x 2).symm.trans
    (by rw [hx2]; simp)

private theorem localRoot : ∃ v : NumberField.FinitePlace ℚ,
    ∃ r : v.maximalIdeal.adicCompletion ℚ, r ^ 2 = -1 := by
  let p : Nat.Primes := ⟨5, by decide⟩
  let prime := (Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm p
  refine ⟨NumberField.FinitePlace.mk prime, ?_⟩
  rw [NumberField.FinitePlace.maximalIdeal_mk]
  change ∃ r : prime.adicCompletion ℚ, r ^ 2 = -1
  let e := Padic.adicCompletionEquiv (R := NumberField.RingOfIntegers ℚ) p
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨r, hr⟩ := padicRoot
  exact ⟨e r, by rw [← map_pow, hr, map_neg, map_one]⟩

end Counterexample

open Matrix

namespace Counterexample

private abbrev M₂ (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev M₄ (R : Type*) := Matrix (Fin 4) (Fin 4) R

private def e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv

private def blocks {R : Type*} [CommRing R] (A B C D : M₂ R) : M₄ R :=
  reindexRingEquiv R e (fromBlocks A B C D)

private theorem blocks_mul {R : Type*} [CommRing R] (A B C D A' B' C' D' : M₂ R) :
    blocks A B C D * blocks A' B' C' D' =
      blocks (A * A' + B * C') (A * B' + B * D') (C * A' + D * C') (C * B' + D * D') := by
  simp only [blocks, ← map_mul, fromBlocks_multiply]

private theorem blocks_one {R : Type*} [CommRing R] : blocks (1 : M₂ R) 0 0 1 = 1 := by
  simp [blocks, fromBlocks_one]

private theorem blocks_diag {R : Type*} [CommRing R] (a b : Fin 2 → R) :
    blocks (diagonal a) 0 0 (diagonal b) = diagonal (Sum.elim a b ∘ e.symm) := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [blocks, reindexRingEquiv, reindex_apply, diagonal_apply]

private def blockGL {R : Type*} [CommRing R] (x y : GL (Fin 2) R) : GL (Fin 4) R where
  val := blocks x.val 0 0 y.val
  inv := blocks x⁻¹.val 0 0 y⁻¹.val
  val_inv := by simp [blocks_mul, blocks_one]
  inv_val := by simp [blocks_mul, blocks_one]

private def productGL {R : Type*} [CommRing R] :
    GL (Fin 2) R × GL (Fin 2) R →* GL (Fin 4) R where
  toFun p := blockGL p.1 p.2
  map_one' := Units.ext (by simp [blockGL, blocks_one])
  map_mul' p q := Units.ext (by simp [blockGL, blocks_mul])

private theorem productGL_injective {R : Type*} [CommRing R] :
    Function.Injective (productGL (R := R)) := by
  intro x y h
  have H := congrArg (fun g : GL (Fin 4) R => g.val) h
  change blocks x.1.val 0 0 x.2.val = blocks y.1.val 0 0 y.2.val at H
  have h' := fromBlocks_inj.mp ((reindexRingEquiv R e).injective H)
  exact Prod.ext (Units.ext h'.1) (Units.ext h'.2.2.2)

private def J {R : Type*} [CommRing R] : M₄ R := blocks 0 1 (-1) 0

private theorem Jsq {R : Type*} [CommRing R] : (J : M₄ R) * J = -1 := by
  simp only [J, blocks_mul]
  simp only [zero_mul, zero_add, mul_neg, mul_one, mul_zero, add_zero, neg_mul,
    neg_zero, one_mul]
  have h : -blocks (1 : M₂ R) 0 0 1 = blocks (-1) 0 0 (-1) := by
    rw [blocks, blocks, ← map_neg]
    apply congrArg (reindexRingEquiv R e)
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply]
  rw [← h, blocks_one]

private def changeBasis {R : Type*} [Field R] [CharZero R] (r : R) (hr : r ^ 2 = -1) :
    GL (Fin 4) R where
  val := blocks 1 1 (r • 1) (-r • 1)
  inv := blocks ((2 : R)⁻¹ • 1) ((-r / 2) • 1) ((2 : R)⁻¹ • 1) ((r / 2) • 1)
  val_inv := by
    have hs : r * r = -1 := by simpa [pow_two] using hr
    simp only [blocks_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      ← add_smul]
    rw [show (2 : R)⁻¹ + 2⁻¹ = 1 by ring,
      show (2 : R)⁻¹ * r + 2⁻¹ * -r = 0 by ring,
      show -r / 2 + r / 2 = 0 by ring,
      show -r / 2 * r + r / 2 * -r = 1 by linear_combination -hs]
    simpa using blocks_one (R := R)
  inv_val := by
    have hs : r * r = -1 := by simpa [pow_two] using hr
    simp only [blocks_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
      ← add_smul]
    rw [show (2 : R)⁻¹ + r * (-r / 2) = 1 by linear_combination -hs / 2,
      show (2 : R)⁻¹ + -r * (-r / 2) = 0 by linear_combination hs / 2,
      show (2 : R)⁻¹ + r * (r / 2) = 0 by linear_combination hs / 2,
      show (2 : R)⁻¹ + -r * (r / 2) = 1 by linear_combination -hs / 2]
    simpa using blocks_one (R := R)

end Counterexample

open Matrix

namespace Counterexample

variable {ι F K : Type*} [Fintype ι] [DecidableEq ι] [Field F] [Field K]

private theorem diagonal_of_offdiag (M : Matrix ι ι K)
    (h : ∀ i j, i ≠ j → M i j = 0) : M = diagonal (fun i => M i i) := by
  ext i j
  by_cases hij : i = j
  · subst j; simp
  · simp [diagonal_apply_ne _ hij, h i j hij]

private theorem commute_diagonal_entries (M : Matrix ι ι K) (d : ι → K)
    (h : Commute M (diagonal d)) (i j : ι) : M i j * (d j - d i) = 0 := by
  have hentry := congrArg (fun A : Matrix ι ι K => A i j) h.eq
  simp [mul_diagonal, diagonal_mul] at hentry
  rw [mul_sub, hentry, mul_comm, sub_self]

private theorem no_simple_diagonal (f : F →+* K) (J : Matrix ι ι F)
    (hJ : J * J = -1) (hnonsq : ∀ x : F, x * x ≠ -1)
    (g : GL ι K) (hc : Commute (J.map f) g.val) (c : GL ι F) (d : ι → K)
    (hd : ((GeneralLinearGroup.map f c * g * (GeneralLinearGroup.map f c)⁻¹).val) = diagonal d)
    (i : ι) (hs : ∀ j, j ≠ i → d j ≠ d i) : False := by
  let A : Matrix ι ι F := c.val * J * c⁻¹.val
  let b := GeneralLinearGroup.map f c
  have hA : A * A = -1 := by
    dsimp [A]
    calc
      _ = c.val * (J * J) * c⁻¹.val := by
        simp [mul_assoc, ← mul_assoc c⁻¹.val]
      _ = -1 := by simp [hJ]
  have hmap : A.map f = b.val * J.map f * b⁻¹.val := by
    simp only [A, Matrix.map_mul, b, GeneralLinearGroup.map_apply, ← map_inv]
    rfl
  have hcomm : Commute (A.map f) (diagonal d) := by
    rw [hmap, ← hd]
    change Commute (b.val * J.map f * b⁻¹.val) (b.val * g.val * b⁻¹.val)
    have ht (X Y : Matrix ι ι K) :
        (b.val * X * b⁻¹.val) * (b.val * Y * b⁻¹.val) = b.val * (X * Y) * b⁻¹.val := by
      simp [mul_assoc, ← mul_assoc b⁻¹.val]
    exact (ht _ _).trans (by rw [hc.eq, ← ht])
  have hrow (j : ι) (hji : j ≠ i) : A i j = 0 := by
    have H := commute_diagonal_entries (A.map f) d hcomm i j
    exact f.injective (by simpa using (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr (hs j hji)))
  have HA := congrArg (fun M : Matrix ι ι F => M i i) hA
  change (∑ j, A i j * A j i) = -(1 : Matrix ι ι F) i i at HA
  have hsum : (∑ j, A i j * A j i) = A i i * A i i :=
    Finset.sum_eq_single i (fun j _ hji => by rw [hrow j hji, zero_mul]) (by simp)
  rw [hsum] at HA
  exact hnonsq _ (by simpa using HA)

private theorem diagonal_unique_transfer (a b : ι → K) (P : GL ι K)
    (hP : diagonal a * P.val = P.val * diagonal b)
    (i : ι) (hi : ∀ j, j ≠ i → a j ≠ a i) :
    ∃ k, b k = a i ∧ ∀ l, l ≠ k → b l ≠ b k := by
  have hterm (j k : ι) : (a j - b k) * P.val j k = 0 := by
    have hv := congrArg (fun M : Matrix ι ι K => M j k) hP
    simp [diagonal_mul, mul_diagonal] at hv
    rw [sub_mul, hv, mul_comm, sub_self]
  have hrow : ∃ k, P.val i k ≠ 0 := by
    by_contra! hz
    have he := congrArg (fun M : Matrix ι ι K => M i i) P.val_inv
    simp [Matrix.mul_apply, hz] at he
  obtain ⟨k, hk⟩ := hrow
  have hki : b k = a i := (sub_eq_zero.mp ((mul_eq_zero.mp (hterm i k)).resolve_right hk)).symm
  refine ⟨k, hki, fun l hl hli => ?_⟩
  have hcol (t : ι) (ht : b t = a i) (j : ι) (hj : j ≠ i) : P.val j t = 0 :=
    (mul_eq_zero.mp (hterm j t)).resolve_left (by rw [ht]; exact sub_ne_zero.mpr (hi j hj))
  have hmul (t : ι) (ht : b t = a i) :
      (P⁻¹.val * P.val) k t = P⁻¹.val k i * P.val i t := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · exact fun j _ hj => by rw [hcol t ht j hj, mul_zero]
    · simp
  have hkk := hmul k hki
  have hkl := hmul l (hli.trans hki)
  change (P.inv * P.val) k k = _ at hkk
  change (P.inv * P.val) k l = _ at hkl
  rw [P.inv_val] at hkk hkl
  simp only [one_apply_eq] at hkk
  rw [one_apply_ne (Ne.symm hl)] at hkl
  have hn : P⁻¹.val k i ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hkk
    exact one_ne_zero hkk
  have hz := (mul_eq_zero.mp hkl.symm).resolve_left hn
  have hll : (P⁻¹.val * P.val) l l = 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_zero]
    intro j _
    by_cases hji : j = i
    · simpa [hji, hz]
    · rw [hcol l (hli.trans hki) j hji, mul_zero]
  change (P.inv * P.val) l l = 0 at hll
  rw [P.inv_val, one_apply_eq] at hll
  exact one_ne_zero hll

end Counterexample

open OMA.S_mo_321346 MvPolynomial

namespace Counterexample

universe u

variable {K : Type u} [Field K] {n : ℕ}

private abbrev Entry (n : ℕ) := Fin n × Fin n

private def evalMat {F : Type*} [Field F] (f : F →+* K) (g : InvertibleMatrix n K) :
    MvPolynomial (Entry n) F →+* K := eval₂Hom f (fun ij => g.val ij.1 ij.2)

private theorem definedOver_of_equations {F : Type u} [Field F] (f : F →+* K)
    (H : Subgroup (InvertibleMatrix n K)) {α : Type*} (p : α → MvPolynomial (Entry n) F)
    (hp : ∀ g, g ∈ H ↔ ∀ i, evalMat f g (p i) = 0) : DefinedOver f H := by
  refine ⟨Set.range p, Set.ext fun g => ?_⟩
  exact (hp g).trans ⟨fun h _ ⟨i, hi⟩ => hi ▸ h i, fun h i => h _ ⟨i, rfl⟩⟩

private theorem definedOver_extend {F L : Type u} [Field F] [Field L]
    (f : F →+* L) (j : L →+* K) (H : Subgroup (InvertibleMatrix n K))
    (h : DefinedOver (j.comp f) H) : DefinedOver j H := by
  obtain ⟨I, hI⟩ := h
  refine ⟨map f '' I, ?_⟩
  rw [hI]
  ext g
  change (∀ p ∈ I, eval₂ (j.comp f) _ p = 0) ↔ ∀ q ∈ map f '' I, eval₂ j _ q = 0
  simp only [Set.forall_mem_image, eval₂_map]

private theorem irreducible_iff (H : Subgroup (InvertibleMatrix n K)) :
    GeometricallyIrreducible H ↔
      ∀ p q : MvPolynomial (Entry n) K,
        (∀ g ∈ H, evalMat (RingHom.id K) g p * evalMat (RingHom.id K) g q = 0) →
        (∀ g ∈ H, evalMat (RingHom.id K) g p = 0) ∨
          (∀ g ∈ H, evalMat (RingHom.id K) g q = 0) := by
  constructor
  · intro h p q hp
    have hu : (H : Set (InvertibleMatrix n K)) ⊆
        zeroLocus (RingHom.id K) {p} ∪ zeroLocus (RingHom.id K) {q} := by
      intro g hg
      simpa [OMA.S_mo_321346.zeroLocus, evalMat, Set.mem_union, mul_eq_zero] using hp g hg
    simpa [OMA.S_mo_321346.zeroLocus, evalMat, Set.subset_def] using h {p} {q} hu
  · intro h I J hcover
    by_contra! hn
    obtain ⟨⟨x, hx, p, hp, hpx⟩, ⟨y, hy, q, hq, hqy⟩⟩ :
        (∃ x ∈ H, ∃ p ∈ I, evalMat (RingHom.id K) x p ≠ 0) ∧
        (∃ y ∈ H, ∃ q ∈ J, evalMat (RingHom.id K) y q ≠ 0) := by
      simpa [Set.subset_def, OMA.S_mo_321346.zeroLocus, evalMat] using hn
    have hprod (g : InvertibleMatrix n K) (hg : g ∈ H) :
        evalMat (RingHom.id K) g p * evalMat (RingHom.id K) g q = 0 := by
      rcases hcover hg with ha | hb
      · exact mul_eq_zero.mpr (Or.inl (ha p hp))
      · exact mul_eq_zero.mpr (Or.inr (hb q hq))
    exact (h p q hprod).elim (fun hl => hpx (hl x hx)) (fun hr => hqy (hr y hy))

private theorem scaled_eval {σ τ : Type*} (X : (σ → K) → τ → K)
    (s : Set (σ → K)) (D : MvPolynomial σ K) (Q : τ → MvPolynomial σ K)
    (hX : ∀ x ∈ s, ∀ i, eval x (Q i) = eval x D * X x i)
    (p : MvPolynomial τ K) : ∃ m : ℕ, ∃ P : MvPolynomial σ K,
      ∀ x ∈ s, eval x P = eval x D ^ m * eval (X x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, A, hA⟩ := hp
    obtain ⟨b, B, hB⟩ := hq
    refine ⟨a + b, A * D ^ b + B * D ^ a, fun x hx => ?_⟩
    simp only [map_add, map_mul, map_pow, hA x hx, hB x hx, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨a, A, hA⟩ := hp
    refine ⟨a + 1, A * Q i, fun x hx => ?_⟩
    simp only [map_mul, hA x hx, hX x hx, eval_X, pow_succ]
    ring

private theorem irreducible_of_scaled_family {σ : Type*}
    (H : Subgroup (InvertibleMatrix n K)) (s : σ → Set K)
    (hs : ∀ i, (s i).Infinite) (D : MvPolynomial σ K) (Q : Entry n → MvPolynomial σ K)
    (g : (σ → K) → InvertibleMatrix n K)
    (hD : ∀ x ∈ Set.univ.pi s, eval x D ≠ 0)
    (hg : ∀ x ∈ Set.univ.pi s, g x ∈ H)
    (hcover : ∀ a ∈ H, ∃ x ∈ Set.univ.pi s, g x = a)
    (hQ : ∀ x ∈ Set.univ.pi s, ∀ ij, eval x (Q ij) = eval x D * (g x).val ij.1 ij.2) :
    GeometricallyIrreducible H := by
  rw [irreducible_iff]
  intro p q hpq
  let X := fun x (ij : Entry n) => (g x).val ij.1 ij.2
  obtain ⟨a, P, hP⟩ := scaled_eval X (Set.univ.pi s) D Q hQ p
  obtain ⟨b, Q', hQ'⟩ := scaled_eval X (Set.univ.pi s) D Q hQ q
  have hmul : P * Q' = 0 := by
    apply funext_set s hs
    intro x hx
    have hz : eval (X x) p * eval (X x) q = 0 := hpq (g x) (hg x hx)
    simp only [map_mul, hP x hx, hQ' x hx, map_zero]
    calc
      _ = (eval x D ^ a * eval x D ^ b) * (eval (X x) p * eval (X x) q) := by ring
      _ = 0 := by rw [hz, mul_zero]
  rcases mul_eq_zero.mp hmul with hP0 | hQ0
  · left
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hcover y hy
    have h := hP x hx
    rw [hP0, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (hD x hx))
  · right
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hcover y hy
    have h := hQ' x hx
    rw [hQ0, map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (hD x hx))

end Counterexample

open Matrix

namespace Counterexample

private abbrev SL₂ (F : Type*) [CommRing F] := SpecialLinearGroup (Fin 2) F

variable {F : Type*} [Field F] [CharZero F]

private theorem psl2_not_solvable : ¬ Group.IsSolvable (ProjectiveSpecialLinearGroup (Fin 2) F) := by
  haveI : Group.IsPerfect (SL₂ F) := ⟨SL2.commutator_eq_top (a := 2) (by norm_num) (by norm_num)⟩
  haveI : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) F) :=
    ProjectiveSpecialLinearGroup.rank_two_simple' ⟨2, by norm_num, by norm_num⟩
  exact Group.IsPerfect.not_isSolvable _

private theorem sl2_not_solvable : ¬ Group.IsSolvable (SL₂ F) := by
  intro h
  exact psl2_not_solvable
    (solvable_of_surjective (QuotientGroup.mk'_surjective (Subgroup.center (SL₂ F))))

private theorem solvable_normal_le_center (H : Subgroup (SL₂ F)) (hN : H.Normal)
    [Group.IsSolvable H] : H ≤ Subgroup.center (SL₂ F) := by
  haveI : IsSimpleGroup (ProjectiveSpecialLinearGroup (Fin 2) F) :=
    ProjectiveSpecialLinearGroup.rank_two_simple' ⟨2, by norm_num, by norm_num⟩
  let q := QuotientGroup.mk' (Subgroup.center (SL₂ F))
  have hq := QuotientGroup.mk'_surjective (Subgroup.center (SL₂ F))
  obtain h | h := (hN.map q hq).eq_bot_or_eq_top
  · intro g hg
    have hmem : q g ∈ H.map q := ⟨g, hg, rfl⟩
    rw [h, Subgroup.mem_bot] at hmem
    have hk : g ∈ q.ker := hmem
    rwa [QuotientGroup.ker_mk'] at hk
  · exfalso
    have hsurj : Function.Surjective (q.comp H.subtype) := by
      intro z
      have hz : z ∈ H.map q := by simpa [h]
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨⟨x, hx⟩, rfl⟩
    exact psl2_not_solvable (solvable_of_surjective hsurj)

private def upper : Subgroup (SL₂ F) where
  carrier := {x | x.val 1 0 = 0}
  one_mem' := by simp [Matrix.one_apply]
  mul_mem' {x y} hx hy := by
    change x.val 1 0 = 0 at hx
    change y.val 1 0 = 0 at hy
    change (x * y).val 1 0 = 0
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
  inv_mem' {x} hx := by
    change x.val 1 0 = 0 at hx
    change x⁻¹.val 1 0 = 0
    simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hx]

private def diagSL : Subgroup (SL₂ F) :=
  { carrier := {x | x.val 1 0 = 0 ∧ x.val 0 1 = 0}
    one_mem' := by simp [Matrix.one_apply]
    mul_mem' := by
      intro x y hx hy
      change x.val 1 0 = 0 ∧ x.val 0 1 = 0 at hx
      change y.val 1 0 = 0 ∧ y.val 0 1 = 0 at hy
      change (x * y).val 1 0 = 0 ∧ (x * y).val 0 1 = 0
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hx, hy]
    inv_mem' := by
      intro x hx
      change x.val 1 0 = 0 ∧ x.val 0 1 = 0 at hx
      change x⁻¹.val 1 0 = 0 ∧ x⁻¹.val 0 1 = 0
      simp [SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hx] }

private def upperUni (x : F) : SL₂ F := ⟨!![1, x; 0, 1], by simp [det_fin_two]⟩

private def diagonalSL (a : F) (ha : a ≠ 0) : SL₂ F :=
  ⟨diagonal ![a, a⁻¹], by simp [det_diagonal, Fin.prod_univ_two, ha]⟩

private def weyl : SL₂ F := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

private theorem upper_det {g : SL₂ F} (hg : g ∈ upper) : g.val 0 0 * g.val 1 1 = 1 := by
  change g.val 1 0 = 0 at hg
  have h := g.property
  rwa [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h

private def upperChar : (upper : Subgroup (SL₂ F)) →* Fˣ where
  toFun g := Units.mk0 (g.val.val 0 0) (fun h => by simpa [h] using upper_det g.property)
  map_one' := Units.ext (by simp)
  map_mul' g h := by
    apply Units.ext
    have hh : h.val.val 1 0 = 0 := h.property
    change (g.val * h.val).val 0 0 = g.val.val 0 0 * h.val.val 0 0
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hh]

private theorem upper_solvable : Group.IsSolvable (upper : Subgroup (SL₂ F)) := by
  haveI : Group.IsSolvable (upperChar (F := F)).ker := by
    apply Group.isSolvable_of_comm
    intro g h
    have g00 : g.val.val.val 0 0 = 1 := congrArg Units.val g.property
    have h00 : h.val.val.val 0 0 = 1 := congrArg Units.val h.property
    have g10 : g.val.val.val 1 0 = 0 := g.val.property
    have h10 : h.val.val.val 1 0 = 0 := h.val.property
    have g11 : g.val.val.val 1 1 = 1 := by simpa [g00] using upper_det g.val.property
    have h11 : h.val.val.val 1 1 = 1 := by simpa [h00] using upper_det h.val.property
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, g00, h00, g10,
        h10, g11, h11, add_comm]
  exact Group.isSolvable_of_ker_le_range upperChar.ker.subtype upperChar (by simp)

private theorem bruhat {g : SL₂ F} (hc : g.val 1 0 ≠ 0) :
    upperUni (-g.val 0 0 / g.val 1 0) * g * upperUni (-g.val 1 1 / g.val 1 0) =
      diagonalSL (g.val 1 0)⁻¹ (inv_ne_zero hc) * weyl := by
  apply Subtype.ext
  change !![1, -g.val 0 0 / g.val 1 0; 0, 1] * g.val *
    !![1, -g.val 1 1 / g.val 1 0; 0, 1] =
    diagonal ![(g.val 1 0)⁻¹, ((g.val 1 0)⁻¹)⁻¹] * !![0, -1; 1, 0]
  have hd := g.property
  rw [Matrix.det_fin_two] at hd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, upperUni,
      diagonalSL, weyl, Matrix.diagonal_apply, Matrix.vecMul, dotProduct]
  all_goals
    try field_simp
    first | linear_combination -hd | ring

private theorem upper_maximal_solvable (H : Subgroup (SL₂ F)) (hH : upper ≤ H)
    [Group.IsSolvable H] : H ≤ upper := by
  intro g hg
  by_contra hng
  have hc : g.val 1 0 ≠ 0 := hng
  have hu (a : F) : upperUni a ∈ H := hH (by rfl)
  have ht (a : F) (ha : a ≠ 0) : diagonalSL a ha ∈ H := hH (by
    change (diagonal ![a, a⁻¹] : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
    simp)
  have hw : weyl ∈ H := by
    have hm := H.mul_mem (H.mul_mem (hu (-g.val 0 0 / g.val 1 0)) hg)
      (hu (-g.val 1 1 / g.val 1 0))
    rw [bruhat hc] at hm
    simpa using H.mul_mem (H.inv_mem (ht _ (inv_ne_zero hc))) hm
  have htop : H = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x ∈ upper
    · exact hH hx
    · have hd : x.val 1 0 ≠ 0 := hx
      have hm := H.mul_mem (ht (x.val 1 0)⁻¹ (inv_ne_zero hd)) hw
      rw [← bruhat hd] at hm
      have hh := H.mul_mem (H.inv_mem (hu (-x.val 0 0 / x.val 1 0)))
        (H.mul_mem hm (H.inv_mem (hu (-x.val 1 1 / x.val 1 0))))
      simpa [mul_assoc] using hh
  have hsurj : Function.Surjective H.subtype := by
    intro x
    exact ⟨⟨x, by simp [htop]⟩, rfl⟩
  exact sl2_not_solvable (solvable_of_surjective hsurj)

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

variable {K : Type*} [Field K] [CharZero K]

private abbrev GL₄ (K : Type*) [Field K] := InvertibleMatrix 4 K
private abbrev PairSL (K : Type*) [Field K] := SL₂ K × SL₂ K

private def embedding (r : K) (hr : r ^ 2 = -1) : PairSL K →* GL₄ K :=
  (MulAut.conj (changeBasis r hr)).toMonoidHom.comp
    (productGL.comp (SpecialLinearGroup.toGL.prodMap SpecialLinearGroup.toGL))

private theorem embedding_injective (r : K) (hr : r ^ 2 = -1) :
    Function.Injective (embedding r hr) := by
  intro x y h
  have H := productGL_injective ((MulAut.conj (changeBasis r hr)).injective h)
  exact Prod.ext (Subtype.ext (congrArg (fun g : GL (Fin 2) K × GL (Fin 2) K => g.1.val) H))
    (Subtype.ext (congrArg (fun g : GL (Fin 2) K × GL (Fin 2) K => g.2.val) H))

private def G (r : K) (hr : r ^ 2 = -1) : Subgroup (GL₄ K) := (embedding r hr).range

private def B (r : K) (hr : r ^ 2 = -1) : Subgroup (GL₄ K) :=
  (upper.prod upper).map (embedding r hr)

private def T (r : K) (hr : r ^ 2 = -1) : Subgroup (GL₄ K) :=
  (diagSL.prod diagSL).map (embedding r hr)

private def diagPair : SL₂ K →* PairSL K where
  toFun x := (x, x)
  map_one' := rfl
  map_mul' _ _ := rfl

private def S (r : K) (hr : r ^ 2 = -1) : Subgroup (GL₄ K) :=
  diagSL.map ((embedding r hr).comp diagPair)

private theorem S_le_T (r : K) (hr : r ^ 2 = -1) : S r hr ≤ T r hr :=
  fun _ ⟨x, hx, he⟩ => ⟨(x, x), ⟨hx, hx⟩, he⟩

private theorem T_le_G (r : K) (hr : r ^ 2 = -1) : T r hr ≤ G r hr :=
  fun _ ⟨x, _, he⟩ => ⟨x, he⟩

private theorem B_le_G (r : K) (hr : r ^ 2 = -1) : B r hr ≤ G r hr :=
  fun _ ⟨x, _, he⟩ => ⟨x, he⟩

private theorem embedding_val (r : K) (hr : r ^ 2 = -1) (p : PairSL K) :
    (embedding r hr p).val =
      (changeBasis r hr).val * blocks p.1.val 0 0 p.2.val * (changeBasis r hr)⁻¹.val := rfl

private theorem embedding_form (r : K) (hr : r ^ 2 = -1) (p : PairSL K) :
    let A := (2 : K)⁻¹ • p.1.val + (2 : K)⁻¹ • p.2.val
    let B := (-r / 2) • p.1.val + (r / 2) • p.2.val
    (embedding r hr p).val = blocks A B (-B) A := by
  have hs : r * r = -1 := by simpa [pow_two] using hr
  rw [embedding_val]
  change blocks 1 1 (r • 1) (-r • 1) * blocks p.1.val 0 0 p.2.val *
    blocks ((2 : K)⁻¹ • 1) ((-r / 2) • 1) ((2 : K)⁻¹ • 1) ((r / 2) • 1) = _
  simp only [blocks_mul, one_mul, Matrix.smul_mul, Matrix.mul_smul, mul_one,
    zero_mul, mul_zero, smul_zero, add_zero, zero_add, smul_smul]
  rw [show (2 : K)⁻¹ * r = r / 2 by ring,
    show (2 : K)⁻¹ * -r = -r / 2 by ring,
    show -r / 2 * r = (2 : K)⁻¹ by linear_combination -hs / 2,
    show r / 2 * -r = (2 : K)⁻¹ by linear_combination -hs / 2]
  congr 1
  module

private theorem embedding_diag (r : K) (hr : r ^ 2 = -1) (g : SL₂ K) :
    (embedding r hr (g, g)).val = blocks g.val 0 0 g.val := by
  rw [embedding_form]
  simp only [← add_smul, show (2 : K)⁻¹ + 2⁻¹ = 1 by ring,
    show -r / 2 + r / 2 = 0 by ring, one_smul, zero_smul, neg_zero]

private theorem J_commutes (r : K) (hr : r ^ 2 = -1) {g : GL₄ K} (hg : g ∈ G r hr) :
    Commute J g.val := by
  obtain ⟨p, rfl⟩ := hg
  rw [embedding_form]
  simp only [J, Commute, SemiconjBy, blocks_mul, mul_zero, zero_mul, one_mul, mul_one,
    zero_add, add_zero, neg_mul, mul_neg, neg_neg, neg_zero]

private theorem map_blocks {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A)
    (a b c d : M₂ R) : (blocks a b c d).map f =
      blocks (a.map f) (b.map f) (c.map f) (d.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [blocks, reindexRingEquiv]

private theorem map_J {R A : Type*} [CommRing R] [CommRing A] (f : R →+* A) :
    (J : M₄ R).map f = J := by
  simp only [J, map_blocks]
  congr 1 <;> ext i j <;> simp [Matrix.one_apply, apply_ite f]

private theorem map_changeBasis {L : Type*} [Field L] [CharZero L] (f : L →+* K)
    (r : L) (hr : r ^ 2 = -1) :
    GeneralLinearGroup.map f (changeBasis r hr) =
      changeBasis (f r) (by rw [← map_pow, hr, map_neg, map_one]) := by
  apply Units.ext
  change (blocks 1 1 (r • 1) (-r • 1)).map f = blocks 1 1 (f r • 1) (-(f r) • 1)
  rw [map_blocks]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;>
    simp [Matrix.smul_apply, map_mul, Matrix.one_apply, hij]

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

private def block11 {R : Type*} (M : M₄ R) : M₂ R := fun i j => M (e (.inl i)) (e (.inl j))
private def block12 {R : Type*} (M : M₄ R) : M₂ R := fun i j => M (e (.inl i)) (e (.inr j))
private def block21 {R : Type*} (M : M₄ R) : M₂ R := fun i j => M (e (.inr i)) (e (.inl j))
private def block22 {R : Type*} (M : M₄ R) : M₂ R := fun i j => M (e (.inr i)) (e (.inr j))

private theorem block11_blocks {R : Type*} [CommRing R] (A B C D : M₂ R) :
    block11 (blocks A B C D) = A := by ext i j; simp [block11, blocks, reindexRingEquiv]

private theorem block12_blocks {R : Type*} [CommRing R] (A B C D : M₂ R) :
    block12 (blocks A B C D) = B := by ext i j; simp [block12, blocks, reindexRingEquiv]

private theorem block21_blocks {R : Type*} [CommRing R] (A B C D : M₂ R) :
    block21 (blocks A B C D) = C := by ext i j; simp [block21, blocks, reindexRingEquiv]

private theorem block22_blocks {R : Type*} [CommRing R] (A B C D : M₂ R) :
    block22 (blocks A B C D) = D := by ext i j; simp [block22, blocks, reindexRingEquiv]

private theorem blocks_decomp {R : Type*} [CommRing R] (M : M₄ R) :
    blocks (block11 M) (block12 M) (block21 M) (block22 M) = M := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [block11, block12, block21, block22, blocks, reindexRingEquiv]

private def cross {R : Type*} [CommRing R] (A B : M₂ R) : R :=
  A 0 0 * B 1 1 + B 0 0 * A 1 1 - (A 0 1 * B 1 0 + B 0 1 * A 1 0)

private theorem det_add_scaled {K : Type*} [Field K] (r : K) (hr : r ^ 2 = -1) (A B : M₂ K) :
    (A + r • B).det = A.det - B.det + r * cross A B := by
  simp [det_fin_two, cross, Matrix.add_apply, Matrix.smul_apply]
  linear_combination (B 0 0 * B 1 1 - B 0 1 * B 1 0) * hr

private theorem det_conditions {K : Type*} [Field K] [CharZero K] (r : K)
    (hr : r ^ 2 = -1) (A B : M₂ K) :
    (A + r • B).det = 1 ∧ (A - r • B).det = 1 ↔ A.det - B.det = 1 ∧ cross A B = 0 := by
  have hsub : A - r • B = A + (-r) • B := by simp [sub_eq_add_neg]
  rw [det_add_scaled r hr, hsub, det_add_scaled (-r) (by simpa using hr)]
  have hn : r ≠ 0 := by
    intro he
    simp [he] at hr
  constructor
  · rintro ⟨hp, hq⟩
    have hz : r * cross A B = 0 := by linear_combination (hp - hq) / 2
    exact ⟨by linear_combination (hp + hq) / 2, (mul_eq_zero.mp hz).resolve_left hn⟩
  · rintro ⟨he, hz⟩
    simp [he, hz]

variable {K : Type*} [Field K] [CharZero K]

private theorem form_in_G (r : K) (hr : r ^ 2 = -1) (A B' : M₂ K) (g : GL₄ K)
    (hg : g.val = blocks A B' (-B') A) :
    g ∈ G r hr ↔ A.det - B'.det = 1 ∧ cross A B' = 0 := by
  rw [← det_conditions r hr]
  constructor
  · rintro ⟨p, rfl⟩
    rw [embedding_form] at hg
    have hh := fromBlocks_inj.mp ((reindexRingEquiv K e).injective hg)
    have hs : r * r = -1 := by simpa [pow_two] using hr
    have ha : A + r • B' = p.1.val := by
      rw [← hh.1, ← hh.2.1, smul_add, smul_smul, smul_smul,
        show r * (-r / 2) = (2 : K)⁻¹ by linear_combination -hs / 2,
        show r * (r / 2) = -(2 : K)⁻¹ by linear_combination hs / 2]
      module
    have hb : A - r • B' = p.2.val := by
      rw [← hh.1, ← hh.2.1, smul_add, smul_smul, smul_smul,
        show r * (-r / 2) = (2 : K)⁻¹ by linear_combination -hs / 2,
        show r * (r / 2) = -(2 : K)⁻¹ by linear_combination hs / 2]
      module
    exact ⟨ha.symm ▸ p.1.property, hb.symm ▸ p.2.property⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨(⟨A + r • B', h₁⟩, ⟨A - r • B', h₂⟩), Units.ext ?_⟩
    rw [embedding_form, hg]
    dsimp only
    have hs : r * r = -1 := by simpa [pow_two] using hr
    have ha : (2 : K)⁻¹ • (A + r • B') + (2 : K)⁻¹ • (A - r • B') = A := by module
    have hb : (-r / 2) • (A + r • B') + (r / 2) • (A - r • B') = B' := by
      rw [smul_add, smul_sub, smul_smul, smul_smul,
        show -r / 2 * r = (2 : K)⁻¹ by linear_combination -hs / 2,
        show r / 2 * r = -(2 : K)⁻¹ by linear_combination hs / 2]
      module
    rw [ha, hb]

private theorem G_equations (r : K) (hr : r ^ 2 = -1) (g : GL₄ K) :
    g ∈ G r hr ↔
      block21 g.val = -block12 g.val ∧ block22 g.val = block11 g.val ∧
      (block11 g.val).det - (block12 g.val).det = 1 ∧ cross (block11 g.val) (block12 g.val) = 0 := by
  constructor
  · intro hg
    obtain ⟨p, hp⟩ := hg
    have hf' := embedding_form r hr p
    rw [← hp]
    simp only [hf', block11_blocks, block12_blocks, block21_blocks, block22_blocks, true_and]
    exact (form_in_G r hr _ _ _ hf').mp ⟨p, rfl⟩
  · rintro ⟨hc, hd, he, hf⟩
    have h := blocks_decomp g.val
    rw [hc, hd] at h
    exact (form_in_G r hr _ _ _ h.symm).mpr ⟨he, hf⟩

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

variable {K F : Type u} [Field K] [CharZero K] [Field F]

private theorem embedding_components (r : K) (hr : r ^ 2 = -1) (p : PairSL K) :
    let g := (embedding r hr p).val
    p.1.val = block11 g + r • block12 g ∧ p.2.val = block11 g - r • block12 g := by
  have hs : r * r = -1 := by simpa [pow_two] using hr
  dsimp only
  rw [embedding_form]
  simp only [block11_blocks, block12_blocks, smul_add, smul_smul,
    show r * (-r / 2) = (2 : K)⁻¹ by linear_combination -hs / 2,
    show r * (r / 2) = -(2 : K)⁻¹ by linear_combination hs / 2]
  constructor <;> module

private theorem B_equations (r : K) (hr : r ^ 2 = -1) (g : GL₄ K) :
    g ∈ B r hr ↔ g ∈ G r hr ∧ block11 g.val 1 0 = 0 ∧ block12 g.val 1 0 = 0 := by
  have test (p : PairSL K) :
      p ∈ upper.prod upper ↔
        block11 (embedding r hr p).val 1 0 = 0 ∧ block12 (embedding r hr p).val 1 0 = 0 := by
    have ⟨hp, hq⟩ := embedding_components r hr p
    change p.1.val 1 0 = 0 ∧ p.2.val 1 0 = 0 ↔ _
    rw [hp, hq]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hn : r ≠ 0 := fun h => by simp [h] at hr
    constructor
    · rintro ⟨h₁, h₂⟩
      have hx : r * block12 (embedding r hr p).val 1 0 = 0 := by
        linear_combination (h₁ - h₂) / 2
      exact ⟨by linear_combination (h₁ + h₂) / 2, (mul_eq_zero.mp hx).resolve_left hn⟩
    · rintro ⟨h₁, h₂⟩
      simp [h₁, h₂]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, rfl⟩, (test p).mp hp⟩
  · rintro ⟨⟨p, rfl⟩, hp⟩
    exact ⟨p, (test p).mpr hp, rfl⟩

private theorem T_equations (r : K) (hr : r ^ 2 = -1) (g : GL₄ K) :
    g ∈ T r hr ↔ g ∈ B r hr ∧ block11 g.val 0 1 = 0 ∧ block12 g.val 0 1 = 0 := by
  have test (p : PairSL K) :
      p.1.val 0 1 = 0 ∧ p.2.val 0 1 = 0 ↔
        block11 (embedding r hr p).val 0 1 = 0 ∧ block12 (embedding r hr p).val 0 1 = 0 := by
    have ⟨hp, hq⟩ := embedding_components r hr p
    rw [hp, hq]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hn : r ≠ 0 := fun h => by simp [h] at hr
    constructor
    · rintro ⟨h₁, h₂⟩
      have hx : r * block12 (embedding r hr p).val 0 1 = 0 := by
        linear_combination (h₁ - h₂) / 2
      exact ⟨by linear_combination (h₁ + h₂) / 2, (mul_eq_zero.mp hx).resolve_left hn⟩
    · rintro ⟨h₁, h₂⟩
      simp [h₁, h₂]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h : (p.1.val 1 0 = 0 ∧ p.1.val 0 1 = 0) ∧
        (p.2.val 1 0 = 0 ∧ p.2.val 0 1 = 0) := hp
    exact ⟨⟨p, ⟨h.1.1, h.2.1⟩, rfl⟩, (test p).mp ⟨h.1.2, h.2.2⟩⟩
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    have hh : p.1.val 1 0 = 0 ∧ p.2.val 1 0 = 0 := hp
    obtain ⟨h₁, h₂⟩ := (test p).mpr h
    exact ⟨p, ⟨⟨hh.1, h₁⟩, ⟨hh.2, h₂⟩⟩, rfl⟩

private theorem S_equations (r : K) (hr : r ^ 2 = -1) (g : GL₄ K) :
    g ∈ S r hr ↔ g ∈ T r hr ∧ block12 g.val = 0 := by
  constructor
  · intro hg
    refine ⟨S_le_T r hr hg, ?_⟩
    obtain ⟨p, _, rfl⟩ := hg
    change block12 (embedding r hr (p, p)).val = 0
    rw [embedding_diag, block12_blocks]
  · rintro ⟨⟨p, hp, rfl⟩, h⟩
    have ⟨hp₁, hp₂⟩ := embedding_components r hr p
    have he : p.1 = p.2 := Subtype.ext (by rw [hp₁, hp₂, h, smul_zero, sub_zero, add_zero])
    refine ⟨p.1, hp.1, ?_⟩
    change embedding r hr (p.1, p.1) = embedding r hr p
    rw [← Prod.mk.eta (p := p), ← he]

private noncomputable def matrixVariables (F : Type*) [CommRing F] : M₄ (MvPolynomial (Entry 4) F) :=
  of fun i j => MvPolynomial.X (i, j)

set_option maxHeartbeats 1000000 in
private theorem G_defined (f : F →+* K) (r : K) (hr : r ^ 2 = -1) : DefinedOver f (G r hr) := by
  let V := matrixVariables F
  let A := block11 V
  let C := block12 V
  let p : (Fin 2 × Fin 2) ⊕ ((Fin 2 × Fin 2) ⊕ Bool) → MvPolynomial (Entry 4) F :=
    Sum.elim (fun ij => block21 V ij.1 ij.2 + C ij.1 ij.2)
      (Sum.elim (fun ij => block22 V ij.1 ij.2 - A ij.1 ij.2)
        (fun b => if b then A.det - C.det - 1 else cross A C))
  apply definedOver_of_equations f (G r hr) p
  intro g
  rw [G_equations]
  have hpol : ∀ i, evalMat f g (p i) = 0 ↔
      match i with
      | .inl ij => block21 g.val ij.1 ij.2 = -block12 g.val ij.1 ij.2
      | .inr (.inl ij) => block22 g.val ij.1 ij.2 = block11 g.val ij.1 ij.2
      | .inr (.inr true) => (block11 g.val).det - (block12 g.val).det = 1
      | .inr (.inr false) => cross (block11 g.val) (block12 g.val) = 0 := by
    rintro (ij | (ij | b))
    · simp [p, A, C, V, matrixVariables, block21, block12, evalMat, add_eq_zero_iff_eq_neg]
    · simp [p, A, C, V, matrixVariables, block22, block11, evalMat, sub_eq_zero]
    · cases b <;>
        simp [p, A, C, V, matrixVariables, block11, block12, evalMat, cross, Matrix.det_fin_two,
          sub_eq_zero]
  simp only [hpol, Sum.forall, Prod.forall, Bool.forall_bool]
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄⟩
    exact ⟨fun i j => congrArg (fun M : M₂ K => M i j) h₁,
      fun i j => congrArg (fun M : M₂ K => M i j) h₂, h₄, h₃⟩
  · rintro ⟨h₁,h₂,h₄,h₃⟩
    exact ⟨Matrix.ext h₁, Matrix.ext h₂, h₃, h₄⟩

private theorem definedOver_extra (f : F →+* K) {H U : Subgroup (GL₄ K)}
    (hH : DefinedOver f H) {α : Type*} (p : α → MvPolynomial (Entry 4) F)
    (hU : ∀ g : GL₄ K, g ∈ U ↔ g ∈ H ∧ ∀ i, evalMat f g (p i) = 0) : DefinedOver f U := by
  obtain ⟨I, hI⟩ := hH
  refine ⟨I ∪ Set.range p, Set.ext fun g => ?_⟩
  change g ∈ U ↔ g ∈ OMA.S_mo_321346.zeroLocus f (I ∪ Set.range p)
  rw [hU]
  change (g ∈ (H : Set (GL₄ K)) ∧ _) ↔ _
  rw [hI]
  constructor
  · rintro ⟨hg, hp⟩ q (hq | ⟨i, rfl⟩)
    · exact hg q hq
    · exact hp i
  · intro hg
    exact ⟨fun q hq => hg q (Or.inl hq), fun i => hg (p i) (Or.inr ⟨i, rfl⟩)⟩

private theorem B_defined (f : F →+* K) (r : K) (hr : r ^ 2 = -1) : DefinedOver f (B r hr) := by
  apply definedOver_extra f (G_defined f r hr)
    (fun b : Bool => MvPolynomial.X (e (.inl 1), e (if b then .inl 0 else .inr 0)))
  intro g
  simp [B_equations, Bool.forall_bool, evalMat, block11, block12, and_comm]

private theorem T_defined (f : F →+* K) (r : K) (hr : r ^ 2 = -1) : DefinedOver f (T r hr) := by
  apply definedOver_extra f (B_defined f r hr)
    (fun b : Bool => MvPolynomial.X (e (.inl 0), e (if b then .inl 1 else .inr 1)))
  intro g
  simp [T_equations, Bool.forall_bool, evalMat, block11, block12, and_comm]

private theorem S_defined (f : F →+* K) (r : K) (hr : r ^ 2 = -1) : DefinedOver f (S r hr) := by
  apply definedOver_extra f (T_defined f r hr)
    (fun ij : Fin 2 × Fin 2 => MvPolynomial.X (e (.inl ij.1), e (.inr ij.2)))
  intro g
  rw [S_equations]
  have hz : block12 g.val = 0 ↔ ∀ i j, block12 g.val i j = 0 := by
    constructor
    · intro h i j
      simp [h]
    · intro h
      exact Matrix.ext fun i j => h i j
  simp [hz, Prod.forall, evalMat, block12]

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

private theorem solvable_image {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (H : Subgroup X) [Group.IsSolvable H] : Group.IsSolvable (H.map f) := by
  let h : H →* H.map f := (f.comp H.subtype).codRestrict _ (fun x => ⟨x.val, x.property, rfl⟩)
  exact solvable_of_surjective (f := h) (fun ⟨_, ⟨x, hx, he⟩⟩ => ⟨⟨x, hx⟩, Subtype.ext he⟩)

private theorem finite_irreducible_bot {K : Type*} [Field K] {n : ℕ}
    (H : Subgroup (InvertibleMatrix n K)) (hH : GeometricallyIrreducible H)
    (hf : (H : Set (InvertibleMatrix n K)).Finite) : H = ⊥ := by
  classical
  apply le_antisymm _ bot_le
  intro g hg
  rw [Subgroup.mem_bot]
  apply Units.ext
  ext i j
  let x := fun t : K => MvPolynomial.X (i, j) - MvPolynomial.C t
  let v := fun a : InvertibleMatrix n K => a.val i j
  have hconst (s : Finset K) : (∀ a ∈ H, v a ∈ s) → ∃ b, ∀ a ∈ H, v a = b := by
    induction s using Finset.induction_on with
    | empty =>
      intro h
      exact (Finset.notMem_empty _ (h 1 H.one_mem)).elim
    | insert b s hbs ih =>
      intro h
      let p := x b
      let q := ∏ a ∈ s, x a
      have hev (a : InvertibleMatrix n K) (t : K) :
          evalMat (RingHom.id K) a (x t) = v a - t := by
        simp [x, v, evalMat]
      have heq (a : InvertibleMatrix n K) :
          evalMat (RingHom.id K) a q = ∏ t ∈ s, (v a - t) := by
        simp [q, map_prod, hev]
      have hzero (a : InvertibleMatrix n K) (ha : a ∈ H) :
          evalMat (RingHom.id K) a p * evalMat (RingHom.id K) a q = 0 := by
        rw [hev, heq]
        rcases Finset.mem_insert.mp (h a ha) with he | hs
        · simp [he]
        · rw [Finset.prod_eq_zero hs (sub_self _), mul_zero]
      rcases (irreducible_iff H).mp hH p q hzero with hp | hq
      · exact ⟨b, fun a ha => sub_eq_zero.mp ((hev a b).symm.trans (hp a ha))⟩
      · apply ih
        intro a ha
        by_contra hn
        have hn' : (∏ t ∈ s, (v a - t)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun t ht => sub_ne_zero.mpr (fun he => hn (he.symm ▸ ht)))
        exact hn' ((heq a).symm.trans (hq a ha))
  obtain ⟨b, hb⟩ := hconst (hf.image v).toFinset (fun a ha => by
    simpa using (show v a ∈ v '' (H : Set (InvertibleMatrix n K)) from ⟨a, ha, rfl⟩))
  exact (hb g hg).trans (hb 1 H.one_mem).symm

variable {K : Type*} [Field K] [CharZero K]

private theorem center_two {x : SL₂ K} (hx : x ∈ Subgroup.center (SL₂ K)) :
    x ∈ ({1, diagonalSL (-1) (neg_ne_zero.mpr one_ne_zero)} : Set (SL₂ K)) := by
  obtain ⟨a, ha, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hx
  have hs : a ^ 2 = 1 := by simpa using ha
  have hh : a = 1 ∨ a = -1 := by
    have hz : (a - 1) * (a + 1) = 0 := by linear_combination hs
    exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  rcases hh with h | h
  · left
    apply Subtype.ext
    rw [← he, h]
    simp
  · right
    apply Subtype.ext
    rw [← he, h]
    change scalar (Fin 2) (-1 : K) = diagonal ![(-1 : K), (-1 : K)⁻¹]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [scalar, Matrix.diagonal_apply]

private theorem semisimple_G (r : K) (hr : r ^ 2 = -1)
    (hi : GeometricallyIrreducible (G r hr)) : Semisimple (G r hr) := by
  refine ⟨hi, ?_⟩
  intro H hH _ hI hSol hN
  let f := embedding r hr
  let H' := H.comap f
  have hs : Group.IsSolvable H' := by
    let u : H' →* H := (f.comp H'.subtype).codRestrict H (fun x => x.property)
    exact Group.isSolvable_of_isSolvable_injective (f := u) (fun x y h =>
      Subtype.ext (embedding_injective r hr (congrArg Subtype.val h)))
  have hn : H'.Normal := ⟨by
    intro x hx y
    change f (y * x * y⁻¹) ∈ H
    simpa only [map_mul, map_inv] using hN (f y) ⟨y, rfl⟩ (f x) hx⟩
  let f₁ := MonoidHom.fst (SL₂ K) (SL₂ K)
  let f₂ := MonoidHom.snd (SL₂ K) (SL₂ K)
  haveI hsol₁ : Group.IsSolvable (H'.map f₁) := solvable_image f₁ H'
  haveI hsol₂ : Group.IsSolvable (H'.map f₂) := solvable_image f₂ H'
  have hcent₁ := solvable_normal_le_center (H'.map f₁) (hn.map f₁ (fun x => ⟨(x, 1), rfl⟩))
  have hcent₂ := solvable_normal_le_center (H'.map f₂) (hn.map f₂ (fun x => ⟨(1, x), rfl⟩))
  let s : Set (SL₂ K) := {1, diagonalSL (-1) (neg_ne_zero.mpr one_ne_zero)}
  have hfin : s.Finite := Set.toFinite _
  apply finite_irreducible_bot H hI
  apply ((hfin.prod hfin).image f).subset
  intro g hg
  obtain ⟨p, rfl⟩ := hH hg
  have hp : p ∈ H' := hg
  exact ⟨p, ⟨center_two (hcent₁ ⟨p, hp, rfl⟩), center_two (hcent₂ ⟨p, hp, rfl⟩)⟩, rfl⟩

private theorem B_solvable (r : K) (hr : r ^ 2 = -1) : Group.IsSolvable (B r hr) := by
  haveI : Group.IsSolvable (upper : Subgroup (SL₂ K)) := upper_solvable
  let v : ↥(upper.prod upper : Subgroup (PairSL K)) →*
      ↥(upper : Subgroup (SL₂ K)) × ↥(upper : Subgroup (SL₂ K)) := {
    toFun g := (⟨g.val.1, g.property.1⟩, ⟨g.val.2, g.property.2⟩)
    map_one' := rfl
    map_mul' _ _ := rfl }
  haveI : Group.IsSolvable (upper.prod upper : Subgroup (PairSL K)) :=
    Group.isSolvable_of_isSolvable_injective (f := v) (fun x y h =>
      Subtype.ext (Prod.ext (congrArg (fun a => a.1.val) h) (congrArg (fun a => a.2.val) h)))
  exact solvable_image (embedding r hr) (upper.prod upper)

private theorem B_maximal_solvable (r : K) (hr : r ^ 2 = -1) (H : Subgroup (GL₄ K))
    (hB : B r hr ≤ H) (hG : H ≤ G r hr) [Group.IsSolvable H] : H ≤ B r hr := by
  let f := embedding r hr
  let H' := H.comap f
  haveI : Group.IsSolvable H' := by
    let u : H' →* H := (f.comp H'.subtype).codRestrict H (fun x => x.property)
    exact Group.isSolvable_of_isSolvable_injective (f := u) (fun x y h =>
      Subtype.ext (embedding_injective r hr (congrArg Subtype.val h)))
  let f₁ := MonoidHom.fst (SL₂ K) (SL₂ K)
  let f₂ := MonoidHom.snd (SL₂ K) (SL₂ K)
  haveI : Group.IsSolvable (H'.map f₁) := solvable_image f₁ H'
  haveI : Group.IsSolvable (H'.map f₂) := solvable_image f₂ H'
  have h₁ : upper ≤ H'.map f₁ := fun x hx => ⟨(x, 1), hB ⟨(x, 1), ⟨hx, upper.one_mem⟩, rfl⟩, rfl⟩
  have h₂ : upper ≤ H'.map f₂ := fun x hx => ⟨(1, x), hB ⟨(1, x), ⟨upper.one_mem, hx⟩, rfl⟩, rfl⟩
  intro g hg
  obtain ⟨p, rfl⟩ := hG hg
  exact ⟨p, ⟨upper_maximal_solvable _ h₁ ⟨p, hg, rfl⟩,
    upper_maximal_solvable _ h₂ ⟨p, hg, rfl⟩⟩, rfl⟩

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

private def chartNumerator {R : Type*} [CommRing R] (a b c s : R) : M₂ R :=
  !![a * a - s * c * a, a * b - s * (1 + b * c); a * c, 1 + b * c]

private noncomputable def chart {K : Type*} [Field K] (a b c s : K) : SL₂ K := by
  classical
  exact if ha : a = 0 then 1 else
    ⟨a⁻¹ • chartNumerator a b c s, by
      simp [chartNumerator, Matrix.det_fin_two, Matrix.smul_apply]
      field_simp
      ring⟩

private theorem chart_val {K : Type*} [Field K] {a : K} (ha : a ≠ 0) (b c s : K) :
    (chart a b c s).val = a⁻¹ • chartNumerator a b c s := by simp [chart, ha]

private theorem chart_upper {K : Type*} [Field K] (a b : K) : chart a b 0 0 ∈ upper := by
  by_cases ha : a = 0
  · simp [chart, ha]
  · change (chart a b 0 0).val 1 0 = 0
    simp [chart_val ha, chartNumerator]

private theorem chart_diag {K : Type*} [Field K] (a : K) : chart a 0 0 0 ∈ diagSL := by
  by_cases ha : a = 0
  · simp [chart, ha]
  · change (chart a 0 0 0).val 1 0 = 0 ∧ (chart a 0 0 0).val 0 1 = 0
    simp [chart_val ha, chartNumerator]

private theorem chart_surj {K : Type*} [Field K] (g : SL₂ K) :
    ∃ a b c s : K, a ≠ 0 ∧ chart a b c s = g := by
  classical
  have hg := g.property
  rw [Matrix.det_fin_two] at hg
  let c := g.val 1 0
  let s : K := if g.val 0 0 = 0 then 1 else 0
  let a := g.val 0 0 + s * c
  let b := g.val 0 1 + s * g.val 1 1
  have ha : a ≠ 0 := by
    by_cases h : g.val 0 0 = 0
    · have hc : c ≠ 0 := by
        intro hc
        change g.val 1 0 = 0 at hc
        simp [h, hc] at hg
      simpa [a, s, h, c] using hc
    · simpa [a, s, h] using h
  refine ⟨a, b, c, s, ha, Subtype.ext ?_⟩
  rw [chart_val ha]
  have hdet : a * g.val 1 1 - b * c = 1 := by dsimp [a, b, c]; linear_combination hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chartNumerator, Matrix.smul_apply] <;>
    try field_simp
  all_goals
    first | linear_combination -hdet | dsimp [a, b, c] <;> linear_combination s * hg | dsimp [a, c] <;> ring

private theorem chart_upper_surj {K : Type*} [Field K] [CharZero K] (g : SL₂ K) (hg : g ∈ upper) :
    ∃ a b : K, a ≠ 0 ∧ chart a b 0 0 = g := by
  have hd := upper_det hg
  have ha : g.val 0 0 ≠ 0 := fun hz => by simp [hz] at hd
  refine ⟨g.val 0 0, g.val 0 1, ha, Subtype.ext ?_⟩
  rw [chart_val ha]
  have h10 : g.val 1 0 = 0 := hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [chartNumerator, Matrix.smul_apply, h10] <;> try field_simp
  all_goals first | linear_combination -hd | ring

private theorem chart_diag_surj {K : Type*} [Field K] [CharZero K] (g : SL₂ K) (hg : g ∈ diagSL) :
    ∃ a : K, a ≠ 0 ∧ chart a 0 0 0 = g := by
  have hh : g.val 1 0 = 0 ∧ g.val 0 1 = 0 := hg
  obtain ⟨a, b, ha, he⟩ := chart_upper_surj g hh.1
  have hb : b = 0 := by
    have h := congrArg (fun x : SL₂ K => x.val 0 1) he
    simpa [chart_val ha, chartNumerator, Matrix.smul_apply, ← mul_assoc, ha, hh.2] using h
  exact ⟨a, ha, hb ▸ he⟩

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

private inductive ChartKind | full | upper | diagonal | same
  deriving DecidableEq

private abbrev Params := Fin 2 × Fin 4

private def chartArgs {R : Type*} [Zero R] (m : ChartKind) (x : Params → R) (i : Fin 2) : Fin 4 → R :=
  ![x (if m = .same then 0 else i, 0),
    if m = .full ∨ m = .upper then x (i, 1) else 0,
    if m = .full then x (i, 2) else 0,
    if m = .full then x (i, 3) else 0]

private noncomputable def chartAt {K : Type*} [Field K] (m : ChartKind) (x : Params → K) (i : Fin 2) : SL₂ K :=
  let a := chartArgs m x i
  chart (a 0) (a 1) (a 2) (a 3)

private def numeratorAt {R : Type*} [CommRing R] (m : ChartKind) (x : Params → R) (i : Fin 2) : M₂ R :=
  let a := chartArgs m x i
  chartNumerator (a 0) (a 1) (a 2) (a 3)

private def choice {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ^ 2 = -1) :
    ChartKind → Subgroup (GL₄ K)
  | .full => G r hr
  | .upper => B r hr
  | .diagonal => T r hr
  | .same => S r hr

private def box {K : Type*} [Field K] (ij : Params) : Set K :=
  if ij.2 = 0 then {0}ᶜ else Set.univ

private theorem input_nonzero {K : Type*} [Field K] {x : Params → K}
    (hx : x ∈ Set.univ.pi box) (i : Fin 2) : x (i, 0) ≠ 0 := by
  simpa [box] using hx (i, 0) (Set.mem_univ _)

private theorem chartArgs_nonzero {K : Type*} [Field K] (m : ChartKind) {x : Params → K}
    (hx : x ∈ Set.univ.pi box) (i : Fin 2) : chartArgs m x i 0 ≠ 0 := by
  simpa [chartArgs] using input_nonzero hx (if m = .same then 0 else i)

private theorem family_maps {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ^ 2 = -1)
    (m : ChartKind) (x : Params → K) :
    embedding r hr (chartAt m x 0, chartAt m x 1) ∈ choice r hr m := by
  cases m
  · exact ⟨_, rfl⟩
  · refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> simpa [chartAt, chartArgs] using chart_upper _ _
  · refine ⟨_, ⟨?_, ?_⟩, rfl⟩ <;> simpa [chartAt, chartArgs] using chart_diag _
  · change embedding r hr _ ∈ S r hr
    refine ⟨chart (x (0, 0)) 0 0 0, chart_diag _, ?_⟩
    change embedding r hr _ = embedding r hr _
    simp [chartAt, chartArgs, diagPair]

private theorem family_covers {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ^ 2 = -1)
    (m : ChartKind) (g : GL₄ K) (hg : g ∈ choice r hr m) :
    ∃ x ∈ Set.univ.pi box, embedding r hr (chartAt m x 0, chartAt m x 1) = g := by
  have make (v w : Fin 4 → K) (hv : v 0 ≠ 0) (hw : w 0 ≠ 0) :
      (fun ij : Params => (![v, w] : Fin 2 → Fin 4 → K) ij.1 ij.2) ∈ Set.univ.pi box := by
    rintro ⟨i,j⟩ _
    by_cases hj : j = 0
    · subst j
      fin_cases i <;> simp [box, hv, hw]
    · simp [box, hj]
  cases m with
  | full =>
    obtain ⟨p, rfl⟩ := hg
    obtain ⟨a,b,c,s,ha,h₁⟩ := chart_surj p.1
    obtain ⟨a',b',c',s',ha',h₂⟩ := chart_surj p.2
    use fun ij => (![![a,b,c,s], ![a',b',c',s']] : Fin 2 → Fin 4 → K) ij.1 ij.2
    exact ⟨make _ _ ha ha', by simpa [chartAt, chartArgs, h₁, h₂]⟩
  | upper =>
    obtain ⟨p, hp, rfl⟩ := hg
    obtain ⟨a,b,ha,h₁⟩ := chart_upper_surj p.1 hp.1
    obtain ⟨a',b',ha',h₂⟩ := chart_upper_surj p.2 hp.2
    use fun ij => (![![a,b,0,0], ![a',b',0,0]] : Fin 2 → Fin 4 → K) ij.1 ij.2
    exact ⟨make _ _ ha ha', by simpa [chartAt, chartArgs, h₁, h₂]⟩
  | diagonal =>
    obtain ⟨p, hp, rfl⟩ := hg
    obtain ⟨a,ha,h₁⟩ := chart_diag_surj p.1 hp.1
    obtain ⟨a',ha',h₂⟩ := chart_diag_surj p.2 hp.2
    use fun ij => (![![a,0,0,0], ![a',0,0,0]] : Fin 2 → Fin 4 → K) ij.1 ij.2
    exact ⟨make _ _ ha ha', by simpa [chartAt, chartArgs, h₁, h₂]⟩
  | same =>
    obtain ⟨p, hp, rfl⟩ := hg
    obtain ⟨a,ha,h₁⟩ := chart_diag_surj p hp
    use fun ij => (![![a,0,0,0], ![a,0,0,0]] : Fin 2 → Fin 4 → K) ij.1 ij.2
    exact ⟨make _ _ ha ha, by simpa [chartAt, chartArgs, h₁, diagPair]⟩

private theorem smul_blocks {R : Type*} [CommRing R] (a : R) (A B C D : M₂ R) :
    a • blocks A B C D = blocks (a • A) (a • B) (a • C) (a • D) := by
  ext i j
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  cases i <;> cases j <;> simp [blocks, reindexRingEquiv]

private theorem irreducible_choice {K : Type*} [Field K] [CharZero K] (r : K) (hr : r ^ 2 = -1)
    (m : ChartKind) : GeometricallyIrreducible (choice r hr m) := by
  let X := MvPolynomial.X (R := K) (σ := Params)
  let a := chartArgs m X 0 0
  let b := chartArgs m X 1 0
  let c := changeBasis r hr
  let Q := c.val.map MvPolynomial.C * blocks (b • numeratorAt m X 0) 0 0 (a • numeratorAt m X 1) *
    c⁻¹.val.map MvPolynomial.C
  refine irreducible_of_scaled_family (choice r hr m) box ?_ (a * b) (fun ij => Q ij.1 ij.2)
    (fun x => embedding r hr (chartAt m x 0, chartAt m x 1)) ?_ ?_ ?_ ?_
  · intro i
    by_cases hi : i.2 = 0
    · simpa [box, hi, Set.compl_eq_univ_sdiff] using Set.infinite_univ.sdiff (Set.finite_singleton (0 : K))
    · simp [box, hi, Set.infinite_univ]
  · intro x hx
    rw [map_mul]
    exact mul_ne_zero (by cases m <;> simpa [a, X, chartArgs] using input_nonzero hx 0)
      (by cases m <;> simp [b, X, chartArgs, input_nonzero hx])
  · exact fun x _ => family_maps r hr m x
  · exact family_covers r hr m
  · intro x hx ij
    have ha := chartArgs_nonzero m hx 0
    have hb := chartArgs_nonzero m hx 1
    have ht (i : Fin 2) (j : Fin 4) :
        MvPolynomial.eval x (chartArgs m X i j) = chartArgs m x i j := by
      cases m <;> fin_cases j <;> simp [X, chartArgs]
    have hn (i : Fin 2) : (numeratorAt m X i).map (MvPolynomial.eval x) = numeratorAt m x i := by
      ext i' j'
      fin_cases i' <;> fin_cases j' <;> simp [numeratorAt, chartNumerator, ht]
    have he (M : M₄ K) : (M.map MvPolynomial.C).map (MvPolynomial.eval x) = M := by
      ext i j
      simp
    have hsmul (a : MvPolynomial Params K) (M : M₂ (MvPolynomial Params K)) :
        (a • M).map (MvPolynomial.eval x) = MvPolynomial.eval x a • M.map (MvPolynomial.eval x) := by
      ext i j
      simp
    have hzero : (0 : M₂ (MvPolynomial Params K)).map (MvPolynomial.eval x) = 0 := by
      ext i j
      simp
    have hm : Q.map (MvPolynomial.eval x) =
        (chartArgs m x 0 0 * chartArgs m x 1 0) • (embedding r hr (chartAt m x 0, chartAt m x 1)).val := by
      dsimp only [Q]
      rw [Matrix.map_mul, Matrix.map_mul, he, he, map_blocks, embedding_val]
      simp only [hzero, hsmul, hn, a, b, ht]
      have hmove (s : K) (M : M₄ K) :
          s • (c.val * M * c⁻¹.val) = c.val * (s • M) * c⁻¹.val := by
        simp only [Matrix.smul_mul, Matrix.mul_smul]
      change _ = _ • (c.val * blocks _ 0 0 _ * c⁻¹.val)
      rw [hmove, smul_blocks]
      have hv (i : Fin 2) (hi : chartArgs m x i 0 ≠ 0) :
          (chartAt m x i).val = (chartArgs m x i 0)⁻¹ • numeratorAt m x i := chart_val hi _ _ _
      rw [hv 0 ha, hv 1 hb]
      simp only [smul_zero, smul_smul,
        show chartArgs m x 0 0 * chartArgs m x 1 0 * (chartArgs m x 0 0)⁻¹ = chartArgs m x 1 0 by field_simp,
        show chartArgs m x 0 0 * chartArgs m x 1 0 * (chartArgs m x 1 0)⁻¹ = chartArgs m x 0 0 by field_simp]
    simpa [a, b, ht] using congrArg (fun M : M₄ K => M ij.1 ij.2) hm

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

variable {K F : Type u} [Field K] [CharZero K] [Field F]

private theorem diagSL_diagonal (x : SL₂ K) (hx : x ∈ diagSL) :
    x.val = diagonal (fun i => x.val i i) := by
  have hs : x.val 1 0 = 0 ∧ x.val 0 1 = 0 := hx
  apply diagonal_of_offdiag
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private theorem diagonalSL_mem (a : K) (ha : a ≠ 0) : diagonalSL a ha ∈ diagSL := by
  change (diagonal ![a, a⁻¹] : M₂ K) 1 0 = 0 ∧ (diagonal ![a, a⁻¹] : M₂ K) 0 1 = 0
  simp

private theorem embedding_unconj (r : K) (hr : r ^ 2 = -1) (p : PairSL K) :
    (changeBasis r hr)⁻¹ * embedding r hr p * changeBasis r hr =
      blockGL (SpecialLinearGroup.toGL p.1) (SpecialLinearGroup.toGL p.2) := by
  change (changeBasis r hr)⁻¹ * ((changeBasis r hr) * _ * (changeBasis r hr)⁻¹) *
    changeBasis r hr = _
  group
  rfl

private theorem S_split (f : F →+* K) (r : K) (hr : r ^ 2 = -1)
    (hI : GeometricallyIrreducible (S r hr)) : SplitTorus f (S r hr) := by
  refine ⟨S_defined f r hr, hI, 1, ?_⟩
  rintro g ⟨p, hp, rfl⟩ i j hij
  change ((GeneralLinearGroup.map f 1 * embedding r hr (p,p) *
    (GeneralLinearGroup.map f 1)⁻¹).val) i j = 0
  simp only [map_one, one_mul, inv_one, mul_one, embedding_diag]
  nth_rewrite 1 2 [diagSL_diagonal p hp]
  rw [blocks_diag, diagonal_apply_ne _ hij]

private theorem T_split [CharZero F] (f : F →+* K) (r : F) (hr : r ^ 2 = -1)
    (hI : GeometricallyIrreducible (T (f r) (by rw [← map_pow, hr, map_neg, map_one]))) :
    SplitTorus f (T (f r) (by rw [← map_pow, hr, map_neg, map_one])) := by
  refine ⟨T_defined f _ _, hI, (changeBasis r hr)⁻¹, ?_⟩
  rintro g ⟨p, hp, rfl⟩ i j hij
  rw [map_inv, map_changeBasis, inv_inv, embedding_unconj]
  change blocks p.1.val 0 0 p.2.val i j = 0
  rw [diagSL_diagonal p.1 hp.1, diagSL_diagonal p.2 hp.2, blocks_diag, diagonal_apply_ne _ hij]

private theorem T_strict (r : K) (hr : r ^ 2 = -1) : ¬ T r hr ≤ S r hr := by
  let p := (diagonalSL (2 : K) (by norm_num), diagonalSL (3 : K) (by norm_num))
  intro h
  obtain ⟨q, _, hq⟩ := h (show embedding r hr p ∈ T r hr from
    ⟨p, ⟨diagonalSL_mem 2 (by norm_num), diagonalSL_mem 3 (by norm_num)⟩, rfl⟩)
  have he : (q,q) = p := embedding_injective r hr hq
  have h₂ := congrArg (fun z : PairSL K => z.1.val 0 0) he
  have h₃ := congrArg (fun z : PairSL K => z.2.val 0 0) he
  have hc : (2 : K) = 3 := h₂.symm.trans h₃
  norm_num at hc

private theorem Q_no_square (x : ℚ) : x * x ≠ -1 := by nlinarith [sq_nonneg x]

private theorem no_simple_in_global_torus {F K : Type u} [Field F] [Field K] [CharZero K]
    (f : F →+* K) (r : K) (hr : r ^ 2 = -1)
    (hF : ∀ x : F, x * x ≠ -1)
    (H : Subgroup (GL₄ K)) (hH : H ≤ G r hr) (hsplit : SplitTorus f H)
    (g : GL₄ K) (hg : g ∈ H) (c : GL₄ K) (d : Fin 4 → K)
    (hd : (c * g * c⁻¹).val = diagonal d)
    (i : Fin 4) (hi : ∀ j, j ≠ i → d j ≠ d i) : False := by
  obtain ⟨_, _, a, ha⟩ := hsplit
  let b := GeneralLinearGroup.map f a
  let D := fun i => (b * g * b⁻¹).val i i
  have hD : (b * g * b⁻¹).val = diagonal D := diagonal_of_offdiag _ (ha g hg)
  have hG : Commute ((J : M₄ F).map f) g.val := by
    rw [map_J]
    exact J_commutes r hr (hH hg)
  have hz : diagonal d * (c * b⁻¹).val = (c * b⁻¹).val * diagonal D := by
    rw [← hd, ← hD]
    exact congrArg (fun x : GL₄ K => x.val)
      (show (c * g * c⁻¹) * (c * b⁻¹) = (c * b⁻¹) * (b * g * b⁻¹) by group)
  obtain ⟨j, _, hj⟩ := diagonal_unique_transfer d D (c * b⁻¹) hz i hi
  exact no_simple_diagonal f J Jsq hF g hG a D hD j hj

private theorem split_commute (f : F →+* K) {H : Subgroup (GL₄ K)}
    (hH : SplitTorus f H) {x y : GL₄ K} (hx : x ∈ H) (hy : y ∈ H) : Commute x y := by
  obtain ⟨_, _, a, ha⟩ := hH
  let b := GeneralLinearGroup.map f a
  let u := MulAut.conj b
  apply (u : GL₄ K ≃* GL₄ K).injective
  rw [map_mul, map_mul]
  apply Units.ext
  have hu (g : GL₄ K) (hg : g ∈ H) : (u g).val = diagonal (fun i => (u g).val i i) :=
    diagonal_of_offdiag _ (ha g hg)
  change (u x).val * (u y).val = (u y).val * (u x).val
  rw [hu x hx, hu y hy, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

variable {K : Type u} [Field K] [CharZero K]

private theorem diagSL_value (p : SL₂ K) (hp : p ∈ diagSL) :
    ∃ a : K, ∃ ha : a ≠ 0, p = diagonalSL a ha := by
  have hoff : p.val 1 0 = 0 ∧ p.val 0 1 = 0 := hp
  have hdet := upper_det (g := p) hoff.1
  have ha : p.val 0 0 ≠ 0 := fun h => by simp [h] at hdet
  refine ⟨p.val 0 0, ha, Subtype.ext ?_⟩
  have h11 : p.val 1 1 = (p.val 0 0)⁻¹ := by
    apply mul_left_cancel₀ ha
    simp [hdet, ha]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalSL, hoff, h11]

private theorem commute_diagTwo (p : SL₂ K)
    (hc : Commute p (diagonalSL (2 : K) (by norm_num))) : p ∈ diagSL := by
  have hmat : Commute p.val (diagonal ![(2 : K), (2 : K)⁻¹]) :=
    congrArg (fun z : SL₂ K => z.val) hc.eq
  change p.val 1 0 = 0 ∧ p.val 0 1 = 0
  constructor
  · exact (mul_eq_zero.mp (commute_diagonal_entries _ _ hmat 1 0)).resolve_right (by norm_num)
  · exact (mul_eq_zero.mp (commute_diagonal_entries _ _ hmat 0 1)).resolve_right (by norm_num)

private theorem choose_scale (a b : K) : ∃ t : K, t ≠ 0 ∧
    t ^ 2 * (a * a) ≠ 1 ∧ t ^ 2 * (a * b) ≠ 1 := by
  by_contra! h
  have either (t : K) (ht : t ≠ 0) : t ^ 2 * (a * a) = 1 ∨ t ^ 2 * (a * b) = 1 := by
    by_cases ht' : t ^ 2 * (a * a) = 1
    · exact Or.inl ht'
    · exact Or.inr (h t ht ht')
  have h₁ := either 1 one_ne_zero
  have h₂ := either 2 (by norm_num)
  have h₃ := either 3 (by norm_num)
  have bad (q : K) (h : (1 : K) ^ 2 * q = 1) (h' : (2 : K) ^ 2 * q = 1) : False := by
    have hf : (3 : K) = 0 := by linear_combination h' - 4 * h
    norm_num at hf
  have bad' (q : K) (h : (1 : K) ^ 2 * q = 1) (h' : (3 : K) ^ 2 * q = 1) : False := by
    have hf : (8 : K) = 0 := by linear_combination h' - 9 * h
    norm_num at hf
  have bad'' (q : K) (h : (2 : K) ^ 2 * q = 1) (h' : (3 : K) ^ 2 * q = 1) : False := by
    have hf : (5 : K) = 0 := by linear_combination 4 * h' - 9 * h
    norm_num at hf
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> rcases h₃ with h₃ | h₃ <;>
    first | exact bad _ h₁ h₂ | exact bad' _ h₁ h₃ | exact bad'' _ h₂ h₃

private theorem diag_product_unique (a b : K) (ha : a ≠ 0) (hab : a ≠ b)
    (haa : a * a ≠ 1) (hab' : a * b ≠ 1) :
    ∀ j, j ≠ e (.inl 0) → (Sum.elim ![a, a⁻¹] ![b, b⁻¹] ∘ e.symm) j ≠
      (Sum.elim ![a, a⁻¹] ![b, b⁻¹] ∘ e.symm) (e (.inl 0)) := by
  intro j hj h
  obtain ⟨j, rfl⟩ := e.surjective j
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h
  cases j with
  | inl i =>
    fin_cases i
    · exact hj rfl
    · change a⁻¹ = a at h
      exact haa ((congrArg (· * a) h.symm).trans (inv_mul_cancel₀ ha))
  | inr i =>
    fin_cases i
    · exact hab h.symm
    · change b⁻¹ = a at h
      by_cases hb : b = 0
      · have hz : a = 0 := by simpa [hb] using h.symm
        exact hab (hz.trans hb.symm)
      · exact hab' (by rw [← h, inv_mul_cancel₀ hb])

private theorem diagonalSL_mul (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    diagonalSL a ha * diagonalSL b hb = diagonalSL (a*b) (mul_ne_zero ha hb) := by
  apply Subtype.ext
  change diagonal ![a,a⁻¹] * diagonal ![b,b⁻¹] = diagonal ![a*b,(a*b)⁻¹]
  rw [diagonal_mul_diagonal]
  congr 1
  funext i
  fin_cases i <;> simp [mul_comm]

private theorem maximal_global {F : Type u} [Field F] (f : F →+* K) (r : K) (hr : r ^ 2 = -1)
    (hF : ∀ x : F, x * x ≠ -1)
    (hS : SplitTorus f (S r hr)) : MaximalSubgroupWith (SplitTorus f) (G r hr) (S r hr) := by
  refine ⟨(S_le_T r hr).trans (T_le_G r hr), hS, ?_⟩
  intro H hSH hHG hH g hg
  obtain ⟨p, rfl⟩ := hHG hg
  let two := diagonalSL (2 : K) (by norm_num)
  have hs : embedding r hr (two, two) ∈ S r hr := ⟨two, diagonalSL_mem _ _, rfl⟩
  have hc := split_commute f hH hg (hSH hs)
  have hp : Commute p (two, two) := embedding_injective r hr (by
    simpa only [map_mul] using hc.eq)
  have hp₁ : Commute p.1 two := congrArg Prod.fst hp.eq
  have hp₂ : Commute p.2 two := congrArg Prod.snd hp.eq
  obtain ⟨a, ha, h₁⟩ := diagSL_value p.1 (commute_diagTwo p.1 hp₁)
  obtain ⟨b, hb, h₂⟩ := diagSL_value p.2 (commute_diagTwo p.2 hp₂)
  have hpair : p = (diagonalSL a ha, diagonalSL b hb) := Prod.ext h₁ h₂
  by_cases hab : a = b
  · subst b
    exact ⟨diagonalSL a ha, diagonalSL_mem a ha,
      congrArg (embedding r hr) hpair.symm⟩
  exfalso
  obtain ⟨t, ht, hta, htb⟩ := choose_scale a b
  have Ht : embedding r hr (diagonalSL t ht, diagonalSL t ht) ∈ H :=
    hSH ⟨diagonalSL t ht, diagonalSL_mem _ _, rfl⟩
  have Hnew : embedding r hr (diagonalSL (t*a) (mul_ne_zero ht ha),
      diagonalSL (t*b) (mul_ne_zero ht hb)) ∈ H := by
    have h := H.mul_mem Ht hg
    rw [← map_mul, hpair] at h
    simpa only [Prod.mk_mul_mk, diagonalSL_mul] using h
  have hd := congrArg (fun x : GL₄ K => x.val)
    (embedding_unconj r hr (diagonalSL (t*a) (mul_ne_zero ht ha),
      diagonalSL (t*b) (mul_ne_zero ht hb)))
  change _ = blocks (diagonal ![t*a,(t*a)⁻¹]) 0 0 (diagonal ![t*b,(t*b)⁻¹]) at hd
  rw [blocks_diag] at hd
  have ha' : (t*a) * (t*a) ≠ 1 := by convert hta using 1 <;> ring
  have hab' : (t*a) * (t*b) ≠ 1 := by convert htb using 1 <;> ring
  exact no_simple_in_global_torus f r hr hF H hHG hH _ Hnew (changeBasis r hr)⁻¹ _
    (by simpa only [inv_inv] using hd) _
    (diag_product_unique _ _ (mul_ne_zero ht ha) (fun h => hab (mul_left_cancel₀ ht h)) ha' hab')

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

variable {K : Type u} [Field K] [CharZero K]

private def columns (E : Matrix (Fin 2) (Fin 4) K) (i j : Fin 4) : M₂ K :=
  Matrix.of fun a b => E a (![i,j] b)

private theorem columns_unit (E : Matrix (Fin 2) (Fin 4) K)
    (F : Matrix (Fin 4) (Fin 2) K) (h : E * F = 1) :
    ∃ i j, IsUnit (columns E i j).det := by
  by_contra! hn
  have hz (i j : Fin 4) : E 0 i * E 1 j = E 0 j * E 1 i := by
    apply sub_eq_zero.mp
    simpa [columns, Matrix.det_fin_two, isUnit_iff_ne_zero] using (hn i j)
  have hfirst : ∃ i, E 0 i ≠ 0 := by
    by_contra! ha
    have hh := congrArg (fun M : M₂ K => M 0 0) h
    simp [Matrix.mul_apply, ha] at hh
  obtain ⟨i, hi⟩ := hfirst
  let t := E 1 i / E 0 i
  have ht (j : Fin 4) : E 1 j = t * E 0 j := by
    dsimp [t]
    field_simp
    simpa [mul_comm] using hz i j
  have hh := congrArg (fun M : M₂ K => M 1 1) h
  have hp := congrArg (fun M : M₂ K => M 0 1) h
  change (∑ x, E 1 x * F x 1) = 1 at hh
  change (∑ x, E 0 x * F x 1) = 0 at hp
  rw [show (∑ x, E 1 x * F x 1) = t * ∑ x, E 0 x * F x 1 by
    simp only [ht, Finset.mul_sum, mul_assoc], hp, mul_zero] at hh
  exact zero_ne_one hh

private theorem projected_basis (D : GL₄ K) (s : Fin 2 → Fin 4) (hs : Function.Injective s) :
    ∃ U : GL (Fin 2) K, ∃ i j : Fin 4, U.val = columns (D.val.submatrix s id) i j := by
  let E := D.val.submatrix s id
  let F := D⁻¹.val.submatrix id s
  have h : E * F = 1 := by
    ext i j
    have hp := congrArg (fun M : M₄ K => M (s i) (s j)) D.val_inv
    simpa [E, F, Matrix.mul_apply, Matrix.one_apply, hs.eq_iff] using hp
  obtain ⟨i,j,hij⟩ := columns_unit E F h
  let U : GL (Fin 2) K :=
    ⟨columns E i j, (columns E i j)⁻¹,
      Matrix.mul_nonsing_inv _ hij, Matrix.nonsing_inv_mul _ hij⟩
  exact ⟨U,i,j,rfl⟩

end Counterexample

open Matrix OMA.S_mo_321346 MvPolynomial

namespace Counterexample

variable {K : Type u} [Field K] [CharZero K]

private def conjHom (c : GL₄ K) : GL₄ K →* GL₄ K := (MulAut.conj c).toMonoidHom

private theorem conjHom_apply (c g : GL₄ K) : conjHom c g = c * g * c⁻¹ := rfl

private theorem conjHom_inv (c g : GL₄ K) : conjHom c⁻¹ (conjHom c g) = g := by
  simp only [conjHom_apply]
  group

private noncomputable def conjugatePolynomial (c : GL₄ K) (p : MvPolynomial (Entry 4) K) :
    MvPolynomial (Entry 4) K :=
  let M : M₄ (MvPolynomial (Entry 4) K) := c.val.map C * matrixVariables K * c⁻¹.val.map C
  bind₁ (fun ij => M ij.1 ij.2) p

private theorem eval_conjugate (c g : GL₄ K) (p : MvPolynomial (Entry 4) K) :
    evalMat (RingHom.id K) g (conjugatePolynomial c p) =
      evalMat (RingHom.id K) (conjHom c g) p := by
  let x := fun ij : Entry 4 => g.val ij.1 ij.2
  have hm (M : M₄ K) : (M.map C).map (eval x) = M := by
    ext i j
    simp
  have hx : (matrixVariables K).map (eval x) = g.val := by
    ext i j
    simp [matrixVariables, x]
  have hprod :
      (c.val.map C * matrixVariables K * c⁻¹.val.map C).map (eval x) =
        (conjHom c g).val := by
    rw [Matrix.map_mul, Matrix.map_mul, hm, hm, hx]
    rfl
  unfold conjugatePolynomial
  change aeval x (bind₁ _ p) = aeval (fun ij => (conjHom c g).val ij.1 ij.2) p
  rw [aeval_bind₁]
  congr 2
  funext ij
  exact congrArg (fun M : M₄ K => M ij.1 ij.2) hprod

private theorem conjugate_defined (c : GL₄ K) (H : Subgroup (GL₄ K))
    (hH : DefinedOver (RingHom.id K) H) : DefinedOver (RingHom.id K) (H.map (conjHom c)) := by
  obtain ⟨I,hI⟩ := hH
  apply definedOver_of_equations (RingHom.id K) (H.map (conjHom c))
    (fun i : I => conjugatePolynomial c⁻¹ i.val)
  intro g
  have hg : g ∈ H.map (conjHom c) ↔ conjHom c⁻¹ g ∈ H := by
    constructor
    · rintro ⟨x,hx,rfl⟩
      rwa [conjHom_inv]
    · intro h
      exact ⟨_, h, by simpa only [inv_inv] using conjHom_inv c⁻¹ g⟩
  rw [hg]
  change conjHom c⁻¹ g ∈ (H : Set (GL₄ K)) ↔ _
  rw [hI]
  exact ⟨fun h i => (eval_conjugate c⁻¹ g i.val).trans (h i.val i.property),
    fun h p hp => (eval_conjugate c⁻¹ g p).symm.trans (h ⟨p,hp⟩)⟩

private theorem conjugate_irreducible (c : GL₄ K) (H : Subgroup (GL₄ K))
    (hH : GeometricallyIrreducible H) : GeometricallyIrreducible (H.map (conjHom c)) := by
  rw [irreducible_iff] at hH ⊢
  intro p q hpq
  have h (g : GL₄ K) (hg : g ∈ H) :
      evalMat (RingHom.id K) g (conjugatePolynomial c p) *
        evalMat (RingHom.id K) g (conjugatePolynomial c q) = 0 := by
    rw [eval_conjugate, eval_conjugate]
    exact hpq _ ⟨g, hg, rfl⟩
  rcases hH _ _ h with hl | hr
  · left
    rintro _ ⟨g,hg,rfl⟩
    exact (eval_conjugate c g p).symm.trans (hl g hg)
  · right
    rintro _ ⟨g,hg,rfl⟩
    exact (eval_conjugate c g q).symm.trans (hr g hg)

end Counterexample

open Matrix OMA.S_mo_321346

namespace Counterexample

variable {K : Type u} [Field K] [CharZero K]

private theorem block_conjugation_GL (p : SL₂ K) (c : GL (Fin 2) K) :
    ∃ q : SL₂ K, SpecialLinearGroup.toGL q = c * SpecialLinearGroup.toGL p * c⁻¹ := by
  let a := c * SpecialLinearGroup.toGL p * c⁻¹
  have h : a.val.det = 1 := by
    change (c.val * p.val * c⁻¹.val).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, p.property, mul_one, ← Matrix.det_mul,
      show c.val * c⁻¹.val = 1 from c.val_inv, Matrix.det_one]
  exact ⟨⟨a.val,h⟩, Units.ext rfl⟩

private theorem product_conjugation (r : K) (hr : r ^ 2 = -1)
    (c₁ c₂ : GL (Fin 2) K) (p : PairSL K) :
    let c := changeBasis r hr
    let b := c * blockGL c₁ c₂ * c⁻¹
    ∃ q : PairSL K, conjHom b (embedding r hr p) = embedding r hr q ∧
      q.1.val = c₁.val * p.1.val * c₁⁻¹.val ∧ q.2.val = c₂.val * p.2.val * c₂⁻¹.val := by
  obtain ⟨q₁,h₁⟩ := block_conjugation_GL p.1 c₁
  obtain ⟨q₂,h₂⟩ := block_conjugation_GL p.2 c₂
  refine ⟨(q₁,q₂), ?_, congrArg Units.val h₁, congrArg Units.val h₂⟩
  change _ = _
  rw [conjHom_apply]
  change
    (changeBasis r hr * productGL (c₁,c₂) * (changeBasis r hr)⁻¹) *
      (changeBasis r hr * productGL (SpecialLinearGroup.toGL p.1, SpecialLinearGroup.toGL p.2) *
        (changeBasis r hr)⁻¹) *
      (changeBasis r hr * productGL (c₁,c₂) * (changeBasis r hr)⁻¹)⁻¹ =
    changeBasis r hr * productGL (SpecialLinearGroup.toGL q₁, SpecialLinearGroup.toGL q₂) *
      (changeBasis r hr)⁻¹
  rw [h₁, h₂]
  simp only [← Prod.mk_mul_mk, ← Prod.inv_mk, map_mul, map_inv]
  group

private theorem projected_eigenvectors (A B : M₂ K) (D : M₄ K) (d : Fin 4 → K)
    (h : blocks A 0 0 B * D = D * diagonal d) :
    (∀ j i, (A *ᵥ (fun x => D (e (.inl x)) j)) i = D (e (.inl i)) j * d j) ∧
    (∀ j i, (B *ᵥ (fun x => D (e (.inr x)) j)) i = D (e (.inr i)) j * d j) := by
  have hd : diagonal d = blocks (diagonal (fun i => d (e (.inl i)))) 0 0
      (diagonal (fun i => d (e (.inr i)))) := by
    rw [blocks_diag]
    congr 1
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    cases j <;> simp
  rw [hd, ← blocks_decomp D, blocks_mul, blocks_mul] at h
  simp only [zero_mul, mul_zero, zero_add, add_zero] at h
  have h₁ := congrArg block11 h
  have h₂ := congrArg block12 h
  have h₃ := congrArg block21 h
  have h₄ := congrArg block22 h
  simp only [block11_blocks] at h₁
  simp only [block12_blocks] at h₂
  simp only [block21_blocks] at h₃
  simp only [block22_blocks] at h₄
  constructor <;> intro j i <;> obtain ⟨j,rfl⟩ := e.surjective j <;> cases j with
  | inl j =>
    first
    | exact (congrArg (fun M : M₂ K => M i j) h₁).trans (Matrix.mul_diagonal _ _ _ _)
    | exact (congrArg (fun M : M₂ K => M i j) h₃).trans (Matrix.mul_diagonal _ _ _ _)
  | inr j =>
    first
    | exact (congrArg (fun M : M₂ K => M i j) h₂).trans (Matrix.mul_diagonal _ _ _ _)
    | exact (congrArg (fun M : M₂ K => M i j) h₄).trans (Matrix.mul_diagonal _ _ _ _)

private theorem projected_conj_diag (A : M₂ K) (D : M₄ K) (d : Fin 4 → K)
    (s : Fin 2 → Fin 4) (U : GL (Fin 2) K) (i j : Fin 4)
    (hU : U.val = columns (D.submatrix s id) i j)
    (h : ∀ j i, (A *ᵥ (fun x => D (s x) j)) i = D (s i) j * d j) :
    U⁻¹.val * A * U.val = diagonal ![d i, d j] := by
  have hh : A * U.val = U.val * diagonal ![d i, d j] := by
    ext a b
    fin_cases b <;>
      simpa [hU, columns, Matrix.mul_apply, Matrix.mulVec, dotProduct] using h _ a
  rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, show U⁻¹.val * U.val = 1 from U.inv_val, one_mul]

private theorem nonsplit_global {F : Type u} [Field F] (f : F →+* K) (r : K) (hr : r ^ 2 = -1)
    (hF : ∀ x : F, x * x ≠ -1)
    (hT : GeometricallyIrreducible (T r hr)) : ¬ Split f (G r hr) := by
  rintro ⟨H, hH, hmax⟩
  have hsplitGlobal := hH
  obtain ⟨_, _, a, ha⟩ := hH
  let c := changeBasis r hr
  let b := GeneralLinearGroup.map f a
  let D := c⁻¹ * b⁻¹
  obtain ⟨U, i, j, hU⟩ := projected_basis D (e ∘ Sum.inl)
    (e.injective.comp Sum.inl_injective)
  obtain ⟨V, i', j', hV⟩ := projected_basis D (e ∘ Sum.inr)
    (e.injective.comp Sum.inr_injective)
  let z := c * blockGL U V * c⁻¹
  let W := (T r hr).map (conjHom z)
  have hG : W ≤ G r hr := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨p, hp, rfl⟩ := hg
    obtain ⟨q, hq, _, _⟩ := product_conjugation r hr U V p
    exact ⟨q, hq.symm⟩
  have hle : H ≤ W := by
    intro g hg
    obtain ⟨p, rfl⟩ := hmax.1 hg
    let d := fun i => (b * embedding r hr p * b⁻¹).val i i
    have hd : (b * embedding r hr p * b⁻¹).val = diagonal d :=
      diagonal_of_offdiag _ (ha _ hg)
    have he : blocks p.1.val 0 0 p.2.val * D.val = D.val * diagonal d := by
      rw [← hd]
      have hu := embedding_unconj r hr p
      change c⁻¹ * embedding r hr p * c = _ at hu
      have heq : blockGL (SpecialLinearGroup.toGL p.1) (SpecialLinearGroup.toGL p.2) * D =
          D * (b * embedding r hr p * b⁻¹) := by rw [← hu]; dsimp [D]; group
      exact congrArg (fun x : GL₄ K => x.val) heq
    obtain ⟨h₁,h₂⟩ := projected_eigenvectors _ _ _ _ he
    obtain ⟨q,hq,hq₁,hq₂⟩ := product_conjugation r hr U⁻¹ V⁻¹ p
    have hq₁' := projected_conj_diag _ _ d _ U i j hU h₁
    have hq₂' := projected_conj_diag _ _ d _ V i' j' hV h₂
    have hz : c * blockGL U⁻¹ V⁻¹ * c⁻¹ = z⁻¹ := by
      change c * productGL (U⁻¹,V⁻¹) * c⁻¹ = (c * productGL (U,V) * c⁻¹)⁻¹
      rw [← Prod.inv_mk, map_inv]
      group
    change conjHom (c * blockGL U⁻¹ V⁻¹ * c⁻¹) _ = _ at hq
    rw [hz] at hq
    refine ⟨embedding r hr q, ⟨q, ?_, rfl⟩, ?_⟩
    · change (q.1.val 1 0 = 0 ∧ q.1.val 0 1 = 0) ∧
        (q.2.val 1 0 = 0 ∧ q.2.val 0 1 = 0)
      rw [hq₁.trans (by simpa only [inv_inv] using hq₁'),
        hq₂.trans (by simpa only [inv_inv] using hq₂')]
      simp [Matrix.diagonal_apply]
    · rw [← hq]
      simpa only [inv_inv] using conjHom_inv z⁻¹ (embedding r hr p)
  have hsplit : SplitTorus (RingHom.id K) W := by
    refine ⟨conjugate_defined z _ (T_defined (RingHom.id K) r hr), conjugate_irreducible z _ hT,
      c⁻¹ * z⁻¹, ?_⟩
    rintro _ ⟨g,hg,rfl⟩ i j hij
    obtain ⟨p,hp,rfl⟩ := hg
    have hh : GeneralLinearGroup.map (RingHom.id K) (c⁻¹ * z⁻¹) *
        conjHom z (embedding r hr p) *
        (GeneralLinearGroup.map (RingHom.id K) (c⁻¹ * z⁻¹))⁻¹ = c⁻¹ * embedding r hr p * c := by
      simp only [GeneralLinearGroup.map_id, MonoidHom.id_apply, conjHom_apply]
      group
    rw [hh, embedding_unconj]
    change blocks p.1.val 0 0 p.2.val i j = 0
    rw [diagSL_diagonal p.1 hp.1, diagSL_diagonal p.2 hp.2, blocks_diag, diagonal_apply_ne _ hij]
  have hWH := hmax.2.2 W hle hG hsplit
  let p : PairSL K := (diagonalSL 2 (by norm_num), diagonalSL 3 (by norm_num))
  have hp : embedding r hr p ∈ T r hr := ⟨p,
    ⟨diagonalSL_mem 2 (by norm_num), diagonalSL_mem 3 (by norm_num)⟩, rfl⟩
  have hm := hWH (show conjHom z (embedding r hr p) ∈ W from ⟨_,hp,rfl⟩)
  have he : c⁻¹ * z⁻¹ * conjHom z (embedding r hr p) * (c⁻¹ * z⁻¹)⁻¹ =
      c⁻¹ * embedding r hr p * c := by rw [conjHom_apply]; group
  have hd := congrArg (fun g : GL₄ K => g.val) (he.trans (embedding_unconj r hr p))
  change _ = blocks (diagonal ![(2 : K),2⁻¹]) 0 0 (diagonal ![(3 : K),3⁻¹]) at hd
  rw [blocks_diag] at hd
  exact no_simple_in_global_torus f r hr hF H hmax.1 hsplitGlobal _ hm (c⁻¹ * z⁻¹) _ hd _
    (diag_product_unique 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))

end Counterexample

open Counterexample OMA.S_mo_321346

section

open IsDedekindDomain NumberField

universe u

private theorem liftNumberField : NumberField (ULift.{u} ℚ) := by
  let f : ULift.{u} ℚ ≃+* ℚ := ULift.ringEquiv
  letI : CharZero (ULift.{u} ℚ) := charZero_of_injective_ringHom
    (show Function.Injective f.symm.toRingHom from f.symm.injective)
  haveI : FiniteDimensional ℚ (ULift.{u} ℚ) :=
    f.toRatAlgEquiv.symm.toLinearEquiv.finiteDimensional
  exact ⟨⟩

local instance : NumberField (ULift.{u} ℚ) := liftNumberField

private noncomputable def adicCompletionRingEquiv {R K : Type*} [CommRing R]
    [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (p : HeightOneSpectrum R) : p.adicCompletion K ≃+* (p.valuation K).Completion :=
  { HeightOneSpectrum.adicCompletion.equivCompletion K p with
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

private theorem liftCompletion (v : HeightOneSpectrum (𝓞 ℚ)) :
    ∃ w : HeightOneSpectrum (𝓞 (ULift.{u} ℚ)), Nonempty
      (v.adicCompletion ℚ →+* w.adicCompletion (ULift.{u} ℚ)) := by
  let e : ℚ ≃+* ULift.{u} ℚ := ULift.ringEquiv.symm
  let E := RingOfIntegers.mapRingEquiv e
  let w := HeightOneSpectrum.equivOfRingEquiv E v
  refine ⟨w, ?_⟩
  have he : (e : ℚ →+* ULift.{u} ℚ) = algebraMap ℚ _ := Subsingleton.elim _ _
  have hE : (E : 𝓞 ℚ →+* 𝓞 (ULift.{u} ℚ)) = algebraMap (𝓞 ℚ) _ := by
    change RingOfIntegers.mapRingHom (e : ℚ →+* ULift.{u} ℚ) = _
    rw [he]
    rfl
  haveI : w.asIdeal.LiesOver v.asIdeal := by
    constructor
    change v.asIdeal = Ideal.comap (algebraMap (𝓞 ℚ) (𝓞 (ULift.{u} ℚ)))
      (Ideal.comap (E.symm : 𝓞 (ULift.{u} ℚ) →+* 𝓞 ℚ) v.asIdeal)
    rw [← hE, Ideal.comap_comap]
    simp
  have hc := HeightOneSpectrum.uniformContinuous_algebraMap_liesOver ℚ (ULift.{u} ℚ) v w
  let fC := UniformSpace.Completion.mapRingHom _ hc.continuous
  exact ⟨(adicCompletionRingEquiv w).symm.toRingHom.comp
    (fC.comp (adicCompletionRingEquiv v).toRingHom)⟩

private theorem localRootLift : ∃ v : NumberField.FinitePlace (ULift.{u} ℚ),
    ∃ r : v.maximalIdeal.adicCompletion (ULift.{u} ℚ), r ^ 2 = -1 := by
  obtain ⟨v, r, hr⟩ := localRoot
  obtain ⟨w, ⟨f⟩⟩ := liftCompletion v.maximalIdeal
  refine ⟨NumberField.FinitePlace.mk w, ?_⟩
  rw [NumberField.FinitePlace.maximalIdeal_mk]
  exact ⟨f r, by rw [← map_pow, hr, map_neg, map_one]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321346.main) := by
  intro h
  specialize h (ULift ℚ)
  obtain ⟨v, t, ht⟩ := localRootLift
  specialize h v 4
  let L := v.maximalIdeal.adicCompletion (ULift ℚ)
  let K := AlgebraicClosure L
  let j : L →+* K := algebraMap L K
  let f := j.comp (NumberField.FinitePlace.embedding v.maximalIdeal)
  letI : CharZero L := charZero_of_injective_ringHom
    (NumberField.FinitePlace.embedding v.maximalIdeal).injective
  letI : CharZero K := charZero_of_injective_ringHom f.injective
  let r := j t
  have hr : r ^ 2 = -1 := by
    change (j t)^2 = -1
    rw [← map_pow, ht, map_neg, map_one]
  have hg : DefinedOver f (G r hr) := G_defined f r hr
  have hsemi := semisimple_G r hr (irreducible_choice r hr .full)
  have hquasi : QuasiSplit f (G r hr) := by
    refine ⟨B r hr, B_defined f r hr, B_le_G r hr,
      ⟨B_defined (RingHom.id K) r hr, irreducible_choice r hr .upper, B_solvable r hr⟩, ?_⟩
    intro U h₁ h₂ hU
    letI := hU.2.2
    exact B_maximal_solvable r hr U h₁ h₂
  have hF (x : ULift ℚ) : x * x ≠ -1 := by
    intro hx
    exact Q_no_square x.down (by simpa using congrArg ULift.down hx)
  have hns : ¬ Split f (G r hr) := nonsplit_global f r hr hF (irreducible_choice r hr .diagonal)
  have hs := maximal_global f r hr hF (S_split f r hr (irreducible_choice r hr .same))
  have ht' : SplitTorus j (T r hr) := T_split j t ht (irreducible_choice r hr .diagonal)
  exact T_strict r hr ((h (G r hr) (S r hr) hg hsemi hquasi hns hs).2.2
    (T r hr) (S_le_T r hr) (T_le_G r hr) ht')

end
