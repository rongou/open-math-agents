import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1
import Mathlib

/-! References.
* O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: The Elekes-Szabo theorem revisited,
  Duke Math. J. 165 (2016), no. 18, 3517-3566, doi:10.1215/00127094-3674103, arXiv:1504.05012, Theorem 6.1.
  The proper collinear triple bound below is a self-contained proof of the qualitative real-sample form of that theorem. -/
namespace OMA.P_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1_H2
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
private def p37 (m : Fin 2 →₀ ℕ) : ℕ := m 0 + m 1
private theorem p97 (m : Fin 2 →₀ ℕ) :
    p37 m = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl),
    Fin.sum_univ_two]
  rfl
noncomputable def p12 {R : Type*} [CommRing R] (a v : R) : R[X] :=
  Polynomial.C a + Polynomial.C v * Polynomial.X
private theorem p89 {R : Type*} [CommRing R] (a v : R) :
    (p12 a v).natDegree ≤ 1 := by
  unfold p12
  exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
    ((Polynomial.natDegree_C_mul_le v Polynomial.X).trans Polynomial.natDegree_X_le)).trans
      (by simp)
private theorem p336 {R : Type*} [CommRing R] (a v : R) :
    (p12 a v).coeff 1 = v := by
  simp [p12]
noncomputable def p41 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) : R[X] :=
  MvPolynomial.aeval (fun i => p12 (a i) (v i)) f
theorem p254 {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) (t : S) :
    (p41 f a v).eval₂ φ t =
      MvPolynomial.eval₂ φ (fun i => φ (a i) + φ (v i) * t) f := by
  let e : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun i => p12 (a i) (v i))
  have he : (Polynomial.eval₂RingHom φ t).comp e.toRingHom =
      MvPolynomial.eval₂Hom φ (fun i => φ (a i) + φ (v i) * t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, Polynomial.algebraMap_eq]
    · intro i
      simp [e, p12]
  exact RingHom.congr_fun he f
private theorem p291 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p12 (a 0) (v 0)) ^ m 0 *
      (p12 (a 1) (v 1)) ^ m 1).natDegree ≤ p37 m := by
  apply Polynomial.natDegree_mul_le_of_le
  · simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p89 (a 0) (v 0))
  · simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p89 (a 1) (v 1))
private theorem p496 {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((p12 (a 0) (v 0)) ^ m 0 *
      (p12 (a 1) (v 1)) ^ m 1).coeff (p37 m) =
        v 0 ^ m 0 * v 1 ^ m 1 := by
  have h₀ : ((p12 (a 0) (v 0)) ^ m 0).natDegree ≤ m 0 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 0) (p89 (a 0) (v 0))
  have h₁ : ((p12 (a 1) (v 1)) ^ m 1).natDegree ≤ m 1 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 1) (p89 (a 1) (v 1))
  rw [p37, Polynomial.coeff_mul_add_eq_of_natDegree_le h₀ h₁]
  have h (i : Fin 2) : ((p12 (a i) (v i)) ^ m i).coeff (m i) = v i ^ m i := by
    simpa [p336] using
      (Polynomial.coeff_pow_of_natDegree_le (m := m i) (p89 (a i) (v i)))
  rw [h 0, h 1]
theorem p293 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (p41 f a v).natDegree ≤ f.totalDegree := by
  unfold p41
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((p291 a v m).trans
    (by rw [p97]; exact MvPolynomial.le_totalDegree hm))
theorem p115 {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (p41 f a v).coeff f.totalDegree =
      ∑ m ∈ f.support.filter (fun m => p37 m = f.totalDegree),
        f.coeff m * (v 0 ^ m 0 * v 1 ^ m 1) := by
  have hsum : p41 f a v = ∑ m ∈ f.support,
      MvPolynomial.aeval (fun i => p12 (a i) (v i)) (monomial m (f.coeff m)) := by
    unfold p41
    conv_lhs => rw [f.as_sum, map_sum]
  rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  by_cases h : p37 m = f.totalDegree
  · rw [if_pos h, ← h, p496]
  · rw [if_neg h]
    have hle : p37 m ≤ f.totalDegree := by
      rw [p97]
      exact MvPolynomial.le_totalDegree hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((p291 a v m).trans_lt
      (lt_of_le_of_ne hle h)), mul_zero]
noncomputable def p42 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) : K[X] :=
  ∑ m ∈ f.support.filter (fun m => p37 m = f.totalDegree),
    Polynomial.monomial (m 0) (f.coeff m * (-1) ^ m 0)
theorem p539 {K : Type*} [Field K]
    {f : MvPolynomial (Fin 2) K} (hn : f ≠ 0) :
    p42 f ≠ 0 := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support
    (MvPolynomial.support_nonempty.mpr hn) (fun d => d.sum (fun _ e => e))
  have hmax' : p37 m = f.totalDegree := by
    rw [p97, MvPolynomial.totalDegree]
    exact hmax.symm
  have hmem : m ∈ f.support.filter (fun j => p37 j = f.totalDegree) :=
    Finset.mem_filter.mpr ⟨hm, hmax'⟩
  have hcoeff : (p42 f).coeff (m 0) = f.coeff m * (-1) ^ m 0 := by
    rw [p42, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · simp
    · intro j hj hne
      have hj0 : j 0 ≠ m 0 := by
        intro he
        have hjMax := (Finset.mem_filter.mp hj).2
        apply hne
        ext i
        fin_cases i
        · exact he
        · change j 1 = m 1
          dsimp only [p37] at hjMax hmax'
          omega
      simp [Polynomial.coeff_monomial, hj0]
    · exact fun h => False.elim (h hmem)
  intro h
  rw [h, Polynomial.coeff_zero] at hcoeff
  exact (mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (pow_ne_zero _ (by simp))) hcoeff.symm
noncomputable def p72 {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s : K) : K[X][Y] :=
  p41 (MvPolynomial.map Polynomial.C f) ![Polynomial.X, 0] ![Polynomial.C (-s), 1]
theorem p405 {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s x y : K) :
    (p72 f s).evalEval x y = MvPolynomial.eval ![x - s * y, y] f := by
  rw [← Polynomial.eval₂_evalRingHom, p72, p254,
    MvPolynomial.eval₂_eq_eval_map, MvPolynomial.map_map]
  have hC : (Polynomial.evalRingHom x).comp Polynomial.C = RingHom.id K := by
    apply RingHom.ext
    intro c
    simp
  rw [hC, MvPolynomial.map_id]
  have hargs : (fun i : Fin 2 => (Polynomial.evalRingHom x) (![Polynomial.X, 0] i) +
      (Polynomial.evalRingHom x) (![Polynomial.C (-s), 1] i) * y) = ![x - s * y, y] := by
    funext i
    fin_cases i
    · simp [sub_eq_add_neg]
    · simp
  rw [hargs]
private theorem p143 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) :
    (MvPolynomial.map Polynomial.C f).totalDegree = f.totalDegree := by
  simp only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ Polynomial.C_injective]
theorem p372 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K) (s : K) :
    (p72 f s).coeff f.totalDegree = Polynomial.C ((p42 f).eval s) := by
  unfold p72
  nth_rw 1 [← p143 f]
  rw [p115, p143,
    MvPolynomial.support_map_of_injective _ Polynomial.C_injective, p42,
    Polynomial.eval_finsetSum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp only [MvPolynomial.coeff_map, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.eval_monomial, ← map_pow, ← map_mul]
  rw [← neg_one_mul s, mul_pow, mul_assoc]
private theorem p221 {K : Type*} [Field K] {p q : K[X][Y]} {a b : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (hq : ∀ i, (q.coeff i).natDegree ≤ b)
    (j : ℕ) : ((p * q).coeff j).natDegree ≤ a + b := by
  rw [Polynomial.coeff_mul]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    Polynomial.natDegree_mul_le_of_le (hp i.1) (hq i.2)
private theorem p222 {K : Type*} [Field K] {p : K[X][Y]} {a : ℕ}
    (hp : ∀ i, (p.coeff i).natDegree ≤ a) (k : ℕ) (j : ℕ) :
    ((p ^ k).coeff j).natDegree ≤ k * a := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Nat.zero_mul, Polynomial.coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact p221 ih hp j
theorem p497 {K : Type*} [Field K]
    (f : MvPolynomial (Fin 2) K) (s : K) (j : ℕ) :
    ((p72 f s).coeff j).natDegree ≤ f.totalDegree := by
  let v₀ : K[X][Y] := p12 (Polynomial.X : K[X]) (Polynomial.C (-s))
  let v₁ : K[X][Y] := p12 0 1
  have h₀ (i : ℕ) : (v₀.coeff i).natDegree ≤ 1 := by
    simp only [v₀, p12, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]
    split_ifs <;> simp_all
  have h₁ (i : ℕ) : (v₁.coeff i).natDegree ≤ 0 := by
    simp only [v₁, p12, map_zero, map_one, zero_add, one_mul, Polynomial.coeff_X]
    split_ifs <;> simp
  let F := MvPolynomial.map Polynomial.C f
  change ((p41 F ![Polynomial.X, 0] ![Polynomial.C (-s), 1]).coeff j).natDegree ≤ _
  unfold p41
  conv_lhs => rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  change ((F.coeff m) * (v₀ ^ m 0 * v₁ ^ m 1).coeff j).natDegree ≤ _
  rw [show F.coeff m = Polynomial.C (f.coeff m) from MvPolynomial.coeff_map ..]
  have hm' : m 0 + m 1 ≤ f.totalDegree := by
    have ht := MvPolynomial.le_totalDegree hm
    rw [show F.totalDegree = f.totalDegree from p143 f, ← p97] at ht
    exact ht
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hprod := p221 (p222 h₀ (m 0)) (p222 h₁ (m 1)) j
  simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at hprod
  omega
theorem p438 {K : Type*} [Field K] (f : MvPolynomial (Fin 2) K)
    (s : K) (hs : (p42 f).eval s ≠ 0) :
    ∃ P : K[X][Y], P.Monic ∧ P.natDegree = f.totalDegree ∧
      (∀ j, (P.coeff j).natDegree ≤ f.totalDegree) ∧
      ∀ x y, P.evalEval x y = 0 ↔ MvPolynomial.eval ![x - s * y, y] f = 0 := by
  let a := (p42 f).eval s
  let P := Polynomial.C (Polynomial.C a⁻¹) * p72 f s
  have hle : P.natDegree ≤ f.totalDegree := by
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    unfold p72
    rw [← p143 f]
    exact p293 _ _ _
  have hcoeff : P.coeff f.totalDegree = 1 := by
    dsimp only [P]
    rw [Polynomial.coeff_C_mul, p372]
    change Polynomial.C a⁻¹ * Polynomial.C a = 1
    rw [← map_mul, inv_mul_cancel₀ hs, map_one]
  refine ⟨P, Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ hle hcoeff,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hcoeff]; exact one_ne_zero), ?_, ?_⟩
  · intro j
    dsimp only [P]
    rw [Polynomial.coeff_C_mul]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (p497 f s j)
  · intro x y
    change (Polynomial.evalEvalRingHom x y) P = 0 ↔ _
    simp [P, p405, a, hs, mul_eq_zero]
theorem p465 {K : Type*} [Field K]
    (F : Finset (MvPolynomial (Fin 2) K)) (hF : ∀ f ∈ F, f ≠ 0) :
    {s : K | ∃ f ∈ F, (p42 f).eval s = 0}.Finite := by
  classical
  let B := F.biUnion (fun f => (p42 f).roots.toFinset)
  refine B.finite_toSet.subset ?_
  rintro s ⟨f, hf, hs⟩
  exact Finset.mem_biUnion.mpr ⟨f, hf, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (p539 (hF f hf))).mpr hs)⟩
private noncomputable def p34 {K : Type*} [Field K] (s : K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval ![X 0 - C s * X 1, X 1]
private theorem p195 {K : Type*} [Field K] (s : K) :
    (p34 (-s)).comp (p34 s) = AlgHom.id K (MvPolynomial (Fin 2) K) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · simp [p34]
  · simp [p34]
noncomputable def p194 {K : Type*} [Field K] (s : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (p34 s) (p34 (-s))
    (by simpa only [neg_neg] using p195 (-s)) (p195 s)
private theorem p326 {K : Type*} [Field K]
    (s : K) (f : MvPolynomial (Fin 2) K) :
    (p34 s f).totalDegree ≤ f.totalDegree := by
  let v : Fin 2 → MvPolynomial (Fin 2) K := ![X 0 - C s * X 1, X 1]
  have hv (i : Fin 2) : (v i).totalDegree ≤ 1 := by
    fin_cases i
    · change (X 0 - C s * X 1 : MvPolynomial (Fin 2) K).totalDegree ≤ 1
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by simp)))
    · simp [v]
  change (MvPolynomial.aeval v f).totalDegree ≤ _
  conv_lhs => rw [f.as_sum, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    MvPolynomial.algebraMap_eq]
  have hp (i : Fin 2) : ((v i) ^ m i).totalDegree ≤ m i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    ((add_le_add (hp 0) (hp 1)).trans (by
      rw [show m 0 + m 1 = p37 m from rfl, p97]
      exact MvPolynomial.le_totalDegree hm))
theorem p203 {K : Type*} [Field K] (s : K)
    (f : MvPolynomial (Fin 2) K) : (p194 s f).totalDegree = f.totalDegree := by
  apply le_antisymm (p326 s f)
  have h := p326 (-s) (p34 s f)
  have e := AlgHom.congr_fun (p195 s) f
  change p34 (-s) (p34 s f) = f at e
  rwa [e] at h
theorem p414 {K : Type*} [Field K] (s x y : K) (f : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval ![x, y] (p194 s f) =
      MvPolynomial.eval ![x - s * y, y] f := by
  have h : (MvPolynomial.eval ![x, y]).comp (p34 s).toRingHom =
      MvPolynomial.eval ![x - s * y, y] := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [p34]
    · intro i
      fin_cases i <;> simp [p34]
  exact RingHom.congr_fun h f
end H3ElekesSzabo
namespace H3ElekesSzabo
open AffineSubspace
open scoped Affine
variable {K : Type*} [Field K]
def area (p q r : Fin 2 → K) : K :=
  (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)
theorem p288 {p q r : Fin 2 → K} (hne : p ≠ q) :
    r ∈ line[K, p, q] ↔ area p q r = 0 := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨s, rfl⟩
    simp [area, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · intro hz
    have hz' := sub_eq_zero.mp hz
    have hcoord (s : K) (h0 : s * (q 0 - p 0) = r 0 - p 0)
        (h1 : s * (q 1 - p 1) = r 1 - p 1) :
        AffineMap.lineMap p q s = r := by
      funext i
      have hi : s * (q i - p i) = r i - p i := by
        fin_cases i
        · exact h0
        · exact h1
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi, sub_add_cancel]
    by_cases h : q 0 - p 0 = 0
    · have h1 : q 1 - p 1 ≠ 0 := by
        intro h1
        apply hne
        funext i
        fin_cases i
        · exact (sub_eq_zero.mp h).symm
        · exact (sub_eq_zero.mp h1).symm
      have hr0 : r 0 - p 0 = 0 := by
        have := hz'.symm
        rw [h, zero_mul] at this
        exact (mul_eq_zero.mp this).resolve_left h1
      exact ⟨(r 1 - p 1) / (q 1 - p 1), hcoord _ (by rw [h, hr0, mul_zero])
        ((div_mul_cancel₀ _ h1))⟩
    · refine ⟨(r 0 - p 0) / (q 0 - p 0), hcoord _ (div_mul_cancel₀ _ h) ?_⟩
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff h).2
      linear_combination -hz'
theorem p464 {p q : Fin 2 → K} (hne : p ≠ q) {D : ℕ}
    (f : MvPolynomial (Fin 2) K)
    (h : ∀ B : Finset (Fin 2 → K),
      (∀ r ∈ B, r ∈ line[K, p, q] ∧ MvPolynomial.eval r f = 0) → B.card ≤ D) :
    {r : Fin 2 → K | MvPolynomial.eval r f = 0 ∧ area p q r = 0}.Finite := by
  classical
  let S : Set (Fin 2 → K) := {r | MvPolynomial.eval r f = 0 ∧ area p q r = 0}
  change S.Finite
  by_contra hn
  have : Infinite S := Set.infinite_coe_iff.mpr hn
  obtain ⟨B, hB⟩ := Finset.exists_card_eq (α := S) (D + 1)
  have hbound := h (B.image Subtype.val) (by
    intro r hr
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(p288 hne).mpr s.property.2, s.property.1⟩)
  rw [Finset.card_image_of_injective _ Subtype.val_injective, hB] at hbound
  omega
theorem p266 [Infinite K] (S : Finset (Fin 2 → K)) (B : Finset K) :
    ∃ s : K, s ∉ B ∧ Set.InjOn (fun p : Fin 2 → K => p 0 + s * p 1) (S : Set (Fin 2 → K)) := by
  classical
  let bad := (S ×ˢ S).image (fun p => (p.2 0 - p.1 0) / (p.1 1 - p.2 1))
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset (bad ∪ B)
  refine ⟨s, fun hsB => hs (Finset.mem_union_right _ hsB), ?_⟩
  intro p hp q hq e
  change p 0 + s * p 1 = q 0 + s * q 1 at e
  by_contra hn
  have hy : p 1 - q 1 ≠ 0 := by
    intro hy
    have h₁ := sub_eq_zero.mp hy
    rw [h₁, add_left_inj] at e
    apply hn
    funext i
    fin_cases i
    · exact e
    · exact h₁
  apply hs
  apply Finset.mem_union_left
  refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
  apply (div_eq_iff hy).2
  linear_combination -e
end H3ElekesSzabo
namespace H3ElekesSzabo
open Polynomial Finset
open scoped Polynomial.Bivariate
variable {K : Type*} [Field K]
theorem p498 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι K[X]) (D : ℕ) (hM : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hprod : (∏ i, M (σ i) i).natDegree ≤ Fintype.card ι * D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hM (σ i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa only [h, one_smul] using hprod
  · simpa only [h, Units.neg_smul, one_smul, Polynomial.natDegree_neg] using hprod
theorem p101 (f g : K[X][Y]) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  refine (p498 _ D ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs <;> simp [hg]
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> simp [hf]
theorem p413 {f g : K[X][Y]} {x y : K}
    {m n : ℕ} (hm : f.natDegree ≤ m) (hn : g.natDegree ≤ n)
    (hpos : m ≠ 0 ∨ n ≠ 0) (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) :
    (f.resultant g m n).eval x = 0 := by
  obtain ⟨a, b, _, _, hab⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hm hn hpos
  have h := congrArg (Polynomial.evalEvalRingHom x y) hab
  simpa [map_add, map_mul, hf, hg, Polynomial.evalEval_C] using h.symm
theorem p535 [IsAlgClosed K] {f g : K[X]} {n : ℕ}
    (hf : f.natDegree ≠ 0) (hn : g.natDegree ≤ n) :
    f.resultant g f.natDegree n = 0 ↔ ∃ x : K, f.eval x = 0 ∧ g.eval x = 0 := by
  have hf₀ : f ≠ 0 := fun h => hf (by simp [h])
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Polynomial.resultant_add_right_deg _ _ _ _ _ le_rfl,
    Polynomial.coeff_natDegree, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf₀)),
    Polynomial.resultant_eq_zero_iff, and_iff_right (Or.inl hf₀),
    Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K f g]
  push Not
  simp [Polynomial.aeval_def]
theorem p135 [IsAlgClosed K] {R : Type*} [CommRing R]
    (φ : R →+* K) {f g : R[X]} {m n : ℕ}
    (hm : (f.map φ).natDegree = m) (hm₀ : m ≠ 0) (hn : g.natDegree ≤ n) :
    φ (f.resultant g m n) = 0 ↔
      ∃ x : K, (f.map φ).eval x = 0 ∧ (g.map φ).eval x = 0 := by
  rw [← Polynomial.resultant_map_map, ← hm]
  exact p535 (hm.trans_ne hm₀) (Polynomial.natDegree_map_le.trans hn)
noncomputable def p31 {k : ℕ} (f g : MvPolynomial (Fin (k + 1)) K) (m n : ℕ) :
    MvPolynomial (Fin k) K :=
  (MvPolynomial.finSuccEquiv K k f).resultant (MvPolynomial.finSuccEquiv K k g) m n
theorem p168 [IsAlgClosed K] {k m n : ℕ}
    {f g : MvPolynomial (Fin (k + 1)) K}
    (hf : f.degreeOf 0 ≤ m) (hg : g.degreeOf 0 ≤ n) (hm : m ≠ 0)
    (a : Fin k → K)
    (hl : MvPolynomial.eval a ((MvPolynomial.finSuccEquiv K k f).coeff m) ≠ 0) :
    MvPolynomial.eval a (p31 f g m n) = 0 ↔
      ∃ t : K, MvPolynomial.eval (Fin.cons t a) f = 0 ∧
        MvPolynomial.eval (Fin.cons t a) g = 0 := by
  let F := MvPolynomial.finSuccEquiv K k f
  let G := MvPolynomial.finSuccEquiv K k g
  have hF : F.natDegree ≤ m := by simpa [F, MvPolynomial.natDegree_finSuccEquiv] using hf
  have hG : G.natDegree ≤ n := by simpa [G, MvPolynomial.natDegree_finSuccEquiv] using hg
  have hFm : (F.map (MvPolynomial.eval a)).natDegree = m := by
    apply le_antisymm (Polynomial.natDegree_map_le.trans hF)
    apply Polynomial.le_natDegree_of_ne_zero
    simpa only [Polynomial.coeff_map] using hl
  simp only [MvPolynomial.eval_eq_eval_mv_eval', p31]
  exact p135 (MvPolynomial.eval a) hFm hm hG
theorem p554 {σ ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (MvPolynomial σ K)) (D : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card ι * D := by
  rw [Matrix.det_apply]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro π _
  have hprod : (∏ i, M (π i) i).totalDegree ≤ Fintype.card ι * D := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    simpa using (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hM (π i) i))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simpa only [h, one_smul] using hprod
  · simpa only [h, Units.neg_smul, one_smul, MvPolynomial.totalDegree_neg] using hprod
theorem p105 {σ : Type*} (f g : Polynomial (MvPolynomial σ K)) (m n D : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ D) (hg : ∀ i, (g.coeff i).totalDegree ≤ D) :
    (f.resultant g m n).totalDegree ≤ (m + n) * D := by
  unfold Polynomial.resultant
  refine (p554 _ D ?_).trans_eq (by simp)
  intro i j
  induction j using Fin.addCases with
  | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs <;> simp [hg]
  | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs <;> simp [hf]
theorem p51 {k : ℕ} (p : MvPolynomial (Fin (k + 1)) K) (i : ℕ) :
    ((MvPolynomial.finSuccEquiv K k p).coeff i).totalDegree ≤ p.totalDegree := by
  by_cases h : (MvPolynomial.finSuccEquiv K k p).coeff i = 0
  · simp [h]
  · exact (Nat.le_add_right _ _).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le p i h)
theorem p322 {k : ℕ} (f g : MvPolynomial (Fin (k + 1)) K)
    (m n : ℕ) :
    (p31 f g m n).totalDegree ≤ (m + n) * max f.totalDegree g.totalDegree := by
  exact p105 _ _ m n _
    (fun i => (p51 f i).trans (le_max_left _ _))
    (fun i => (p51 g i).trans (le_max_right _ _))
theorem p141 {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]
    {f g : R[X]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (hfg : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let L := FractionRing R
  let φ := algebraMap R L
  have hp := hf.isPrimitive hdeg
  have hi : Irreducible (f.map φ) :=
    hp.irreducible_iff_irreducible_map_fraction_map.mp hf
  have hc : IsCoprime (f.map φ) (g.map φ) :=
    hi.coprime_iff_not_dvd.mpr (fun h => hfg (hp.dvd_of_fraction_map_dvd_fraction_map h))
  have hz : (f.map φ).resultant (g.map φ) ≠ 0 := Polynomial.resultant_ne_zero _ _ hc
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  rw [Polynomial.natDegree_map_eq_of_injective hφ,
    Polynomial.natDegree_map_eq_of_injective hφ, Polynomial.resultant_map_map] at hz
  exact fun e => hz (by simp [e])
theorem p166 {k : ℕ} {f g : MvPolynomial (Fin (k + 1)) K}
    (hf : Irreducible f) (hdeg : f.degreeOf 0 ≠ 0) (hg : g ≠ 0)
    (hl : g.totalDegree < f.totalDegree) :
    p31 f g (f.degreeOf 0) (g.degreeOf 0) ≠ 0 := by
  let e := MvPolynomial.finSuccEquiv K k
  have hfe : Irreducible (e f) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf
  have hfg : ¬ e f ∣ e g := by
    intro h
    have hd : f ∣ g := by simpa using map_dvd e.symm h
    exact hl.not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hd hg)
  have hdeg' : (e f).natDegree ≠ 0 := by
    simpa [e, MvPolynomial.natDegree_finSuccEquiv] using hdeg
  simpa only [e, MvPolynomial.natDegree_finSuccEquiv, p31] using
    p141 hfe hdeg' hfg
theorem p319 {f : K[X][Y]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (x : K) :
    f.map (Polynomial.evalRingHom x) ≠ 0 := by
  intro h
  have hdiv : C (X - C x) ∣ f := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    simpa using congrArg (fun p : K[X] => p.coeff i) h
  obtain ⟨q, hq⟩ := hdiv
  have huv := hf.isUnit_or_isUnit hq
  have hconst : ¬ IsUnit (C (X - C x) : K[X][Y]) := by
    simpa only [Polynomial.isUnit_C] using Polynomial.not_isUnit_X_sub_C x
  have hq0 := Polynomial.natDegree_eq_zero_of_isUnit (huv.resolve_left hconst)
  have hx : X - C x ≠ 0 := Polynomial.X_sub_C_ne_zero x
  exact hdeg (by rw [hq, Polynomial.natDegree_C_mul hx, hq0])
theorem p348 [DecidableEq K] {f g : K[X][Y]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (hfg : ¬ f ∣ g)
    (D : ℕ) (hfD : ∀ i, (f.coeff i).natDegree ≤ D) (hgD : ∀ i, (g.coeff i).natDegree ≤ D)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    (S.image Prod.fst).card ≤ (f.natDegree + g.natDegree) * D := by
  classical
  have hRes := p141 hf hdeg hfg
  refine (Polynomial.card_le_degree_of_subset_roots ?_).trans
    (p101 _ _ _ _ _ hfD hgD)
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
  exact (Polynomial.mem_roots hRes).mpr
    (p413 le_rfl le_rfl (Or.inl hdeg)
      (hS p hp).1 (hS p hp).2)
theorem p349 {f g : K[X][Y]}
    (hf : Irreducible f) (hdeg : f.natDegree ≠ 0) (hfg : ¬ f ∣ g)
    (D : ℕ) (hfD : ∀ i, (f.coeff i).natDegree ≤ D) (hgD : ∀ i, (g.coeff i).natDegree ≤ D)
    (S : Finset (K × K))
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    S.card ≤ (f.natDegree + g.natDegree) * D * f.natDegree := by
  classical
  have hbound (x : K) : (S.filter (fun p => p.1 = x)).card ≤ f.natDegree := by
    let T := S.filter (fun p => p.1 = x)
    have hinj : Set.InjOn Prod.snd (T : Set (K × K)) := by
      intro p hp q hq h
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) h
    change T.card ≤ _
    rw [← Finset.card_image_of_injOn hinj]
    have hne := p319 hf hdeg x
    refine (Polynomial.card_le_degree_of_subset_roots (p := f.map (Polynomial.evalRingHom x))
      ?_).trans Polynomial.natDegree_map_le
    intro y hy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hy)
    have ⟨hmem, hx⟩ := Finset.mem_filter.mp hp
    apply (Polynomial.mem_roots hne).mpr
    rw [Polynomial.IsRoot, Polynomial.map_evalRingHom_eval, ← hx]
    exact (hS p hmem).1
  calc
    S.card = ∑ x ∈ S.image Prod.fst, (S.filter (fun p => p.1 = x)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ => Finset.mem_image_of_mem Prod.fst)
    _ ≤ (S.image Prod.fst).card * f.natDegree := by
      simpa using Finset.sum_le_sum fun x (_ : x ∈ S.image Prod.fst) => hbound x
    _ ≤ _ := Nat.mul_le_mul_right _ (p348 hf hdeg hfg D hfD hgD S hS)
noncomputable def bivariate (K : Type*) [Field K] : MvPolynomial (Fin 2) K ≃+* K[X][Y] :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)
theorem p46 (f : MvPolynomial (Fin 2) K) (x y : K) :
    (bivariate K f).evalEval x y = MvPolynomial.eval ![y, x] f := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have he : (Polynomial.evalRingHom x).comp e.toRingEquiv.toRingHom =
      MvPolynomial.eval (fun _ : Fin 1 => x) := by
    apply RingHom.ext
    intro p
    change (e p).eval x = MvPolynomial.eval (fun _ : Fin 1 => x) p
    simpa only [e, Polynomial.eval₂_id, MvPolynomial.eval₂_id] using
      (MvPolynomial.eval₂_uniqueAlgEquiv (φ := RingHom.id K)
        (a := fun _ : Fin 1 => x) (f := p))
  change (Polynomial.map e.toRingEquiv.toRingHom (MvPolynomial.finSuccEquiv K 1 f)).evalEval x y =
    MvPolynomial.eval ![y, x] f
  rw [← Polynomial.map_evalRingHom_eval, Polynomial.map_map, he, ← MvPolynomial.eval_eq_eval_mv_eval']
  have h : Fin.cons y (fun _ : Fin 1 => x) = ![y, x] := by
    funext i
    fin_cases i <;> rfl
  rw [h]
theorem p83 (f : MvPolynomial (Fin 2) K) :
    (bivariate K f).natDegree = f.degreeOf 0 := by
  change (Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 f)).natDegree = f.degreeOf 0
  rw [Polynomial.natDegree_map_eq_of_injective (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective,
    MvPolynomial.natDegree_finSuccEquiv]
theorem p62 (f : MvPolynomial (Fin 2) K) (i : ℕ) :
    ((bivariate K f).coeff i).natDegree ≤ f.totalDegree := by
  let p := (MvPolynomial.finSuccEquiv K 1 f).coeff i
  have hp : p.totalDegree ≤ f.totalDegree := by
    by_cases e : p = 0
    · simp [e]
    · exact (Nat.le_add_right _ _).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le f i e)
  change ((Polynomial.map (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv K 1 f)).coeff i).natDegree ≤ f.totalDegree
  rw [Polynomial.coeff_map]
  refine le_trans ?_ hp
  rw [Polynomial.natDegree_le_iff_degree_le, Polynomial.degree_le_iff_coeff_zero]
  intro j hj
  change ((MvPolynomial.uniqueAlgEquiv K (Fin 1)) p).coeff j = 0
  rw [MvPolynomial.coeff_uniqueAlgEquiv]
  by_contra h
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  rw [Finsupp.sum_single_index (h := fun _ n => n) rfl] at hle
  exact (not_lt_of_ge hle) (by exact_mod_cast hj)
theorem p214 {f g : MvPolynomial (Fin 2) K}
    (hf : Irreducible f) (hy : f.degreeOf 0 ≠ 0) (hfg : ¬ f ∣ g)
    (S : Finset (Fin 2 → K)) (hS : ∀ p ∈ S, MvPolynomial.eval p f = 0 ∧ MvPolynomial.eval p g = 0) :
    S.card ≤ (f.totalDegree + g.totalDegree) * max f.totalDegree g.totalDegree * f.totalDegree := by
  classical
  let proj := fun p : Fin 2 → K => (p 1, p 0)
  have hinj : Function.Injective proj := by
    intro p q h
    funext i
    fin_cases i
    · exact congrArg Prod.snd h
    · exact congrArg Prod.fst h
  let e := bivariate K
  have hf' : Irreducible (e f) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf
  have hd : (e f).natDegree ≠ 0 := (p83 f) ▸ hy
  have hfg' : ¬ e f ∣ e g := by
    intro h
    apply hfg
    simpa using map_dvd e.symm h
  have hfD (i : ℕ) : ((e f).coeff i).natDegree ≤ max f.totalDegree g.totalDegree :=
    (p62 f i).trans (le_max_left ..)
  have hgD (i : ℕ) : ((e g).coeff i).natDegree ≤ max f.totalDegree g.totalDegree :=
    (p62 g i).trans (le_max_right ..)
  have heval : ∀ p ∈ S.image proj, (e f).evalEval p.1 p.2 = 0 ∧ (e g).evalEval p.1 p.2 = 0 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have eq : ![q 0, q 1] = q := by
      funext i
      fin_cases i <;> rfl
    simpa only [proj, e, p46, eq] using hS q hq
  have h := p349 hf' hd hfg' _ hfD hgD (S.image proj) heval
  rw [Finset.card_image_of_injective _ hinj] at h
  refine h.trans ?_
  rw [show (e f).natDegree = f.degreeOf 0 from p83 f,
    show (e g).natDegree = g.degreeOf 0 from p83 g]
  gcongr <;> exact MvPolynomial.degreeOf_le_totalDegree _ _
private theorem p295 (c : K) :
    ¬ Irreducible (MvPolynomial.C c : MvPolynomial (Fin 2) K) := by
  intro h
  have hc : c ≠ 0 := by
    intro e
    exact h.ne_zero (by simp [e])
  exact h.not_isUnit ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
theorem p148 {f g : MvPolynomial (Fin 2) K}
    (hf : Irreducible f) (hfg : ¬ f ∣ g)
    (S : Finset (Fin 2 → K)) (hS : ∀ p ∈ S, MvPolynomial.eval p f = 0 ∧ MvPolynomial.eval p g = 0) :
    S.card ≤ (f.totalDegree + g.totalDegree) * max f.totalDegree g.totalDegree * f.totalDegree := by
  classical
  by_cases h0 : f.degreeOf 0 = 0
  · have h1 : f.degreeOf 1 ≠ 0 := by
      intro h1
      have hv : f.vars = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hi
        have h := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
        fin_cases i
        · exact h h0
        · exact h h1
      have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hv
      exact p295 (f.coeff 0) (he ▸ hf)
    let σ := Equiv.swap (0 : Fin 2) 1
    let e := MvPolynomial.renameEquiv K σ
    have hf' : Irreducible (e f) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hf
    have hfg' : ¬ e f ∣ e g := by
      intro h
      apply hfg
      simpa using map_dvd e.symm h
    have h1' : (e f).degreeOf 0 ≠ 0 := by
      have h := MvPolynomial.degreeOf_rename_of_injective (p := f) σ.injective 1
      simpa [e, σ] using h.trans_ne h1
    let swapPoint := fun p : Fin 2 → K => p ∘ σ
    have hinj : Function.Injective swapPoint := by
      intro p q h
      funext i
      obtain ⟨j, rfl⟩ := σ.surjective i
      exact congrFun h j
    have heval (p : Fin 2 → K) (F : MvPolynomial (Fin 2) K) :
        MvPolynomial.eval (swapPoint p) (e F) = MvPolynomial.eval p F := by
      rw [show e F = MvPolynomial.rename σ F from rfl, MvPolynomial.eval_rename]
      suffices swapPoint p ∘ σ = p by rw [this]
      funext i
      simp [swapPoint, σ]
    have hS' : ∀ p ∈ S.image swapPoint, MvPolynomial.eval p (e f) = 0 ∧
        MvPolynomial.eval p (e g) = 0 := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      simpa only [heval] using hS q hq
    have h := p214 hf' h1' hfg' _ hS'
    simpa only [Finset.card_image_of_injective _ hinj, e, MvPolynomial.totalDegree_renameEquiv] using h
  · exact p214 hf h0 hfg S hS
theorem p149 (f : MvPolynomial (Fin 2) K)
    (D : ℕ) (hf : f ≠ 0) (hd : f.totalDegree ≤ D)
    (family : Finset (MvPolynomial (Fin 2) K)) (hfamily : ∀ g ∈ family, g.totalDegree ≤ D)
    (S : Finset (Fin 2 → K)) (hF : ∀ p ∈ S, MvPolynomial.eval p f = 0)
    (hS : ∀ g ∈ family, ∀ p ∈ S, MvPolynomial.eval p g = 0)
    (havoid : ∀ q : MvPolynomial (Fin 2) K, Irreducible q → q ∣ f →
      (∀ g ∈ family, q ∣ g) → ∀ p ∈ S, MvPolynomial.eval p q ≠ 0) :
    S.card ≤ f.totalDegree * (2 * D ^ 3) := by
  classical
  by_cases hu : IsUnit f
  · have hempty := Finset.eq_empty_iff_forall_notMem.mpr
      (fun p hp => (hu.map (MvPolynomial.eval p)).ne_zero (hF p hp))
    simp [hempty]
  obtain ⟨q, hq, r, hqr⟩ := WfDvdMonoid.exists_irreducible_factor hu hf
  have hr : r ≠ 0 := by
    intro e
    exact hf (by simp [hqr, e])
  have hdegree : f.totalDegree = q.totalDegree + r.totalDegree := by
    rw [hqr, MvPolynomial.totalDegree_mul_of_isDomain hq.ne_zero hr]
  have hqpos : 1 ≤ q.totalDegree := by
    by_contra! h
    have he := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
    exact p295 (q.coeff 0) (he ▸ hq)
  let T := S.filter (fun p => MvPolynomial.eval p q = 0)
  let U := S.filter (fun p => MvPolynomial.eval p q ≠ 0)
  have hT : T.card ≤ 2 * D ^ 3 := by
    by_cases hshared : ∀ g ∈ family, q ∣ g
    · have hT0 : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
        intro p hp
        obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
        exact havoid q hq ⟨r, hqr⟩ hshared p hpS hpq)
      simp [hT0]
    · push Not at hshared
      obtain ⟨g, hg, hn⟩ := hshared
      have hb := p148 hq hn T (by
        intro p hp
        obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
        exact ⟨hpq, hS g hg p hpS⟩)
      have hqD : q.totalDegree ≤ D := by omega
      have hgD := hfamily g hg
      have hbound : (q.totalDegree + g.totalDegree) * max q.totalDegree g.totalDegree *
          q.totalDegree ≤ (D + D) * D * D :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.add_le_add hqD hgD) (max_le hqD hgD)) hqD
      exact hb.trans (hbound.trans_eq (by ring))
  have hU : U.card ≤ r.totalDegree * (2 * D ^ 3) :=
    p149 r D hr (by omega) family hfamily U
      (by
        intro p hp
        obtain ⟨hpS, hpq⟩ := Finset.mem_filter.mp hp
        have hz := hF p hpS
        rw [hqr, map_mul] at hz
        exact (mul_eq_zero.mp hz).resolve_left hpq)
      (fun g hg p hp => hS g hg p (Finset.mem_filter.mp hp).1)
      (fun Q hQ hQr hcommon p hp =>
        havoid Q hQ (hQr.trans (hqr ▸ dvd_mul_left r q)) hcommon p (Finset.mem_filter.mp hp).1)
  have hc : T.card + U.card = S.card := Finset.card_filter_add_card_filter_not _
  rw [← hc, hdegree, Nat.add_mul]
  exact Nat.add_le_add (hT.trans (Nat.le_mul_of_pos_left _ hqpos)) hU
termination_by f.totalDegree
decreasing_by omega
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate
variable {K : Type*} [Field K]
private noncomputable def p56 {k : ℕ} (i : Fin k) :
    K[X] →+* MvPolynomial (Fin k) K :=
  Polynomial.eval₂RingHom MvPolynomial.C (X i)
private theorem p406 {k : ℕ} (i : Fin k) (a : Fin k → K) :
    (MvPolynomial.eval a).comp (p56 i) = Polynomial.evalRingHom (a i) := by
  apply Polynomial.ringHom_ext
  · intro c
    simp [p56]
  · simp [p56]
private theorem p556 {k : ℕ} (i : Fin k) (p : K[X]) :
    (p56 i p).totalDegree ≤ p.natDegree := by
  conv_lhs => rw [p.as_sum_support, map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  have hd : m ≤ p.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hm)
  rw [show p56 i (Polynomial.monomial m (p.coeff m)) =
    C (p.coeff m) * X i ^ m by simp [p56, Polynomial.eval₂_monomial]]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simpa using (MvPolynomial.totalDegree_pow (X i : MvPolynomial (Fin k) K) m).trans
    (by simpa using hd)
noncomputable def p70 {k : ℕ}
    (F : K[X][Y]) (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) : MvPolynomial (Fin k) K :=
  (F.map (p56 i)).resultant (MvPolynomial.finSuccEquiv K k g) F.natDegree g.totalDegree
theorem p169 [IsAlgClosed K] {k : ℕ} {F : K[X][Y]}
    (hF : F.Monic) (hF₀ : F.natDegree ≠ 0)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) (a : Fin k → K) :
    MvPolynomial.eval a (p70 F g i) = 0 ↔
      ∃ t : K, F.evalEval (a i) t = 0 ∧ MvPolynomial.eval (Fin.cons t a) g = 0 := by
  have hm : ((F.map (p56 i)).map (MvPolynomial.eval a)).natDegree = F.natDegree := by
    rw [Polynomial.map_map]
    exact hF.natDegree_map _
  have hn : (MvPolynomial.finSuccEquiv K k g).natDegree ≤ g.totalDegree := by
    rw [MvPolynomial.natDegree_finSuccEquiv]
    exact MvPolynomial.degreeOf_le_totalDegree _ _
  have h := p135 (MvPolynomial.eval a) hm hF₀ hn
  simpa only [p70, Polynomial.map_map, p406,
    Polynomial.map_evalRingHom_eval, ← MvPolynomial.eval_eq_eval_mv_eval'] using h
def p28 (d m : ℕ) : ℕ := (d + m) * max d m
theorem p200 {k d : ℕ} {F : K[X][Y]}
    (hdeg : F.natDegree ≤ d) (hcoeff : ∀ j, (F.coeff j).natDegree ≤ d)
    (g : MvPolynomial (Fin (k + 1)) K) (i : Fin k) :
    (p70 F g i).totalDegree ≤ p28 d g.totalDegree := by
  unfold p70 p28
  have hf (j : ℕ) : ((F.map (p56 i)).coeff j).totalDegree ≤ max d g.totalDegree := by
    rw [Polynomial.coeff_map]
    exact (p556 _ _).trans ((hcoeff j).trans (le_max_left _ _))
  have hg (j : ℕ) : ((MvPolynomial.finSuccEquiv K k g).coeff j).totalDegree ≤ max d g.totalDegree :=
    (p51 _ _).trans (le_max_right _ _)
  exact (p105 _ _ _ _ _ hf hg).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right hdeg _))
private noncomputable def p116 : MvPolynomial (Fin 6) K :=
  (X 4 - X 3) * (X 2 - X 0) - (X 1 - X 0) * (X 5 - X 3)
private theorem p373 : (p116 (K := K)).totalDegree ≤ 2 := by
  have h (i j : Fin 6) : (X i - X j : MvPolynomial (Fin 6) K).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub ..).trans (by simp)
  have hm (a b c d : Fin 6) :
      ((X a - X b) * (X c - X d) : MvPolynomial (Fin 6) K).totalDegree ≤ 2 :=
    (MvPolynomial.totalDegree_mul ..).trans (add_le_add (h a b) (h c d))
  exact (MvPolynomial.totalDegree_sub ..).trans (max_le (hm 4 3 2 0) (hm 1 0 5 3))
theorem p441 [IsAlgClosed K] (d : ℕ)
    (F₀ F₁ F₂ : K[X][Y])
    (hm₀ : F₀.Monic) (hm₁ : F₁.Monic) (hm₂ : F₂.Monic)
    (hp₀ : F₀.natDegree ≠ 0) (hp₁ : F₁.natDegree ≠ 0) (hp₂ : F₂.natDegree ≠ 0)
    (hd₀ : F₀.natDegree ≤ d) (hd₁ : F₁.natDegree ≤ d) (hd₂ : F₂.natDegree ≤ d)
    (hc₀ : ∀ j, (F₀.coeff j).natDegree ≤ d) (hc₁ : ∀ j, (F₁.coeff j).natDegree ≤ d)
    (hc₂ : ∀ j, (F₂.coeff j).natDegree ≤ d) :
    ∃ g : MvPolynomial (Fin 3) K,
      g.totalDegree ≤ p28 d (p28 d (p28 d 2)) ∧
      ∀ x y z : K, MvPolynomial.eval ![x, y, z] g = 0 ↔
        ∃ a b c : K, F₀.evalEval x a = 0 ∧ F₁.evalEval y b = 0 ∧ F₂.evalEval z c = 0 ∧
          (y - x) * (c - a) - (b - a) * (z - x) = 0 := by
  let g₀ := p70 F₀ p116 2
  let g₁ := p70 F₁ g₀ 2
  let g₂ := p70 F₂ g₁ 2
  have hmono : Monotone (p28 d) := fun _ _ h =>
    Nat.mul_le_mul (Nat.add_le_add_left h _) (max_le_max le_rfl h)
  have h₀ : g₀.totalDegree ≤ p28 d 2 :=
    (p200 hd₀ hc₀ _ _).trans (hmono p373)
  have h₁ : g₁.totalDegree ≤ p28 d (p28 d 2) :=
    (p200 hd₁ hc₁ _ _).trans (hmono h₀)
  have h₂ := (p200 hd₂ hc₂ g₁ 2).trans (hmono h₁)
  refine ⟨g₂, h₂, ?_⟩
  intro x y z
  simp only [g₂, g₁, g₀, p169 hm₂ hp₂,
    p169 hm₁ hp₁, p169 hm₀ hp₀]
  have hdet (a b c : K) : MvPolynomial.eval (Fin.cons a (Fin.cons b (Fin.cons c ![x, y, z])))
      p116 = (y - x) * (c - a) - (b - a) * (z - x) := by
    have hargs : Fin.cons a (Fin.cons b (Fin.cons c ![x, y, z])) = ![a, b, c, x, y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [hargs]
    simp [p116]
  simp only [hdet]
  constructor
  · rintro ⟨c, hc, b, hb, a, ha, he⟩
    exact ⟨a, b, c, ha, hb, hc, he⟩
  · rintro ⟨a, b, c, ha, hb, hc, he⟩
    exact ⟨c, hc, b, hb, a, ha, he⟩
private theorem p268 (F : K[X][Y]) (hm : F.Monic) (x : K) :
    {y : K | F.evalEval x y = 0}.Finite := by
  have h := (hm.map (Polynomial.evalRingHom x)).ne_zero
  simpa only [Polynomial.IsRoot, Polynomial.map_evalRingHom_eval] using
    (Polynomial.finite_setOfPred_isRoot h)
theorem p524 [Infinite K] {F₀ F₁ F₂ : K[X][Y]}
    (hm₀ : F₀.Monic) (hm₁ : F₁.Monic)
    (g : MvPolynomial (Fin 3) K)
    (hg : ∀ x y z : K, MvPolynomial.eval ![x, y, z] g = 0 →
      ∃ a b c : K, F₀.evalEval x a = 0 ∧ F₁.evalEval y b = 0 ∧ F₂.evalEval z c = 0 ∧
        (y - x) * (c - a) - (b - a) * (z - x) = 0)
    (hline : ∀ a b : K, F₀.evalEval 0 a = 0 → F₁.evalEval 1 b = 0 →
      {z : K | F₂.evalEval z ((b - a) * z + a) = 0}.Finite) : g ≠ 0 := by
  let A : Set K := {a | F₀.evalEval 0 a = 0}
  let B : Set K := {b | F₁.evalEval 1 b = 0}
  let bad : Set K := ⋃ a ∈ A, ⋃ b ∈ B, {z | F₂.evalEval z ((b - a) * z + a) = 0}
  have hA : A.Finite := p268 F₀ hm₀ 0
  have hB : B.Finite := p268 F₁ hm₁ 1
  have hbad : bad.Finite := hA.biUnion (fun a ha => hB.biUnion (fun b hb => hline a b ha hb))
  obtain ⟨z, hz⟩ := hbad.exists_notMem
  intro h
  obtain ⟨a, b, c, ha, hb, hc, hd⟩ := hg 0 1 z (by simp [h])
  have hce : c = (b - a) * z + a := by linear_combination hd
  subst c
  apply hz
  simp only [bad, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨a, ha, b, hb, hc⟩
theorem p444 (S : Finset (Fin 2 → ℝ)) (d : ℕ)
    (F : Fin 3 → MvPolynomial (Fin 2) ℂ) (hpos : ∀ i, 0 < (F i).totalDegree)
    (hdeg : ∀ i, (F i).totalDegree ≤ d)
    (hline : ∀ p q : Fin 2 → ℂ, p ≠ q → ∀ B : Finset (Fin 2 → ℂ),
      (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ MvPolynomial.eval r (F 2) = 0) →
      B.card ≤ (F 2).totalDegree) :
    ∃ s : ℝ, Set.InjOn (fun p : Fin 2 → ℝ => p 0 + s * p 1) S ∧
      ∃ g : MvPolynomial (Fin 3) ℂ, g ≠ 0 ∧
        g.totalDegree ≤ p28 d (p28 d (p28 d 2)) ∧
        ∀ x y z : ℂ, MvPolynomial.eval ![x, y, z] g = 0 ↔
          ∃ a b c : ℂ,
            MvPolynomial.eval ![x - (s : ℂ) * a, a] (F 0) = 0 ∧
            MvPolynomial.eval ![y - (s : ℂ) * b, b] (F 1) = 0 ∧
            MvPolynomial.eval ![z - (s : ℂ) * c, c] (F 2) = 0 ∧
            (y - x) * (c - a) - (b - a) * (z - x) = 0 := by
  classical
  let curves : Finset (MvPolynomial (Fin 2) ℂ) := Finset.univ.image F
  have hf : ∀ f ∈ curves, f ≠ 0 := by
    intro f hf hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hf
    simpa [hz] using hpos i
  have hfinite := p465 curves hf
  have hreal := hfinite.preimage Complex.ofReal_injective.injOn
  obtain ⟨s, hbad, hsep⟩ := p266 S hreal.toFinset
  have hs (i : Fin 3) : (p42 (F i)).eval (s : ℂ) ≠ 0 :=
    fun hz => hbad (hreal.mem_toFinset.mpr
      ⟨F i, Finset.mem_image_of_mem F (Finset.mem_univ i), hz⟩)
  choose P hm hnat hc hval using fun i => p438 (F i) (s : ℂ) (hs i)
  have hP (i : Fin 3) : (P i).natDegree ≠ 0 := by rw [hnat i]; exact (hpos i).ne'
  have hd (i : Fin 3) : (P i).natDegree ≤ d := (hnat i).le.trans (hdeg i)
  have hcoeff (i : Fin 3) (j : ℕ) : ((P i).coeff j).natDegree ≤ d := (hc i j).trans (hdeg i)
  obtain ⟨g, hdegree, hg⟩ := p441 d
    (P 0) (P 1) (P 2) (hm 0) (hm 1) (hm 2) (hP 0) (hP 1) (hP 2)
    (hd 0) (hd 1) (hd 2) (hcoeff 0) (hcoeff 1) (hcoeff 2)
  have hne : g ≠ 0 := by
    apply p524 (hm 0) (hm 1) g (fun x y z => (hg x y z).mp)
    intro a b _ _
    let p : Fin 2 → ℂ := ![-(s : ℂ) * a, a]
    let q : Fin 2 → ℂ := ![1 - (s : ℂ) * b, b]
    let project := fun r : Fin 2 → ℂ => r 0 + (s : ℂ) * r 1
    have hpq : p ≠ q := by
      intro e
      have h := congrArg project e
      simp [project, p, q] at h
    apply ((p464 hpq (F 2) (hline p q hpq)).image project).subset
    intro z hz
    let c := (b - a) * z + a
    let r : Fin 2 → ℂ := ![z - (s : ℂ) * c, c]
    refine ⟨r, ⟨(hval 2 z c).mp hz, ?_⟩, ?_⟩
    · simp [area, p, q, r, c]
      ring
    · simp [project, r]
  refine ⟨s, hsep, g, hne, hdegree, fun x y z => ?_⟩
  simp only [hg x y z, hval]
end H3ElekesSzabo
namespace H3ElekesSzabo
variable {K : Type*}
theorem p139 [CommRing K] (ax ay bx by_ cx cy dx dy : K) :
    (!![ax, 0, ay, 0; bx, 0, 0, by_; 0, cx, cy, 0; 0, dx, 0, dy] :
      Matrix (Fin 4) (Fin 4) K).det = ay * bx * cx * dy - ax * by_ * cy * dx := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Matrix.submatrix_apply,
    show (2 : Fin 4).succAbove (1 : Fin 3) = 1 by decide,
    show (2 : Fin 4).succAbove (2 : Fin 3) = 3 by decide]
  ring
theorem p525 [Field K] {ax ay bx by_ cx cy dx dy : K}
    (hay : ay ≠ 0) (hby : by_ ≠ 0) (hcy : cy ≠ 0) (hdx : dx ≠ 0)
    (ht : (!![ax, 0, ay, 0; bx, 0, 0, by_; 0, cx, cy, 0; 0, dx, 0, dy] :
      Matrix (Fin 4) (Fin 4) K).det = 0) :
    ax / ay = (bx / by_) * (cx / cy) / (dx / dy) := by
  rw [p139, sub_eq_zero] at ht
  field_simp [hay, hby, hcy, hdx]
  linear_combination -ht
theorem p527 [Field K]
    {ax ay bx by_ cx cy dx dy slope h₁ h₂ : K} (hs : slope ≠ 0)
    (hb₁ : bx = h₁ * ax) (hb₂ : by_ * slope = h₁ * ay)
    (hd₁ : dx = h₂ * cx) (hd₂ : dy * slope = h₂ * cy) :
    (!![ax, 0, ay, 0; bx, 0, 0, by_; 0, cx, cy, 0; 0, dx, 0, dy] :
      Matrix (Fin 4) (Fin 4) K).det = 0 := by
  rw [p139, hb₁, hd₁]
  apply (mul_right_cancel₀ hs)
  rw [zero_mul]
  linear_combination ay * (h₁ * ax) * cx * hd₂ - ax * cy * (h₂ * cx) * hb₂
end H3ElekesSzabo
namespace H3ElekesSzabo
open Set
theorem p174 {X I : Type*} [TopologicalSpace X]
    (indices : Finset I) (branch : I → Set X) {U : Set X}
    (hclosed : ∀ i ∈ indices, IsClosed (branch i)) (hopen : IsOpen U) (hne : U.Nonempty)
    (hcover : ∀ x ∈ U, ∃ i ∈ indices, x ∈ branch i) :
    ∃ i ∈ indices, ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ branch i := by
  classical
  induction indices using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, _⟩ := hcover x hx
    exact (Finset.notMem_empty i hi).elim
  | insert i s hi ih =>
    by_cases hiV : ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∩ branch i
    · exact ⟨i, Finset.mem_insert_self i s, hiV⟩
    have hw : (U \ branch i).Nonempty := by
      by_contra hw
      apply hiV
      exact ⟨U, hopen, hne, fun x hx => ⟨hx, not_not.mp (fun h => hw ⟨x, hx, h⟩)⟩⟩
    have hcw : ∀ x ∈ U \ branch i, ∃ j ∈ s, x ∈ branch j := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := hcover x hx.1
      rcases Finset.mem_insert.mp hj with hji | hj
      · exact (hx.2 (hji ▸ hxj)).elim
      · exact ⟨j, hj, hxj⟩
    obtain ⟨j, hj, V, hv, hn, hsub⟩ := ih
      (fun j hj => hclosed j (Finset.mem_insert_of_mem hj))
      (hopen.sdiff (hclosed i (Finset.mem_insert_self i s))) hw hcw
    exact ⟨j, Finset.mem_insert_of_mem hj, V, hv, hn, fun x hx =>
      ⟨(hsub hx).1.1, (hsub hx).2⟩⟩
theorem p403 {g : ℂ × ℂ → ℂ}
    {D : Set (ℂ × ℂ)} (hDopen : IsOpen D) (hD : Convex ℝ D)
    (dg : ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ))
    (hg : ∀ z ∈ D, HasFDerivAt g (dg z) z)
    (hz : ∀ z ∈ D, dg z (1, -1) = 0)
    {p q : ℂ × ℂ} (hp : p ∈ D) (hq : q ∈ D) (hs : p.1 + p.2 = q.1 + q.2) :
    g p = g q := by
  let u := p.1 + p.2
  let S : Set ℂ := {x | (x, u - x) ∈ D}
  let f : ℂ → ℂ := fun x => g (x, u - x)
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hmem := hD (show (x, u - x) ∈ D from hx) (show (y, u - y) ∈ D from hy) ha hb hab
    change (a • x + b • y, u - (a • x + b • y)) ∈ D
    have hcomb : a • (x, u - x) + b • (y, u - y) =
        (a • x + b • y, u - (a • x + b • y)) := by
      apply Prod.ext
      · rfl
      · change a • (u - x) + b • (u - y) = u - (a • x + b • y)
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    exact hcomb ▸ hmem
  have hSopen : IsOpen S :=
    hDopen.preimage (continuous_id.prodMk (continuous_const.sub continuous_id))
  have hf (x : ℂ) (hx : x ∈ S) : HasDerivAt f 0 x := by
    have hi : HasDerivAt (id : ℂ → ℂ) 1 x := hasDerivAt_id x
    have hφ : HasDerivAt (fun x : ℂ => (x, u - x)) (1, -1) x :=
      hi.prodMk (hi.const_sub u)
    have h := HasFDerivAt.comp_hasDerivAt x (hg (x, u - x) hx) hφ
    rw [hz (x, u - x) hx] at h
    exact h
  have hpu : u - p.1 = p.2 := by dsimp [u]; abel
  have hqu : u - q.1 = q.2 := by dsimp [u]; rw [hs]; abel
  have hpS : p.1 ∈ S := by simpa [S, hpu] using hp
  have hqS : q.1 ∈ S := by simpa [S, hqu] using hq
  have h := hSopen.is_const_of_deriv_eq_zero hS.isPreconnected
    (fun x hx => (hf x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hf x hx).deriv) hpS hqS
  simpa [f, hpu, hqu] using h
theorem p404 {g : ℂ × ℂ → ℂ} {a b : ℂ} {r : ℝ}
    (hr : 0 < r) (dg : ℂ × ℂ → (ℂ × ℂ →L[ℂ] ℂ))
    (hg : ∀ z ∈ Metric.ball a r ×ˢ Metric.ball b r, HasFDerivAt g (dg z) z)
    (hz : ∀ z ∈ Metric.ball a r ×ˢ Metric.ball b r, dg z (1, -1) = 0)
    {x y : ℂ} (hx : x ∈ Metric.ball a (r / 2)) (hy : y ∈ Metric.ball b (r / 2)) :
    g (x, y) = g (a, x + y - a) := by
  have hp : (x, y) ∈ Metric.ball a r ×ˢ Metric.ball b r :=
    ⟨Metric.ball_subset_ball (by linarith) hx, Metric.ball_subset_ball (by linarith) hy⟩
  have hq : (a, x + y - a) ∈ Metric.ball a r ×ˢ Metric.ball b r := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hx' : ‖x - a‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy' : ‖y - b‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    rw [show x + y - a - b = (x - a) + (y - b) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact p403 (Metric.isOpen_ball.prod Metric.isOpen_ball)
    ((convex_ball a r).prod (convex_ball b r))
    dg hg hz hp hq (by change x + y = a + (x + y - a); abel)
end H3ElekesSzabo
namespace H3ElekesSzabo
open Finset MvPolynomial
private def p77 : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2),
    (3, 0), (2, 1), (1, 2), (0, 3)]
private noncomputable def cubicIndex (i : Fin 10) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (p77 i).1 + Finsupp.single 1 (p77 i).2
private lemma p386 : Function.Injective cubicIndex := by
  have hp : ∀ i j : Fin 10, p77 i = p77 j → i = j := by decide
  intro i j e
  apply hp
  apply Prod.ext
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) e
private lemma p385 (i : Fin 10) : (cubicIndex i).sum (fun _ e => e) ≤ 3 := by
  have hp : ∀ j : Fin 10, (p77 j).1 + (p77 j).2 ≤ 3 := by decide
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl), Fin.sum_univ_two]
  simpa only [
    cubicIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add, add_zero] using hp i
theorem p426 {K : Type*} [Field K] (p : Fin 9 → (Fin 2 → K)) :
    ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧ ∀ i, eval (p i) F = 0 := by
  classical
  let M : Matrix (Fin 9) (Fin 10) K := fun i j => eval (p i) (monomial (cubicIndex j) 1)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let F : MvPolynomial (Fin 2) K := ∑ j, monomial (cubicIndex j) (v j)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro h
    apply hv₀
    funext i
    have e := congrArg (coeff (cubicIndex i)) h
    simpa [F, coeff_sum, coeff_monomial, p386.eq_iff] using e
  · apply (totalDegree_finsetSum _ _).trans
    exact Finset.sup_le fun j _ =>
      (totalDegree_monomial_le _ _).trans (p385 j)
  · intro i
    have e := congrFun (LinearMap.mem_ker.mp hv) i
    rw [Matrix.mulVecLin_apply] at e
    simpa [M, F, Matrix.mulVec, dotProduct, eval_monomial, mul_comm]
      using e
def CubicSeed (A B C : ℤ → Prop) (a b : ℤ) : Prop :=
  (∀ i : ℤ, 0 ≤ i → i ≤ 2 → A (a + i)) ∧
  (∀ i : ℤ, 0 ≤ i → i ≤ 2 → B (b + i)) ∧
  (∀ i : ℤ, -4 ≤ i → i ≤ -2 → C (-a - b + i))
theorem p234 {A B C : ℤ → Prop} {a b : ℤ}
    (h : CubicSeed A B C a b) (ha : A (a + 3)) (hb : B (b + 3))
    (hc : C (-a - b - 5)) :
    CubicSeed A B C (a + 1) b ∧ CubicSeed A B C a (b + 1) := by
  have nextLabel (P : ℤ → Prop) (s : ℤ)
      (hp : ∀ i : ℤ, 0 ≤ i → i ≤ 2 → P (s + i)) (he : P (s + 3)) :
      ∀ i : ℤ, 0 ≤ i → i ≤ 2 → P (s + 1 + i) := by
    intro i hi hlo
    by_cases h2 : i = 2
    · convert he using 1; omega
    · convert hp (1 + i) (by omega) (by omega) using 1; omega
  have nextC : ∀ i : ℤ, -4 ≤ i → i ≤ -2 → C (-a - b - 1 + i) := by
    intro i hlo hhi
    by_cases h4 : i = -4
    · convert hc using 1; omega
    · convert h.2.2 (i - 1) (by omega) (by omega) using 1; omega
  refine ⟨⟨nextLabel A a h.1 ha, h.2.1, ?_⟩, ⟨h.1, nextLabel B b h.2.1 hb, ?_⟩⟩
  · intro i hlo hhi
    convert nextC i hlo hhi using 1; omega
  · intro i hlo hhi
    convert nextC i hlo hhi using 1; omega
theorem p389 {A B C : ℤ → Prop} (N : ℕ)
    (hseed : CubicSeed A B C 0 0)
    (hstep : ∀ a b : ℕ, a + b < N → CubicSeed A B C a b →
      A ((a : ℤ) + 3) ∧ B ((b : ℤ) + 3) ∧ C (-(a : ℤ) - b - 5)) :
    ∀ k : ℕ, k ≤ N → CubicSeed A B C k 0 ∧ CubicSeed A B C 0 k := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨hseed, hseed⟩
  | succ k ih =>
    intro hk
    obtain ⟨hA, hB⟩ := ih (by omega)
    obtain ⟨ha, hb, hc⟩ := hstep k 0 (by omega) hA
    obtain ⟨ha', hb', hc'⟩ := hstep 0 k (by omega) hB
    exact ⟨by simpa using (p234 hA ha hb hc).1,
      by simpa using (p234 hB ha' hb' hc').2⟩
structure p65 where
  label : Fin 3 → Fin 3 → Fin 3 × ℤ
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 => label ij.1 ij.2)
  rowColors : ∀ i, Function.Injective (fun j => (label i j).1)
  columnColors : ∀ j, Function.Injective (fun i => (label i j).1)
  rowSum : ∀ i, (∑ j, (label i j).2) = 0
  columnSum : ∀ j, (∑ i, (label i j).2) = 0
private def p65.translate (G : p65) (t : Fin 3 → ℤ)
    (ht : (∑ i, t i) = 0) : p65 where
  label i j := ((G.label i j).1, t (G.label i j).1 + (G.label i j).2)
  distinct := by
    intro a b h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp only at h₁ h₂
    rw [h₁] at h₂
    exact G.distinct (Prod.ext h₁ (add_left_cancel h₂))
  rowColors := G.rowColors
  columnColors := G.columnColors
  rowSum i := by
    change (∑ j : Fin 3, (t (G.label i j).1 + (G.label i j).2)) = 0
    let e := Equiv.ofBijective _ ⟨G.rowColors i, Finite.surjective_of_injective (G.rowColors i)⟩
    rw [Finset.sum_add_distrib, G.rowSum, add_zero]
    exact (Equiv.sum_comp e t).trans ht
  columnSum j := by
    change (∑ i : Fin 3, (t (G.label i j).1 + (G.label i j).2)) = 0
    let e := Equiv.ofBijective _ ⟨G.columnColors j, Finite.surjective_of_injective (G.columnColors j)⟩
    rw [Finset.sum_add_distrib, G.columnSum, add_zero]
    exact (Equiv.sum_comp e t).trans ht
private def p25 : Fin 3 → Fin 3 → Fin 3 → Fin 3 × ℤ :=
  ![
    ![![(0, 1), (2, -2), (1, 1)], ![(1, 2), (0, 2), (2, -4)], ![(2, -3), (1, 0), (0, 3)]],
    ![![(2, -2), (1, 2), (0, 0)], ![(1, 1), (0, 2), (2, -3)], ![(0, 1), (2, -4), (1, 3)]],
    ![![(0, 0), (2, -2), (1, 2)], ![(2, -3), (1, 0), (0, 3)], ![(1, 3), (0, 2), (2, -5)]]
  ]
private def p456 (k : Fin 3) : p65 where
  label := p25 k
  distinct :=
    (show ∀ k (a b : Fin 3 × Fin 3), p25 k a.1 a.2 = p25 k b.1 b.2 → a = b
      by decide) k
  rowColors :=
    (show ∀ k i j l, (p25 k i j).1 = (p25 k i l).1 → j = l
      by decide) k
  columnColors :=
    (show ∀ k j i l, (p25 k i j).1 = (p25 k l j).1 → i = l
      by decide) k
  rowSum := (show ∀ k i, (∑ j, (p25 k i j).2) = 0 by decide) k
  columnSum := (show ∀ k j, (∑ i, (p25 k i j).2) = 0 by decide) k
def p160 (a b : ℤ) (k : Fin 3) : p65 :=
  (p456 k).translate ![a, b, -a-b] (by simp [Fin.sum_univ_three])
theorem p384 {a b N : ℕ} (h : a + b ≤ N) (k i j : Fin 3) :
    ((p160 a b k).label i j).2 ∈ Set.Icc (-(N : ℤ) - 5) ((N : ℤ) + 5) := by
  have hs : ∀ k i j : Fin 3, -5 ≤ (p25 k i j).2 ∧ (p25 k i j).2 ≤ 3 := by decide
  have ht (l : Fin 3) : -(N : ℤ) ≤ ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] l ∧
      ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] l ≤ (N : ℤ) := by
    fin_cases l <;> simp <;> omega
  obtain ⟨hlo, hhi⟩ := hs k i j
  obtain ⟨htlo, hthi⟩ := ht (p25 k i j).1
  change -(N : ℤ) - 5 ≤ ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] (p25 k i j).1 +
      (p25 k i j).2 ∧
    ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] (p25 k i j).1 +
      (p25 k i j).2 ≤ (N : ℤ) + 5
  constructor <;> omega
def p144 (P : Fin 3 × ℤ → Prop) (G : p65) : Prop :=
  (∀ i j, i ≠ 2 ∨ j ≠ 2 → P (G.label i j)) → P (G.label 2 2)
theorem p387 {A B C : ℤ → Prop} {a b : ℤ}
    (h : CubicSeed A B C a b)
    (hgrid : ∀ k, p144 (fun p => ![A, B, C] p.1 p.2) (p160 a b k)) :
    A (a + 3) ∧ B (b + 3) ∧ C (-a - b - 5) := by
  have ha : A (a + 3) := by
    apply hgrid 0
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact h.1 1 (by decide) (by decide)
    · exact h.2.2 (-2) (by decide) (by decide)
    · exact h.2.1 1 (by decide) (by decide)
    · exact h.2.1 2 (by decide) (by decide)
    · exact h.1 2 (by decide) (by decide)
    · exact h.2.2 (-4) (by decide) (by decide)
    · exact h.2.2 (-3) (by decide) (by decide)
    · exact h.2.1 0 (by decide) (by decide)
    · exact False.elim (hij.elim (fun h => h rfl) (fun h => h rfl))
  have hb : B (b + 3) := by
    apply hgrid 1
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact h.2.2 (-2) (by decide) (by decide)
    · exact h.2.1 2 (by decide) (by decide)
    · exact h.1 0 (by decide) (by decide)
    · exact h.2.1 1 (by decide) (by decide)
    · exact h.1 2 (by decide) (by decide)
    · exact h.2.2 (-3) (by decide) (by decide)
    · exact h.1 1 (by decide) (by decide)
    · exact h.2.2 (-4) (by decide) (by decide)
    · exact False.elim (hij.elim (fun h => h rfl) (fun h => h rfl))
  refine ⟨ha, hb, ?_⟩
  apply hgrid 2
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact h.1 0 (by decide) (by decide)
  · exact h.2.2 (-2) (by decide) (by decide)
  · exact h.2.1 2 (by decide) (by decide)
  · exact h.2.2 (-3) (by decide) (by decide)
  · exact h.2.1 0 (by decide) (by decide)
  · exact ha
  · exact hb
  · exact h.1 2 (by decide) (by decide)
  · exact False.elim (hij.elim (fun h => h rfl) (fun h => h rfl))
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped Polynomial
variable {K : Type*} [Field K]
private theorem p402 {p q : K[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.natDegree = d) (hq₀ : q ≠ 0) (hd : 0 < d)
    (S : Finset K) (hS : d ≤ S.card)
    (hz : ∀ x ∈ S, p.eval x = 0 ∧ q.eval x = 0) :
    ∃ c : K, p = Polynomial.C c * q := by
  let c := p.coeff d / q.coeff d
  have hc : q.coeff d ≠ 0 := by
    rw [← hq, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq₀
  have hh : (p - Polynomial.C c * q).coeff d = 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, div_mul_cancel₀ _ hc, sub_self]
  have hdeg : (p - Polynomial.C c * q).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans_eq hq
  have hcard : (p - Polynomial.C c * q).natDegree < S.card :=
    (Polynomial.natDegree_le_pred hdeg hh).trans_lt (by omega)
  have hz₀ := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
    (p - Polynomial.C c * q) S (fun x hx => by simp [(hz x hx).1, (hz x hx).2]) hcard
  exact ⟨c, sub_eq_zero.mp hz₀⟩
def p8 (l : K × K) (x : K) : K := l.1 * x + l.2
private noncomputable def graphLine (l : K × K) : MvPolynomial (Fin 2) K :=
  X 1 - (C l.2 + C l.1 * X 0)
private noncomputable def p14 (l : K × K) :
    MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![Polynomial.X, p12 l.2 l.1]
private theorem p132 (l : K × K) (f : MvPolynomial (Fin 2) K) :
    p14 l f = p41 f ![0, l.2] ![1, l.1] := by
  unfold p14 p41
  congr 2
  funext i
  fin_cases i
  · simp [p12]
  · rfl
private theorem p95 (l : K × K) (f : MvPolynomial (Fin 2) K) (x : K) :
    (p14 l f).eval x = MvPolynomial.eval ![x, p8 l x] f := by
  rw [p132, ← Polynomial.eval₂_id, p254, MvPolynomial.eval₂_id]
  have h : (fun i : Fin 2 => (RingHom.id K) (![0, l.2] i) +
      (RingHom.id K) (![1, l.1] i) * x) = ![x, p8 l x] := by
    funext i
    fin_cases i
    · simp
    · simp [p8, add_comm]
  rw [h]
private theorem p78 (l : K × K) (p : Fin 2 → K) :
    MvPolynomial.eval p (graphLine l) = p 1 - p8 l (p 0) := by
  simp [graphLine, p8, add_comm]
private theorem p98 (l : K × K) : (graphLine l).totalDegree = 1 := by
  have hle : (graphLine l).totalDegree ≤ 1 := by
    unfold graphLine
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h₀ : graphLine l ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval (![0, l.2 + 1] : Fin 2 → K)) h
    simp [p78, p8] at e
  have h₁ : ¬ IsUnit (graphLine l) := by
    intro hu
    exact ((hu.map (MvPolynomial.eval ![0, l.2])).ne_zero)
      (by simp [p78, p8])
  by_contra! h
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (graphLine l).totalDegree = 0 by omega)
  have hc₀ : (graphLine l).coeff 0 ≠ 0 := by
    intro e
    exact h₀ (hc.trans (by rw [e, map_zero]))
  exact h₁ (hc ▸ (isUnit_iff_ne_zero.mpr hc₀).map MvPolynomial.C)
private theorem p275 (l : K × K) : Irreducible (graphLine l) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (p98 l)
  intro c h
  apply isUnit_iff_ne_zero.mpr
  intro hc
  have hzero : graphLine l = 0 := by
    ext i
    exact zero_dvd_iff.mp (hc ▸ h i)
  simpa [hzero] using p98 l
private theorem p470 (l : K × K) (f : MvPolynomial (Fin 2) K)
    (h : p14 l f = 0) : graphLine l ∣ f := by
  let a : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![X 0, C l.2 + C l.1 * X 0]
  let lift : K[X] →+* MvPolynomial (Fin 2) K :=
    Polynomial.eval₂RingHom MvPolynomial.C (X 0)
  have hcomp : lift.comp (p14 l).toRingHom = a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [a, p14, lift, Polynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [a, lift, p14, p12]
  have ha : a f = 0 := by
    have e := RingHom.congr_fun hcomp f
    simpa [h] using e.symm
  have hdiv : graphLine l ∣ f - a f := by
    clear h ha
    induction f using MvPolynomial.induction_on with
    | C c => simp [a]
    | add p q hp hq =>
        rw [map_add, add_sub_add_comm]
        exact dvd_add hp hq
    | mul_X p i hp =>
        have hi : graphLine l ∣ X i - a (X i) := by
          fin_cases i <;> simp [graphLine, a]
        rw [map_mul, show p * X i - a p * a (X i) =
          (p - a p) * X i + a p * (X i - a (X i)) by ring]
        exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right hi _)
  simpa [ha] using hdiv
private theorem p131 (l : K × K) (f : MvPolynomial (Fin 2) K) :
    (p14 l f).natDegree ≤ f.totalDegree := by
  rw [p132]
  exact p293 _ _ _
private theorem p276 (l m : K × K)
    (hslope : l.1 = m.1) (f : MvPolynomial (Fin 2) K) (d : ℕ) (hd : f.totalDegree ≤ d) :
    (p14 l f).coeff d = (p14 m f).coeff d := by
  rcases hd.lt_or_eq with hlt | he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((p131 l f).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((p131 m f).trans_lt hlt)]
  · rw [← he, p132, p132,
      p115, p115, hslope]
structure p74 (K : Type*) [Field K] where
  row : Fin 3 → K × K
  column : Fin 3 → K × K
  abscissa : Fin 3 → Fin 3 → K
  meet : ∀ i j, p8 (row i) (abscissa i j) = p8 (column j) (abscissa i j)
  crossSlope : ∀ i j, (row i).1 ≠ (column j).1
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 =>
    (abscissa ij.1 ij.2, p8 (row ij.1) (abscissa ij.1 ij.2)))
def p74.point (G : p74 K) (i j : Fin 3) : Fin 2 → K :=
  ![G.abscissa i j, p8 (G.row i) (G.abscissa i j)]
namespace p74
variable (G : p74 K)
private theorem unique_abscissa (i j : Fin 3) (x : K)
    (hx : p8 (G.row i) x = p8 (G.column j) x) :
    x = G.abscissa i j := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (G.crossSlope i j))
  have hm := G.meet i j
  dsimp only [p8] at hx hm
  linear_combination hx - hm
private theorem abscissa_injective (i : Fin 3) : Function.Injective (G.abscissa i) := by
  intro j k h
  have hij : (i, j) = (i, k) := G.distinct (Prod.ext h (congrArg (p8 (G.row i)) h))
  exact congrArg Prod.snd hij
private theorem row_nonzero_at_other_row {i i' : Fin 3} (hne : i ≠ i') (j : Fin 3) :
    MvPolynomial.eval (G.point i' j) (graphLine (G.row i)) ≠ 0 := by
  intro h
  have he : p8 (G.row i') (G.abscissa i' j) = p8 (G.row i) (G.abscissa i' j) :=
    sub_eq_zero.mp (by simpa [p78, point] using h)
  have hx := G.unique_abscissa i j _ (he.symm.trans (G.meet i' j))
  have hp : (i', j) = (i, j) := G.distinct
    (Prod.ext hx (he.trans (congrArg (p8 (G.row i)) hx)))
  exact hne (congrArg Prod.fst hp).symm
private noncomputable def columnProduct : MvPolynomial (Fin 2) K := ∏ j, graphLine (G.column j)
private theorem columnProduct_degree : G.columnProduct.totalDegree ≤ 3 := by
  unfold columnProduct
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp [p98])
private theorem columnProduct_zero (i j : Fin 3) : MvPolynomial.eval (G.point i j) G.columnProduct = 0 := by
  unfold columnProduct
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa [p78, point] using sub_eq_zero.mpr (G.meet i j)
private theorem p472 (l m : K × K) :
    p14 l (graphLine m) = p12 (l.2 - m.2) (l.1 - m.1) := by
  simp [p14, graphLine, p12, Polynomial.algebraMap_eq]
  ring
private theorem section_columnProduct_degree (i : Fin 3) :
    (p14 (G.row i) G.columnProduct).natDegree = 3 := by
  have hdeg (j : Fin 3) :
      (p14 (G.row i) (graphLine (G.column j))).natDegree = 1 := by
    rw [p472]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · unfold p12
      exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans (by simp)
    · simp [p12, sub_ne_zero.mpr (G.crossSlope i j)]
  unfold columnProduct
  rw [map_prod, Polynomial.natDegree_prod]
  · simp [hdeg]
  · intro j _ h
    have h' := hdeg j
    simp [h] at h'
private theorem two_full_rows_same_scale (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3)
    (hzero : ∀ i j, i ≠ 2 ∨ j ≠ 2 → MvPolynomial.eval (G.point i j) f = 0) :
    ∃ c : K, ∀ i : Fin 3, i ≠ 2 →
      p14 (G.row i) f = Polynomial.C c * p14 (G.row i) G.columnProduct := by
  classical
  have propRow (i : Fin 3) (hi : i ≠ 2) :
      ∃ c : K, p14 (G.row i) f =
        Polynomial.C c * p14 (G.row i) G.columnProduct := by
    let S := Finset.univ.image (G.abscissa i)
    have hcard : S.card = 3 := by simp [S, Finset.card_image_of_injective _ (G.abscissa_injective i)]
    have hn : p14 (G.row i) G.columnProduct ≠ 0 := by
      intro h
      have hd := G.section_columnProduct_degree i
      simp [h] at hd
    refine p402 ((p131 _ f).trans hf)
      (G.section_columnProduct_degree i) hn (by omega) S hcard.ge ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [p95]
    exact ⟨hzero i j (Or.inl hi), G.columnProduct_zero i j⟩
  obtain ⟨c₀, hc₀⟩ := propRow 0 (by decide)
  obtain ⟨c₁, hc₁⟩ := propRow 1 (by decide)
  have he : c₀ = c₁ := by
    by_cases h : (G.row 0).1 = (G.row 1).1
    · have hf3 := p276 _ _ h f 3 hf
      have hb3 := p276 _ _ h G.columnProduct 3 G.columnProduct_degree
      have hn : (p14 (G.row 1) G.columnProduct).coeff 3 ≠ 0 := by
        have hd := G.section_columnProduct_degree 1
        have hn' : p14 (G.row 1) G.columnProduct ≠ 0 := by
          intro h
          simp [h] at hd
        simpa only [← Polynomial.coeff_natDegree, hd] using Polynomial.leadingCoeff_ne_zero.mpr hn'
      have e₀ := congrArg (fun p : K[X] => p.coeff 3) hc₀
      have e₁ := congrArg (fun p : K[X] => p.coeff 3) hc₁
      simp only [Polynomial.coeff_C_mul] at e₀ e₁
      apply mul_right_cancel₀ hn
      calc
        _ = (p14 (G.row 0) f).coeff 3 := by rw [e₀, hb3]
        _ = (p14 (G.row 1) f).coeff 3 := hf3
        _ = _ := e₁
    · let x := ((G.row 1).2 - (G.row 0).2) / ((G.row 0).1 - (G.row 1).1)
      let p : Fin 2 → K := ![x, p8 (G.row 0) x]
      have hx : p8 (G.row 0) x = p8 (G.row 1) x := by
        have hx' := div_mul_cancel₀ ((G.row 1).2 - (G.row 0).2) (sub_ne_zero.mpr h)
        dsimp only [p8]
        change x * ((G.row 0).1 - (G.row 1).1) = (G.row 1).2 - (G.row 0).2 at hx'
        linear_combination hx'
      have hn : MvPolynomial.eval p G.columnProduct ≠ 0 := by
        rw [columnProduct, map_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro j _ hj
        have hz : p8 (G.row 0) x = p8 (G.column j) x :=
          sub_eq_zero.mp (by simpa [p78, p] using hj)
        have ha := G.unique_abscissa 0 j x hz
        have hb := G.unique_abscissa 1 j x (hx.symm.trans hz)
        have he' : ((0, j) : Fin 3 × Fin 3) = (1, j) :=
          G.distinct (Prod.ext (ha.symm.trans hb)
            ((congrArg (p8 (G.row 0)) ha.symm).trans
              (hx.trans (congrArg (p8 (G.row 1)) hb))))
        exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst he')
      have e₀ : MvPolynomial.eval p f = c₀ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₀
        simpa [Polynomial.eval_mul, p95, p] using eq
      have e₁ : MvPolynomial.eval p f = c₁ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₁
        simpa [Polynomial.eval_mul, p95, p, ← hx] using eq
      exact mul_right_cancel₀ hn (e₀.symm.trans e₁)
  refine ⟨c₀, ?_⟩
  intro i hi
  fin_cases i
  · exact hc₀
  · exact he.symm ▸ hc₁
  · exact False.elim (hi rfl)
theorem ninth_of_eight (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3)
    (hzero : ∀ i j, i ≠ 2 ∨ j ≠ 2 → MvPolynomial.eval (G.point i j) f = 0) :
    MvPolynomial.eval (G.point 2 2) f = 0 := by
  classical
  obtain ⟨c, hc⟩ := G.two_full_rows_same_scale f hf hzero
  let D := f - C c * G.columnProduct
  have hd : D.totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le hf ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using G.columnProduct_degree)
  have hD (i : Fin 3) (hi : i ≠ 2) : graphLine (G.row i) ∣ D := by
    apply p470
    simp [D, hc i hi, Polynomial.algebraMap_eq]
  obtain ⟨R, hR⟩ := hD 0 (by decide)
  have hndvd : ¬ graphLine (G.row 1) ∣ graphLine (G.row 0) := by
    intro h
    have hz := map_dvd (MvPolynomial.eval (G.point 1 0)) h
    have hz' : MvPolynomial.eval (G.point 1 0) (graphLine (G.row 1)) = 0 := by
      simp [p78, point]
    rw [hz', zero_dvd_iff] at hz
    exact G.row_nonzero_at_other_row (by decide : (0 : Fin 3) ≠ 1) 0 hz
  have hp : Prime (graphLine (G.row 1)) := (p275 _).prime
  obtain ⟨Q, hQ⟩ := (hp.dvd_mul.mp (hR ▸ hD 1 (by decide))).resolve_left hndvd
  have hform : D = graphLine (G.row 0) * (graphLine (G.row 1) * Q) := by rw [hR, hQ]
  have hq : Q.totalDegree ≤ 1 := by
    by_cases h : Q = 0
    · simp [h]
    · have hu (i : Fin 3) : graphLine (G.row i) ≠ 0 := (p275 _).ne_zero
      rw [hform, MvPolynomial.totalDegree_mul_of_isDomain (hu 0) (mul_ne_zero (hu 1) h),
        MvPolynomial.totalDegree_mul_of_isDomain (hu 1) h, p98, p98] at hd
      omega
  have hknown (j : Fin 3) (hj : j ≠ 2) : (p14 (G.row 2) Q).eval (G.abscissa 2 j) = 0 := by
    rw [p95]
    have he : MvPolynomial.eval (G.point 2 j) D = 0 := by
      simp [D, hzero _ _ (Or.inr hj), G.columnProduct_zero _ _]
    rw [hform, map_mul, map_mul] at he
    have hz := (mul_eq_zero.mp he).resolve_left (G.row_nonzero_at_other_row (by decide) j)
    exact (mul_eq_zero.mp hz).resolve_left (G.row_nonzero_at_other_row (by decide) j)
  have hsection : p14 (G.row 2) Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      {G.abscissa 2 0, G.abscissa 2 1}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hknown 0 (by decide)
      · exact hknown 1 (by decide)
    · have hne := (G.abscissa_injective 2).ne (show (0 : Fin 3) ≠ 1 by decide)
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
      exact ((p131 _ _).trans hq).trans_lt (by decide)
  have hz : MvPolynomial.eval (G.point 2 2) Q = 0 := by
    have e := congrArg (Polynomial.eval (G.abscissa 2 2)) hsection
    simpa [point, p95] using e
  have hDz : MvPolynomial.eval (G.point 2 2) D = 0 := by simp [hform, hz]
  simpa [D, G.columnProduct_zero _ _] using hDz
end p74
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
open scoped BigOperators
variable {K : Type*} [Field K]
def p20 (l : K × K) (p : Fin 2 → K) : Prop :=
  p8 l (p 0) = p 1
def p58 (p : (Fin 3 × ℤ) → Fin 2 → K) (L : Set (Fin 3 × ℤ)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
    ((∃ l, p20 l (p a) ∧ p20 l (p b) ∧ p20 l (p c)) ↔
      a.2 + b.2 + c.2 = 0)
private theorem p181 {p : (Fin 3 × ℤ) → Fin 2 → K} {L : Set (Fin 3 × ℤ)}
    (h : p58 p L) (f : Fin 3 → Fin 3 × ℤ)
    (hm : ∀ i, f i ∈ L) (hi : Function.Injective fun i => (f i).1) :
    (∃ l, ∀ i, p20 l (p (f i))) ↔ (∑ i, (f i).2) = 0 := by
  rw [Fin.sum_univ_three]
  refine Iff.trans ?_ (h _ (hm 0) _ (hm 1) _ (hm 2)
    (hi.ne (by decide)) (hi.ne (by decide)) (hi.ne (by decide)))
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, hl 0, hl 1, hl 2⟩
  · rintro ⟨l, h₀, h₁, h₂⟩
    refine ⟨l, ?_⟩
    intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
theorem p467 {p : (Fin 3 × ℤ) → Fin 2 → K} {L : Set (Fin 3 × ℤ)}
    (h : p58 p L) (hsep : Set.InjOn (fun a => p a 0) L)
    (G : p65) (hm : ∀ i j, G.label i j ∈ L)
    (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3) :
    p144 (fun a => MvPolynomial.eval (p a) f = 0) G := by
  classical
  have hr (i : Fin 3) : ∃ l, ∀ j, p20 l (p (G.label i j)) :=
    (p181 h _ (hm i) (G.rowColors i)).mpr (G.rowSum i)
  have hc (j : Fin 3) : ∃ l, ∀ i, p20 l (p (G.label i j)) :=
    (p181 h _ (fun i => hm i j) (G.columnColors j)).mpr (G.columnSum j)
  choose row hrow using hr
  choose col hcol using hc
  have hcross (i j : Fin 3) : (row i).1 ≠ (col j).1 := by
    intro hs
    have he : row i = col j := by
      apply Prod.ext hs
      have hmatch := (hrow i j).trans (hcol j i).symm
      simpa only [p8, hs, add_right_inj] using hmatch
    let i' : Fin 3 := if i = 0 then 1 else 0
    have hi' : i' ≠ i := by
      dsimp [i']
      split_ifs with hi
      · simp [hi]
      · exact Ne.symm hi
    let v := G.label i' j
    obtain ⟨j', hj'⟩ := Finite.surjective_of_injective (G.rowColors i) v.1
    let labels := fun k : Fin 3 => if k = j' then v else G.label i k
    have hcolors (k : Fin 3) : (labels k).1 = (G.label i k).1 := by
      by_cases hk : k = j'
      · subst k
        simpa [labels] using hj'.symm
      · simp [labels, hk]
    have hli : Function.Injective (fun k => (labels k).1) := by
      intro u w h
      exact G.rowColors i ((hcolors u).symm.trans (h.trans (hcolors w)))
    have hlm (k : Fin 3) : labels k ∈ L := by
      by_cases hk : k = j'
      · simpa [labels, hk, v] using hm i' j
      · simpa [labels, hk] using hm i k
    have hl (k : Fin 3) : p20 (row i) (p (labels k)) := by
      by_cases hk : k = j'
      · simpa [labels, hk, he, v] using hcol j i'
      · simpa [labels, hk] using hrow i k
    have hadd := (p181 h labels hlm hli).mp ⟨row i, hl⟩
    have hsub : (∑ k, ((labels k).2 - (G.label i k).2)) = 0 := by
      rw [Finset.sum_sub_distrib, hadd, G.rowSum, sub_self]
    rw [Finset.sum_eq_single j'] at hsub
    · have hv : v.2 = (G.label i j').2 := sub_eq_zero.mp (by simpa [labels] using hsub)
      have hidx : (i', j) = (i, j') := G.distinct (Prod.ext hj'.symm hv)
      exact hi' (congrArg Prod.fst hidx)
    · intro k _ hk
      simp [labels, hk]
    · simp
  let grid : p74 K := {
    row := row
    column := col
    abscissa := fun i j => p (G.label i j) 0
    meet := fun i j => (hrow i j).trans (hcol j i).symm
    crossSlope := hcross
    distinct := by
      intro i j hij
      exact G.distinct (hsep (hm i.1 i.2) (hm j.1 j.2) (congrArg Prod.fst hij)) }
  have hpoint (i j : Fin 3) : grid.point i j = p (G.label i j) := by
    funext k
    fin_cases k
    · rfl
    · exact hrow i j
  intro hzero
  rw [← hpoint]
  exact grid.ninth_of_eight f hf (fun i j hij => hpoint i j |>.symm ▸ hzero i j hij)
def p15 (n : ℕ) : Set (Fin 3 × ℤ) :=
  {a | a.2 ∈ Set.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5)}
theorem p388 {d n : ℕ} (hlarge : (d + 3) * max d 3 * d < n)
    (p : (Fin 3 × ℤ) → Fin 2 → K)
    (hchart : p58 p (p15 n))
    (hsep : Set.InjOn (fun a => p a 0) (p15 n))
    (G : Fin 3 → MvPolynomial (Fin 2) K)
    (hirr : ∀ i, Irreducible (G i)) (hd : ∀ i, (G i).totalDegree ≤ d)
    (hcurve : ∀ a ∈ p15 n, MvPolynomial.eval (p a) (G a.1) = 0) :
    ∃ f : MvPolynomial (Fin 2) K, f ≠ 0 ∧ f.totalDegree ≤ 3 ∧ ∀ i, G i ∣ f := by
  classical
  let seeds : Fin 9 → Fin 3 × ℤ :=
    ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, -4), (2, -3), (2, -2)]
  obtain ⟨f, hf₀, hf₃, hfseed⟩ := p426 (p ∘ seeds)
  let A (v : ℤ) : Prop := MvPolynomial.eval (p (0, v)) f = 0
  let B (v : ℤ) : Prop := MvPolynomial.eval (p (1, v)) f = 0
  let C (v : ℤ) : Prop := MvPolynomial.eval (p (2, v)) f = 0
  have seed : CubicSeed A B C 0 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro v hv hv'
      interval_cases v
      · exact hfseed 0
      · exact hfseed 1
      · exact hfseed 2
    · intro v hv hv'
      interval_cases v
      · exact hfseed 3
      · exact hfseed 4
      · exact hfseed 5
    · intro v hv hv'
      interval_cases v
      · exact hfseed 6
      · exact hfseed 7
      · exact hfseed 8
  have hP (a : Fin 3 × ℤ) : ![A, B, C] a.1 a.2 = (MvPolynomial.eval (p a) f = 0) := by
    obtain ⟨i, v⟩ := a
    fin_cases i <;> rfl
  have run := p389 n seed (fun a b hab hseed => p387 hseed
    (fun k => by
      simp only [p144, hP]
      exact p467 hchart hsep (p160 a b k)
        (fun i j => p384 hab.le k i j) f hf₃))
  let label (i : Fin 3) (k : ℕ) : Fin 3 × ℤ := (i, if i = 2 then -(k : ℤ) - 4 else k)
  have hmem (i : Fin 3) {k : ℕ} (hk : k ≤ n) : label i k ∈ p15 n := by
    simp only [label, p15, Set.mem_ofPred_eq, Set.mem_Icc]
    split_ifs <;> constructor <;> omega
  have hzero (i : Fin 3) {k : ℕ} (hk : k ≤ n) : MvPolynomial.eval (p (label i k)) f = 0 := by
    obtain ⟨ha, hb⟩ := run k hk
    fin_cases i
    · simpa [label, A] using ha.1 0 le_rfl (by decide)
    · simpa [label, B] using hb.2.1 0 le_rfl (by decide)
    · simpa [label, C, sub_eq_add_neg] using ha.2.2 (-4) le_rfl (by decide)
  refine ⟨f, hf₀, hf₃, ?_⟩
  intro i
  by_contra hn
  let S := (Finset.range n).image (fun k => p (label i k))
  have hcard : S.card = n := by
    have hinj : Set.InjOn (fun k => p (label i k)) (Finset.range n : Set ℕ) := by
      intro a ha b hb h
      have ha' : a < n := Finset.mem_range.mp ha
      have hb' : b < n := Finset.mem_range.mp hb
      have e := hsep (hmem i ha'.le) (hmem i hb'.le) (congrFun h 0)
      have ev := congrArg Prod.snd e
      simp only [label] at ev
      split_ifs at ev <;> omega
    dsimp only [S]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hc := p148 (hirr i) hn S (by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hq
    have hk' := (Finset.mem_range.mp hk).le
    exact ⟨hcurve _ (hmem i hk'), hzero i hk'⟩)
  rw [hcard] at hc
  have hb : (G i).totalDegree + f.totalDegree ≤ d + 3 := Nat.add_le_add (hd i) hf₃
  have hm := max_le_max (hd i) hf₃
  exact hlarge.not_ge (hc.trans (Nat.mul_le_mul (Nat.mul_le_mul hb hm) (hd i)))
theorem p502 {d n : ℕ} (hlarge : (d + 3) * max d 3 * d < n)
    (p : (Fin 3 × ℤ) → Fin 2 → K)
    (hchart : p58 p (p15 n))
    (hsep : Set.InjOn (fun a => p a 0) (p15 n))
    (G : Fin 3 → MvPolynomial (Fin 2) K)
    (hirr : ∀ i, Irreducible (G i)) (hd : ∀ i, (G i).totalDegree ≤ d)
    (hmin : ∀ i, 2 ≤ (G i).totalDegree)
    (hcurve : ∀ a ∈ p15 n, MvPolynomial.eval (p a) (G a.1) = 0)
    (heligible : ¬ Associated (G 0) (G 1) ∨ 4 ≤ (G 0).totalDegree) : False := by
  obtain ⟨f, hf₀, hf₃, hdiv⟩ := p388 hlarge p hchart hsep G hirr hd hcurve
  rcases heligible with hn | h₄
  · obtain ⟨q, hq⟩ := hdiv 0
    have hndvd : ¬ G 1 ∣ G 0 := fun e => hn ((hirr 1).associated_of_dvd (hirr 0) e).symm
    obtain ⟨r, hr⟩ := ((hirr 1).prime.dvd_mul.mp (hq ▸ hdiv 1)).resolve_left hndvd
    have hprod : G 0 * G 1 ∣ f := ⟨r, by rw [hq, hr, mul_assoc]⟩
    have h := MvPolynomial.totalDegree_le_of_dvd_of_isDomain hprod hf₀
    rw [MvPolynomial.totalDegree_mul_of_isDomain (hirr 0).ne_zero (hirr 1).ne_zero] at h
    have h₀ := hmin 0
    have h₁ := hmin 1
    omega
  · have h := MvPolynomial.totalDegree_le_of_dvd_of_isDomain (hdiv 0) hf₀
    omega
end H3ElekesSzabo
namespace H3ElekesSzabo
open AffineSubspace MvPolynomial
open scoped Affine Classical
def RealSample (S : Finset (Fin 2 → ℂ)) : Prop :=
  ∀ p ∈ S, ∀ i, (p i).im = 0
theorem p49 {α : Type*} (S : Finset α) (f : α → Fin 2 → ℝ) :
    RealSample (S.image (fun p i => (f p i : ℂ))) := by
  intro p hp i
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hp
  exact Complex.ofReal_im _
def H3Real : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (G H I : MvPolynomial (Fin 2) ℂ),
      Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → 2 ≤ H.totalDegree → 2 ≤ I.totalDegree →
      G.totalDegree ≤ d → H.totalDegree ≤ d → I.totalDegree ≤ d →
      (¬ Associated G H ∨ 4 ≤ G.totalDegree) →
      ∀ (U V W : Finset (Fin 2 → ℂ)),
        U.card ≤ n → V.card ≤ n → W.card ≤ n →
        (∀ p ∈ U, eval p G = 0) → (∀ p ∈ V, eval p H = 0) →
        (∀ p ∈ W, eval p I = 0) →
        RealSample U → RealSample V → RealSample W →
        (((U ×ˢ (V ×ˢ W)).filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          t.2.2 ∈ line[ℂ, t.1, t.2.1])).card : ℝ) ≤ ε * (n : ℝ) ^ 2
end H3ElekesSzabo
namespace H3ElekesSzabo
open MvPolynomial Finset
theorem p450
    {K σ V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (M : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → V) (d : ℕ)
    (hd : ∀ m ∈ M, m.sum (fun _ n => n) ≤ d) :
    ∃ Q : Finset (MvPolynomial σ K), (∀ q ∈ Q, q.totalDegree ≤ d) ∧
      ∀ x : σ → K, (∑ m ∈ M, (m.prod fun i n => x i ^ n) • c m) = 0 ↔
        ∀ q ∈ Q, MvPolynomial.eval x q = 0 := by
  classical
  let J := Module.Free.ChooseBasisIndex K V
  let b : Module.Basis J K V := Module.Free.chooseBasis K V
  let I : Finset J := M.biUnion (fun m => (b.repr (c m)).support)
  let q (j : J) : MvPolynomial σ K := ∑ m ∈ M, monomial m (b.repr (c m) j)
  refine ⟨I.image q, ?_, ?_⟩
  · intro p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
    exact MvPolynomial.totalDegree_finsetSum_le fun m hm =>
      (MvPolynomial.totalDegree_monomial_le _ _).trans (hd m hm)
  · intro x
    let w : V := ∑ m ∈ M, (m.prod fun i n => x i ^ n) • c m
    have heval (j : J) : MvPolynomial.eval x (q j) = b.repr w j := by
      simp [q, w, eval_monomial, mul_comm]
    change w = 0 ↔ _
    constructor
    · intro hw p hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
      simp [heval, hw]
    · intro h
      apply b.repr.injective
      ext j
      rw [map_zero, Finsupp.zero_apply, ← heval]
      by_cases hj : j ∈ I
      · exact h (q j) (Finset.mem_image_of_mem q hj)
      · have hz (m : σ →₀ ℕ) (hm : m ∈ M) : b.repr (c m) j = 0 :=
          Finsupp.notMem_support_iff.mp (fun hn => hj (Finset.mem_biUnion.mpr ⟨m, hm, hn⟩))
        simp only [q, map_sum, eval_monomial]
        exact Finset.sum_eq_zero fun m hm => by rw [hz m hm, zero_mul]
theorem p449
    {K R σ : Type*} [Field K] [CommRing R] [Algebra K R]
    (f : R) (G : MvPolynomial σ R) :
    ∃ Q : Finset (MvPolynomial σ K), (∀ q ∈ Q, q.totalDegree ≤ G.totalDegree) ∧
      ∀ x : σ → K, f ∣ MvPolynomial.eval (fun i => algebraMap K R (x i)) G ↔
        ∀ q ∈ Q, MvPolynomial.eval x q = 0 := by
  let I : Ideal R := Ideal.span {f}
  let p : R →ₐ[K] R ⧸ I := Ideal.Quotient.mkₐ K I
  obtain ⟨Q, hd, hQ⟩ := p450 (K := K) G.support
    (fun m => p (G.coeff m)) G.totalDegree (fun _ hm => MvPolynomial.le_totalDegree hm)
  refine ⟨Q, hd, fun x => ?_⟩
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  change p (MvPolynomial.eval (fun i => algebraMap K R (x i)) G) = 0 ↔ _
  rw [← hQ x]
  suffices h : p (MvPolynomial.eval (fun i => algebraMap K R (x i)) G) =
      ∑ m ∈ G.support, (m.prod fun i n => x i ^ n) • p (G.coeff m) by rw [h]
  conv_lhs => rw [G.as_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [MvPolynomial.eval_monomial, map_mul, map_finsuppProd, Algebra.smul_def,
    map_finsuppProd, mul_comm]
  simp only [map_pow, AlgHom.commutes]
end H3ElekesSzabo
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
theorem p101 (f g : Polynomial (Polynomial K)) (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ a) (hg : ∀ i, (g.coeff i).natDegree ≤ b) :
    (f.resultant g m n).natDegree ≤ m * b + n * a := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  let B (j : Fin (m + n)) : ℕ := j.addCases (fun _ => b) (fun _ => a)
  calc
    _ ≤ ∑ j : Fin (m + n), B j := by
      apply Finset.sum_le_sum
      intro j _
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, B]
        split
        · exact hg _
        · simp
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, B]
        split
        · exact hf _
        · simp
    _ = _ := by simp [B, Fin.sum_univ_add]
theorem p105 {σ : Type*}
    (f g : Polynomial (MvPolynomial σ K)) (m n a b : ℕ)
    (hf : ∀ i, (f.coeff i).totalDegree ≤ a) (hg : ∀ i, (g.coeff i).totalDegree ≤ b) :
    (f.resultant g m n).totalDegree ≤ m * b + n * a := by
  rw [Polynomial.resultant, Matrix.det_apply]
  apply (MvPolynomial.totalDegree_finsetSum _ _).trans
  refine Finset.sup_le_iff.mpr (fun τ _ => (MvPolynomial.totalDegree_smul_le _ _).trans ?_)
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  let B (j : Fin (m + n)) : ℕ := j.addCases (fun _ => b) (fun _ => a)
  calc
    _ ≤ ∑ j : Fin (m + n), B j := by
      apply Finset.sum_le_sum
      intro j _
      refine Fin.addCases ?_ ?_ j
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left, B]
        split
        · exact hg _
        · simp
      · intro i
        simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, B]
        split
        · exact hf _
        · simp
    _ = _ := by simp [B, Fin.sum_univ_add]
theorem p287 {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f g : Polynomial A) {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hdeg : m ≠ 0 ∨ n ≠ 0)
    {y : B} (hF : f.eval₂ φ y = 0) (hG : g.eval₂ φ y = 0) :
    φ (f.resultant g m n) = 0 := by
  obtain ⟨p, q, _, _, h⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant f g hf hg hdeg
  have he := congrArg (Polynomial.eval₂RingHom φ y) h
  simpa only [map_add, map_mul, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    hF, hG, zero_mul, add_zero, eq_comm] using he
theorem p412 (f g : Polynomial (Polynomial K))
    {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hdeg : m ≠ 0 ∨ n ≠ 0)
    {x y : K} (hF : f.evalEval x y = 0) (hG : g.evalEval x y = 0) :
    (f.resultant g m n).eval x = 0 := by
  exact p287 (Polynomial.evalRingHom x) f g hf hg hdeg
    (Polynomial.eval₂_evalRingHom x ▸ hF) (Polynomial.eval₂_evalRingHom x ▸ hG)
theorem p523 {A : Type*} [CommRing A] [IsDomain A]
    {f : Polynomial A} (hf : Irreducible f) (hd : f.natDegree ≠ 0) : f.IsPrimitive := by
  rw [Polynomial.isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  obtain ⟨q, heq⟩ := hr
  obtain h | h := hf.isUnit_or_isUnit heq
  · exact Polynomial.isUnit_C.mp h
  · exfalso
    apply hd
    rw [heq]
    have hle := Polynomial.natDegree_mul_le (p := Polynomial.C r) (q := q)
    simpa [Polynomial.natDegree_eq_zero_of_isUnit h] using hle
theorem p534 {A : Type*} [CommRing A] [IsDomain A] [IsGCDMonoid A]
    (f g : Polynomial A)
    (hf : Irreducible f) (hp : f.IsPrimitive) (hfg : ¬ f ∣ g) :
    f.resultant g ≠ 0 := by
  let L := FractionRing A
  let ι : A →+* L := algebraMap A L
  have hi : Function.Injective ι := IsFractionRing.injective _ _
  have hfi : Irreducible (f.map ι) :=
    (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map (K := L) hp).mp hf
  have hc : IsCoprime (f.map ι) (g.map ι) := by
    refine isCoprime_of_irreducible_dvd (fun h => hfi.ne_zero h.1) ?_
    intro p hp' hpf hpg
    have hd : f.map ι ∣ g.map ι := (hp'.associated_of_dvd hfi hpf).dvd'.trans hpg
    exact hfg (Polynomial.IsPrimitive.dvd_of_fraction_map_dvd_fraction_map (K := L) hp hd)
  intro hz
  have hr := Polynomial.resultant_ne_zero (f.map ι) (g.map ι) hc
  rw [Polynomial.natDegree_map_eq_of_injective hi,
    Polynomial.natDegree_map_eq_of_injective hi, Polynomial.resultant_map_map, hz, map_zero] at hr
  exact hr rfl
theorem p350 (f g : Polynomial (Polynomial K))
    (hf : Irreducible f) (hp : f.IsPrimitive)
    (hfg : ¬ f ∣ g) (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0)
    (a b : ℕ) (ha : ∀ i, (f.coeff i).natDegree ≤ a) (hb : ∀ i, (g.coeff i).natDegree ≤ b)
    (S : Finset (K × K)) (hs : Set.InjOn Prod.fst (S : Set (K × K)))
    (hz : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0) :
    S.card ≤ f.natDegree * b + g.natDegree * a := by
  classical
  have hres := p534 f g hf hp hfg
  have hsub : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hpS, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hF, hG⟩ := hz p hpS
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hres).mpr
      (p412 f g le_rfl le_rfl hdeg hF hG))
  calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hs).symm
    _ ≤ (f.resultant g).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ (f.resultant g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f.resultant g).natDegree := Polynomial.card_roots' _
    _ ≤ _ := p101 f g _ _ a b ha hb
end Erdos101Incidence
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
section Coordinates
variable {K : Type*} [Field K]
theorem p434 [Infinite K] (S : Finset (Fin 2 → K)) :
    ∃ a : K, Set.InjOn (fun p : Fin 2 → K => p 0 + a * p 1) ↑S := by
  classical
  let bad := ((S ×ˢ S).filter (fun t => t.1 1 ≠ t.2 1)).image
    (fun t => (t.2 0 - t.1 0) / (t.1 1 - t.2 1))
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a, fun p hp q hq he => ?_⟩
  change p 0 + a * p 1 = q 0 + a * q 1 at he
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at he; exact add_right_cancel he
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · exfalso
    apply ha
    refine Finset.mem_image.mpr ⟨(p, q), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩
    · exact (div_eq_iff (sub_ne_zero.mpr h1)).mpr (by linear_combination -he)
end Coordinates
end Erdos101Incidence
namespace Erdos101Incidence
open Finset MvPolynomial
open scoped Classical
variable {K : Type*} [Field K]
private abbrev Biv (K : Type*) [CommRing K] := Polynomial (Polynomial K)
noncomputable abbrev p27 :
    MvPolynomial (Fin 2) K ≃ₐ[K] Biv K :=
  (Polynomial.Bivariate.equivMvPolynomial K).symm
noncomputable abbrev bivariate (F : MvPolynomial (Fin 2) K) : Biv K :=
  p27 F
private lemma p213 (m : Fin 2 →₀ ℕ) (r : K) :
    bivariate (monomial m r) =
      Polynomial.monomial (m 1) (Polynomial.monomial (m 0) r) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero (X i)),
    Fin.prod_univ_two]
  simp [bivariate, p27, ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc]
theorem p46 (F : MvPolynomial (Fin 2) K) (x y : K) :
    (bivariate F).evalEval x y = eval ![x, y] F := by
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] Biv K := p27
  have h : (Polynomial.aevalAeval x y).comp e.toAlgHom =
      MvPolynomial.aeval ![x, y] := by
    ext i
    fin_cases i <;> simp [e, p27]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    MvPolynomial.aeval_eq_eval, e, bivariate] using DFunLike.congr_fun h F
theorem p159 {F : MvPolynomial (Fin 2) K} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ F.support) : m 0 + m 1 ≤ F.totalDegree := by
  simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using le_totalDegree hm
theorem p183 (F : MvPolynomial (Fin 2) K) :
    (bivariate F).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeff m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum p27 _ _)
  rw [heq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [p213]
  exact Polynomial.natDegree_monomial_le _ |>.trans (by have := p159 hm; omega)
theorem p62 (F : MvPolynomial (Fin 2) K) (i : ℕ) :
    ((bivariate F).coeff i).natDegree ≤ F.totalDegree := by
  have heq : bivariate F = ∑ m ∈ F.support, bivariate (monomial m (coeff m F)) :=
    (congrArg bivariate F.as_sum).trans (map_sum p27 _ _)
  rw [heq, Polynomial.finsetSum_coeff]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun m hm => ?_)
  rw [p213, Polynomial.coeff_monomial]
  split
  · exact Polynomial.natDegree_monomial_le _ |>.trans (by have := p159 hm; omega)
  · simp
private lemma p553 (F : MvPolynomial (Fin 2) K)
    (v : Fin 2 → MvPolynomial (Fin 2) K) (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (aeval v F).totalDegree ≤ F.totalDegree := by
  nth_rewrite 1 [F.as_sum]
  rw [map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le_iff.mpr
  intro m hm
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (v i)), Fin.prod_univ_two]
  refine (totalDegree_mul _ _).trans ?_
  simp only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  calc
    _ ≤ m 0 * (v 0).totalDegree + m 1 * (v 1).totalDegree :=
      Nat.add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)
    _ ≤ m 0 * 1 + m 1 * 1 := by gcongr <;> exact hv _
    _ ≤ _ := by simpa using p159 hm
private noncomputable def p104 (a : K) :
    MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (aeval ![X 0 - C a * X 1, X 1]) (aeval ![X 0 + C a * X 1, X 1])
    (by ext i; fin_cases i <;> simp)
    (by ext i; fin_cases i <;> simp)
private lemma p415 (a : K) (F : MvPolynomial (Fin 2) K) (p : Fin 2 → K) :
    eval ![p 0 + a * p 1, p 1] (p104 a F) = eval p F := by
  change aeval ![p 0 + a * p 1, p 1] (aeval ![X 0 - C a * X 1, X 1] F) = aeval p F
  rw [MvPolynomial.comp_aeval_apply]
  have he : (fun i => aeval ![p 0 + a * p 1, p 1] (![X 0 - C a * X 1, X 1] i)) = p := by
    funext i
    fin_cases i <;> simp
  rw [he]
private lemma p325 (a : K) (F : MvPolynomial (Fin 2) K) :
    (p104 a F).totalDegree ≤ F.totalDegree := by
  apply p553
  intro i
  fin_cases i
  · have h := totalDegree_mul (C a : MvPolynomial (Fin 2) K) (X 1)
    exact (totalDegree_sub _ _).trans (max_le (by simp) (by simpa using h))
  · simp
theorem p358 [Infinite K] {F G : MvPolynomial (Fin 2) K}
    (hf : Irreducible F) (hfg : ¬ F ∣ G) (hg : 0 < G.totalDegree)
    (S : Finset (Fin 2 → K)) (hz : ∀ p ∈ S, eval p F = 0 ∧ eval p G = 0) :
    S.card ≤ 2 * F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨a, ha⟩ := p434 S
  let coords (p : Fin 2 → K) : K × K := (p 0 + a * p 1, p 1)
  let T := S.image coords
  let F' := p104 a F
  let G' := p104 a G
  let f := bivariate F'
  let g := bivariate G'
  have hi : Set.InjOn coords (S : Set (Fin 2 → K)) :=
    fun p hp q hq h => ha hp hq (congrArg Prod.fst h)
  have ht : Set.InjOn Prod.fst (T : Set (K × K)) := by
    intro p hp q hq hpq
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
    exact congrArg coords (ha hp₀ hq₀ hpq)
  have hz' : ∀ p ∈ T, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0 := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [f, g, F', G', coords, p46, p415]
    exact hz p hp
  rw [← Finset.card_image_of_injOn hi]
  change T.card ≤ _
  have hfi : Irreducible f :=
    (MulEquiv.irreducible_iff p27).mpr
      ((MulEquiv.irreducible_iff (p104 a)).mpr hf)
  have hfd := p325 a F
  have hgd := p325 a G
  by_cases hfdeg : f.natDegree = 0
  · have heq : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hfdeg
    have hf0 : f.coeff 0 ≠ 0 := by
      intro h
      exact hfi.ne_zero (by simpa [h] using heq)
    have hsub : T.image Prod.fst ⊆ (f.coeff 0).roots.toFinset := by
      intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have he := (hz' p hp).1
      nth_rewrite 1 [heq] at he
      rw [Polynomial.evalEval_C] at he
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr he)
    calc
      T.card = (T.image Prod.fst).card := (Finset.card_image_of_injOn ht).symm
      _ ≤ (f.coeff 0).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ ((f.coeff 0).roots).card := Multiset.toFinset_card_le _
      _ ≤ (f.coeff 0).natDegree := Polynomial.card_roots' _
      _ ≤ F.totalDegree := (p62 F' 0).trans hfd
      _ ≤ F.totalDegree * G.totalDegree := by
        simpa using Nat.mul_le_mul_left F.totalDegree hg
      _ ≤ _ := by rw [Nat.mul_assoc]; omega
  · have hndvd : ¬ f ∣ g := by
      simpa only [f, g, F', G', bivariate, map_dvd_iff] using hfg
    have hbound := p350 f g hfi
      (p523 hfi hfdeg) hndvd (Or.inl hfdeg)
      F.totalDegree G.totalDegree
      (fun i => (p62 F' i).trans hfd)
      (fun i => (p62 G' i).trans hgd) T ht hz'
    calc
      T.card ≤ f.natDegree * G.totalDegree + g.natDegree * F.totalDegree := hbound
      _ ≤ F.totalDegree * G.totalDegree + G.totalDegree * F.totalDegree :=
        Nat.add_le_add
          (Nat.mul_le_mul_right _ ((p183 F').trans hfd))
          (Nat.mul_le_mul_right _ ((p183 G').trans hgd))
      _ = _ := by ring
end Erdos101Incidence
namespace Erdos101Incidence
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
theorem p220 (P : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial n p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add]
      simp only [map_add, Polynomial.coeff_add, hp, hq]
    | monomial m c =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hi : m = i <;> by_cases hj : n = j <;>
        simp [Polynomial.coeff_monomial, hi, hj]
end Erdos101Incidence
namespace Erdos101Incidence
open Filter Set
open scoped Topology Classical
private lemma p437 {a x : ℝ} (ha : a < x) {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 x, P t) : ∃ t ∈ Ioo a x, P t := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp hP
  let η := min δ (x - a) / 2
  have hη : 0 < η := by
    dsimp [η]
    positivity
  have hl := min_le_right δ (x - a)
  have hr := min_le_left δ (x - a)
  refine ⟨x - η, ⟨?_, by linarith⟩, h ?_⟩
  · change a < x - min δ (x - a) / 2
    linarith
  · rw [Real.dist_eq, abs_lt]
    dsimp [η] at hη ⊢
    constructor <;> linarith
private lemma p435 {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {a x y₀ y₁ : ℝ} (ha : a < x) (hy : y₀ ≤ y₁)
    (h₀ : f (x, y₀) < 0) (h₁ : 0 < f (x, y₁)) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Icc y₀ y₁, f (u, v) = 0 := by
  have hc (y : ℝ) : Continuous (fun t : ℝ => f (t, y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  have h₀' := (hc y₀).continuousAt.eventually (eventually_lt_nhds h₀)
  have h₁' := (hc y₁).continuousAt.eventually (eventually_gt_nhds h₁)
  obtain ⟨u, hu, hu₀, hu₁⟩ := p437 ha (h₀'.and h₁')
  have hh : Continuous (fun t : ℝ => f (u, t)) :=
    hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hy hh.continuousOn
    (show (0 : ℝ) ∈ Icc (f (u, y₀)) (f (u, y₁)) from ⟨hu₀.le, hu₁.le⟩)
  exact ⟨u, hu, v, hv, hv0⟩
private lemma p436 {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {g : ℝ → ℝ} (hg : Continuous g) {a x c y d : ℝ}
    (ha : a < x) (hyc : c < y) (hyd : y < d)
    (hfac : ∀ t, f (x, t) = (t - y) * g t) (hgn : g y ≠ 0) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Ioo c d, f (u, v) = 0 := by
  have hpos : 0 < g y * g y := mul_self_pos.mpr hgn
  have hcont : Continuous (fun t : ℝ => g y * g t) := continuous_const.mul hg
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp
    (hcont.continuousAt.eventually (eventually_gt_nhds hpos))
  let η := min δ (min (y - c) (d - y)) / 2
  have he : 0 < η := by
    dsimp [η]
    positivity
  have hc := (min_le_right δ (min (y - c) (d - y))).trans (min_le_left _ _)
  have hd := (min_le_right δ (min (y - c) (d - y))).trans (min_le_right _ _)
  have hδ' := min_le_left δ (min (y - c) (d - y))
  have hminus : g y * g (y - η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have hplus : g y * g (y + η) > 0 := H (by
    rw [Real.dist_eq, abs_lt]
    dsimp [η] at he ⊢
    constructor <;> linarith)
  have h₀ : g y * f (x, y - η) < 0 := by
    rw [hfac, mul_left_comm]
    exact mul_neg_of_neg_of_pos (by linarith) hminus
  have h₁ : 0 < g y * f (x, y + η) := by
    rw [hfac, mul_left_comm]
    exact mul_pos (by linarith) hplus
  obtain ⟨u, hu, v, hv, hz⟩ := p435 (continuous_const.mul hf)
    ha (show y - η ≤ y + η by linarith) h₀ h₁
  refine ⟨u, hu, v, ⟨?_, ?_⟩, (mul_eq_zero.mp hz).resolve_left hgn⟩
  · dsimp [η] at he hv
    linarith [hv.1]
  · dsimp [η] at he hv
    linarith [hv.2]
private abbrev RealBiv := Polynomial (Polynomial ℝ)
private lemma p230 (F : RealBiv) :
    Continuous (fun p : ℝ × ℝ => F.evalEval p.1 p.2) := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : Continuous (fun r : ℝ × ℝ => p.evalEval r.1 r.2 + q.evalEval r.1 r.2) :=
      hp.add hq
    simpa only [Polynomial.evalEval_add] using h
  | monomial n p =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.evalEval_mul,
      Polynomial.evalEval_C, Polynomial.evalEval_pow, Polynomial.evalEval_X]
    exact (p.continuous.comp continuous_fst).mul (continuous_snd.pow _)
theorem p530 (F : RealBiv) {a b c d : ℝ}
    (h : ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0) :
    ∃ p ∈ Icc a b ×ˢ Icc c d, F.evalEval p.1 p.2 = 0 ∧
      (p ∉ Ioo a b ×ˢ Ioo c d ∨ F.derivative.evalEval p.1 p.2 = 0) := by
  let Z := (Icc a b ×ˢ Icc c d) ∩ {p : ℝ × ℝ | F.evalEval p.1 p.2 = 0}
  have hcompact : IsCompact Z :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_eq (p230 F) continuous_const)
  have hnonempty : Z.Nonempty := by
    obtain ⟨p, hp, hz⟩ := h
    exact ⟨p, hp, hz⟩
  obtain ⟨p, hp, hmin⟩ := hcompact.exists_isMinOn hnonempty continuous_fst.continuousOn
  refine ⟨p, hp.1, hp.2, ?_⟩
  by_cases hinside : p ∈ Ioo a b ×ˢ Ioo c d
  · right
    by_contra! hderiv
    let q := F.map (Polynomial.evalRingHom p.1)
    have hq : q.eval p.2 = 0 := by
      simpa only [q, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, Set.mem_ofPred_eq] using hp.2
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hq
    have hrne : r.eval p.2 ≠ 0 := by
      have he : q.derivative.eval p.2 = r.eval p.2 := by
        rw [hr, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C]
        simp
      rw [← he]
      simpa only [q, Polynomial.derivative_map, Polynomial.eval_map,
        Polynomial.eval₂_evalRingHom] using hderiv
    have hfactor (t : ℝ) : F.evalEval p.1 t = (t - p.2) * r.eval t := by
      calc
        _ = q.eval t := by rw [Polynomial.eval_map, Polynomial.eval₂_evalRingHom]
        _ = _ := by rw [hr]; simp
    obtain ⟨u, hu, v, hv, hz⟩ := p436
      (p230 F) r.continuous hinside.1.1 hinside.2.1 hinside.2.2 hfactor hrne
    have hmem : (u, v) ∈ Z :=
      ⟨⟨⟨hu.1.le, (hu.2.trans hinside.1.2).le⟩, ⟨hv.1.le, hv.2.le⟩⟩, hz⟩
    exact (not_lt_of_ge (hmin hmem)) hu.2
  · exact Or.inl hinside
def p43 (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Icc lower.1 upper.1 ×ˢ Icc lower.2 upper.2
def p33 (lower upper : ℝ × ℝ) : Set (ℝ × ℝ) :=
  Ioo lower.1 upper.1 ×ˢ Ioo lower.2 upper.2
private lemma p342 {l u p : ℝ × ℝ}
    (h₁ : p ∈ p43 l u) (h₂ : p ∉ p33 l u) :
    p.1 = l.1 ∨ p.1 = u.1 ∨ p.2 = l.2 ∨ p.2 = u.2 := by
  by_contra! h
  exact h₂ ⟨⟨lt_of_le_of_ne h₁.1.1 h.1.symm, lt_of_le_of_ne h₁.1.2 h.2.1⟩,
    ⟨lt_of_le_of_ne h₁.2.1 h.2.2.1.symm, lt_of_le_of_ne h₁.2.2 h.2.2.2⟩⟩
private lemma p235 (f : Polynomial ℝ) (d : ℕ) (h : f.natDegree ≤ d)
    {α : Type*} [DecidableEq α] (p : ℝ → α) : (f.roots.toFinset.image p).card ≤ d :=
  Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans h))
theorem p259 (F : RealBiv) (hF : F ≠ 0) :
    ∃ B : Finset ℝ, ∀ x ∉ B, F.map (Polynomial.evalRingHom x) ≠ 0 := by
  classical
  refine ⟨F.leadingCoeff.roots.toFinset, fun x hx hzero => ?_⟩
  apply hx
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hF)).mpr
  have h := congrArg (fun q : Polynomial ℝ => q.coeff F.natDegree) hzero
  simpa [Polynomial.coeff_map, Polynomial.coeff_natDegree] using h
theorem p362 {ι : Type*} [Fintype ι]
    (F : RealBiv) (d k : ℕ)
    (hFx : F.natDegree ≤ d) (hFy : (Polynomial.Bivariate.swap F).natDegree ≤ d)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, F.map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ p43 (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ p33 (lower i) (upper i) →
      p ∈ p33 (lower j) (upper j) → i = j)
    (hcrit : ∀ A : Finset (ℝ × ℝ), (∀ p ∈ A, F.evalEval p.1 p.2 = 0 ∧
      F.derivative.evalEval p.1 p.2 = 0) → A.card ≤ k)
    (hhit : ∀ i, ∃ p ∈ p43 (lower i) (upper i), F.evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * d * (cutsX.card + cutsY.card) + k := by
  classical
  let V (x : ℝ) := ((F.map (Polynomial.evalRingHom x)).roots.toFinset).image (fun y => (x, y))
  let H (y : ℝ) := (((Polynomial.Bivariate.swap F).map (Polynomial.evalRingHom y)).roots.toFinset).image
    (fun x => (x, y))
  let B := (cutsX.biUnion V) ∪ (cutsY.biUnion H)
  have hv (x : ℝ) : (V x).card ≤ d :=
    p235 _ _ (Polynomial.natDegree_map_le.trans hFx) _
  have hh (y : ℝ) : (H y).card ≤ d :=
    p235 _ _ (Polynomial.natDegree_map_le.trans hFy) _
  have hbnd : B.card ≤ d * (cutsX.card + cutsY.card) := by
    calc
      _ ≤ (cutsX.biUnion V).card + (cutsY.biUnion H).card := Finset.card_union_le _ _
      _ ≤ (∑ x ∈ cutsX, (V x).card) + ∑ y ∈ cutsY, (H y).card :=
        Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
      _ ≤ (∑ _x ∈ cutsX, d) + ∑ _y ∈ cutsY, d :=
        Nat.add_le_add (Finset.sum_le_sum (fun x _ => hv x)) (Finset.sum_le_sum (fun y _ => hh y))
      _ = _ := by simp [Nat.mul_add, Nat.mul_comm]
  have memV (p : ℝ × ℝ) (hp : p.1 ∈ cutsX) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p.1, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.2, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hX _ hp)).mpr ?_), rfl⟩
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom] using hz
  have memH (p : ℝ × ℝ) (hp : p.2 ∈ cutsY) (hz : F.evalEval p.1 p.2 = 0) : p ∈ B := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p.2, hp, ?_⟩)
    refine Finset.mem_image.mpr ⟨p.1, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hY _ hp)).mpr ?_), rfl⟩
    have he := Polynomial.Bivariate.aevalAeval_swap (R := ℝ) p.2 p.1 F
    rw [Polynomial.coe_aevalAeval_eq_evalEval, Polynomial.coe_aevalAeval_eq_evalEval] at he
    simpa only [Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval₂_evalRingHom, he] using hz
  have hw (i : ι) : ∃ p ∈ p43 (lower i) (upper i), F.evalEval p.1 p.2 = 0 ∧
      (p ∉ p33 (lower i) (upper i) ∨ F.derivative.evalEval p.1 p.2 = 0) :=
    p530 F (hhit i)
  choose z hzclosed hzF hzclass using hw
  let inside (i : ι) := z i ∈ p33 (lower i) (upper i)
  let A := (Finset.univ : Finset ι).filter inside
  let D := (Finset.univ : Finset ι).filter (fun i => ¬ inside i)
  have hzB (i) (hi : i ∈ D) : z i ∈ B := by
    have h := (Finset.mem_filter.mp hi).2
    obtain ⟨lx, ux, ly, uy⟩ := hcuts i
    rcases p342 (hzclosed i) h with h | h | h | h
    · exact memV _ (h.symm ▸ lx) (hzF i)
    · exact memV _ (h.symm ▸ ux) (hzF i)
    · exact memH _ (h.symm ▸ ly) (hzF i)
    · exact memH _ (h.symm ▸ uy) (hzF i)
  have hD : D.card ≤ 4 * B.card := by
    rw [Finset.card_eq_sum_card_fiberwise hzB]
    refine (Finset.sum_le_sum (g := fun _ => 4) (fun p _ => ?_)).trans (by simp [Nat.mul_comm])
    refine (Finset.card_le_card (t := Finset.univ.filter
      (fun i => p ∈ p43 (lower i) (upper i))) ?_).trans (hclosed p)
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2 ▸ hzclosed i⟩
  have hinj : Set.InjOn z (A : Set ι) := by
    intro i hi j hj he
    exact hopen (Finset.mem_filter.mp hi).2
      (he.symm ▸ (Finset.mem_filter.mp hj).2)
  have hA : A.card ≤ k := by
    rw [← Finset.card_image_of_injOn hinj]
    refine hcrit _ (fun p hp => ?_)
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hzF i, (hzclass i).resolve_left (not_not.mpr (Finset.mem_filter.mp hi).2)⟩
  rw [← Finset.card_univ, ← Finset.card_filter_add_card_filter_not (p := inside)]
  calc
    A.card + D.card ≤ k + 4 * B.card := Nat.add_le_add hA hD
    _ ≤ _ := by
      calc
        _ ≤ k + 4 * (d * (cutsX.card + cutsY.card)) := Nat.add_le_add_left (Nat.mul_le_mul_left 4 hbnd) k
        _ = _ := by ring
private lemma p555 {K : Type*} [Field K]
    {F : MvPolynomial (Fin 2) K} (i : Fin 2) (h : MvPolynomial.pderiv i F ≠ 0) :
    (MvPolynomial.pderiv i F).totalDegree < F.totalDegree := by
  have hstep (m : Fin 2 →₀ ℕ) (hm : m ∈ (MvPolynomial.pderiv i F).support) :
      m.sum (fun _ e => e) + 1 ≤ F.totalDegree := by
    have hm' := MvPolynomial.mem_support_iff.mp hm
    rw [MvPolynomial.coeff_pderiv] at hm'
    have hmF : m + Finsupp.single i 1 ∈ F.support :=
      MvPolynomial.mem_support_iff.mpr (fun hzero => hm' (by rw [hzero, zero_mul]))
    have hsum : (m + Finsupp.single i 1).sum (fun _ e => e) =
        m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
      simp
    exact hsum ▸ MvPolynomial.le_totalDegree hmF
  obtain ⟨m, hm⟩ : (MvPolynomial.pderiv i F).support.Nonempty := by simpa using h
  have hpos := hstep m hm
  have hd : (MvPolynomial.pderiv i F).totalDegree ≤ F.totalDegree - 1 := by
    apply Finset.sup_le_iff.mpr
    intro n hn
    have hbound := hstep n hn
    omega
  omega
theorem p361 (F : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (A : Finset (ℝ × ℝ))
    (hA : ∀ p ∈ A, (bivariate F).evalEval p.1 p.2 = 0 ∧
      (bivariate F).derivative.evalEval p.1 p.2 = 0) :
    A.card ≤ 2 * F.totalDegree ^ 2 := by
  let D := MvPolynomial.pderiv 1 F
  have hd := p555 1 hD
  have hndvd : ¬ F ∣ D := fun h =>
    (not_le_of_gt hd) (MvPolynomial.totalDegree_le_of_dvd_of_isDomain h hD)
  have he : D = p27.symm (bivariate F).derivative := by
    simpa [D, bivariate, p27] using
      Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
  have hbiv : bivariate D = (bivariate F).derivative := by
    rw [he]
    exact AlgEquiv.apply_symm_apply _ _
  let φ (p : ℝ × ℝ) : Fin 2 → ℝ := ![p.1, p.2]
  have hi : Function.Injective φ := by
    intro p q hpq
    exact Prod.ext (congrFun hpq 0) (congrFun hpq 1)
  have hz (p) (hp : p ∈ A) : MvPolynomial.eval (φ p) F = 0 ∧ MvPolynomial.eval (φ p) D = 0 := by
    change MvPolynomial.eval ![p.1, p.2] F = 0 ∧ MvPolynomial.eval ![p.1, p.2] D = 0
    simp only [← p46, hbiv]
    exact hA p hp
  by_cases hpos : 0 < D.totalDegree
  · have h := p358 hF hndvd hpos (A.image φ) (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact hz q hq)
    rw [Finset.card_image_of_injective _ hi] at h
    exact h.trans (by simpa only [pow_two, Nat.mul_assoc] using
      Nat.mul_le_mul_left (2 * F.totalDegree) hd.le)
  · have hconst : D = MvPolynomial.C (D.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_not_pos hpos)
    have hzero : A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      have h := (hz p hp).2
      nth_rewrite 1 [hconst] at h
      rw [MvPolynomial.eval_C] at h
      exact hD (hconst.trans (by simp [h]))
    simp [hzero]
theorem p363 {ι : Type*} [Fintype ι]
    (F : MvPolynomial (Fin 2) ℝ) (hf : Irreducible F) (hD : MvPolynomial.pderiv 1 F ≠ 0)
    (cutsX cutsY : Finset ℝ) (lower upper : ι → ℝ × ℝ)
    (hX : ∀ x ∈ cutsX, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ y ∈ cutsY, (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom y) ≠ 0)
    (hcuts : ∀ i, (lower i).1 ∈ cutsX ∧ (upper i).1 ∈ cutsX ∧
      (lower i).2 ∈ cutsY ∧ (upper i).2 ∈ cutsY)
    (hclosed : ∀ p, ((Finset.univ : Finset ι).filter
      (fun i => p ∈ p43 (lower i) (upper i))).card ≤ 4)
    (hopen : ∀ {p i j}, p ∈ p33 (lower i) (upper i) →
      p ∈ p33 (lower j) (upper j) → i = j)
    (hhit : ∀ i, ∃ p ∈ p43 (lower i) (upper i), (bivariate F).evalEval p.1 p.2 = 0) :
    Fintype.card ι ≤ 4 * F.totalDegree * (cutsX.card + cutsY.card) + 2 * F.totalDegree ^ 2 := by
  have hy : (Polynomial.Bivariate.swap (bivariate F)).natDegree ≤ F.totalDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    ext i
    rw [p220, Polynomial.coeff_zero]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((p62 F i).trans_lt hj)
  exact p362 _ _ _ (p183 F) hy
    cutsX cutsY lower upper hX hY hcuts hclosed hopen
    (p361 F hf hD) hhit
end Erdos101Incidence
namespace Erdos101Incidence
open scoped BigOperators Classical
open Finset
variable {α β κ : Type*}
theorem p198 (s : Finset α) (f : α → ℝ) :
    (∑ a ∈ s, f a) ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, (f a) ^ 2 := by
  simpa using (Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f)
theorem p401 (s : Finset α) (row : α → Finset β) (d : ℕ)
    (hfiber : ∀ b, (s.filter (fun a => b ∈ row a)).card ≤ d) :
    let E := s.sigma (fun a => row a ×ˢ row a)
    let Q := E.image Sigma.snd
    (∑ a ∈ s, (row a).card) ^ 2 ≤ s.card * d * Q.card := by
  classical
  let E : Finset (Σ _ : α, β × β) := s.sigma (fun a => row a ×ˢ row a)
  let Q := E.image Sigma.snd
  change (∑ a ∈ s, (row a).card) ^ 2 ≤ s.card * d * Q.card
  have hE : E.card = ∑ a ∈ s, (row a).card ^ 2 := by
    simp [E, Finset.card_sigma, Finset.card_product, pow_two]
  have hf (b : β × β) : (E.filter (fun t => t.2 = b)).card ≤ d := by
    refine (Finset.card_le_card_of_injOn (fun t : Σ _ : α, β × β => t.1) ?_ ?_).trans
      (hfiber b.1)
    · intro t ht
      obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
      obtain ⟨ha, hrow⟩ := Finset.mem_sigma.mp ht
      exact Finset.mem_filter.mpr ⟨ha, he ▸ (Finset.mem_product.mp hrow).1⟩
    · intro t ht r hr he
      exact Sigma.ext he (heq_of_eq ((Finset.mem_filter.mp ht).2.trans
        (Finset.mem_filter.mp hr).2.symm))
  have hQ : E.card ≤ d * Q.card := by
    rw [Finset.card_eq_sum_card_fiberwise
      (fun t ht => Finset.mem_image_of_mem (f := Sigma.snd) ht)]
    simpa [Nat.mul_comm] using (Finset.sum_le_sum (s := Q) (fun b _ => hf b))
  have hcs := p198 s (fun a => ((row a).card : ℝ))
  have hnat : (∑ a ∈ s, (row a).card) ^ 2 ≤
      s.card * ∑ a ∈ s, (row a).card ^ 2 := by
    exact_mod_cast hcs
  rw [← hE] at hnat
  exact hnat.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left s.card hQ)
theorem p507 (P : Finset α) (Q : Finset β) (row : β → Finset α)
    (bad : α → Finset α) (μ a : ℕ)
    (hrow : ∀ b ∈ Q, row b ⊆ P) (hbad : ∀ x ∈ P, (bad x).card ≤ a)
    (hgood : ∀ x ∈ P, ∀ y ∈ P, y ∉ bad x →
      (Q.filter (fun b => x ∈ row b ∧ y ∈ row b)).card ≤ μ) :
    (∑ b ∈ Q, (row b).card ^ 2) ≤ a * (∑ b ∈ Q, (row b).card) + μ * P.card ^ 2 := by
  classical
  let E : Finset (Σ _ : β, α × α) := Q.sigma (fun b => row b ×ˢ row b)
  let Ebad := E.filter (fun t => t.2.2 ∈ bad t.2.1)
  let Egood := E.filter (fun t => t.2.2 ∉ bad t.2.1)
  have he : E.card = ∑ b ∈ Q, (row b).card ^ 2 := by
    simp [E, Finset.card_sigma, Finset.card_product, pow_two]
  have hbad_fiber (b : β) (hb : b ∈ Q) :
      (Ebad.filter (fun t => t.1 = b)).card ≤ (row b).card * a := by
    let B := (row b).sigma bad
    have hmap : (Ebad.filter (fun t => t.1 = b)).card ≤ B.card := by
      apply Finset.card_le_card_of_injOn (fun t : Σ _ : β, α × α => ⟨t.2.1, t.2.2⟩)
      · intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        obtain ⟨ht, hbad⟩ := Finset.mem_filter.mp ht
        have hfirst := (Finset.mem_product.mp (Finset.mem_sigma.mp ht).2).1
        exact Finset.mem_sigma.mpr ⟨heq ▸ hfirst, hbad⟩
      · intro t ht r hr heq
        have htr := (Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hr).2.symm
        have hfst : t.2.1 = r.2.1 := congrArg Sigma.fst heq
        have hsnd : t.2.2 = r.2.2 := congrArg Sigma.snd heq
        exact Sigma.ext htr (heq_of_eq (Prod.ext hfst hsnd))
    refine hmap.trans ?_
    rw [Finset.card_sigma]
    simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
      (Finset.sum_le_sum (s := row b) (fun x hx => hbad x (hrow b hb hx)))
  have hb : Ebad.card ≤ a * ∑ b ∈ Q, (row b).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.fst)
      (fun _ ht => (Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1).1)]
    simpa only [Finset.sum_mul, Nat.mul_comm a] using
      (Finset.sum_le_sum (s := Q) hbad_fiber)
  have hgood_fiber (p : α × α) (hp : p ∈ P ×ˢ P) :
      (Egood.filter (fun t => t.2 = p)).card ≤ μ := by
    by_cases hgood' : p.2 ∈ bad p.1
    · have hzero : Egood.filter (fun t => t.2 = p) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        exact (Finset.mem_filter.mp ht).2 (heq.symm ▸ hgood')
      simp [hzero]
    · obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      refine (Finset.card_le_card_of_injOn (fun t : Σ _ : β, α × α => t.1) ?_ ?_).trans
        (hgood p.1 hx p.2 hy hgood')
      · intro t ht
        obtain ⟨ht, heq⟩ := Finset.mem_filter.mp ht
        obtain ⟨hb, hp⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1
        exact Finset.mem_filter.mpr ⟨hb, heq ▸ Finset.mem_product.mp hp⟩
      · intro t ht r hr htr
        exact Sigma.ext htr (heq_of_eq
          ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hr).2.symm))
  have hg : Egood.card ≤ μ * P.card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Sigma.snd) (t := P ×ˢ P) (s := Egood) (by
      intro t ht
      obtain ⟨hb, hp⟩ := Finset.mem_sigma.mp (Finset.mem_filter.mp ht).1
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
      exact Finset.mem_product.mpr ⟨hrow _ hb hx, hrow _ hb hy⟩)]
    simpa [Finset.card_product, pow_two, Nat.mul_comm μ] using
      (Finset.sum_le_sum (s := P ×ˢ P) hgood_fiber)
  rw [← he, ← Finset.card_filter_add_card_filter_not (p := fun t => t.2.2 ∈ bad t.2.1)]
  exact Nat.add_le_add hb hg
theorem p487 {m a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : m ^ 2 ≤ a * m + b) :
    m ≤ a + Real.sqrt b := by
  by_contra! hbad
  have hd : Real.sqrt b < m - a := by linarith
  have hm : 0 ≤ m - a := (Real.sqrt_nonneg b).trans hd.le
  have hsq : b < (m - a) ^ 2 := by
    rw [← Real.sq_sqrt hb]
    exact pow_lt_pow_left₀ hd (Real.sqrt_nonneg _) (by decide)
  nlinarith [mul_nonneg ha hm]
theorem p365 (q : Finset β) (f : β → ℝ) (a B : ℝ)
    (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hpair : ∑ b ∈ q, (f b) ^ 2 ≤ a * (∑ b ∈ q, f b) + B) :
    (∑ b ∈ q, f b) ≤ a * q.card + Real.sqrt (B * q.card) := by
  apply p487 (by positivity) (by positivity)
  calc
    _ ≤ (q.card : ℝ) * ∑ b ∈ q, (f b) ^ 2 := p198 q f
    _ ≤ (q.card : ℝ) * (a * (∑ b ∈ q, f b) + B) :=
      mul_le_mul_of_nonneg_left hpair (by positivity)
    _ = _ := by ring
theorem p478 (cells : Finset κ) (m q : κ → ℝ) (a b : ℝ)
    (hq : ∀ c ∈ cells, 0 ≤ q c) (hb : 0 ≤ b)
    (hcell : ∀ c ∈ cells, m c ≤ a * q c + b * Real.sqrt (q c)) :
    (∑ c ∈ cells, m c) ≤
      a * (∑ c ∈ cells, q c) + b * Real.sqrt ((cells.card : ℝ) * ∑ c ∈ cells, q c) := by
  have hsqrt : (∑ c ∈ cells, Real.sqrt (q c)) ≤
      Real.sqrt ((cells.card : ℝ) * ∑ c ∈ cells, q c) := by
    apply Real.le_sqrt_of_sq_le
    have heq : (∑ c ∈ cells, Real.sqrt (q c) ^ 2) = ∑ c ∈ cells, q c :=
      Finset.sum_congr rfl (fun c hc => Real.sq_sqrt (hq c hc))
    rw [← heq]
    exact p198 cells (fun c => Real.sqrt (q c))
  calc
    _ ≤ ∑ c ∈ cells, (a * q c + b * Real.sqrt (q c)) := Finset.sum_le_sum hcell
    _ = a * (∑ c ∈ cells, q c) + b * (∑ c ∈ cells, Real.sqrt (q c)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hsqrt hb) _
theorem p418 (A B ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ Q : ℝ,
      (∀ s : ℕ, 1 ≤ s → s ≤ n →
        Q ≤ A * s * (n : ℝ) ^ 2 + B * (n : ℝ) ^ 3 / Real.sqrt s) →
      Q ≤ ε * (n : ℝ) ^ 3 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (2 * B / ε))
  have hk₁ : (1 : ℝ) < k := (le_max_left ..).trans_lt hk
  have hk₀ : (0 : ℝ) < k := zero_lt_one.trans hk₁
  let s := k ^ 2
  have hs₁ : 1 ≤ s := by
    have hk' : 1 ≤ k := by exact_mod_cast hk₁.le
    simpa only [s, one_pow] using Nat.pow_le_pow_left hk' 2
  have hsqrt : Real.sqrt (s : ℝ) = k := by
    simp only [s, Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg k)]
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * A * s / ε)
  refine ⟨max s m, ?_⟩
  intro n hn Q hQ
  have hsn : s ≤ n := (le_max_left ..).trans hn
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast (le_max_right s m).trans hn
  have hB : B / (k : ℝ) ≤ ε / 2 := by
    apply (div_le_iff₀ hk₀).mpr
    have h := (div_lt_iff₀ hε).mp ((le_max_right (1 : ℝ) _).trans_lt hk)
    linarith
  have hA : A * (s : ℝ) ≤ ε / 2 * n := by
    have h := (div_lt_iff₀ hε).mp hm
    linarith [mul_le_mul_of_nonneg_right hmn hε.le]
  calc
    Q ≤ A * s * (n : ℝ)^2 + B * (n : ℝ)^3 / Real.sqrt s := hQ s hs₁ hsn
    _ = (A * s) * (n : ℝ)^2 + (B / (k : ℝ)) * (n : ℝ)^3 := by rw [hsqrt]; ring
    _ ≤ (ε / 2 * n) * (n : ℝ)^2 + (ε / 2) * (n : ℝ)^3 :=
      add_le_add (mul_le_mul_of_nonneg_right hA (by positivity))
        (mul_le_mul_of_nonneg_right hB (by positivity))
    _ = _ := by ring
theorem p419 (d A B ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ M Q : ℝ, M ^ 2 ≤ d * n * Q →
      (∀ s : ℕ, 1 ≤ s → s ≤ n →
        Q ≤ A * s * (n : ℝ) ^ 2 + B * (n : ℝ) ^ 3 / Real.sqrt s) →
      M ≤ ε * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := p418 A B (ε ^ 2 / d) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn M Q hMQ hQ
  have hsq : M ^ 2 ≤ (ε * (n : ℝ) ^ 2) ^ 2 := by
    calc
      _ ≤ d * n * Q := hMQ
      _ ≤ d * n * (ε ^ 2 / d * (n : ℝ) ^ 3) :=
        mul_le_mul_of_nonneg_left (hN n hn Q hQ) (by positivity)
      _ = _ := by field_simp
  simpa only [Real.sqrt_sq (by positivity : 0 ≤ ε * (n : ℝ) ^ 2)] using
    Real.le_sqrt_of_sq_le hsq
end Erdos101Incidence
namespace Erdos101.Hypergraph
open Finset SimpleGraph
variable {α : Type*} [Fintype α] [DecidableEq α]
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Finset SimpleGraph
open scoped Classical
variable {A B C P : Type*}
variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq P]
variable [Fintype A] [Fintype B] [Fintype C]
def p16 (T : Finset (A × B × C)) (D : ℕ) : Prop :=
  (∀ a b, (T.filter fun t => t.1 = a ∧ t.2.1 = b).card ≤ D) ∧
  (∀ a c, (T.filter fun t => t.1 = a ∧ t.2.2 = c).card ≤ D) ∧
  (∀ b c, (T.filter fun t => t.2.1 = b ∧ t.2.2 = c).card ≤ D)
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Finset
open scoped Classical
abbrev Point := Fin 2 → ℂ
def Proper (p q r : Point) : Prop :=
  p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ r ∈ line[ℂ, p, q]
theorem Proper.rotate {p q r : Point} (h : Proper p q r) : Proper q r p := by
  obtain ⟨hpq, hpr, hqr, hr⟩ := h
  have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (right_mem_affineSpan_pair (k := ℂ) p q) hr hqr
  exact ⟨hqr, hpq.symm, hpr.symm, hline ▸ left_mem_affineSpan_pair (k := ℂ) p q⟩
theorem Proper.swapLast {p q r : Point} (h : Proper p q r) : Proper p r q := by
  obtain ⟨hpq, hpr, hqr, hr⟩ := h
  have hline := affineSpan_pair_eq_of_mem_of_mem_of_ne
    (left_mem_affineSpan_pair (k := ℂ) p q) hr hpr
  exact ⟨hpr, hpq, hqr.symm, hline ▸ right_mem_affineSpan_pair (k := ℂ) p q⟩
noncomputable def p40 (U V W : Finset Point) : Finset (U × V × W) :=
  univ.filter fun t => Proper t.1 t.2.1 t.2.2
theorem p54 {U V W : Finset Point} {t : U × V × W} :
    t ∈ p40 U V W ↔ Proper t.1 t.2.1 t.2.2 := by
  simp [p40]
theorem p216 (U V W : Finset Point) :
    (p40 U V W).card =
      ((U ×ˢ (V ×ˢ W)).filter fun t => Proper t.1 t.2.1 t.2.2).card := by
  let f (t : U × V × W) : Point × Point × Point := (t.1, t.2.1, t.2.2)
  have hf : Function.Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Prod.ext
      (Subtype.ext (congrArg (fun t => t.2.1) h)) (Subtype.ext (congrArg (fun t => t.2.2) h)))
  have himage : (p40 U V W).image f =
      (U ×ˢ (V ×ˢ W)).filter (fun t => Proper t.1 t.2.1 t.2.2) := by
    ext t
    constructor
    · rintro ht
      obtain ⟨⟨a, b, c⟩, htr, rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨mem_product.mpr ⟨a.2, mem_product.mpr ⟨b.2, c.2⟩⟩,
        p54.mp htr⟩
    · rintro ht
      obtain ⟨⟨ha, hbc⟩, hz⟩ := (mem_filter.mp ht).imp_left mem_product.mp
      obtain ⟨hb, hc⟩ := mem_product.mp hbc
      exact mem_image.mpr ⟨(⟨t.1, ha⟩, ⟨t.2.1, hb⟩, ⟨t.2.2, hc⟩),
        p54.mpr hz, rfl⟩
  rw [← himage, card_image_of_injective _ hf]
def LineBound (U : Finset Point) (d : ℕ) : Prop :=
  ∀ p q : Point, p ≠ q → (U.filter fun r => r ∈ line[ℂ, p, q]).card ≤ d
theorem p308 {U V W : Finset Point} {d : ℕ}
    (hU : LineBound U d) (hV : LineBound V d) (hW : LineBound W d) :
    p16 (p40 U V W) d := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    by_cases hab : (a : Point) = b
    · have he : ((p40 U V W).filter fun t => t.1 = a ∧ t.2.1 = b) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        have h := (p54.mp htr).1
        exact h (by simpa only [h₁, h₂] using hab)
      simp [he]
    · refine le_trans ?_ (hW a b hab)
      apply card_le_card_of_injOn (fun t : U × V × W => (t.2.2 : Point))
      · intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨t.2.2.2, by
          simpa only [h₁, h₂] using (p54.mp htr).2.2.2⟩
      · intro t ht t' ht' he
        obtain ⟨_, rfl, rfl⟩ := mem_filter.mp ht
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ht'
        exact Prod.ext h₁.symm (Prod.ext h₂.symm (Subtype.ext he))
  · intro a c
    by_cases hac : (a : Point) = c
    · have he : ((p40 U V W).filter fun t => t.1 = a ∧ t.2.2 = c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        have h := (p54.mp htr).2.1
        exact h (by simpa only [h₁, h₂] using hac)
      simp [he]
    · refine le_trans ?_ (hV a c hac)
      apply card_le_card_of_injOn (fun t : U × V × W => (t.2.1 : Point))
      · intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨t.2.1.2, by
          simpa only [h₁, h₂] using (p54.mp htr).swapLast.2.2.2⟩
      · intro t ht t' ht' he
        obtain ⟨_, rfl, rfl⟩ := mem_filter.mp ht
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ht'
        exact Prod.ext h₁.symm (Prod.ext (Subtype.ext he) h₂.symm)
  · intro b c
    by_cases hbc : (b : Point) = c
    · have he : ((p40 U V W).filter fun t => t.2.1 = b ∧ t.2.2 = c) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        have h := (p54.mp htr).2.2.1
        exact h (by simpa only [h₁, h₂] using hbc)
      simp [he]
    · refine le_trans ?_ (hU b c hbc)
      apply card_le_card_of_injOn (fun t : U × V × W => (t.1 : Point))
      · intro t ht
        obtain ⟨htr, h₁, h₂⟩ := mem_filter.mp ht
        exact mem_filter.mpr ⟨t.1.2, by
          simpa only [h₁, h₂] using (p54.mp htr).rotate.2.2.2⟩
      · intro t ht t' ht' he
        obtain ⟨_, rfl, rfl⟩ := mem_filter.mp ht
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ht'
        exact Prod.ext (Subtype.ext he) (Prod.ext h₁.symm h₂.symm)
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open Polynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
theorem p250 {f g : Polynomial (K[X])}
    (hdeg : f.natDegree ≠ 0 ∨ g.natDegree ≠ 0) {x y : K}
    (hf : f.evalEval x y = 0) (hg : g.evalEval x y = 0) :
    (f.resultant g).eval x = 0 := by
  obtain ⟨u, v, _, _, h⟩ := exists_mul_add_mul_eq_C_resultant f g le_rfl le_rfl hdeg
  have h' := congrArg (evalEval x y) h
  simpa only [evalEval_add, evalEval_mul, hf, hg, zero_mul, add_zero, evalEval_C] using h'.symm
theorem p101 {f g : Polynomial (K[X])} {D m n : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (f.resultant g m n).natDegree ≤ (m + n) * D := by
  have hb (i j : Fin (m + n)) : (f.sylvester g m n i j).natDegree ≤ D := by
    induction j using Fin.addCases <;>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left, Fin.addCases_right] <;>
      split_ifs <;> first | exact hf _ | exact hg _ | simp
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hterm := natDegree_prod_le (univ : Finset (Fin (m + n)))
    (fun i => f.sylvester g m n (σ i) i)
  have hsum : (∑ i : Fin (m + n), (f.sylvester g m n (σ i) i).natDegree) ≤ (m + n) * D := by
    calc
      _ ≤ ∑ _i : Fin (m + n), D := sum_le_sum fun i _ => hb (σ i) i
      _ = _ := by simp
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul] using hterm.trans hsum
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg] using hterm.trans hsum
theorem p500 {f g : Polynomial (K[X])} {m n : ℕ}
    (hf : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ m)
    (hg : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ n) :
    (f.resultant g m n).natDegree ≤ m * n := by
  let w (j : Fin (m + n)) : ℕ := if (j : ℕ) < m then n else 0
  have hentry (i j : Fin (m + n)) (hne : f.sylvester g m n i j ≠ 0) :
      (f.sylvester g m n i j).natDegree + (i : ℕ) ≤ (j : ℕ) + w j := by
    induction j using Fin.addCases with
    | left j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left] at hne ⊢
      have hj : (j : ℕ) < m := j.isLt
      simp only [w, Fin.val_castAdd, if_pos hj]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hg ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
    | right j =>
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right] at hne ⊢
      have hj : ¬ m + (j : ℕ) < m := by omega
      simp only [w, Fin.val_natAdd, if_neg hj, add_zero]
      split_ifs at hne ⊢ with h
      · have hi : (j : ℕ) ≤ i := h.1
        have hd := hf ((i : ℕ) - j) hne
        omega
      · exact (hne rfl).elim
  have hweight : (∑ j, w j) = m * n := by
    rw [Fin.sum_univ_add]
    have hw₁ (j : Fin m) : w (j.castAdd n) = n := by simp [w, j.isLt]
    have hw₂ (j : Fin n) : w (j.natAdd m) = 0 := by
      have h : ¬ m + (j : ℕ) < m := by omega
      simp [w, h]
    simp [hw₁, hw₂]
  rw [resultant, Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  let a (j : Fin (m + n)) : K[X] := f.sylvester g m n (σ j) j
  have hprod : (∏ j, a j).natDegree ≤ m * n := by
    by_cases hz : ∃ j, a j = 0
    · obtain ⟨j, h⟩ := hz
      rw [Finset.prod_eq_zero (mem_univ j) h, natDegree_zero]
      exact Nat.zero_le _
    · push Not at hz
      apply (natDegree_prod_le _ a).trans
      have hsum := sum_le_sum (s := (univ : Finset (Fin (m + n))))
        (fun j _ => hentry (σ j) j (hz j))
      simp only [sum_add_distrib, hweight, Equiv.sum_comp σ (fun j : Fin (m + n) => (j : ℕ))] at hsum
      exact Nat.le_of_add_le_add_right (hsum.trans_eq (Nat.add_comm _ _))
  obtain hs | hs := Int.units_eq_one_or (Equiv.Perm.sign σ)
  · simpa only [hs, one_smul, a] using hprod
  · simpa only [hs, Units.neg_smul, one_smul, natDegree_neg, a] using hprod
theorem p315 {f g : Polynomial (K[X])}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g) :
    f.resultant g ≠ 0 := by
  let a := algebraMap K[X] (FractionRing K[X])
  have hA : Function.Injective a := IsFractionRing.injective _ _
  have hfi' : Irreducible (f.map a) := (hf.irreducible_iff_irreducible_map_fraction_map).mp hfi
  have hgi' : Irreducible (g.map a) := (hg.irreducible_iff_irreducible_map_fraction_map).mp hgi
  have hc : IsCoprime (f.map a) (g.map a) := hfi'.coprime_iff_not_dvd.mpr fun hd => by
    have he := eq_of_monic_of_associated (hf.map a) (hg.map a) (hfi'.associated_of_dvd hgi' hd)
    exact hne (Polynomial.map_injective _ hA he)
  have hn := resultant_ne_zero _ _ hc
  rw [hf.natDegree_map, hg.natDegree_map] at hn
  intro hz
  apply hn
  simp [hz]
theorem p346 {f g : Polynomial (K[X])} {S : Finset (K × K)}
    (hf : f.Monic) (hg : g.Monic) (hfi : Irreducible f) (hgi : Irreducible g) (hne : f ≠ g)
    (hfc : ∀ i, f.coeff i ≠ 0 → (f.coeff i).natDegree + i ≤ f.natDegree)
    (hgc : ∀ i, g.coeff i ≠ 0 → (g.coeff i).natDegree + i ≤ g.natDegree)
    (hS : ∀ p ∈ S, f.evalEval p.1 p.2 = 0 ∧ g.evalEval p.1 p.2 = 0)
    (hinj : Set.InjOn Prod.fst (S : Set (K × K))) :
    S.card ≤ f.natDegree * g.natDegree := by
  have hn : f.natDegree ≠ 0 := fun h => hfi.not_isUnit (by simp [eq_one_of_monic_natDegree_zero hf h])
  have hR := p315 hf hg hfi hgi hne
  have hi : S.image Prod.fst ⊆ (f.resultant g).roots.toFinset := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨hfz, hgz⟩ := hS p hp
    exact Multiset.mem_toFinset.mpr ((mem_roots hR).mpr
      (p250 (Or.inl hn) hfz hgz))
  calc
    S.card = (S.image Prod.fst).card := (card_image_of_injOn hinj).symm
    _ ≤ (f.resultant g).roots.toFinset.card := card_le_card hi
    _ ≤ (f.resultant g).natDegree := (Multiset.toFinset_card_le _).trans (card_roots' _)
    _ ≤ _ := p500 hfc hgc
end Erdos101.Hypergraph
namespace Erdos101.Hypergraph
open MvPolynomial Finset
open scoped Classical
variable {K : Type*} [Field K]
private abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 2) K
private noncomputable def shearHom (t : K) : Plane K →ₐ[K] Plane K :=
  aeval ![X 0, X 1 + C t * X 0]
noncomputable def planeShear (t : K) : Plane K ≃ₐ[K] Plane K :=
  AlgEquiv.ofAlgHom (shearHom t) (shearHom (-t))
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
    (by ext i; fin_cases i <;> simp [shearHom, add_assoc])
private theorem p303 (t : K) (p : Plane K) : planeShear t p = shearHom t p := rfl
theorem p248 (t u v : K) (p : Plane K) :
    eval ![v, u] (planeShear t p) = eval ![v, u + t * v] p := by
  have h : (aeval ![v, u]).comp (shearHom t) = (aeval ![v, u + t * v] :
      Plane K →ₐ[K] K) := by
    ext i
    fin_cases i <;> simp [shearHom]
  exact DFunLike.congr_fun h p
private theorem degree_two (m : Fin 2 →₀ ℕ) : m.degree = m 0 + m 1 := by
  simp [Finsupp.degree_eq_sum, Fin.sum_univ_two]
theorem p202 (t : K) (p : Plane K) :
    (planeShear t p).totalDegree ≤ p.totalDegree := by
  let a : Plane K := X 1 + C t * X 0
  have ha : a.totalDegree ≤ 1 :=
    (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans (by simp)))
  rw [p303]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  change (aeval ![X 0, a] (monomial m (p.coeff m))).totalDegree ≤ _
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change (C (p.coeff m) * (X 0 ^ m 0 * a ^ m 1)).totalDegree ≤ _
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  refine (totalDegree_mul _ _).trans ?_
  have h₁ : ((X (R := K) (0 : Fin 2)) ^ m 0).totalDegree ≤ m 0 := by simp
  have h₂ : (a ^ m 1).totalDegree ≤ m 1 :=
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m 1) ha)
  exact (add_le_add h₁ h₂).trans (by
    rw [← degree_two, Finsupp.degree_apply]
    exact le_totalDegree hm)
noncomputable def p10 (K : Type*) [Field K] :
    Plane K ≃ₐ[K] Polynomial (Polynomial K) :=
  (finSuccEquiv K 1).trans (Polynomial.mapAlgEquiv (uniqueAlgEquiv K (Fin 1)))
@[simp] private theorem p580 :
    p10 K (X 0) = Polynomial.X := by
  simp [p10, finSuccEquiv_X_zero]
@[simp] private theorem p579 :
    p10 K (X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map (uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom
    (finSuccEquiv K 1 (X ((0 : Fin 1).succ))) = _
  rw [finSuccEquiv_X_succ, Polynomial.map_C]
  simp [uniqueAlgEquiv]
@[simp] private theorem p578 (c : K) :
    p10 K (C c) = Polynomial.C (Polynomial.C c) := by
  simpa only [MvPolynomial.algebraMap_eq, Polynomial.coe_algebraMap_eq_CC] using
    (p10 K).commutes c
private theorem p253 (u v : K) (p : Plane K) :
    (p10 K p).evalEval u v = eval ![v, u] p := by
  have h : (Polynomial.aevalAeval u v).comp (p10 K).toAlgHom =
      (aeval ![v, u] : Plane K →ₐ[K] K) := by
    ext i
    fin_cases i
    · change Polynomial.aevalAeval u v (p10 K (X 0)) = aeval ![v, u] (X 0)
      simp
    · change Polynomial.aevalAeval u v (p10 K (X 1)) = aeval ![v, u] (X 1)
      simp
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Polynomial.coe_aevalAeval_eq_evalEval,
    aeval_eq_eval] using DFunLike.congr_fun h p
private theorem p501 (p : MvPolynomial (Fin 1) K) :
    (uniqueAlgEquiv K (Fin 1) p).natDegree ≤ p.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_uniqueAlgEquiv]
  by_contra hn
  have h := le_totalDegree (mem_support_iff.mpr hn)
  simpa using hi.not_ge (by simpa using h)
theorem p184 (p : Plane K) (i : ℕ)
    (hi : (p10 K p).coeff i ≠ 0) :
    ((p10 K p).coeff i).natDegree + i ≤ p.totalDegree := by
  have hc : (p10 K p).coeff i =
      uniqueAlgEquiv K (Fin 1) ((finSuccEquiv K 1 p).coeff i) := by
    simp [p10, Polynomial.coeff_map]
  have hn : (finSuccEquiv K 1 p).coeff i ≠ 0 := by
    intro hz
    apply hi
    simp [hc, hz]
  rw [hc]
  exact (Nat.add_le_add_right (p501 _) _).trans
    (totalDegree_coeff_finSuccEquiv_add_le p i hn)
theorem p416 (t u v : K) (p : Plane K) :
    (p10 K (planeShear t p)).evalEval (u - t * v) v = eval ![v, u] p := by
  rw [p253, p248]
  simp
private noncomputable def topSlope (p : Plane K) : Polynomial K :=
  ∑ m ∈ p.support with m.degree = p.totalDegree, Polynomial.monomial (m 1) (p.coeff m)
private theorem p199 {p : Plane K} (hp : p ≠ 0) : topSlope p ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ := exists_mem_eq_sup p.support (support_nonempty.mpr hp) Finsupp.degree
  change p.totalDegree = m.degree at hdeg
  have hm' : m ∈ p.support.filter (fun m => m.degree = p.totalDegree) := mem_filter.mpr ⟨hm, hdeg.symm⟩
  have hc : (topSlope p).coeff (m 1) = p.coeff m := by
    rw [topSlope, Polynomial.finsetSum_coeff, sum_eq_single m]
    · simp
    · intro q hq hne
      have hdiff : q 1 ≠ m 1 := by
        intro he
        have h := (mem_filter.mp hq).2.trans hdeg
        rw [degree_two, degree_two] at h
        apply hne
        ext i
        fin_cases i
        · change q 0 = m 0
          omega
        · exact he
      simp [Polynomial.coeff_monomial, hdiff]
    · exact fun h => (h hm').elim
  intro hz
  rw [hz, Polynomial.coeff_zero] at hc
  exact (mem_support_iff.mp hm) hc.symm
private theorem p560 (t : K) (p : Plane K) :
    (p10 K (planeShear t p)).map (Polynomial.evalRingHom 0) =
      aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] p := by
  let φ := (Polynomial.mapAlgHom (Polynomial.aeval (0 : K))).comp (p10 K).toAlgHom
  have h : φ.comp (shearHom t) = (aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] :
      Plane K →ₐ[K] Polynomial K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · change φ (shearHom t (X 0)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (0 : Fin 2))
      simp [φ, shearHom]
    · change φ (shearHom t (X 1)) =
        aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (X (R := K) (1 : Fin 2))
      simp [φ, shearHom]
  simpa [φ, p303, Polynomial.aeval_def] using DFunLike.congr_fun h p
private theorem p561 (t : K) (m : Fin 2 →₀ ℕ) (a : K) :
    aeval ![Polynomial.X, Polynomial.C t * Polynomial.X] (monomial m a) =
      Polynomial.monomial m.degree (a * t ^ m 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  change Polynomial.C a * (Polynomial.X ^ m 0 * (Polynomial.C t * Polynomial.X) ^ m 1) = _
  rw [mul_pow, ← Polynomial.C_mul_X_pow_eq_monomial, degree_two, pow_add, Polynomial.C_mul,
    Polynomial.C_pow, mul_left_comm (Polynomial.X ^ m 0), mul_assoc]
private theorem p321 (t : K) (p : Plane K) :
    ((p10 K (planeShear t p)).coeff p.totalDegree).coeff 0 = (topSlope p).eval t := by
  have hc : ((p10 K (planeShear t p)).map (Polynomial.evalRingHom 0)).coeff p.totalDegree =
      ((p10 K (planeShear t p)).coeff p.totalDegree).coeff 0 := by
    rw [Polynomial.coeff_map]
    change Polynomial.eval (0 : K) _ = _
    exact (Polynomial.coeff_zero_eq_eval_zero _).symm
  rw [← hc, p560]
  conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
  simp only [p561, Polynomial.finsetSum_coeff, topSlope, Polynomial.eval_finsetSum,
    Finset.sum_filter, Polynomial.coeff_monomial]
  apply sum_congr rfl
  intro m _
  rw [p.support_sum_monomial_coeff]
  by_cases h : m.degree = p.totalDegree
  · simp only [h, if_true, Polynomial.eval_monomial]
  · simp only [h, if_false, Polynomial.eval_zero]
private theorem p317 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    (p10 K (planeShear t p)).natDegree = p.totalDegree ∧
    (p10 K (planeShear t p)).leadingCoeff = Polynomial.C ((topSlope p).eval t) := by
  let q := p10 K (planeShear t p)
  have hc : q.coeff p.totalDegree ≠ 0 := fun hz => h (by simpa [q, hz] using (p321 t p).symm)
  have hq : q ≠ 0 := fun hz => hc (by simp [hz])
  have hd₁ := (p184 (planeShear t p) q.natDegree
    (by simpa [q] using Polynomial.leadingCoeff_ne_zero.mpr hq)).trans (p202 t p)
  have hd₂ := Polynomial.le_natDegree_of_ne_zero hc
  have hd : q.natDegree = p.totalDegree := by omega
  refine ⟨hd, ?_⟩
  have hconst : (q.coeff p.totalDegree).natDegree + p.totalDegree ≤ p.totalDegree :=
    (p184 (planeShear t p) p.totalDegree hc).trans
      (p202 t p)
  have hz : (q.coeff p.totalDegree).natDegree = 0 := by omega
  change q.leadingCoeff = _
  rw [Polynomial.leadingCoeff, hd, Polynomial.eq_C_of_natDegree_eq_zero hz, p321]
private theorem p432 [Infinite K] {f g : Plane K} (hf : f ≠ 0) (hg : g ≠ 0)
    (S : Finset (Fin 2 → K)) :
    ∃ t : K, (topSlope f).eval t ≠ 0 ∧ (topSlope g).eval t ≠ 0 ∧
      Set.InjOn (fun p => p 1 - t * p 0) (S : Set (Fin 2 → K)) := by
  let ratio (pair : (Fin 2 → K) × (Fin 2 → K)) : K :=
    (pair.1 1 - pair.2 1) / (pair.1 0 - pair.2 0)
  let bad := S.offDiag.image ratio
  let rootsF := (topSlope f).roots.toFinset
  let rootsG := (topSlope g).roots.toFinset
  obtain ⟨t, ht⟩ := (bad ∪ rootsF ∪ rootsG).exists_notMem
  rw [mem_union, mem_union, not_or, not_or] at ht
  refine ⟨t, ?_, ?_, ?_⟩
  · exact fun h => ht.1.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p199 hf)).mpr h))
  · exact fun h => ht.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (p199 hg)).mpr h))
  intro p hp q hq he
  have he' : p 1 - q 1 = t * (p 0 - q 0) := by linear_combination he
  by_cases hpq : p 0 = q 0
  · have h : p 1 = q 1 := sub_eq_zero.mp (by simpa only [hpq, sub_self, mul_zero] using he')
    funext i
    fin_cases i
    · exact hpq
    · exact h
  · exfalso
    have hneq : p ≠ q := fun h => hpq (congrFun h 0)
    have hv : ratio (p, q) = t := (div_eq_iff (sub_ne_zero.mpr hpq)).mpr he'
    exact ht.1.1 (mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hneq⟩, hv⟩)
private theorem p294 {p : Plane K} (t : K) (h : (topSlope p).eval t ≠ 0) :
    ∃ q : Polynomial (Polynomial K),
      Associated (p10 K (planeShear t p)) q ∧ q.Monic ∧ q.natDegree = p.totalDegree ∧
      (∀ i, q.coeff i ≠ 0 → (q.coeff i).natDegree + i ≤ q.natDegree) ∧
      ∀ u v, eval ![v, u] p = 0 → q.evalEval (u - t * v) v = 0 := by
  let r := p10 K (planeShear t p)
  let a := (topSlope p).eval t
  let q := Polynomial.C (Polynomial.C a⁻¹) * r
  obtain ⟨hdeg, hlead⟩ := p317 t h
  have ha : a⁻¹ ≠ 0 := inv_ne_zero h
  have hC : Polynomial.C a⁻¹ ≠ 0 := Polynomial.C_ne_zero.mpr ha
  have hdegq : q.natDegree = p.totalDegree := (Polynomial.natDegree_C_mul hC).trans hdeg
  have hm : q.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by
    change Polynomial.C a⁻¹ * r.leadingCoeff = 1
    rw [hlead, ← Polynomial.C_mul, inv_mul_cancel₀ h, Polynomial.C_1])
  have hassoc : Associated r q :=
    (associated_unit_mul_left _ _ (((isUnit_iff_ne_zero.mpr ha).map Polynomial.C).map Polynomial.C)).symm
  refine ⟨q, hassoc, hm, hdegq, ?_, ?_⟩
  · intro i hi
    have hr : r.coeff i ≠ 0 := fun hz => hi (by simp [q, Polynomial.coeff_C_mul, hz])
    have hc : (q.coeff i).natDegree ≤ (r.coeff i).natDegree := by
      dsimp [q]
      rw [Polynomial.coeff_C_mul]
      exact Polynomial.natDegree_C_mul_le _ _
    rw [hdegq]
    exact (Nat.add_le_add_right hc i).trans
      ((p184 (planeShear t p) i hr).trans
        (p202 t p))
  · intro u v hz
    have hr : r.evalEval (u - t * v) v = 0 := (p416 t u v p).trans hz
    rw [show q = Polynomial.C (Polynomial.C a⁻¹) * r from rfl, Polynomial.evalEval_mul, hr, mul_zero]
theorem p351 [Infinite K] {f g : Plane K}
    (hf : Irreducible f) (hg : Irreducible g) (hne : ¬ Associated f g)
    (S : Finset (Fin 2 → K)) (hS : ∀ z ∈ S, eval z f = 0 ∧ eval z g = 0) :
    S.card ≤ f.totalDegree * g.totalDegree := by
  obtain ⟨t, ht, ht', hinj⟩ := p432 hf.ne_zero hg.ne_zero S
  obtain ⟨F, hF, hFm, hFd, hFc, hFe⟩ := p294 t ht
  obtain ⟨G, hG, hGm, hGd, hGc, hGe⟩ := p294 t ht'
  let e := (planeShear t).trans (p10 K)
  have hFi : Irreducible F := hF.irreducible_iff.mp (hf.map e.toMulEquiv)
  have hGi : Irreducible G := hG.irreducible_iff.mp (hg.map e.toMulEquiv)
  have hFG : F ≠ G := by
    intro he
    have h : Associated (e f) (e g) := hF.trans (he ▸ hG.symm)
    exact hne (by simpa using h.map e.symm.toRingEquiv.toMonoidHom)
  let point (z : Fin 2 → K) : K × K := (z 1 - t * z 0, z 0)
  have hp : Set.InjOn point (S : Set (Fin 2 → K)) :=
    fun _ ha _ hb h => hinj ha hb (congrArg Prod.fst h)
  have hpi : Set.InjOn Prod.fst (S.image point : Set (K × K)) := by
    intro a ha b hb h
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (show a ∈ S.image point from ha)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (show b ∈ S.image point from hb)
    exact congrArg point (hinj hx hy h)
  have hz : ∀ z ∈ S.image point, F.evalEval z.1 z.2 = 0 ∧ G.evalEval z.1 z.2 = 0 := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    have he : ![w 0, w 1] = w := by funext i; fin_cases i <;> rfl
    exact ⟨hFe _ _ (he ▸ (hS w hw).1), hGe _ _ (he ▸ (hS w hw).2)⟩
  simpa only [card_image_of_injOn hp, hFd, hGd] using
    p346 hFm hGm hFi hGi hFG hFc hGc hz hpi
end Erdos101.Hypergraph
namespace H3Polynomial
open scoped Classical
variable {K : Type*} [Field K]
theorem p204 {P : MvPolynomial (Fin 2) K} (hP : P ≠ 0) (A B : Finset K) :
    ((A ×ˢ B).filter (fun z => MvPolynomial.eval ![z.1, z.2] P = 0)).card ≤
      P.totalDegree * (A.card + B.card) := by
  classical
  let S := A ∪ B
  let Z := (Fintype.piFinset (fun _ : Fin 2 => S)).filter (fun z => MvPolynomial.eval z P = 0)
  have hZ : Z.card ≤ P.totalDegree * S.card := by
    rcases S.eq_empty_or_nonempty with hs | hs
    · simp [Z, hs, Fintype.piFinset_empty]
    · have ht : (0 : ℚ≥0) < S.card := by
        exact_mod_cast hs.card_pos
      have hb := MvPolynomial.schwartz_zippel_totalDegree hP S
      change (Z.card : ℚ≥0) / (S.card : ℚ≥0)^2 ≤ P.totalDegree / (S.card : ℚ≥0) at hb
      have hcross := (div_le_div_iff₀ (pow_pos ht 2) ht).mp hb
      have hmul : (Z.card : ℚ≥0) * S.card ≤ (P.totalDegree * (S.card : ℚ≥0)) * S.card := by
        simpa [pow_two, mul_assoc] using hcross
      exact_mod_cast (le_of_mul_le_mul_right hmul ht)
  have hsrc : ((A ×ˢ B).filter (fun z => MvPolynomial.eval ![z.1, z.2] P = 0)).card ≤
      Z.card := by
    apply Finset.card_le_card_of_injOn (fun z : K × K => ![z.1, z.2])
    · intro z hz
      obtain ⟨hAB, hPz⟩ := Finset.mem_filter.mp hz
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      change (![z.1, z.2] : Fin 2 → K) ∈ Z
      dsimp only [Z]
      rw [Finset.mem_filter]
      refine ⟨?_, hPz⟩
      apply Fintype.mem_piFinset.mpr
      intro i
      fin_cases i
      · exact Finset.mem_union_left _ hA
      · exact Finset.mem_union_right _ hB
    · intro z _ w _ he
      exact Prod.ext (congrFun he 0) (congrFun he 1)
  exact hsrc.trans (hZ.trans (Nat.mul_le_mul_left _ (Finset.card_union_le A B)))
end H3Polynomial
namespace H3LineSection
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
private lemma p130 (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
private lemma p93 {f : Fin 2 → MvPolynomial (Fin 2) ℂ}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) ℂ) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap ℂ (MvPolynomial (Fin 2) ℂ)) (coeff d P) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : (algebraMap ℂ (MvPolynomial (Fin 2) ℂ) (coeff d P)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp0 : (f 0 ^ d 0).totalDegree ≤ d 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 0) (hf 0)).trans_eq (Nat.mul_one _))
  have hp1 : (f 1 ^ d 1).totalDegree ≤ d 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 1) (hf 1)).trans_eq (Nat.mul_one _))
  have hmul := (MvPolynomial.totalDegree_mul (f 0 ^ d 0) (f 1 ^ d 1)).trans (add_le_add hp0 hp1)
  refine hmul.trans ?_
  simpa only [p130] using le_totalDegree hd
private lemma p177 {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {α β : ℂ} {T : Finset (Fin 2 → ℂ)}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p 1 = α * p 0 + β)
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  let f : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 + C α * X 0 + C β]
  let g : Fin 2 → MvPolynomial (Fin 2) ℂ := ![X 0, X 1 - C α * X 0 - C β]
  let φ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval f
  let ψ : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval g
  have hgf : ∀ P, ψ (φ P) = P := by
    intro P
    have hcomp : ψ.comp φ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  have hfg : ∀ P, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  let e : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf)
  let H : MvPolynomial (Fin 2) ℂ := φ G
  have hH_irr : Irreducible H := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
  have hf_deg : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X 1 + C α * X 0 + C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [g]
    · change (X 1 - C α * X 0 - C β : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hH_deg : H.totalDegree = G.totalDegree := by
    apply le_antisymm (p93 hf_deg G)
    have h1 := p93 hg_deg H
    rwa [show ψ H = G from hgf G] at h1
  let h : Polynomial ℂ := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H
  have hh_deg : h.natDegree ≤ H.totalDegree := by
    change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).natDegree ≤ H.totalDegree
    conv_lhs => rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro d hd
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have hle : d 0 + d 1 ≤ H.totalDegree := by
        simpa only [p130] using le_totalDegree hd
      omega
    · rw [zero_pow hd1, mul_zero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hh_eval : ∀ x : ℂ, Polynomial.eval x h = MvPolynomial.eval ![x, α * x + β] G := by
    intro x
    have h1 : Polynomial.eval x h = MvPolynomial.eval ![x, 0] H := by
      have : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]).toRingHom =
          MvPolynomial.eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this H
    rw [h1]
    have h2 : (MvPolynomial.eval ![x, 0]).comp φ.toRingHom = MvPolynomial.eval ![x, α * x + β] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [φ, f]
    exact RingHom.congr_fun h2 G
  have hT_inj : Function.Injective (fun p : T => (p : (Fin 2 → ℂ)) 0) := by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    ext i; fin_cases i
    · exact hpq
    · change (p : (Fin 2 → ℂ)) 1 = (q : (Fin 2 → ℂ)) 1
      rw [hT_line p.1 p.2, hT_line q.1 q.2, hpq]
  have hh_roots : ∀ p : T, Polynomial.eval ((p : (Fin 2 → ℂ)) 0) h = 0 := by
    intro p
    rw [hh_eval]
    have heq : ![(p : (Fin 2 → ℂ)) 0, α * (p : (Fin 2 → ℂ)) 0 + β] = (fun i => (p : (Fin 2 → ℂ)) i) := by
      ext i; fin_cases i
      · simp
      · change α * (p : (Fin 2 → ℂ)) 0 + β = (p : (Fin 2 → ℂ)) 1
        exact (hT_line p.1 p.2).symm
    rw [heq]
    exact hT_zero p.1 p.2
  have hh_zero : h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hT_inj hh_roots
    rw [Fintype.card_coe]
    omega
  have hcoeff_zero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → H.coeff d = 0 := by
    intro d hd1
    have hcoeff_h : h.coeff (d 0) = H.coeff d := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)] H).coeff (d 0) = H.coeff d
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial ℂ)]) (monomial d (coeff d H))).coeff (d 0) =
          coeff d H := by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [hd1, Polynomial.algebraMap_eq]
      rw [Finset.sum_eq_single d]
      · exact hterm
      · intro e _ hed
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          split_ifs with he0
          · exfalso; apply hed
            ext i; fin_cases i
            · exact (by omega : e 0 = d 0)
            · exact (by omega : e 1 = d 1)
          · rfl
        · simp [zero_pow he1]
      · intro hd_not
        rw [hterm]
        exact MvPolynomial.notMem_support_iff.mp hd_not
    rw [← hcoeff_h, hh_zero, Polynomial.coeff_zero]
  have hdvd : X (1 : Fin 2) ∣ H := by
    refine ⟨∑ d ∈ H.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (H.coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1_pos : 1 ≤ d 1 := by
      by_contra h0
      exact MvPolynomial.mem_support_iff.mp hd (hcoeff_zero d (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hadd]
  have hX1_not_unit : ¬ IsUnit (X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) := by
    intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    simp at this
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_unit : IsUnit Q := (hH_irr.isUnit_or_isUnit hQ).resolve_left hX1_not_unit
  have h1 : H.totalDegree = 1 := by
    rw [hQ, totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 1) hQ_unit.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hQ_unit).2, MvPolynomial.totalDegree_X, add_zero]
  omega
theorem prove_H2 :
  ∀ (G : MvPolynomial (Fin 2) ℂ) (p q : Fin 2 → ℂ) (B : Finset (Fin 2 → ℂ)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[ℂ, p, q] ∧ eval r G = 0) → B.card ≤ G.totalDegree := by
  intro G p q B hG hdeg hpq hB
  by_contra! hcard
  obtain ⟨σ, hdir⟩ : ∃ σ : Fin 2 ≃ Fin 2, q (σ 0) - p (σ 0) ≠ 0 := by
    by_cases h : q 0 = p 0
    · refine ⟨Equiv.swap 0 1, ?_⟩
      rw [Equiv.swap_apply_left, sub_ne_zero]
      intro he
      apply hpq
      ext i
      fin_cases i
      · exact h.symm
      · exact he.symm
    · exact ⟨Equiv.refl _, sub_ne_zero.mpr h⟩
  let flip (r : Fin 2 → ℂ) : Fin 2 → ℂ := fun i => r (σ i)
  have hflip : Function.Injective flip := fun r s h => by
    funext i
    simpa [flip] using congrFun h (σ.symm i)
  let G' := MvPolynomial.renameEquiv ℂ σ.symm G
  have hG' : Irreducible G' := (MulEquiv.irreducible_iff
    (MvPolynomial.renameEquiv ℂ σ.symm).toMulEquiv).mpr hG
  have hdeg' : G'.totalDegree = G.totalDegree := MvPolynomial.totalDegree_renameEquiv _ _
  let α := (q (σ 1) - p (σ 1)) / (q (σ 0) - p (σ 0))
  let β := p (σ 1) - α * p (σ 0)
  apply p177 hG' (hdeg' ▸ hdeg) (α := α) (β := β)
    (T := B.image flip) (by simpa [hdeg', Finset.card_image_of_injective _ hflip])
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hB x hx).1
    have hx' (i) : x i = t * (q i - p i) + p i := by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using congrFun ht.symm i
    change x (σ 1) = α * x (σ 0) + β
    rw [hx' (σ 1), hx' (σ 0)]
    dsimp only [α, β]
    field_simp
    ring
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    change MvPolynomial.eval (flip x) (MvPolynomial.rename σ.symm G) = 0
    rw [MvPolynomial.eval_rename]
    simpa [flip, Function.comp_def] using (hB x hx).2
end H3LineSection
namespace H3Campaign
noncomputable section
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators
abbrev PlanePoly := MvPolynomial (Fin 2) ℂ
abbrev Tripoly := MvPolynomial (Fin 3) ℂ
abbrev FourPoly := MvPolynomial (Fin 4) ℂ
abbrev Triple := ℝ × ℝ × ℝ
abbrev Pair := ℝ × ℝ
def p48 (d : ℕ) : ℕ :=
  p28 d (p28 d (p28 d 2))
def eval3 (F : Tripoly) (x y z : ℂ) : ℂ :=
  eval ![x, y, z] F
def eval2 (F : PlanePoly) (p : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2] F
def eval4 (F : FourPoly) (p q : ℂ × ℂ) : ℂ :=
  eval ![p.1, p.2, q.1, q.2] F
def p3 (p : Pair) : ℂ × ℂ :=
  (p.1, p.2)
def p52 (F : Tripoly) (t : Triple) : Prop :=
  eval3 F t.1 t.2.1 t.2.2 = 0
structure p17 (d n : ℕ) where
  curves : Fin 3 → PlanePoly
  irreducible : ∀ i, Irreducible (curves i)
  minDegree : ∀ i, 2 ≤ (curves i).totalDegree
  maxDegree : ∀ i, (curves i).totalDegree ≤ d
  eligible : ¬ Associated (curves 0) (curves 1) ∨ 4 ≤ (curves 0).totalDegree
  A : Finset ℝ
  B : Finset ℝ
  C : Finset ℝ
  cardA : A.card ≤ n
  cardB : B.card ≤ n
  cardC : C.card ≤ n
  triples : Finset Triple
  inProduct : triples ⊆ A ×ˢ (B ×ˢ C)
  pairFibres : p16 triples d
  projection : Tripoly
  projection_ne : projection ≠ 0
  degree_projection : projection.totalDegree ≤ p48 d
  onProjection : ∀ t ∈ triples, p52 projection t
  exactProjection : ∀ x y z : ℂ, eval3 projection x y z = 0 ↔
    ∃ a b c : ℂ, eval ![x, a] (curves 0) = 0 ∧ eval ![y, b] (curves 1) = 0 ∧
      eval ![z, c] (curves 2) = 0 ∧ (y - x) * (c - a) - (b - a) * (z - x) = 0
def p6 (F : Tripoly) : Prop :=
  Irreducible F ∧ ∀ i : Fin 3, 0 < degreeOf i F
def Active {d n : ℕ} (p : p17 d n) (F : Tripoly) (T : Finset Triple) : Prop :=
  p6 F ∧ F ∣ p.projection ∧ F.totalDegree ≤ p48 d ∧
    T ⊆ p.triples ∧ ∀ t ∈ T, p52 F t
def p108 : Prop :=
  ∀ d : ℕ, ∃ K : ℕ, ∀ (n : ℕ) (p : p17 d n),
    ∃ (factors : Finset Tripoly) (rows : Tripoly → Finset Triple),
      factors.card ≤ K ∧ (∀ F ∈ factors, Active p F (rows F)) ∧
      p.triples.card ≤ K * n + ∑ F ∈ factors, (rows F).card
def p9 (F : Tripoly) (x y z : ℂ) : Prop :=
  eval3 F x y z = 0 ∧ ∀ i : Fin 3, eval3 (pderiv i F) x y z ≠ 0
def p53 (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) : Prop :=
  let u i x y j := eval3 (pderiv i F) x y (w j)
  u 1 a.1 b.1 0 * u 0 a.1 b.2 1 * u 0 a.2 b.1 2 * u 1 a.2 b.2 3 =
    u 0 a.1 b.1 0 * u 1 a.1 b.2 1 * u 1 a.2 b.1 2 * u 0 a.2 b.2 3
def FourRoots (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) : Prop :=
  p9 F a.1 b.1 (w 0) ∧ p9 F a.1 b.2 (w 1) ∧
    p9 F a.2 b.1 (w 2) ∧ p9 F a.2 b.2 (w 3)
def p88 (F : Tripoly) (J : FourPoly) : Prop :=
  ∀ a b w, FourRoots F a b w → p53 F a b w → eval4 J a b = 0
def Slice (J : FourPoly) (a : ℂ × ℂ) (E : PlanePoly) : Prop :=
  ∀ b, eval2 E b = eval4 J a b
structure p35 (F : Tripoly) (J : FourPoly) (K : ℕ) where
  guard : PlanePoly
  guard_ne : guard ≠ 0
  forward : p88 F J
  regular : ∀ x y z, eval2 guard (x, y) ≠ 0 → eval3 F x y z = 0 → p9 F x y z
  reverse : ∀ a b : ℂ × ℂ,
    eval2 guard (a.1, b.1) ≠ 0 → eval2 guard (a.1, b.2) ≠ 0 →
    eval2 guard (a.2, b.1) ≠ 0 → eval2 guard (a.2, b.2) ≠ 0 →
    eval4 J a b = 0 → ∃ w, FourRoots F a b w ∧ p53 F a b w
  slice : J ≠ 0 → ∃ a E, E ≠ 0 ∧ E.totalDegree ≤ K ∧ Slice J a E
def p111 : Prop :=
  ∀ D : ℕ, ∃ K : ℕ, ∀ F : Tripoly, p6 F → F.totalDegree ≤ D →
    ∃ J : FourPoly, J.totalDegree ≤ K ∧ Nonempty (p35 F J K)
structure p19 (F : Tripoly) where
  radius : ℝ
  positive : 0 < radius
  coord : Fin 3 → ℂ → ℂ
  continuous : ∀ i, ContinuousOn (coord i) (Metric.ball 0 radius)
  injective : ∀ i, Set.InjOn (coord i) (Metric.ball 0 radius)
  equation : ∀ u ∈ Metric.ball (0 : ℂ) radius, ∀ v ∈ Metric.ball (0 : ℂ) radius,
    ∀ w ∈ Metric.ball (0 : ℂ) radius,
    eval3 F (coord 0 u) (coord 1 v) (coord 2 w) = 0 ↔ u + v + w = 0
def p84 : Prop :=
  ∀ (F : Tripoly) (J : FourPoly) (K : ℕ),
    p6 F → p35 F J K → J = 0 → Nonempty (p19 F)
def p87 : Prop :=
  ∀ (d n : ℕ) (p : p17 d n) (F : Tripoly), p6 F → F ∣ p.projection →
    p19 F → ∀ m : ℕ, ∃ q : (Fin 3 × ℤ) → Point,
      p58 q (p15 m) ∧
      Set.InjOn (fun a => q a 0) (p15 m) ∧
      ∀ a ∈ p15 m, eval (q a) (p.curves a.1) = 0
structure p11 (F : Tripoly) (K : ℕ) where
  equation : FourPoly
  degree : equation.totalDegree ≤ K
  guard : PlanePoly
  guard_ne : guard ≠ 0
  badY : Finset ℂ
  badZ : Finset ℂ
  regular : ∀ x y z, eval2 guard (y, z) ≠ 0 → eval3 F x y z = 0 → p9 F x y z
  exact : ∀ b c : ℂ × ℂ, eval2 guard (b.1, c.1) ≠ 0 → eval2 guard (b.2, c.2) ≠ 0 →
    (eval4 equation b c = 0 ↔
      ∃ x, p9 F x b.1 c.1 ∧ p9 F x b.2 c.2)
  goodY : ∀ y ∉ badY, (∃ z, eval2 guard (y, z) ≠ 0) ∧ ∀ x, ∃ z, eval3 F x y z ≠ 0
  goodZ : ∀ z ∉ badZ, (∃ y, eval2 guard (y, z) ≠ 0) ∧ ∀ x, ∃ y, eval3 F x y z ≠ 0
  primal : ℂ × ℂ → PlanePoly
  primal_eval : ∀ b c, eval2 (primal b) c = eval4 equation b c
  primal_degree : ∀ b, (primal b).totalDegree ≤ K
  primal_ne : ∀ b : ℂ × ℂ, b.1 ∉ badY → b.2 ∉ badY → primal b ≠ 0
  dual : ℂ × ℂ → PlanePoly
  dual_eval : ∀ b c, eval2 (dual c) b = eval4 equation b c
  dual_degree : ∀ c, (dual c).totalDegree ≤ K
  dual_ne : ∀ c : ℂ × ℂ, c.1 ∉ badZ → c.2 ∉ badZ → dual c ≠ 0
def Admissible {F : Tripoly} {K : ℕ} (w : p11 F K) (T : Finset Triple) : Prop :=
  ∀ t ∈ T, p52 F t ∧ (t.2.1 : ℂ) ∉ w.badY ∧ (t.2.2 : ℂ) ∉ w.badZ ∧
    eval2 w.guard (t.2.1, t.2.2) ≠ 0
def p107 : Prop :=
  ∀ D : ℕ, ∃ K : ℕ, ∀ F : Tripoly, p6 F → F.totalDegree ≤ D →
    ∃ w : p11 F K,
      ∀ (d n : ℕ) (A B C : Finset ℝ) (T : Finset Triple),
        A.card ≤ n → B.card ≤ n → C.card ≤ n → T ⊆ A ×ˢ (B ×ˢ C) →
        p16 T d → (∀ t ∈ T, p52 F t) →
        ∃ S ⊆ T, T.card ≤ K * d * n + S.card ∧ Admissible w S
def NonAxis (P : PlanePoly) : Prop :=
  Irreducible P ∧ 0 < degreeOf 0 P ∧ 0 < degreeOf 1 P
def p66 {F : Tripoly} {K : ℕ} (w : p11 F K)
    (E : PlanePoly) : Prop :=
  ∀ γ δ : PlanePoly, NonAxis γ → NonAxis δ →
    (∀ b c, eval2 γ b = 0 → eval2 δ c = 0 → eval4 w.equation b c = 0) → γ ∣ E
def p112 : Prop :=
  ∀ (F : Tripoly) (K : ℕ) (w : p11 F K) (J : FourPoly),
    p6 F → p88 F J → ∀ a E, Slice J a E → p66 w E
noncomputable def p18 (A C : Finset ℝ) (T : Finset Triple) (b : Pair) : Finset Pair :=
  (C ×ˢ C).filter fun c => ∃ x ∈ A, (x, b.1, c.1) ∈ T ∧ (x, b.2, c.2) ∈ T
def incidences (B : Finset Pair) (row : Pair → Finset Pair) : ℕ :=
  ∑ b ∈ B, (row b).card
def p61 (B : Finset ℝ) (E : PlanePoly) : Finset Pair :=
  (B ×ˢ B).filter fun b => eval2 E (p3 b) ≠ 0
def p85 (B P : Finset Pair) (row : Pair → Finset Pair) (a μ : ℕ) : Prop :=
  ∃ bad : Pair → Finset Pair,
    (∀ c ∈ P, (bad c).card ≤ a) ∧
    ∀ c ∈ P, ∀ c' ∈ P, c' ∉ bad c →
      (B.filter fun b => c ∈ row b ∧ c' ∈ row b).card ≤ μ
def p110 : Prop :=
  ∀ d K L : ℕ, ∃ a μ loss : ℕ,
    ∀ (F : Tripoly) (w : p11 F K) (E : PlanePoly),
      E ≠ 0 → E.totalDegree ≤ L → p66 w E →
      ∀ (n : ℕ) (A B C : Finset ℝ) (T : Finset Triple),
        A.card ≤ n → B.card ≤ n → C.card ≤ n → T ⊆ A ×ˢ (B ×ˢ C) →
        p16 T d → Admissible w T →
        let row := p18 A C T
        p85 (p61 B E) (C ×ˢ C) row a μ ∧
          incidences (B ×ˢ B) row ≤ loss * n ^ 2 + incidences (p61 B E) row
def p109 : Prop :=
  ∀ K a μ : ℕ, ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
    ∀ (n s : ℕ) (B C : Finset ℝ) (I : Finset Pair) (row : Pair → Finset Pair),
      1 ≤ s → s ≤ n → B.card ≤ n → C.card ≤ n → I ⊆ B ×ˢ B →
      (∀ b ∈ I, row b ⊆ C ×ˢ C) →
      (∀ b ∈ I, ∃ P : PlanePoly, P ≠ 0 ∧ P.totalDegree ≤ K ∧
        ∀ c ∈ row b, eval2 P (p3 c) = 0) →
      p85 I (C ×ˢ C) row a μ →
      (incidences I row : ℝ) ≤ u * s * (n : ℝ)^2 + v * (n : ℝ)^3 / Real.sqrt s
def p206 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ (p : p17 d n) (F : Tripoly) (T : Finset Triple),
      Active p F T → (T.card : ℝ) ≤ ε * (n : ℝ)^2
def p207 : Prop :=
  ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ p : p17 d n, (p.triples.card : ℝ) ≤ ε * (n : ℝ)^2
def p332 : Prop :=
  ∀ {d n K : ℕ} (p : p17 d n) (F : Tripoly) (J : FourPoly),
    p6 F → F ∣ p.projection → p35 F J K → J ≠ 0
set_option maxHeartbeats 1200000 in
theorem p532 (hadd : p84) (hlift : p87) :
    p332 := by
  intro d n K p F J hF hdiv cert hJ
  obtain ⟨chart⟩ := hadd F J K hF cert hJ
  let m := (d + 3) * max d 3 * d + 1
  obtain ⟨q, hq, hsep, hzero⟩ := hlift d n p F hF hdiv chart m
  exact p502 (Nat.lt_succ_self _) q hq hsep
    p.curves p.irreducible p.maxDegree p.minDegree hzero p.eligible
set_option maxHeartbeats 1200000 in
private theorem p299 {α β γ : Type*} {S T : Finset (α × β × γ)} {d : ℕ}
    (hS : S ⊆ T) (hT : p16 T d) : p16 S d := by
  exact ⟨fun a b => (card_le_card (filter_subset_filter _ hS)).trans (hT.1 a b),
    fun a c => (card_le_card (filter_subset_filter _ hS)).trans (hT.2.1 a c),
    fun b c => (card_le_card (filter_subset_filter _ hS)).trans (hT.2.2 b c)⟩
set_option maxHeartbeats 1200000 in
private theorem p68 {α : Type*} (s : Finset α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] {d : ℕ} (h : ∀ t ∈ s, p t ↔ q t)
    (hq : (s.filter q).card ≤ d) : (s.filter p).card ≤ d := by
  rw [filter_congr h]
  exact hq
def p331 : Prop :=
  ∀ {A B C : Finset ℝ} {T : Finset Triple} {d : ℕ},
    T ⊆ A ×ˢ (B ×ˢ C) → p16 T d →
    T.card ^ 2 ≤ A.card * d * incidences (B ×ˢ B) (p18 A C T)
set_option maxHeartbeats 1200000 in
theorem p375 : p331 := by
  classical
  intro A B C T d hT hf
  let row (x : ℝ) : Finset Pair := (B ×ˢ C).filter fun p => (x, p.1, p.2) ∈ T
  have hrow (p : Pair) : (A.filter (fun x => p ∈ row x)).card ≤ d := by
    apply le_trans _ (hf.2.2 p.1 p.2)
    apply card_le_card_of_injOn (fun x => (x, p.1, p.2))
    · intro x hx
      have hm := (mem_filter.mp (mem_filter.mp hx).2).2
      simp [hm]
    · intro x _ y _ h
      exact congrArg Prod.fst h
  have hsum : ∑ x ∈ A, (row x).card = T.card := by
    let f : (Σ _ : ℝ, Pair) → Triple := fun t => (t.1, t.2)
    have hi : Function.Injective f := by
      rintro ⟨a, p⟩ ⟨a', p'⟩ h
      cases h
      rfl
    have he : (A.sigma row).image f = T := by
      ext t
      constructor
      · intro ht
        obtain ⟨p, hp, rfl⟩ := mem_image.mp ht
        exact (mem_filter.mp (mem_sigma.mp hp).2).2
      · intro ht
        obtain ⟨ha, hp⟩ := mem_product.mp (hT ht)
        exact mem_image.mpr ⟨⟨t.1, t.2⟩, mem_sigma.mpr ⟨ha, mem_filter.mpr ⟨hp, ht⟩⟩, rfl⟩
    rw [← card_sigma, ← card_image_of_injective _ hi, he]
  let Q := @Finset.image _ (Pair × Pair)
    (@instDecidableEqProd Pair Pair (fun _ _ => Classical.propDecidable _)
      (fun _ _ => Classical.propDecidable _))
    Sigma.snd (A.sigma fun x => row x ×ˢ row x)
  have hQ : Q.card ≤ incidences (B ×ˢ B) (p18 A C T) := by
    rw [incidences, ← card_sigma]
    apply card_le_card_of_injOn
      (fun p : Pair × Pair => (⟨(p.1.1, p.2.1), (p.1.2, p.2.2)⟩ : Σ _ : Pair, Pair))
    · intro p hp
      obtain ⟨⟨x, q⟩, hq, rfl⟩ :=
        (@mem_image _ _ (@instDecidableEqProd Pair Pair (fun _ _ => Classical.propDecidable _)
          (fun _ _ => Classical.propDecidable _)) _ _ _).mp hp
      obtain ⟨hx, hq⟩ := mem_sigma.mp hq
      obtain ⟨h₁, h₂⟩ := mem_product.mp hq
      obtain ⟨h₁, ht₁⟩ := mem_filter.mp h₁
      obtain ⟨h₂, ht₂⟩ := mem_filter.mp h₂
      exact mem_sigma.mpr ⟨mem_product.mpr ⟨(mem_product.mp h₁).1, (mem_product.mp h₂).1⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp h₁).2, (mem_product.mp h₂).2⟩,
          x, hx, ht₁, ht₂⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨c, e⟩⟩ _ ⟨⟨a', b'⟩, ⟨c', e'⟩⟩ _ h
      cases h
      rfl
  have henergy : (∑ x ∈ A, (row x).card) ^ 2 ≤ A.card * d * Q.card := by
    apply Erdos101Incidence.p401 A row d
    exact fun p => @p68 ℝ A _ _
      (fun x => @Finset.decidableMem Pair (fun _ _ => Classical.propDecidable _) p (row x))
      _ d (fun _ _ => Iff.rfl) (hrow p)
  rw [hsum] at henergy
  exact henergy.trans (Nat.mul_le_mul_left _ hQ)
set_option maxHeartbeats 1200000 in
theorem p82 {A C : Finset ℝ} {T : Finset Triple} {b c : Pair} :
    c ∈ p18 A C T b ↔
      c ∈ C ×ˢ C ∧ ∃ x ∈ A, (x, b.1, c.1) ∈ T ∧ (x, b.2, c.2) ∈ T := by
  exact mem_filter
set_option maxHeartbeats 1200000 in
theorem p223 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {A C : Finset ℝ} {T : Finset Triple} (hT : Admissible w T) {b : Pair}
    (hb : (p18 A C T b).Nonempty) :
    ∃ P : PlanePoly, P ≠ 0 ∧ P.totalDegree ≤ K ∧
      ∀ c ∈ p18 A C T b, eval2 P (p3 c) = 0 := by
  obtain ⟨c, hc⟩ := hb
  obtain ⟨_, x, _, h₁, h₂⟩ := p82.mp hc
  refine ⟨w.primal (p3 b),
    w.primal_ne _ (hT (x, b.1, c.1) h₁).2.1 (hT (x, b.2, c.2) h₂).2.1,
    w.primal_degree _, ?_⟩
  intro c hc
  obtain ⟨_, x, _, h₁, h₂⟩ := p82.mp hc
  have h₁' := hT (x, b.1, c.1) h₁
  have h₂' := hT (x, b.2, c.2) h₂
  rw [w.primal_eval]
  exact (w.exact (p3 b) (p3 c) h₁'.2.2.2 h₂'.2.2.2).mpr
    ⟨(x : ℂ), w.regular x b.1 c.1 h₁'.2.2.2 h₁'.1,
      w.regular x b.2 c.2 h₂'.2.2.2 h₂'.1⟩
set_option maxHeartbeats 1200000 in
private theorem p255 (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (k : ℝ) * n ≤ ε * (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((k : ℝ) / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hkn : (k : ℝ) ≤ ε * n := by
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h := (div_lt_iff₀ hε).mp (hN.trans_le hn')
    linarith
  simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hkn (Nat.cast_nonneg n)
set_option maxHeartbeats 1200000 in
theorem p544 (hrect : p111)
    (hadd : p84) (hlift : p87)
    (hcollision : p107) (hshare : p112)
    (hpopular : p110) (hgrid : p109) : p206 := by
  intro d ε hε
  obtain ⟨L, hL⟩ := hrect (p48 d)
  obtain ⟨K, hK⟩ := hcollision (p48 d)
  obtain ⟨a, μ, loss, hcode⟩ := hpopular d K L
  obtain ⟨u, v, _, _, hgrid⟩ := hgrid K a μ
  obtain ⟨N₁, hN₁⟩ := Erdos101Incidence.p419
    ((d : ℝ) + 1) (u + loss) v (ε / 2) (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := p255 (K * d) (show 0 < ε / 2 by positivity)
  refine ⟨max N₁ N₂, fun n hn p F T hT => ?_⟩
  obtain ⟨hF, hdiv, hdeg, hsub, hz⟩ := hT
  obtain ⟨J, _, ⟨rect⟩⟩ := hL F hF hdeg
  obtain ⟨fixed, E, hE, hEL, hs⟩ := rect.slice (p532 hadd hlift p F J hF hdiv rect)
  obtain ⟨w, hw⟩ := hK F hF hdeg
  have hpr := p.inProduct.trans' hsub
  have hpairs := p299 hsub p.pairFibres
  obtain ⟨S, hST, hdel, hS⟩ := hw d n p.A p.B p.C T p.cardA p.cardB p.cardC hpr hpairs hz
  have hSpr := hST.trans hpr
  have hSf := p299 hST hpairs
  let row := p18 p.A p.C S
  let I := p61 p.B E
  obtain ⟨hc, hloss⟩ := hcode F w E hE hEL (hshare F K w J hF rect.forward fixed E hs)
    n p.A p.B p.C S p.cardA p.cardB p.cardC hSpr hSf hS
  have hQ : (S.card : ℝ)^2 ≤ ((d : ℝ) + 1) * n * (incidences (p.B ×ˢ p.B) row : ℝ) := by
    have h := p375 hSpr hSf
    have hb : (S.card : ℝ)^2 ≤ (p.A.card : ℝ) * d * (incidences (p.B ×ˢ p.B) row : ℝ) := by
      exact_mod_cast h
    have ha : (p.A.card : ℝ) ≤ n := by exact_mod_cast p.cardA
    have hd : (d : ℝ) ≤ (d : ℝ) + 1 := by linarith
    calc
      _ ≤ _ := hb
      _ = (d : ℝ) * p.A.card * (incidences (p.B ×ˢ p.B) row : ℝ) := by ring
      _ ≤ _ := by gcongr
  have hSb := hN₁ n ((le_max_left N₁ N₂).trans hn)
    (S.card : ℝ) (incidences (p.B ×ˢ p.B) row : ℝ) hQ (by
      intro s hs₁ hsn
      have hi := hgrid n s p.B p.C I row hs₁ hsn p.cardB p.cardC (filter_subset ..)
        (fun b _ => filter_subset ..) (by
          intro b _
          by_cases hb : (row b).Nonempty
          · exact p223 w hS hb
          · exact ⟨1, one_ne_zero, by simp, fun c hc => (hb ⟨c, hc⟩).elim⟩) hc
      have hreal : (incidences (p.B ×ˢ p.B) row : ℝ) ≤
          (loss : ℝ) * (n : ℝ)^2 + (incidences I row : ℝ) := by
        exact_mod_cast hloss
      have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs₁
      have hln : (loss : ℝ) * (n : ℝ)^2 ≤ (loss : ℝ) * s * (n : ℝ)^2 := by
        calc
          _ = (loss : ℝ) * 1 * (n : ℝ)^2 := by ring
          _ ≤ _ := by gcongr
      linarith [show (u + (loss : ℝ)) * s * (n : ℝ)^2 =
        u * s * (n : ℝ)^2 + (loss : ℝ) * s * (n : ℝ)^2 by ring])
  have hdel' : (T.card : ℝ) ≤ ((K * d : ℕ) : ℝ) * n + S.card := by exact_mod_cast hdel
  linarith [hN₂ n ((le_max_right N₁ N₂).trans hn)]
set_option maxHeartbeats 1200000 in
theorem p545 (hcover : p108) (hsmall : p206) :
    p207 := by
  intro d ε hε
  obtain ⟨K, hK⟩ := hcover d
  let η := ε / (2 * ((K : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N₁, hN₁⟩ := hsmall d η hη
  obtain ⟨N₂, hN₂⟩ := p255 K (show 0 < ε / 2 by positivity)
  refine ⟨max N₁ N₂, fun n hn p => ?_⟩
  obtain ⟨fs, rows, hcard, hrow, hsum⟩ := hK n p
  have hsum' : (p.triples.card : ℝ) ≤ (K : ℝ) * n + ∑ F ∈ fs, ((rows F).card : ℝ) := by
    exact_mod_cast hsum
  have hcard' : (fs.card : ℝ) ≤ K := by exact_mod_cast hcard
  have hηK : (K : ℝ) * η ≤ ε / 2 := by
    have heq : ((K : ℝ) + 1) * η = ε / 2 := by dsimp [η]; field_simp
    linarith
  have hrows : ∑ F ∈ fs, ((rows F).card : ℝ) ≤ (ε / 2) * (n : ℝ)^2 := by
    calc
      _ ≤ ∑ _F ∈ fs, η * (n : ℝ)^2 :=
        sum_le_sum (fun F hF => hN₁ n ((le_max_left N₁ N₂).trans hn) p F (rows F) (hrow F hF))
      _ = (fs.card : ℝ) * η * (n : ℝ)^2 := by simp [mul_assoc]
      _ ≤ (K : ℝ) * η * (n : ℝ)^2 := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hηK (by positivity)
  linarith [hN₂ n ((le_max_right N₁ N₂).trans hn)]
set_option maxHeartbeats 1200000 in
private theorem p178 {α β ι κ : Type*}
    [DecidableEq β] [DecidableEq ι] [DecidableEq κ] (S : Finset α) (f : α → β)
    (q : β → κ) (key : α → ι) (g : ι → κ) (hg : Function.Injective g)
    (hcomp : ∀ x, q (f x) = g (key x)) (d : ℕ)
    (hS : ∀ i, (S.filter (fun x => key x = i)).card ≤ d) (k : κ) :
    ((S.image f).filter (fun y => q y = k)).card ≤ d := by
  classical
  have hf : (S.image f).filter (fun y => q y = k) =
      (S.filter (fun x => q (f x) = k)).image f := by
    ext y
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hk⟩
      exact ⟨x, ⟨hx, hk⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hk⟩
  rw [hf]
  apply card_image_le.trans
  by_cases h : ∃ x ∈ S, q (f x) = k
  · obtain ⟨x, _, hx⟩ := h
    apply le_trans (card_le_card ?_) (hS (key x))
    intro y hy
    obtain ⟨hy, hky⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hy, hg ((hcomp y).symm.trans (hky.trans (hx.symm.trans (hcomp x))))⟩
  · have he : S.filter (fun x => q (f x) = k) = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x hx => h ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    simp [he]
set_option maxHeartbeats 1200000 in
private theorem p484 {α β γ α' β' γ' : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    [DecidableEq α'] [DecidableEq β'] [DecidableEq γ'] (S : Finset (α × β × γ))
    (f : α → α') (g : β → β') (h : γ → γ')
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    {d : ℕ} (hS : p16 S d) :
    p16 (S.image (fun t => (f t.1, g t.2.1, h t.2.2))) d := by
  classical
  let mapTriple (t : α × β × γ) : α' × β' × γ' := (f t.1, g t.2.1, h t.2.2)
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    refine p68 _ (q := fun t => (t.1, t.2.1) = (a, b))
      (fun _ _ => by rw [Prod.mk.injEq]) ?_
    exact p178 S mapTriple
      (fun t => (t.1, t.2.1)) (fun t => (t.1, t.2.1)) (Prod.map f g)
      (fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (hg (congrArg Prod.snd e)))
      (fun _ => rfl) d
      (fun ⟨a, b⟩ => p68 S (fun _ _ => by rw [Prod.mk.injEq]) (hS.1 a b)) (a, b)
  · intro a c
    refine p68 _ (q := fun t => (t.1, t.2.2) = (a, c))
      (fun _ _ => by rw [Prod.mk.injEq]) ?_
    exact p178 S mapTriple
      (fun t => (t.1, t.2.2)) (fun t => (t.1, t.2.2)) (Prod.map f h)
      (fun _ _ e => Prod.ext (hf (congrArg Prod.fst e)) (hh (congrArg Prod.snd e)))
      (fun _ => rfl) d
      (fun ⟨a, c⟩ => p68 S (fun _ _ => by rw [Prod.mk.injEq]) (hS.2.1 a c)) (a, c)
  · intro b c
    refine p68 _ (q := fun t => t.2 = (b, c))
      (fun _ _ => ⟨fun e => Prod.ext e.1 e.2, fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩⟩) ?_
    exact p178 S mapTriple
      Prod.snd Prod.snd (Prod.map g h)
      (fun _ _ e => Prod.ext (hg (congrArg Prod.fst e)) (hh (congrArg Prod.snd e)))
      (fun _ => rfl) d
      (fun ⟨b, c⟩ => p68 S
        (fun _ _ => ⟨fun e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩, fun e => Prod.ext e.1 e.2⟩)
        (hS.2.2 b c))
      (b, c)
set_option maxHeartbeats 1200000 in
open scoped Affine in
theorem p483 (hsmall : p207) : H3Real := by
  classical
  intro d ε hε
  obtain ⟨N, hN⟩ := hsmall d ε hε
  refine ⟨N, fun n hn G H I hiG hiH hiI hlG hlH hlI huG huH huI he
    U V W hU hV hW hzU hzV hzW hrU hrV hrW => ?_⟩
  let curves : Fin 3 → PlanePoly := ![G, H, I]
  have hi (i : Fin 3) : Irreducible (curves i) := by
    fin_cases i <;> assumption
  have hl (i : Fin 3) : 2 ≤ (curves i).totalDegree := by
    fin_cases i <;> assumption
  have hu (i : Fin 3) : (curves i).totalDegree ≤ d := by
    fin_cases i <;> assumption
  let realPart (p : Point) : Fin 2 → ℝ := fun i => (p i).re
  let S := (U ∪ V ∪ W).image realPart
  obtain ⟨s, hsep, P, hP, hdP, hexact⟩ :=
    p444 S d curves (fun i => by have := hl i; omega) hu
      (fun p q hpq B hB => H3LineSection.prove_H2 I p q B hiI hlI hpq hB)
  let φ (p : Point) : ℝ := (p 0).re + s * (p 1).re
  have hreal : RealSample (U ∪ V ∪ W) := by
    intro p hp i
    rcases mem_union.mp hp with huv | hw
    · rcases mem_union.mp huv with hu | hv
      · exact hrU p hu i
      · exact hrV p hv i
    · exact hrW p hw i
  have hproj : Set.InjOn φ (↑(U ∪ V ∪ W) : Set Point) := by
    intro p hp q hq hpq
    have h := hsep (mem_image_of_mem realPart hp) (mem_image_of_mem realPart hq) hpq
    funext i
    exact Complex.ext (congrFun h i) ((hreal p hp i).trans (hreal q hq i).symm)
  have hcast (p : Point) (hp : p ∈ U ∪ V ∪ W) :
      (φ p : ℂ) = p 0 + (s : ℂ) * p 1 := by
    apply Complex.ext <;> simp [φ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, hreal p hp]
  have hUS : U ⊆ U ∪ V ∪ W := subset_union_left.trans subset_union_left
  have hVS : V ⊆ U ∪ V ∪ W := subset_union_right.trans subset_union_left
  have hWS : W ⊆ U ∪ V ∪ W := subset_union_right
  have hφ (X : Finset Point) (hX : X ⊆ U ∪ V ∪ W) :
      Function.Injective (fun x : X => φ x) :=
    fun p q e => Subtype.ext (hproj (hX p.2) (hX q.2) e)
  let f (t : U × V × W) : Triple := (φ t.1, φ t.2.1, φ t.2.2)
  have hf : Function.Injective f := by
    intro a b e
    exact Prod.ext (hφ U hUS (congrArg Prod.fst e))
      (Prod.ext (hφ V hVS (congrArg (fun t : Triple => t.2.1) e))
        (hφ W hWS (congrArg (fun t : Triple => t.2.2) e)))
  let T := (p40 U V W).image f
  have lineBound (X : Finset Point) (F : PlanePoly) (hF : Irreducible F)
      (h₁ : 2 ≤ F.totalDegree) (h₂ : F.totalDegree ≤ d)
      (hX : ∀ p ∈ X, eval p F = 0) : LineBound X d := by
    intro p q hpq
    exact (H3LineSection.prove_H2 F p q _ hF h₁ hpq
      (fun r hr => ⟨(mem_filter.mp hr).2, hX r (mem_filter.mp hr).1⟩)).trans h₂
  let σ := p194 (s : ℂ)
  let p : p17 d n := {
    curves := fun i => σ (curves i)
    irreducible := fun i => (hi i).map σ.toMulEquiv
    minDegree := fun i => (p203 (s : ℂ) (curves i)).symm ▸ hl i
    maxDegree := fun i => (p203 (s : ℂ) (curves i)).symm ▸ hu i
    eligible := by
      rcases he with hne | h₄
      · left
        intro e
        apply hne
        simpa [σ, curves] using e.map σ.symm.toRingEquiv.toMonoidHom
      · right
        rw [p203]
        exact h₄
    A := U.image φ
    B := V.image φ
    C := W.image φ
    cardA := card_image_le.trans hU
    cardB := card_image_le.trans hV
    cardC := card_image_le.trans hW
    triples := T
    inProduct := by
      intro z hz
      obtain ⟨t, _, rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem φ t.1.2,
        mem_product.mpr ⟨mem_image_of_mem φ t.2.1.2, mem_image_of_mem φ t.2.2.2⟩⟩
    pairFibres := p484 (p40 U V W) _ _ _ (hφ U hUS) (hφ V hVS) (hφ W hWS)
      (p308 (lineBound U G hiG hlG huG hzU)
        (lineBound V H hiH hlH huH hzV) (lineBound W I hiI hlI huI hzW))
    projection := P
    projection_ne := hP
    degree_projection := hdP
    onProjection := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      have hproper := p54.mp ht
      have hdet := (p288 hproper.1).mp hproper.2.2.2
      have ha := hcast t.1 (hUS t.1.2)
      have hb := hcast t.2.1 (hVS t.2.1.2)
      have hc := hcast t.2.2 (hWS t.2.2.2)
      change eval3 P (φ t.1) (φ t.2.1) (φ t.2.2) = 0
      refine (hexact _ _ _).mpr ⟨t.1.val 1, t.2.1.val 1, t.2.2.val 1, ?_, ?_, ?_, ?_⟩
      · rw [ha, add_sub_cancel_right]
        rw [show ![t.1.val 0, t.1.val 1] = t.1.val by funext i; fin_cases i <;> rfl]
        exact hzU t.1 t.1.2
      · rw [hb, add_sub_cancel_right]
        rw [show ![t.2.1.val 0, t.2.1.val 1] = t.2.1.val by funext i; fin_cases i <;> rfl]
        exact hzV t.2.1 t.2.1.2
      · rw [hc, add_sub_cancel_right]
        rw [show ![t.2.2.val 0, t.2.2.val 1] = t.2.2.val by funext i; fin_cases i <;> rfl]
        exact hzW t.2.2 t.2.2.2
      · rw [ha, hb, hc]
        dsimp [area] at hdet
        linear_combination hdet
    exactProjection := by
      intro x y z
      simpa only [eval3, σ, p414] using hexact x y z }
  have hbound := hN n hn p
  change (T.card : ℝ) ≤ ε * (n : ℝ)^2 at hbound
  rw [show T.card = (p40 U V W).card from card_image_of_injective _ hf,
    p216] at hbound
  have hfilter : ((U ×ˢ (V ×ˢ W)).filter fun t => Proper t.1 t.2.1 t.2.2) =
      ((U ×ˢ (V ×ˢ W)).filter fun t =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℂ, t.1, t.2.1]) :=
    filter_congr (fun _ _ => Iff.rfl)
  rwa [hfilter] at hbound
set_option maxHeartbeats 1200000 in
theorem assembly :
    (p108 ∧ p111 ∧ p84 ∧ p87 ∧
      p107 ∧ p112 ∧ p110 ∧
      p109) → H3ElekesSzabo.H3Real := by
  rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩
  exact p483
    (p545 h₁ (p544 h₂ h₃ h₄ h₅ h₆ h₇ h₈))
end
end H3Campaign
namespace H3Campaign.T01
open Finset MvPolynomial UniqueFactorizationMonoid Erdos101.Hypergraph
open scoped Classical BigOperators
noncomputable local instance : StrongNormalizationMonoid Tripoly :=
  UniqueFactorizationMonoid.strongNormalizationMonoid
private theorem p353 (s : Multiset Tripoly)
    (hs : ∀ F ∈ s, Irreducible F) : s.card ≤ s.prod.totalDegree := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons F s ih =>
    have hF := hs F (Multiset.mem_cons_self _ _)
    have hs' : ∀ G ∈ s, Irreducible G :=
      fun G hG => hs G (Multiset.mem_cons_of_mem hG)
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero fun h => (hs' 0 h).ne_zero rfl
    have hdeg : 1 ≤ F.totalDegree := by
      by_contra! h
      have heq := totalDegree_eq_zero_iff_eq_C.mp (Nat.lt_one_iff.mp h)
      have hc : F.coeff 0 ≠ 0 := by
        intro hc
        exact hF.ne_zero (by simpa [hc] using heq)
      exact hF.not_isUnit (isUnit_iff_totalDegree_of_isReduced.mpr
        ⟨isUnit_iff_ne_zero.mpr hc, Nat.lt_one_iff.mp h⟩)
    rw [Multiset.card_cons, Multiset.prod_cons, totalDegree_mul_of_isDomain hF.ne_zero hprod]
    simpa [Nat.add_comm] using Nat.add_le_add hdeg (ih hs')
private theorem p457 {P : Tripoly} (hP : P ≠ 0) :
    (normalizedFactors P).toFinset.card ≤ P.totalDegree := by
  refine (Multiset.toFinset_card_le _).trans ((p353 _
    irreducible_of_normalized_factor).trans ?_)
  obtain ⟨u, hu⟩ := prod_normalizedFactors hP
  have hprod : (normalizedFactors P).prod ≠ 0 := fun h => hP (by rw [← hu, h, zero_mul])
  have hdeg := congrArg totalDegree hu
  rw [totalDegree_mul_of_isDomain hprod u.isUnit.ne_zero,
    (isUnit_iff_totalDegree_of_isReduced.mp u.isUnit).2, Nat.add_zero] at hdeg
  exact hdeg.le
private theorem p559 {P : Tripoly} (hP : P ≠ 0) {t : Triple}
    (ht : p52 P t) :
    ∃ F ∈ (normalizedFactors P).toFinset, p52 F t := by
  let e : Tripoly →+* ℂ := eval ![(t.1 : ℂ), (t.2.1 : ℂ), (t.2.2 : ℂ)]
  obtain ⟨u, hu⟩ := prod_normalizedFactors hP
  change e P = 0 at ht
  rw [← hu, map_mul] at ht
  have hz : e (normalizedFactors P).prod = 0 :=
    (mul_eq_zero.mp ht).resolve_right (u.isUnit.map e).ne_zero
  rw [map_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hz
  obtain ⟨F, hF, hz⟩ := hz
  exact ⟨F, Multiset.mem_toFinset.mpr hF, hz⟩
private theorem p495 {F : Tripoly} {i : Fin 3}
    (hi : degreeOf i F = 0) :
    ∃ Q : PlanePoly, rename i.succAbove Q = F ∧ Q.totalDegree ≤ F.totalDegree := by
  have hvars : ↑F.vars ⊆ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    intro j hj
    change j ∈ F.vars at hj
    change j ≠ i
    intro hji
    subst j
    obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp hj
    exact (Finsupp.mem_support_iff.mp hmi)
      (Nat.eq_zero_of_le_zero (hi ▸ monomial_le_degreeOf i hm))
  obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range F i.succAbove
    Fin.succAbove_right_injective hvars
  let inverse := Function.invFun i.succAbove
  have hleft : inverse ∘ i.succAbove = id :=
    (Function.leftInverse_invFun Fin.succAbove_right_injective).comp_eq_id
  refine ⟨Q, hQ, ?_⟩
  have hback : rename inverse F = Q := by
    rw [← hQ, rename_rename, hleft, rename_id_apply]
  simpa only [hback] using totalDegree_rename_le inverse F
private def pairOf (i : Fin 3) (t : Triple) : Pair :=
  let x : Fin 3 → ℝ := ![t.1, t.2.1, t.2.2]
  (x (i.succAbove 0), x (i.succAbove 1))
private theorem p411 {i : Fin 3} {Q : PlanePoly} {F : Tripoly}
    (hQ : rename i.succAbove Q = F) (t : Triple) :
    eval2 Q (p3 (pairOf i t)) = eval3 F t.1 t.2.1 t.2.2 := by
  rw [← hQ, eval3, eval_rename, eval2]
  have hcoords : ![(p3 (pairOf i t)).1, (p3 (pairOf i t)).2] =
      ![(t.1 : ℂ), (t.2.1 : ℂ), (t.2.2 : ℂ)] ∘ i.succAbove := by
    funext j
    fin_cases j <;> fin_cases i <;> rfl
  rw [hcoords]
private theorem p114 {Q : PlanePoly} (hQ : Q ≠ 0) (A B : Finset ℝ) :
    ((A ×ˢ B).filter (fun b => eval2 Q (p3 b) = 0)).card ≤
      Q.totalDegree * (A.card + B.card) := by
  let cast : ℝ ↪ ℂ := ⟨Complex.ofReal, Complex.ofReal_injective⟩
  have hcast : ((A ×ˢ B).filter (fun b => eval2 Q (p3 b) = 0)).card ≤
      (((A.map cast) ×ˢ (B.map cast)).filter (fun b => eval ![b.1, b.2] Q = 0)).card := by
    apply card_le_card_of_injOn p3
    · intro b hb
      obtain ⟨hAB, hzero⟩ := mem_filter.mp hb
      obtain ⟨hA, hB⟩ := mem_product.mp hAB
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_map.mpr ⟨b.1, hA, rfl⟩, mem_map.mpr ⟨b.2, hB, rfl⟩⟩, hzero⟩
    · intro a _ b _ hab
      exact Prod.ext (cast.injective (congrArg Prod.fst hab))
        (cast.injective (congrArg Prod.snd hab))
  exact hcast.trans (by simpa using H3Polynomial.p204 hQ (A.map cast) (B.map cast))
private theorem p509 {d n : ℕ} (p : p17 d n)
    (i : Fin 3) (b : Pair) :
    (p.triples.filter (fun t => pairOf i t = b)).card ≤ d := by
  fin_cases i
  · change (p.triples.filter fun t => (t.2.1, t.2.2) = (b.1, b.2)).card ≤ d
    simpa only [Prod.mk.injEq] using p.pairFibres.2.2 b.1 b.2
  · change (p.triples.filter fun t => (t.1, t.2.2) = (b.1, b.2)).card ≤ d
    simpa only [Prod.mk.injEq] using p.pairFibres.2.1 b.1 b.2
  · change (p.triples.filter fun t => (t.1, t.2.1) = (b.1, b.2)).card ≤ d
    simpa only [Prod.mk.injEq] using p.pairFibres.1 b.1 b.2
private theorem p494 {d n : ℕ} (p : p17 d n) {F : Tripoly}
    (hF : F ≠ 0) (hdeg : F.totalDegree ≤ p48 d) {i : Fin 3}
    (hi : degreeOf i F = 0) :
    (p.triples.filter (p52 F)).card ≤ 2 * d * p48 d * n := by
  obtain ⟨Q, hQ, hdQ⟩ := p495 hi
  have hQne : Q ≠ 0 := by
    rintro rfl
    exact hF (by simpa using hQ.symm)
  let axes : Fin 3 → Finset ℝ := ![p.A, p.B, p.C]
  let A := axes (i.succAbove 0)
  let B := axes (i.succAbove 1)
  let Z := (A ×ˢ B).filter fun b => eval2 Q (p3 b) = 0
  let S := p.triples.filter (p52 F)
  have haxes (j : Fin 3) : (axes j).card ≤ n := by
    fin_cases j
    · exact p.cardA
    · exact p.cardB
    · exact p.cardC
  have hZ : Z.card ≤ p48 d * (n + n) :=
    (p114 hQne A B).trans
      (Nat.mul_le_mul (hdQ.trans hdeg) (Nat.add_le_add (haxes _) (haxes _)))
  have hmap : ∀ t ∈ S, pairOf i t ∈ Z := by
    intro t ht
    obtain ⟨hp, hz⟩ := mem_filter.mp ht
    obtain ⟨ha, hbc⟩ := mem_product.mp (p.inProduct hp)
    obtain ⟨hb, hc⟩ := mem_product.mp hbc
    refine mem_filter.mpr ⟨mem_product.mpr ?_, (p411 hQ t).trans hz⟩
    fin_cases i
    · exact ⟨hb, hc⟩
    · exact ⟨ha, hc⟩
    · exact ⟨ha, hb⟩
  change S.card ≤ _
  calc
    S.card = ∑ b ∈ Z, (S.filter (fun t => pairOf i t = b)).card :=
      card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _b ∈ Z, d := by
      refine sum_le_sum fun b _ => ?_
      exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (p509 p i b)
    _ = Z.card * d := by simp
    _ ≤ p48 d * (n + n) * d := Nat.mul_le_mul_right _ hZ
    _ = 2 * d * p48 d * n := by ring
theorem proof : p108 := by
  unfold p108
  intro d
  let D := p48 d
  let K := D + 2 * d * D ^ 2
  refine ⟨K, ?_⟩
  intro n p
  let all := (normalizedFactors p.projection).toFinset
  let good := all.filter fun F => ∀ i : Fin 3, 0 < degreeOf i F
  let bad := all.filter fun F => ¬ ∀ i : Fin 3, 0 < degreeOf i F
  let rows := fun F => p.triples.filter (p52 F)
  have hall : all.card ≤ D := (p457 p.projection_ne).trans p.degree_projection
  have hfactor (F : Tripoly) (hF : F ∈ all) :
      Irreducible F ∧ F ∣ p.projection ∧ F.totalDegree ≤ D := by
    have hm := Multiset.mem_toFinset.mp hF
    have hdvd := dvd_of_mem_normalizedFactors hm
    exact ⟨irreducible_of_normalized_factor _ hm, hdvd,
      (totalDegree_le_of_dvd_of_isDomain hdvd p.projection_ne).trans p.degree_projection⟩
  refine ⟨good, rows, ?_, ?_, ?_⟩
  · exact (card_le_card (filter_subset _ _)).trans (hall.trans (Nat.le_add_right _ _))
  · intro F hF
    obtain ⟨hm, hs⟩ := mem_filter.mp hF
    obtain ⟨hirr, hdvd, hdeg⟩ := hfactor F hm
    exact ⟨⟨hirr, hs⟩, hdvd, hdeg, filter_subset _ _, fun t ht => (mem_filter.mp ht).2⟩
  have hcover : p.triples.card ≤ ∑ F ∈ all, (rows F).card := by
    refine (card_le_card (t := all.biUnion rows) ?_).trans card_biUnion_le
    intro t ht
    obtain ⟨F, hF, hz⟩ := p559 p.projection_ne (p.onProjection t ht)
    exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨ht, hz⟩⟩
  have hbad : ∑ F ∈ bad, (rows F).card ≤ (2 * d * D ^ 2) * n := by
    calc
      ∑ F ∈ bad, (rows F).card ≤ ∑ _F ∈ bad, 2 * d * D * n := by
        refine sum_le_sum fun F hF => ?_
        obtain ⟨hm, hmissing⟩ := mem_filter.mp hF
        push Not at hmissing
        obtain ⟨i, hi⟩ := hmissing
        obtain ⟨hirr, _, hdeg⟩ := hfactor F hm
        exact p494 p hirr.ne_zero hdeg (Nat.eq_zero_of_le_zero hi)
      _ = bad.card * (2 * d * D * n) := by simp
      _ ≤ D * (2 * d * D * n) :=
        Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hall)
      _ = (2 * d * D ^ 2) * n := by ring
  have hsplit : (∑ F ∈ good, (rows F).card) + ∑ F ∈ bad, (rows F).card =
      ∑ F ∈ all, (rows F).card := sum_filter_add_sum_filter_not all _ _
  rw [← hsplit] at hcover
  have hloss : (2 * d * D ^ 2) * n ≤ K * n :=
    Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  exact hcover.trans ((Nat.add_le_add_left (hbad.trans hloss) _).trans_eq (Nat.add_comm _ _))
end H3Campaign.T01
namespace H3Campaign.T02
open MvPolynomial H3ElekesSzabo
open scoped Classical BigOperators
noncomputable section
private theorem p519 {F : Tripoly} {i : Fin 3}
    (hi : 0 < F.degreeOf i) : pderiv i F ≠ 0 := by
  rw [degreeOf_eq_sup, Finset.lt_sup_iff] at hi
  obtain ⟨s, hs, hsi⟩ := hi
  let t := s - Finsupp.single i 1
  have ht : t + Finsupp.single i 1 = s := Finsupp.sub_add_single_one_cancel hsi.ne'
  intro h
  have hz := coeff_pderiv (i := i) F t
  rw [h, coeff_zero, ht] at hz
  exact (mul_ne_zero (mem_support_iff.mp hs) (by exact_mod_cast Nat.succ_ne_zero (t i))) hz.symm
private theorem p302 {F : Tripoly} {i : Fin 3} (hi : 0 < F.degreeOf i) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hF : 0 < F.totalDegree := hi.trans_le (degreeOf_le_totalDegree F i)
  rw [totalDegree, Finset.sup_lt_iff hF]
  intro s hs
  have hmem : s + Finsupp.single i 1 ∈ F.support := by
    apply mem_support_iff.mpr
    intro hz
    exact (mem_support_iff.mp hs) (by rw [coeff_pderiv, hz, zero_mul])
  have hsum := le_totalDegree hmem
  simp [Finsupp.sum_add_index'] at hsum
  omega
private theorem p518 (F : Tripoly) (i : Fin 3) :
    (pderiv i F).totalDegree ≤ F.totalDegree := by
  by_cases h : 0 < F.degreeOf i
  · exact (p302 h).le
  · have hn : i ∉ F.vars := mt mem_vars_iff_degreeOf_ne_zero.mp (by omega)
    simp [pderiv_eq_zero_of_notMem_vars hn]
private def p22 (F : Tripoly) : Tripoly := rename (finRotate 3) F
private def p21 (F : Tripoly) : ℕ := (p22 F).degreeOf 0
private def leading (F : Tripoly) : PlanePoly :=
  (finSuccEquiv ℂ 2 (p22 F)).coeff (p21 F)
private theorem p508 (F : Tripoly) : p21 F = F.degreeOf 2 := by
  exact degreeOf_rename_of_injective (finRotate 3).injective 2
private theorem p102 {F : Tripoly} (hF : p6 F) : p21 F ≠ 0 := by
  rw [p508]
  exact (hF.2 2).ne'
private theorem p171 (F : Tripoly) (x y z : ℂ) :
    eval (Fin.cons z (![x, y] : Fin 2 → ℂ)) (p22 F) = eval3 F x y z := by
  rw [p22, eval_rename, eval3]
  apply congrArg (fun v => eval v F)
  funext i
  fin_cases i <;> rfl
private theorem p245 {k m n : ℕ}
    {f g : MvPolynomial (Fin (k + 1)) ℂ}
    (hf : f.degreeOf 0 ≤ m) (hg : g.degreeOf 0 ≤ n) (hm : m ≠ 0)
    {a : Fin k → ℂ} {t : ℂ}
    (hfz : eval (Fin.cons t a) f = 0) (hgz : eval (Fin.cons t a) g = 0) :
    eval a (p31 f g m n) = 0 := by
  let f₁ := (finSuccEquiv ℂ k f).map (eval a)
  let g₁ := (finSuccEquiv ℂ k g).map (eval a)
  have hf₁ : f₁.natDegree ≤ m :=
    Polynomial.natDegree_map_le.trans (by rwa [natDegree_finSuccEquiv])
  have hg₁ : g₁.natDegree ≤ n :=
    Polynomial.natDegree_map_le.trans (by rwa [natDegree_finSuccEquiv])
  obtain ⟨u, v, _, _, h⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f₁ g₁ hf₁ hg₁ (Or.inl hm)
  rw [eval_eq_eval_mv_eval'] at hfz hgz
  change f₁.eval t = 0 at hfz
  change g₁.eval t = 0 at hgz
  have he := congrArg (Polynomial.evalRingHom t) h
  have hz : f₁.resultant g₁ m n = 0 := by simpa [hfz, hgz] using he.symm
  simpa only [f₁, g₁, p31, Polynomial.resultant_map_map] using hz
private def p99 (F : Tripoly) (i : Fin 3) : PlanePoly :=
  p31 (p22 F) (p22 (pderiv i F))
    (p21 F) (p21 (pderiv i F))
private def guard (F : Tripoly) : PlanePoly :=
  leading F * ∏ i : Fin 3, p99 F i
private theorem p481 {F : Tripoly} (hF : p6 F) (i : Fin 3) :
    p99 F i ≠ 0 := by
  let e := renameEquiv ℂ (finRotate 3)
  have hf : Irreducible (p22 F) :=
    (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF.1
  have hg : p22 (pderiv i F) ≠ 0 :=
    fun h => p519 (hF.2 i) (e.injective (h.trans e.map_zero.symm))
  have hd : (p22 (pderiv i F)).totalDegree < (p22 F).totalDegree := by
    change (e (pderiv i F)).totalDegree < (e F).totalDegree
    rw [totalDegree_renameEquiv, totalDegree_renameEquiv]
    exact p302 (hF.2 i)
  exact p166 hf (p102 hF) hg hd
private theorem guard_ne {F : Tripoly} (hF : p6 F) : guard F ≠ 0 := by
  have hF' : p22 F ≠ 0 := by
    intro hz
    exact p102 hF (by simp [p21, hz])
  have hl : leading F ≠ 0 := by
    rw [leading, p21, ← natDegree_finSuccEquiv, Polynomial.coeff_natDegree]
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro hz
    exact hF' ((finSuccEquiv ℂ 2).injective (hz.trans (map_zero (finSuccEquiv ℂ 2)).symm))
  exact mul_ne_zero hl (Finset.prod_ne_zero_iff.mpr fun i _ => p481 hF i)
private theorem p482 {F : Tripoly} {x y : ℂ} (h : eval2 (guard F) (x, y) ≠ 0) :
    eval2 (leading F) (x, y) ≠ 0 :=
  (mul_ne_zero_iff.mp (by simpa only [eval2, guard, map_mul] using h)).1
private theorem p100 {F : Tripoly} (hF : p6 F) {x y z : ℂ}
    (hg : eval2 (guard F) (x, y) ≠ 0) (hz : eval3 F x y z = 0) : p9 F x y z := by
  refine ⟨hz, fun i hi => ?_⟩
  have hr : eval2 (p99 F i) (x, y) = 0 :=
    p245 le_rfl le_rfl (p102 hF)
      ((p171 F x y z).trans hz) ((p171 (pderiv i F) x y z).trans hi)
  have hp : ∀ i : Fin 3, eval2 (p99 F i) (x, y) ≠ 0 := by
    have hprod : (∏ j : Fin 3, eval2 (p99 F j) (x, y)) ≠ 0 :=
      (mul_ne_zero_iff.mp (by simpa only [eval2, guard, map_mul, map_prod] using hg)).2
    exact fun j => Finset.prod_ne_zero_iff.mp hprod j (Finset.mem_univ j)
  exact hp i hr
private abbrev Corner := Fin 4 × Fin 4
private def point : (k : ℕ) → (Fin 4 → ℂ) → (Fin k → ℂ) → Fin (4 + k) → ℂ
  | 0, a, _ => a
  | k + 1, a, w => Fin.cons (w 0) (point k a (Fin.tail w))
private theorem point_base (k : ℕ) (a : Fin 4 → ℂ) (w : Fin k → ℂ) (i : Fin 4) :
    point k a w (i.addNat k) = a i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (Fin.cons (w 0) (point k a (Fin.tail w)) : Fin ((4 + k) + 1) → ℂ)
      (i.addNat k).succ = a i
    exact ih (Fin.tail w)
private def outputVar {k : ℕ} : Fin k → Fin (4 + k) :=
  Fin.castLE (Nat.le_add_left k 4)
private theorem p520 (k : ℕ) (a : Fin 4 → ℂ) (w : Fin k → ℂ) (i : Fin k) :
    point k a w (outputVar i) = w i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change (Fin.cons (w 0) (point k a (Fin.tail w)) : Fin ((4 + k) + 1) → ℂ)
        (outputVar j).succ = w j.succ
      exact ih (Fin.tail w) j
private def liftBase (k : ℕ) (c : Corner) (j : Fin 2) : Fin (4 + k) :=
  (![c.1, c.2] : Fin 2 → Fin 4) j |>.addNat k
private def liftCorner (F : Tripoly) (k : ℕ) (c : Corner) :
    MvPolynomial (Fin (4 + (k + 1))) ℂ :=
  rename (Fin.cons 0 (fun j => (liftBase k c j).succ)) (p22 F)
private theorem p305 (k : ℕ) (a : Fin 4 → ℂ) (w : Fin k → ℂ) (c : Corner) :
    point k a w ∘ liftBase k c = ![a c.1, a c.2] := by
  funext j
  fin_cases j <;> exact point_base k a w _
private theorem p247 (F : Tripoly) (k : ℕ) (a : Fin 4 → ℂ)
    (w : Fin k → ℂ) (c : Corner) (t : ℂ) :
    eval (Fin.cons t (point k a w)) (liftCorner F k c) = eval3 F (a c.1) (a c.2) t := by
  rw [liftCorner, eval_rename, ← p171]
  apply congrArg (fun v => eval v (p22 F))
  funext j
  refine Fin.cases rfl (fun i => ?_) j
  simpa only [Function.comp_apply, Fin.cons_succ] using congrFun (p305 k a w c) i
private theorem p267 (F : Tripoly) (k : ℕ) (c : Corner) :
    finSuccEquiv ℂ (4 + k) (liftCorner F k c) =
      (finSuccEquiv ℂ 2 (p22 F)).map (rename (liftBase k c)).toRingHom := by
  let f : Fin 3 → Fin (4 + (k + 1)) := Fin.cons 0 (fun j => (liftBase k c j).succ)
  have h :
      (finSuccEquiv ℂ (4 + k)).toAlgHom.comp (rename f) =
        (Polynomial.mapAlgHom (rename (liftBase k c))).comp (finSuccEquiv ℂ 2).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [f, finSuccEquiv_X_zero, Polynomial.coe_mapAlgHom]
    · simp [f, finSuccEquiv_X_succ, Polynomial.coe_mapAlgHom]
  exact DFunLike.congr_fun h (p22 F)
private theorem p283 (F : Tripoly) (k : ℕ) (c : Corner) :
    (liftCorner F k c).degreeOf 0 ≤ p21 F := by
  calc
    (liftCorner F k c).degreeOf 0 =
        (finSuccEquiv ℂ (4 + k) (liftCorner F k c)).natDegree :=
      (natDegree_finSuccEquiv _).symm
    _ = ((finSuccEquiv ℂ 2 (p22 F)).map (rename (liftBase k c)).toRingHom).natDegree :=
      congrArg Polynomial.natDegree (p267 F k c)
    _ ≤ (finSuccEquiv ℂ 2 (p22 F)).natDegree := Polynomial.natDegree_map_le
    _ = p21 F := natDegree_finSuccEquiv _
private theorem p488 (F : Tripoly) (k : ℕ) (c : Corner) :
    (liftCorner F k c).totalDegree ≤ F.totalDegree :=
  (totalDegree_rename_le _ _).trans (totalDegree_rename_le _ _)
private theorem p409 (F : Tripoly) (k : ℕ) (a : Fin 4 → ℂ)
    (w : Fin k → ℂ) (c : Corner) :
    eval (point k a w) ((finSuccEquiv ℂ (4 + k) (liftCorner F k c)).coeff (p21 F)) =
      eval2 (leading F) (a c.1, a c.2) := by
  rw [p267, Polynomial.coeff_map]
  change eval (point k a w) (rename (liftBase k c) (leading F)) = _
  rw [eval_rename, p305]
  rfl
private def nextBound (D B : ℕ) : ℕ := (D + B) * max D B
private def finalBound (D : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | k + 1, B => finalBound D k (nextBound D B)
private def p94 (F : Tripoly) (D : ℕ) :
    (cs : List Corner) → ℕ → MvPolynomial (Fin (4 + cs.length)) ℂ → FourPoly
  | [], _, P => P
  | c :: cs, B, P =>
    p94 F D cs (nextBound D B)
      (p31 (liftCorner F cs.length c) P (p21 F) B)
private theorem p167 {F : Tripoly} {D B k : ℕ} (c : Corner)
    {P : MvPolynomial (Fin (4 + (k + 1))) ℂ}
    (hF : F.totalDegree ≤ D) (hP : P.totalDegree ≤ B) :
    (p31 (liftCorner F k c) P (p21 F) B).totalDegree ≤ nextBound D B := by
  have hm : p21 F ≤ D :=
    (degreeOf_le_totalDegree _ _).trans ((totalDegree_rename_le _ _).trans hF)
  exact (p322 _ _ _ _).trans
    (Nat.mul_le_mul (Nat.add_le_add_right hm B)
      (max_le_max ((p488 F k c).trans hF) hP))
private theorem p398 {F : Tripoly} {D : ℕ} (hF : F.totalDegree ≤ D)
    (cs : List Corner) (B : ℕ) (P : MvPolynomial (Fin (4 + cs.length)) ℂ)
    (hP : P.totalDegree ≤ B) :
    (p94 F D cs B P).totalDegree ≤ finalBound D cs.length B := by
  induction cs generalizing B with
  | nil => exact hP
  | cons c cs ih => exact ih _ _ (p167 c hF hP)
private def p119 (F : Tripoly) (a : Fin 4 → ℂ) :
    (cs : List Corner) → (Fin cs.length → ℂ) → Prop
  | [], _ => True
  | c :: cs, w => eval3 F (a c.1) (a c.2) (w 0) = 0 ∧ p119 F a cs (Fin.tail w)
private def p176 (F : Tripoly) (a : Fin 4 → ℂ) : List Corner → Prop
  | [] => True
  | c :: cs => eval2 (guard F) (a c.1, a c.2) ≠ 0 ∧ p176 F a cs
private theorem p399 {F : Tripoly} {D : ℕ}
    (hm : p21 F ≠ 0) (hF : F.totalDegree ≤ D) (a : Fin 4 → ℂ)
    (cs : List Corner) (B : ℕ) (P : MvPolynomial (Fin (4 + cs.length)) ℂ)
    (hP : P.totalDegree ≤ B) (w : Fin cs.length → ℂ)
    (hw : p119 F a cs w) (hz : eval (point cs.length a w) P = 0) :
    eval a (p94 F D cs B P) = 0 := by
  induction cs generalizing B with
  | nil => exact hz
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := hw
    have hstep : eval (point cs.length a (Fin.tail w))
        (p31 (liftCorner F cs.length c) P (p21 F) B) = 0 :=
      p245 (k := 4 + cs.length)
        (p283 F cs.length c) ((degreeOf_le_totalDegree P 0).trans hP)
        hm ((p247 F cs.length a (Fin.tail w) c (w 0)).trans hc) hz
    exact ih _ _ (p167 c hF hP) (Fin.tail w) hcs hstep
private theorem p400 {F : Tripoly} {D : ℕ}
    (hm : p21 F ≠ 0) (hF : F.totalDegree ≤ D) (a : Fin 4 → ℂ)
    (cs : List Corner) (B : ℕ) (P : MvPolynomial (Fin (4 + cs.length)) ℂ)
    (hP : P.totalDegree ≤ B) (hg : p176 F a cs)
    (hz : eval a (p94 F D cs B P) = 0) :
    ∃ w, p119 F a cs w ∧ eval (point cs.length a w) P = 0 := by
  induction cs generalizing B with
  | nil => exact ⟨Fin.elim0, trivial, hz⟩
  | cons c cs ih =>
    obtain ⟨hc, hcs⟩ := hg
    obtain ⟨w, hw, hres⟩ := ih _ _ (p167 c hF hP) hcs hz
    have hl : eval (point cs.length a w)
        ((finSuccEquiv ℂ (4 + cs.length) (liftCorner F cs.length c)).coeff (p21 F)) ≠ 0 :=
      (p409 F cs.length a w c).trans_ne (p482 hc)
    obtain ⟨t, ht, htP⟩ := (p168 (k := 4 + cs.length)
      (p283 F cs.length c) ((degreeOf_le_totalDegree P 0).trans hP)
      hm (point cs.length a w) hl).mp hres
    refine ⟨Fin.cons t w, ⟨?_, ?_⟩, ?_⟩
    · exact (p247 F cs.length a w c t).symm.trans ht
    · simpa only [Fin.tail_cons] using hw
    · simpa only [List.length_cons, point, Fin.cons_zero, Fin.tail_cons] using htP
private def corners : List Corner := [(0, 2), (0, 3), (1, 2), (1, 3)]
private def corner (j : Fin 4) : Corner := corners.get j
private def p118 (F : Tripoly) (i : Fin 3) (j : Fin 4) :
    MvPolynomial (Fin 8) ℂ :=
  rename ![(corner j).1.addNat 4, (corner j).2.addNat 4, outputVar j] (pderiv i F)
private theorem p408 (F : Tripoly) (i : Fin 3) (j : Fin 4) (a w : Fin 4 → ℂ) :
    eval (point 4 a w) (p118 F i j) =
      eval3 (pderiv i F) (a (corner j).1) (a (corner j).2) (w j) := by
  rw [p118, eval_rename, eval3]
  apply congrArg (fun v => eval v (pderiv i F))
  funext l
  fin_cases l
  · exact point_base 4 a w _
  · exact point_base 4 a w _
  · exact p520 4 a w j
private def p90 (F : Tripoly) : MvPolynomial (Fin 8) ℂ :=
  let u := p118 F
  u 1 0 * u 0 1 * u 0 2 * u 1 3 - u 0 0 * u 1 1 * u 1 2 * u 0 3
private theorem p323 {D : ℕ} {p q r s : MvPolynomial (Fin 8) ℂ}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D)
    (hr : r.totalDegree ≤ D) (hs : s.totalDegree ≤ D) :
    (p * q * r * s).totalDegree ≤ 4 * D := by
  have h₁ := totalDegree_mul p q
  have h₂ := totalDegree_mul (p * q) r
  have h₃ := totalDegree_mul (p * q * r) s
  omega
private theorem p150 {F : Tripoly} {D : ℕ} (hF : F.totalDegree ≤ D) :
    (p90 F).totalDegree ≤ 4 * D := by
  have h (i : Fin 3) (j : Fin 4) : (p118 F i j).totalDegree ≤ D :=
    (totalDegree_rename_le _ _).trans ((p518 F i).trans hF)
  rw [p90, sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact p323 (h _ _) (h _ _) (h _ _) (h _ _)
  · rw [totalDegree_neg]
    exact p323 (h _ _) (h _ _) (h _ _) (h _ _)
private def basePoint (a b : ℂ × ℂ) : Fin 4 → ℂ := ![a.1, a.2, b.1, b.2]
private theorem p244 (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) :
    eval (point 4 (basePoint a b) w) (p90 F) = 0 ↔
      p53 F a b w := by
  simp only [p90, map_sub, map_mul, p408, sub_eq_zero]
  rfl
private theorem p233 (F : Tripoly) (a b : ℂ × ℂ) (w : Fin 4 → ℂ) :
    p119 F (basePoint a b) corners w ↔
      eval3 F a.1 b.1 (w 0) = 0 ∧ eval3 F a.1 b.2 (w 1) = 0 ∧
      eval3 F a.2 b.1 (w 2) = 0 ∧ eval3 F a.2 b.2 (w 3) = 0 := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ True) ↔ _
  rw [and_true]
  rfl
private theorem p469 (F : Tripoly) (a b : ℂ × ℂ)
    (h₀ : eval2 (guard F) (a.1, b.1) ≠ 0) (h₁ : eval2 (guard F) (a.1, b.2) ≠ 0)
    (h₂ : eval2 (guard F) (a.2, b.1) ≠ 0) (h₃ : eval2 (guard F) (a.2, b.2) ≠ 0) :
    p176 F (basePoint a b) corners :=
  ⟨h₀, h₁, h₂, h₃, trivial⟩
private def rectangle (F : Tripoly) (D : ℕ) : FourPoly :=
  p94 F D corners (4 * D) (p90 F)
private theorem p528 {F : Tripoly} {D : ℕ} (hF : p6 F)
    (hD : F.totalDegree ≤ D) : p88 F (rectangle F D) := by
  intro a b w hw hs
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hw
  exact p399 (p102 hF) hD (basePoint a b) corners _ _
    (p150 hD) w ((p233 F a b w).mpr ⟨h₀.1, h₁.1, h₂.1, h₃.1⟩)
    ((p244 F a b w).mpr hs)
private theorem p533 {F : Tripoly} {D : ℕ} (hF : p6 F)
    (hD : F.totalDegree ≤ D) (a b : ℂ × ℂ)
    (h₀ : eval2 (guard F) (a.1, b.1) ≠ 0) (h₁ : eval2 (guard F) (a.1, b.2) ≠ 0)
    (h₂ : eval2 (guard F) (a.2, b.1) ≠ 0) (h₃ : eval2 (guard F) (a.2, b.2) ≠ 0)
    (hz : eval4 (rectangle F D) a b = 0) :
    ∃ w, FourRoots F a b w ∧ p53 F a b w := by
  obtain ⟨w, hw, hP⟩ := p400 (p102 hF) hD (basePoint a b)
    corners _ _ (p150 hD) (p469 F a b h₀ h₁ h₂ h₃) hz
  obtain ⟨hw₀, hw₁, hw₂, hw₃⟩ := (p233 F a b w).mp hw
  exact ⟨w, ⟨p100 hF h₀ hw₀, p100 hF h₁ hw₁,
    p100 hF h₂ hw₂, p100 hF h₃ hw₃⟩, (p244 F a b w).mp hP⟩
private def fixFirst {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℂ) (x : ℂ) :
    MvPolynomial (Fin k) ℂ :=
  (finSuccEquiv ℂ k F).eval (C x)
private theorem p246 {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℂ)
    (x : ℂ) (a : Fin k → ℂ) : eval a (fixFirst F x) = eval (Fin.cons x a) F := by
  rw [fixFirst, eval_eq_eval_mv_eval']
  simpa only [eval_C] using
    (Polynomial.eval_map_apply (p := finSuccEquiv ℂ k F) (f := eval a) (C x)).symm
private theorem p272 {k : ℕ} (F : MvPolynomial (Fin (k + 1)) ℂ) (x : ℂ) :
    (fixFirst F x).totalDegree ≤ F.totalDegree := by
  rw [fixFirst, Polynomial.eval_eq_sum, Polynomial.sum]
  apply totalDegree_finsetSum_le
  intro i _
  rw [← map_pow]
  exact (totalDegree_mul _ _).trans (by
    rw [totalDegree_C, add_zero]
    exact p51 F i)
private theorem p542 {J : FourPoly} {K : ℕ} (hK : J.totalDegree ≤ K) (hJ : J ≠ 0) :
    ∃ a E, E ≠ 0 ∧ E.totalDegree ≤ K ∧ Slice J a E := by
  have h : ∃ p : Fin 4 → ℂ, eval p J ≠ 0 := by
    by_contra! hz
    exact hJ (MvPolynomial.funext (fun p => (hz p).trans (map_zero _).symm))
  obtain ⟨p, hp⟩ := h
  let a := (p 0, p 1)
  let E := fixFirst (fixFirst J a.1) a.2
  have hE : Slice J a E := by
    intro b
    rw [eval2, eval4, show E = fixFirst (fixFirst J a.1) a.2 from rfl,
      p246, p246]
    rfl
  have hp' : eval4 J a (p 2, p 3) ≠ 0 := by
    have he : basePoint a (p 2, p 3) = p := by
      funext i
      fin_cases i <;> rfl
    exact (congrArg (fun v => eval v J) he).trans_ne hp
  refine ⟨a, E, ?_, (p272 _ _).trans ((p272 _ _).trans hK), hE⟩
  intro hz
  exact hp' ((hE (p 2, p 3)).symm.trans (by simp [eval2, hz]))
theorem proof : H3Campaign.p111 := by
  unfold H3Campaign.p111
  intro D
  refine ⟨finalBound D 4 (4 * D), fun F hF hD => ?_⟩
  have hJ : (rectangle F D).totalDegree ≤ finalBound D 4 (4 * D) :=
    p398 hD corners _ _ (p150 hD)
  exact ⟨rectangle F D, hJ, ⟨{
    guard := guard F
    guard_ne := guard_ne hF
    forward := p528 hF hD
    regular := fun _ _ _ => p100 hF
    reverse := p533 hF hD
    slice := p542 hJ
  }⟩⟩
end
end H3Campaign.T02
namespace H3Campaign.T03
noncomputable section
open MvPolynomial Set Filter Metric H3ElekesSzabo
open scoped Topology NNReal
private abbrev Base := ℂ × ℂ
private abbrev Space := Base × ℂ
private def value (F : Tripoly) (p : Space) : ℂ :=
  eval3 F p.1.1 p.1.2 p.2
private def p5 (F : Tripoly) (i : Fin 3) (p : Space) : ℂ :=
  value (pderiv i F) p
private def linear₂ (a b : ℂ) : Base →L[ℂ] ℂ :=
  a • ContinuousLinearMap.fst ℂ ℂ ℂ + b • ContinuousLinearMap.snd ℂ ℂ ℂ
@[simp] private theorem p286 (a b : ℂ) (v : Base) :
    linear₂ a b v = a * v.1 + b * v.2 := by
  simp [linear₂, smul_eq_mul]
private def p30 (F : Tripoly) (p : Space) : Space →L[ℂ] ℂ :=
  (linear₂ (p5 F 0 p) (p5 F 1 p)).comp (ContinuousLinearMap.fst ℂ Base ℂ) +
    p5 F 2 p • ContinuousLinearMap.snd ℂ Base ℂ
@[simp] private theorem p571 (F : Tripoly) (p v : Space) :
    p30 F p v =
      p5 F 0 p * v.1.1 + p5 F 1 p * v.1.2 + p5 F 2 p * v.2 := by
  simp [p30, smul_eq_mul]
private def axis (i : Fin 3) : Space →L[ℂ] ℂ :=
  ![(ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Base ℂ),
    (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.fst ℂ Base ℂ),
    ContinuousLinearMap.snd ℂ Base ℂ] i
@[simp] private theorem value_X (i : Fin 3) (p : Space) :
    value (X i) p = axis i p := by
  fin_cases i <;> simp [value, eval3, axis]
private theorem p279 (F : Tripoly) (p : Space) :
    HasStrictFDerivAt (value F) (p30 F p) p := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    have hd : p30 (C a) p = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [p5, value, eval3]
    rw [hd, show value (C a) = fun _ => a by funext q; simp [value, eval3]]
    exact hasStrictFDerivAt_const a p
  | add F G hF hG =>
    have hd : p30 (F + G) p = p30 F p + p30 G p := by
      apply ContinuousLinearMap.ext
      intro v
      simp [p5, value, eval3, add_mul]
      ring
    rw [hd, show value (F + G) = value F + value G by
      funext q
      simp [value, eval3]]
    exact hF.add hG
  | mul_X F i hF =>
    have hd : p30 (F * X i) p =
        value F p • axis i + value (X i) p • p30 F p := by
      apply ContinuousLinearMap.ext
      intro v
      fin_cases i <;> simp [p5, value, eval3, pderiv_X, axis, smul_eq_mul] <;> ring
    have hi : HasStrictFDerivAt (value (X i)) (axis i) p := by
      rw [show value (X i) = axis i by funext q; exact value_X i q]
      exact (axis i).hasStrictFDerivAt
    rw [hd, show value (F * X i) = value F * value (X i) by
      funext q
      simp [value, eval3]]
    exact hF.mul hi
private theorem p122 (F : Tripoly) : Differentiable ℂ (value F) :=
  fun p => (p279 F p).hasFDerivAt.differentiableAt
private theorem p238 (F : PlanePoly) : Differentiable ℂ (eval2 F) := by
  let ι : Fin 2 → Fin 3 := fun i => i.castSucc
  have he (p : Base) : value (rename ι F) (p, 0) = eval2 F p := by
    unfold value eval3 eval2
    rw [eval_rename]
    rw [show (![p.1, p.2, (0 : ℂ)] ∘ ι) = ![p.1, p.2] by
      funext i
      fin_cases i <;> rfl]
  rw [show eval2 F = value (rename ι F) ∘ (fun p : Base => (p, 0)) by
    funext p
    exact (he p).symm]
  exact (p122 (rename ι F)).comp
    (differentiable_id.prodMk (differentiable_const (0 : ℂ)))
private def inZ (F : Tripoly) : Polynomial PlanePoly :=
  finSuccEquiv ℂ 2 (rename (finRotate 3) F)
private theorem p499 (F : Tripoly) : (inZ F).natDegree = degreeOf 2 F := by
  rw [inZ, natDegree_finSuccEquiv, ← show finRotate 3 2 = 0 by decide]
  exact degreeOf_rename_of_injective (finRotate 3).injective 2
private def specialize (F : Tripoly) (p : Base) : Polynomial ℂ :=
  (inZ F).map (eval ![p.1, p.2])
@[simp] private theorem p318 (F : Tripoly) (p : Base) (z : ℂ) :
    (specialize F p).eval z = value F (p, z) := by
  rw [specialize, inZ, ← eval_eq_eval_mv_eval', eval_rename]
  congr 1
  exact congrArg eval (by
    funext i
    fin_cases i <;> rfl :
    Fin.cons z ![p.1, p.2] ∘ finRotate 3 = ![p.1, p.2, z])
@[simp] private theorem p197 (F : Tripoly) (p : Base) (i : ℕ) :
    (specialize F p).coeff i = eval2 ((inZ F).coeff i) p :=
  Polynomial.coeff_map _ _
private theorem p546 {F : Tripoly} {p : Base}
    (h : eval2 (inZ F).leadingCoeff p ≠ 0) :
    (specialize F p).natDegree = (inZ F).natDegree :=
  Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h
private theorem p439 {G : PlanePoly} (hG : G ≠ 0) :
    ∃ p : Base, eval2 G p ≠ 0 := by
  by_contra! h
  apply hG
  apply MvPolynomial.funext
  intro f
  rw [map_zero, ← h (f 0, f 1)]
  unfold eval2
  rw [show ![f 0, f 1] = f by funext i; fin_cases i <;> rfl]
private theorem p431 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (hF : p6 F) (rect : p35 F J K) :
    ∃ p : Base, eval2 rect.guard p ≠ 0 ∧ eval2 (inZ F).leadingCoeff p ≠ 0 := by
  have hdeg : 0 < (inZ F).natDegree := p499 F ▸ hF.2 2
  have hlead : (inZ F).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hdeg)
  obtain ⟨p, hp⟩ := p439 (mul_ne_zero rect.guard_ne hlead)
  change eval ![p.1, p.2] (rect.guard * (inZ F).leadingCoeff) ≠ 0 at hp
  rw [map_mul] at hp
  exact ⟨p, (mul_ne_zero_iff.mp hp).1, (mul_ne_zero_iff.mp hp).2⟩
private def graphX (F : Tripoly) (p : Space) : ℂ :=
  -p5 F 0 p / p5 F 2 p
private def graphY (F : Tripoly) (p : Space) : ℂ :=
  -p5 F 1 p / p5 F 2 p
private theorem p239 (F : Tripoly) (u : Space) (v : ℂ) :
    ((p30 F u).comp (ContinuousLinearMap.inr ℂ Base ℂ)) v =
      p5 F 2 u * v := by
  simp
private theorem p392 {F : Tripoly} {u : Space}
    (hz : p5 F 2 u ≠ 0) :
    ((p30 F u).comp (ContinuousLinearMap.inr ℂ Base ℂ)).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hz), ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rw [p239, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.unitsEquivAut_apply]
  exact mul_comm _ _
private theorem p280 {F : Tripoly} {u : Space} (hzero : value F u = 0)
    (hz : p5 F 2 u ≠ 0) :
    ∃ g : Base → ℂ,
      HasStrictFDerivAt g (linear₂ (graphX F u) (graphY F u)) u.1 ∧
      Tendsto g (𝓝 u.1) (𝓝 u.2) ∧
      (∀ᶠ v in 𝓝 u, value F v = 0 ↔ g v.1 = v.2) ∧
      (∀ᶠ p in 𝓝 u.1, value F (p, g p) = 0) := by
  let h := p279 F u
  let hzInv := p392 hz
  let L := (p30 F u).comp (ContinuousLinearMap.inr ℂ Base ℂ)
  have hi (c : ℂ) : L.inverse c = c / p5 F 2 u := by
    apply hzInv.inverse_apply_eq.mpr
    rw [p239]
    field_simp
  have hder :
      (-L.inverse).comp ((p30 F u).comp (ContinuousLinearMap.inl ℂ Base ℂ)) =
        linear₂ (graphX F u) (graphY F u) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [hi, L, graphX, graphY, div_eq_mul_inv]
    ring
  refine ⟨h.implicitFunctionOfProdDomain hzInv, ?_,
    h.tendsto_implicitFunctionOfProdDomain hzInv, ?_, ?_⟩
  · rw [← hder]
    exact h.hasStrictFDerivAt_implicitFunctionOfProdDomain hzInv
  · simpa only [hzero] using h.eventually_apply_eq_iff_implicitFunctionOfProdDomain hzInv
  · simpa only [hzero] using h.eventually_apply_implicitFunctionOfProdDomain hzInv
private structure RootChart (F : Tripoly) (center : Base) (root : ℂ) where
  g : Base → ℂ
  U : Set Base
  W : Set ℂ
  openU : IsOpen U
  openW : IsOpen W
  center_mem : center ∈ U
  root_mem : root ∈ W
  memW : ∀ p ∈ U, g p ∈ W
  equation : ∀ p ∈ U, ∀ z ∈ W, value F (p, z) = 0 ↔ g p = z
private theorem RootChart.zero {F : Tripoly} {p : Base} {z : ℂ} (c : RootChart F p z)
    {q : Base} (hq : q ∈ c.U) : value F (q, c.g q) = 0 :=
  (c.equation q hq _ (c.memW q hq)).2 rfl
private theorem RootChart.hasStrictFDerivAt {F : Tripoly} {p : Base} {z : ℂ}
    (c : RootChart F p z) {q : Base} (hq : q ∈ c.U)
    (hz : p5 F 2 (q, c.g q) ≠ 0) :
    HasStrictFDerivAt c.g (linear₂ (graphX F (q, c.g q)) (graphY F (q, c.g q))) q := by
  obtain ⟨g, hder, hlim, _, hzero⟩ := p280 (c.zero hq) hz
  apply hder.congr_of_eventuallyEq
  filter_upwards [c.openU.mem_nhds hq, hlim (c.openW.mem_nhds (c.memW q hq)), hzero]
    with q' hq' hw hqzero
  exact ((c.equation q' hq' _ hw).mp hqzero).symm
private theorem p445 {F : Tripoly} {p : Base} {z : ℂ}
    (h : p9 F p.1 p.2 z) : Nonempty (RootChart F p z) := by
  obtain ⟨g, _, hlim, hgraph, _⟩ := p280 (F := F) (u := (p, z)) h.1 (h.2 2)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgraph
  have hW : ∀ᶠ q in 𝓝 p, g q ∈ ball z r := hlim (ball_mem_nhds z hr)
  have hbase : ∀ᶠ q in 𝓝 p, q ∈ ball p r := ball_mem_nhds p hr
  obtain ⟨U, hU, hUopen, hp⟩ := _root_.mem_nhds_iff.mp (hbase.and hW)
  refine ⟨⟨g, U, ball z r, hUopen, isOpen_ball, hp, mem_ball_self hr,
    fun q hq => (hU hq).2, ?_⟩⟩
  intro q hq w hw
  apply hball
  rw [← ball_prod_same]
  exact ⟨(hU hq).1, hw⟩
private theorem p172 {G : PlanePoly} {p : Base} (h : eval2 G p ≠ 0) :
    ∀ᶠ q in 𝓝 p, eval2 G q ≠ 0 :=
  (isClosed_eq (p238 G).continuous continuous_const).isOpen_compl.mem_nhds h
private theorem p558 {F : Tripoly} {p : Base}
    (hlead : eval2 (inZ F).leadingCoeff p ≠ 0) :
    ∃ R : ℝ, ∀ᶠ q in 𝓝 p, ∀ z, value F (q, z) = 0 → z ∈ closedBall (0 : ℂ) R := by
  let n := (inZ F).natDegree
  let c (i : ℕ) (q : Base) := ‖eval2 ((inZ F).coeff i) q‖₊
  let bound (q : Base) : ℝ≥0 := (Finset.range n).sup (fun i => c i q) / c n q + 1
  have hc (i : ℕ) : Continuous (c i) := (p238 _).continuous.nnnorm
  have hn : c n p ≠ 0 := by simpa [c, n, Polynomial.coeff_natDegree] using hlead
  have hb : ContinuousAt bound p :=
    ((ContinuousAt.finset_sup_apply (fun i _ => (hc i).continuousAt)).div
      (hc n).continuousAt hn).add continuousAt_const
  let R : ℝ≥0 := bound p + 1
  have hR : bound p < R := lt_add_of_pos_right _ zero_lt_one
  have hev : ∀ᶠ q in 𝓝 p, bound q < R := hb (Iio_mem_nhds hR)
  refine ⟨R, ?_⟩
  filter_upwards [p172 hlead, hev] with q hq hqR z hz
  have hd := p546 hq
  have hne : specialize F q ≠ 0 := by
    intro he
    have hcoeff := p197 F q n
    rw [he, Polynomial.coeff_zero, Polynomial.coeff_natDegree] at hcoeff
    exact hq hcoeff.symm
  have hroot : (specialize F q).IsRoot z := (p318 F q z).trans hz
  have hidentity : (specialize F q).cauchyBound = bound q := by
    simp only [Polynomial.cauchyBound, Polynomial.leadingCoeff, hd, p197, bound, n, c]
  have hlt := hroot.norm_lt_cauchyBound hne
  rw [hidentity] at hlt
  exact mem_closedBall_zero_iff.mpr (hlt.trans hqR).le
private theorem p417 {F : Tripoly} {p : Base}
    (hlead : eval2 (inZ F).leadingCoeff p ≠ 0) {W : Set ℂ} (hW : IsOpen W)
    (hroots : ∀ z, value F (p, z) = 0 → z ∈ W) :
    ∀ᶠ q in 𝓝 p, ∀ z, value F (q, z) = 0 → z ∈ W := by
  obtain ⟨R, hR⟩ := p558 hlead
  let S := closedBall (0 : ℂ) R \ W
  have hS : IsCompact S := (isCompact_closedBall _ _).inter_right hW.isClosed_compl
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let Z : Set (Base × S) := {q | value F (q.1, q.2.1) = 0}
  have hZ : IsClosed Z :=
    isClosed_eq ((p122 F).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) continuous_const
  have hbad : IsClosed (Prod.fst '' Z) := isClosedMap_fst_of_compactSpace Z hZ
  have hp : p ∉ Prod.fst '' Z := by
    rintro ⟨⟨q, z⟩, hq, rfl⟩
    exact z.2.2 (hroots z hq)
  filter_upwards [hR, hbad.isOpen_compl.mem_nhds hp] with q hq hqbad z hz
  by_contra hzW
  exact hqbad ⟨(q, ⟨z, hq z hz, hzW⟩), hz, rfl⟩
private structure RootFamily (F : Tripoly) (guard : PlanePoly) where
  center : Base
  roots : Finset ℂ
  chart : ∀ i : roots, RootChart F center i
  U : Set Base
  openU : IsOpen U
  center_mem : center ∈ U
  good : ∀ q ∈ U, eval2 guard q ≠ 0 ∧ eval2 (inZ F).leadingCoeff q ≠ 0
  sub : ∀ i : roots, U ⊆ (chart i).U
  exhaustive : ∀ q ∈ U, ∀ z, value F (q, z) = 0 → ∃ i : roots, (chart i).g q = z
private theorem p446 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (hF : p6 F) (rect : p35 F J K) :
    Nonempty (RootFamily F rect.guard) := by
  classical
  obtain ⟨p, hp, hl⟩ := p431 hF rect
  have hne : specialize F p ≠ 0 := by
    intro he
    apply hl
    rw [← Polynomial.coeff_natDegree, ← p197, he, Polynomial.coeff_zero]
  let roots := (specialize F p).roots.toFinset
  have hroots (z : ℂ) : z ∈ roots ↔ value F (p, z) = 0 := by
    rw [show roots = (specialize F p).roots.toFinset from rfl,
      Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact p318 F p z ▸ Iff.rfl
  let c (i : roots) : RootChart F p i :=
    Classical.choice (p445 (rect.regular p.1 p.2 i hp ((hroots i).mp i.2)))
  let W := ⋃ i : roots, (c i).W
  have hW : IsOpen W := isOpen_iUnion (fun i => (c i).openW)
  have he := p417 hl hW (fun z hz =>
    mem_iUnion.mpr ⟨⟨z, (hroots z).mpr hz⟩, (c ⟨z, (hroots z).mpr hz⟩).root_mem⟩)
  have hc : ∀ᶠ q in 𝓝 p, ∀ i : roots, q ∈ (c i).U :=
    Filter.eventually_all.mpr fun i => (c i).openU.mem_nhds (c i).center_mem
  have hg := (p172 hp).and (p172 hl)
  obtain ⟨U, hU, ho, hcent⟩ := _root_.mem_nhds_iff.mp (hg.and (hc.and he))
  refine ⟨⟨p, roots, c, U, ho, hcent, fun q hq => (hU hq).1,
    fun i q hq => (hU hq).2.1 i, ?_⟩⟩
  intro q hq z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((hU hq).2.2 z hz)
  exact ⟨i, ((c i).equation q ((hU hq).2.1 i) z hi).mp hz⟩
private theorem RootFamily.regular {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p35 F J K) (family : RootFamily F rect.guard) (i : family.roots)
    {q : Base} (hq : q ∈ family.U) : p9 F q.1 q.2 ((family.chart i).g q) :=
  rect.regular q.1 q.2 _ (family.good q hq).1 ((family.chart i).zero (family.sub i hq))
private theorem RootFamily.differentiableOn {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p35 F J K) (family : RootFamily F rect.guard) (i : family.roots) :
    DifferentiableOn ℂ (family.chart i).g family.U := by
  intro q hq
  exact ((family.chart i).hasStrictFDerivAt (family.sub i hq)
    ((family.regular rect i hq).2 2)).hasFDerivAt.differentiableAt.differentiableWithinAt
private abbrev RectSpace := Base × Base
private def corner (i : Fin 4) (q : RectSpace) : Base :=
  ![(q.1.1, q.2.1), (q.1.1, q.2.2), (q.1.2, q.2.1), (q.1.2, q.2.2)] i
private theorem p229 (i : Fin 4) : Continuous (corner i) := by
  fin_cases i
  · exact continuous_fst.fst.prodMk continuous_snd.fst
  · exact continuous_fst.fst.prodMk continuous_snd.snd
  · exact continuous_fst.snd.prodMk continuous_snd.fst
  · exact continuous_fst.snd.prodMk continuous_snd.snd
private def p63 {F : Tripoly} {G : PlanePoly} (family : RootFamily F G)
    (select : Fin 4 → family.roots) (q : RectSpace) : Fin 4 → ℂ :=
  fun i => (family.chart (select i)).g (corner i q)
private theorem p451 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p35 F J K) (hJ : J = 0) (family : RootFamily F rect.guard) :
    ∃ (select : Fin 4 → family.roots) (V : Set RectSpace), IsOpen V ∧ V.Nonempty ∧
      ∀ q ∈ V, (∀ i, corner i q ∈ family.U) ∧
        p53 F q.1 q.2 (p63 family select q) := by
  classical
  let U : Set RectSpace := ⋂ i : Fin 4, corner i ⁻¹' family.U
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i =>
    family.openU.preimage (p229 i))
  have hu (q : U) (i : Fin 4) : corner i q.1 ∈ family.U :=
    mem_iInter.mp q.2 i
  let q₀ : U := ⟨((family.center.1, family.center.1), (family.center.2, family.center.2)),
    mem_iInter.mpr (fun i => by
      fin_cases i <;> exact family.center_mem)⟩
  let locus (select : Fin 4 → family.roots) : Set U := {q |
    p53 F q.1.1 q.1.2 (p63 family select q.1)}
  have hclosed (select : Fin 4 → family.roots) : IsClosed (locus select) := by
    let a (i : Fin 3) (j : Fin 4) (q : U) : ℂ :=
      p5 F i (corner j q.1, p63 family select q.1 j)
    have ha (i : Fin 3) (j : Fin 4) : Continuous (a i j) := by
      have hj : Continuous (fun q : U => corner j q.1) :=
        (p229 j).comp continuous_subtype_val
      have hg : Continuous (fun q : U => p63 family select q.1 j) :=
        (family.differentiableOn rect (select j)).continuousOn.comp_continuous hj
          (fun q => hu q j)
      exact (p122 (pderiv i F)).continuous.comp (hj.prodMk hg)
    change IsClosed {q | a 1 0 q * a 0 1 q * a 0 2 q * a 1 3 q =
      a 0 0 q * a 1 1 q * a 1 2 q * a 0 3 q}
    exact isClosed_eq (((ha 1 0).mul (ha 0 1)).mul (ha 0 2) |>.mul (ha 1 3))
      (((ha 0 0).mul (ha 1 1)).mul (ha 1 2) |>.mul (ha 0 3))
  have hcover (q : U) : ∃ select : Fin 4 → family.roots, q ∈ locus select := by
    have hguard (i : Fin 4) := (family.good _ (hu q i)).1
    obtain ⟨w, hw, hs⟩ := rect.reverse q.1.1 q.1.2
      (hguard 0) (hguard 1) (hguard 2) (hguard 3) (by simp [hJ, eval4])
    have hz (i : Fin 4) : value F (corner i q.1, w i) = 0 := by
      fin_cases i
      · exact hw.1.1
      · exact hw.2.1.1
      · exact hw.2.2.1.1
      · exact hw.2.2.2.1
    choose select hselect using fun i => family.exhaustive _ (hu q i) _ (hz i)
    have eqw : p63 family select q.1 = w := funext hselect
    exact ⟨select, show p53 F q.1.1 q.1.2 _ by rw [eqw]; exact hs⟩
  obtain ⟨select, _, V, ho, hn, hsub⟩ := p174
    Finset.univ locus (fun select _ => hclosed select) isOpen_univ
    ⟨q₀, mem_univ q₀⟩ (fun q _ => by
      obtain ⟨select, h⟩ := hcover q
      exact ⟨select, Finset.mem_univ _, h⟩)
  refine ⟨select, Subtype.val '' V, hU.isOpenMap_subtype_val V ho, hn.image _, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact ⟨hu q, (hsub hq).2⟩
private def p39 {F : Tripoly} {G : PlanePoly} (family : RootFamily F G)
    (i : family.roots) (q : Base) : ℂ :=
  p5 F 0 (q, (family.chart i).g q) / p5 F 1 (q, (family.chart i).g q)
private theorem RootFamily.ratio_ne {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p35 F J K) (family : RootFamily F rect.guard) (i : family.roots)
    {q : Base} (hq : q ∈ family.U) : p39 family i q ≠ 0 :=
  div_ne_zero ((family.regular rect i hq).2 0) ((family.regular rect i hq).2 1)
private theorem RootFamily.ratio_differentiableOn {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p35 F J K) (family : RootFamily F rect.guard) (i : family.roots) :
    DifferentiableOn ℂ (p39 family i) family.U := by
  intro q hq
  have hg := ((family.differentiableOn rect i) q hq).differentiableAt (family.openU.mem_nhds hq)
  have hp := differentiableAt_id.prodMk hg
  have hpart (j : Fin 3) :
      DifferentiableAt ℂ (fun q => p5 F j (q, (family.chart i).g q)) q :=
    ((p122 (pderiv j F)) _).comp q hp
  apply DifferentiableAt.differentiableWithinAt
  change DifferentiableAt ℂ (fun t : Base =>
    p5 F 0 (t, (family.chart i).g t) / p5 F 1 (t, (family.chart i).g t)) q
  simp only [div_eq_mul_inv]
  exact (hpart 0).mul ((hpart 1).inv (by exact (family.regular rect i hq).2 1))
private theorem p526 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p35 F J K) (family : RootFamily F rect.guard)
    (select : Fin 4 → family.roots) (q : RectSpace) (hq : ∀ i, corner i q ∈ family.U)
    (hs : p53 F q.1 q.2 (p63 family select q)) :
    p39 family (select 0) (corner 0 q) =
      p39 family (select 1) (corner 1 q) * p39 family (select 2) (corner 2 q) /
        p39 family (select 3) (corner 3 q) := by
  let a (i : Fin 3) (j : Fin 4) :=
    p5 F i (corner j q, p63 family select q j)
  have hne (i : Fin 3) (j : Fin 4) : a i j ≠ 0 :=
    (family.regular rect (select j) (hq j)).2 i
  exact p525 (hne 1 0) (hne 1 1) (hne 1 2) (hne 0 3) (by
    rw [p139, sub_eq_zero]
    exact hs)
private structure p205 (F : Tripoly) where
  a : ℂ
  b : ℂ
  r : ℝ
  r_pos : 0 < r
  g : Base → ℂ
  W : Set ℂ
  openW : IsOpen W
  memW : ∀ q ∈ ball a r ×ˢ ball b r, g q ∈ W
  equation : ∀ q ∈ ball a r ×ˢ ball b r, ∀ z ∈ W, value F (q, z) = 0 ↔ g q = z
  dx : Base → ℂ
  dy : Base → ℂ
  derivative : ∀ q ∈ ball a r ×ˢ ball b r, HasStrictFDerivAt g (linear₂ (dx q) (dy q)) q
  dy_ne : ∀ q ∈ ball a r ×ˢ ball b r, dy q ≠ 0
  P : ℂ → ℂ
  Q : ℂ → ℂ
  P_diff : DifferentiableOn ℂ P (ball a r)
  Q_diff : DifferentiableOn ℂ Q (ball b r)
  P_ne : ∀ x ∈ ball a r, P x ≠ 0
  Q_ne : ∀ y ∈ ball b r, Q y ≠ 0
  separate : ∀ q ∈ ball a r ×ˢ ball b r, dx q / dy q = P q.1 * Q q.2
private theorem p468 {F : Tripoly} {J : FourPoly} {K : ℕ}
    (rect : p35 F J K) (family : RootFamily F rect.guard)
    (select : Fin 4 → family.roots) {V : Set RectSpace} (hV : IsOpen V) (hne : V.Nonempty)
    (hvs : ∀ q ∈ V, (∀ i, corner i q ∈ family.U) ∧
      p53 F q.1 q.2 (p63 family select q)) :
    Nonempty (p205 F) := by
  obtain ⟨v, hv⟩ := hne
  let a := v.1.1
  let b := v.2.1
  let embed (q : Base) : RectSpace := ((q.1, v.1.2), (q.2, v.2.2))
  have he : Continuous embed := by fun_prop
  have hab : (a, b) ∈ embed ⁻¹' V := by simpa [a, b, embed] using hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hV.preimage he).mem_nhds hab)
  let D := ball a r ×ˢ ball b r
  have hD : D ⊆ embed ⁻¹' V := by rwa [show D = ball (a, b) r from ball_prod_same ..]
  have hcorners (q : Base) (hq : q ∈ D) (i : Fin 4) := (hvs _ (hD hq)).1 i
  have hfirst (q : Base) (hq : q ∈ D) : q ∈ family.U := hcorners q hq 0
  have hleft (x : ℂ) (hx : x ∈ ball a r) : (x, v.2.2) ∈ family.U :=
    hcorners (x, b) ⟨hx, mem_ball_self hr⟩ 1
  have hright (y : ℂ) (hy : y ∈ ball b r) : (v.1.2, y) ∈ family.U :=
    hcorners (a, y) ⟨mem_ball_self hr, hy⟩ 2
  let c := family.chart (select 0)
  let d := p39 family (select 3) (corner 3 v)
  have hd : d ≠ 0 := family.ratio_ne rect (select 3) ((hvs v hv).1 3)
  let P (x : ℂ) := p39 family (select 1) (x, v.2.2)
  let Q (y : ℂ) := p39 family (select 2) (v.1.2, y) / d
  have hP : DifferentiableOn ℂ P (ball a r) :=
    (family.ratio_differentiableOn rect (select 1)).comp
      (differentiable_id.prodMk (differentiable_const v.2.2)).differentiableOn hleft
  have hQ : DifferentiableOn ℂ Q (ball b r) :=
    ((family.ratio_differentiableOn rect (select 2)).comp
      ((differentiable_const v.1.2).prodMk differentiable_id).differentiableOn hright).div_const d
  have hs (q : Base) (hq : q ∈ D) := family.regular rect (select 0) (hfirst q hq)
  have hc (q : Base) (hq : q ∈ D) : q ∈ c.U := family.sub (select 0) (hfirst q hq)
  refine ⟨⟨a, b, r, hr, c.g, c.W, c.openW, fun q hq => c.memW q (hc q hq),
    fun q hq => c.equation q (hc q hq),
    fun q => graphX F (q, c.g q), fun q => graphY F (q, c.g q),
    fun q hq => c.hasStrictFDerivAt (hc q hq) ((hs q hq).2 2), ?_,
    P, Q, hP, hQ, fun x hx => family.ratio_ne rect (select 1) (hleft x hx),
    fun y hy => div_ne_zero (family.ratio_ne rect (select 2) (hright y hy)) hd, ?_⟩⟩
  · intro q hq
    have hn : p5 F 1 (q, c.g q) ≠ 0 := (hs q hq).2 1
    exact div_ne_zero (neg_ne_zero.mpr hn) ((hs q hq).2 2)
  · intro q hq
    have hz : p5 F 2 (q, c.g q) ≠ 0 := (hs q hq).2 2
    have hy : p5 F 1 (q, c.g q) ≠ 0 := (hs q hq).2 1
    have hratio : graphX F (q, c.g q) / graphY F (q, c.g q) =
        p39 family (select 0) q := by
      change (-p5 F 0 (q, c.g q) / p5 F 2 (q, c.g q)) /
        (-p5 F 1 (q, c.g q) / p5 F 2 (q, c.g q)) =
          p5 F 0 (q, c.g q) / p5 F 1 (q, c.g q)
      field_simp
    rw [hratio]
    have h := p526 rect family select (embed q)
      (hcorners q hq) (hvs _ (hD hq)).2
    change p39 family (select 0) q = P q.1 * (p39 family (select 2) (v.1.2, q.2)) / d at h
    simpa only [Q, div_eq_mul_inv, mul_assoc] using h
private structure p145 (f : ℂ → ℂ) (a : ℂ) (r : ℝ) where
  inv : ℂ → ℂ
  radius : ℝ
  positive : 0 < radius
  mapsTo : MapsTo inv (ball 0 radius) (ball a r)
  injective : InjOn inv (ball 0 radius)
  derivative : ∀ u ∈ ball 0 radius, HasStrictDerivAt inv (f (inv u))⁻¹ u
private theorem p145.continuousOn {f : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (c : p145 f a r) : ContinuousOn c.inv (ball 0 c.radius) :=
  fun t ht => (c.derivative t ht).hasStrictFDerivAt.continuousAt.continuousWithinAt
private theorem p282 {f : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball a r)) (hn : ∀ t ∈ ball a r, f t ≠ 0) :
    Nonempty (p145 f a r) := by
  obtain ⟨primitive, hzero, hder⟩ := hf.isExactOn_ball.with_val_at a 0
  have hdiff : DifferentiableOn ℂ primitive (ball a r) :=
    fun t ht => (hder t ht).differentiableAt.differentiableWithinAt
  have hstrict (t : ℂ) (ht : t ∈ ball a r) : HasStrictDerivAt primitive (f t) t := by
    have h := (hdiff.analyticAt (isOpen_ball.mem_nhds ht)).hasStrictDerivAt
    rwa [(hder t ht).deriv] at h
  have ha : a ∈ ball a r := mem_ball_self hr
  let hs := (hstrict a ha).hasStrictFDerivAt_equiv (hn a ha)
  let e := hs.toOpenPartialHomeomorph primitive
  have he₀ : a ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have ht₀ : (0 : ℂ) ∈ e.target := hzero ▸ hs.image_mem_toOpenPartialHomeomorph_target
  have hsym : e.symm 0 = a := by
    rw [← hzero]
    exact e.left_inv he₀
  have htarget : ∀ᶠ u in 𝓝 (0 : ℂ), u ∈ e.target := e.open_target.mem_nhds ht₀
  have hmap : ∀ᶠ u in 𝓝 (0 : ℂ), e.symm u ∈ ball a r :=
    (e.continuousAt_symm ht₀) (hsym ▸ ball_mem_nhds a hr)
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (htarget.and hmap)
  refine ⟨⟨e.symm, s, hs, fun _ hu => (hsub hu).2,
    e.symm.injOn.mono (fun _ hu => (hsub hu).1), ?_⟩⟩
  intro u hu
  have ht : u ∈ e.target := (hsub hu).1
  have hsource : e.symm u ∈ e.source := e.map_target ht
  have hmem : e.symm u ∈ ball a r := (hsub hu).2
  have hl : ∀ᶠ t in 𝓝 (e.symm u), e.symm (primitive t) = t :=
    e.eventually_left_inverse hsource
  have heq : primitive (e.symm u) = u := e.right_inv ht
  simpa only [heq] using (hstrict _ hmem).to_local_left_inverse (hn _ hmem) hl
private theorem p549 {g : Base → ℂ} {X Y : ℂ → ℂ}
    {p : Base} {a b dx dy : ℂ}
    (hg : HasStrictFDerivAt g (linear₂ a b) (X p.1, Y p.2))
    (hx : HasStrictDerivAt X dx p.1) (hy : HasStrictDerivAt Y dy p.2) :
    HasStrictFDerivAt (fun q : Base => g (X q.1, Y q.2)) (linear₂ (a * dx) (b * dy)) p := by
  let A := (ContinuousLinearMap.toSpanSingleton ℂ dx).comp (ContinuousLinearMap.fst ℂ ℂ ℂ)
  let B := (ContinuousLinearMap.toSpanSingleton ℂ dy).comp (ContinuousLinearMap.snd ℂ ℂ ℂ)
  have hx' : HasStrictFDerivAt (fun q : Base => X q.1) A p :=
    hx.hasStrictFDerivAt.comp p (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt
  have hy' : HasStrictFDerivAt (fun q : Base => Y q.2) B p :=
    hy.hasStrictFDerivAt.comp p (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt
  have heq : (linear₂ a b).comp (A.prod B) = linear₂ (a * dx) (b * dy) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [A, B, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  rw [← heq]
  exact hg.comp p (hx'.prodMk hy')
private theorem p368 {F : Tripoly} {r : ℝ} (hr : 0 < r)
    {X Y sectionMap : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hX : ContinuousOn X (ball 0 (r / 2))) (hY : ContinuousOn Y (ball 0 (r / 2)))
    (hiX : InjOn X (ball 0 (r / 2))) (hiY : InjOn Y (ball 0 (r / 2)))
    (hcenter : sectionMap 0 ∈ W) {d : ℂ} (hsection : HasStrictDerivAt sectionMap d 0) (hd : d ≠ 0)
    (hzero : ∀ u ∈ ball (0 : ℂ) (r / 2), ∀ v ∈ ball (0 : ℂ) (r / 2), ∀ z ∈ W,
      eval3 F (X u) (Y v) z = 0 ↔ sectionMap (u + v) = z) :
    Nonempty (p19 F) := by
  let hs := hsection.hasStrictFDerivAt_equiv hd
  let e := hs.toOpenPartialHomeomorph sectionMap
  have hmem : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ e.source := e.open_source.mem_nhds
    hs.mem_toOpenPartialHomeomorph_source
  have hval : ∀ᶠ t in 𝓝 (0 : ℂ), sectionMap t ∈ W :=
    hsection.hasStrictFDerivAt.continuousAt (hW.mem_nhds hcenter)
  obtain ⟨s, hs_pos, hs_sub⟩ := Metric.mem_nhds_iff.mp (hmem.and hval)
  let ρ := min (r / 2) (s / 2)
  have hρ : 0 < ρ := lt_min (half_pos hr) (half_pos hs_pos)
  have hρr : ball (0 : ℂ) ρ ⊆ ball 0 (r / 2) := ball_subset_ball (min_le_left ..)
  have hρs : ρ ≤ s / 2 := min_le_right ..
  have hneg : MapsTo (fun w : ℂ => -w) (ball 0 ρ) (ball 0 s) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_neg]
    linarith
  have hsum {u v : ℂ} (hu : u ∈ ball (0 : ℂ) ρ) (hv : v ∈ ball (0 : ℂ) ρ) :
      u + v ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff] at hu hv ⊢
    exact (norm_add_le u v).trans_lt (by linarith)
  have hi : InjOn sectionMap (ball 0 s) := e.injOn.mono (fun _ ht => (hs_sub ht).1)
  have hc : ContinuousOn sectionMap (ball 0 s) :=
    e.continuousOn.mono (fun _ ht => (hs_sub ht).1)
  let Z (w : ℂ) := sectionMap (-w)
  let coord : Fin 3 → ℂ → ℂ := ![X, Y, Z]
  refine ⟨⟨ρ, hρ, coord, ?_, ?_, ?_⟩⟩
  · intro i
    fin_cases i
    · exact hX.mono hρr
    · exact hY.mono hρr
    · exact hc.comp continuous_neg.continuousOn hneg
  · intro i
    fin_cases i
    · exact hiX.mono hρr
    · exact hiY.mono hρr
    · exact hi.comp (fun _ _ _ _ h => neg_injective h) hneg
  · intro u hu v hv w hw
    change eval3 F (X u) (Y v) (sectionMap (-w)) = 0 ↔ u + v + w = 0
    rw [hzero u (hρr hu) v (hρr hv) _ (hs_sub (hneg hw)).2]
    constructor
    · intro h
      rw [hi (hsum hu hv) (hneg hw) h, neg_add_cancel]
    · intro h
      rw [eq_neg_of_add_eq_zero_left h]
private theorem p367 {F : Tripoly} {r : ℝ} (hr : 0 < r)
    {X Y : ℂ → ℂ} {k : Base → ℂ} {dk : Base → (Base →L[ℂ] ℂ)} {W : Set ℂ}
    (hW : IsOpen W) (hX : ContinuousOn X (ball 0 r)) (hY : ContinuousOn Y (ball 0 r))
    (hiX : InjOn X (ball 0 r)) (hiY : InjOn Y (ball 0 r)) (hcenter : k (0, 0) ∈ W)
    (hvertical : dk (0, 0) (0, 1) ≠ 0)
    (hder : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r, HasStrictFDerivAt k (dk p) p)
    (hdiff : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r, dk p (1, -1) = 0)
    (hzero : ∀ p ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r, ∀ z ∈ W,
      eval3 F (X p.1) (Y p.2) z = 0 ↔ k p = z) :
    Nonempty (p19 F) := by
  let sectionMap (t : ℂ) := k (0, t)
  have h0 : (0, 0) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r := ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hv : HasStrictDerivAt (fun t : ℂ => ((0 : ℂ), t)) (0, 1) 0 :=
    (hasStrictDerivAt_const 0 0).prodMk (hasStrictDerivAt_id 0)
  have hd : HasStrictDerivAt sectionMap (dk (0, 0) (0, 1)) 0 :=
    (hder (0, 0) h0).comp_hasStrictDerivAt 0 hv
  have hsub : ball (0 : ℂ) (r / 2) ⊆ ball 0 r := ball_subset_ball (half_le_self hr.le)
  refine p368 hr hW (hX.mono hsub) (hY.mono hsub) (hiX.mono hsub)
    (hiY.mono hsub) hcenter hd hvertical ?_
  intro u hu v hv' z hz
  have hsection := p404 (a := (0 : ℂ)) (b := (0 : ℂ)) hr dk
    (fun p hp => (hder p hp).hasFDerivAt) hdiff hu hv'
  have hsum : k (u, v) = sectionMap (u + v) := by
    simpa only [sub_zero, sectionMap] using hsection
  rw [← hsum]
  exact hzero (u, v) ⟨hsub hu, hsub hv'⟩ z hz
private theorem straighten {F : Tripoly} (s : p205 F) : Nonempty (p19 F) := by
  obtain ⟨cx⟩ := p282 s.r_pos s.P_diff s.P_ne
  obtain ⟨cy⟩ := p282 (f := fun t => (s.Q t)⁻¹) s.r_pos
    (s.Q_diff.inv s.Q_ne) (fun t ht => inv_ne_zero (s.Q_ne t ht))
  let X := cx.inv
  let Y := cy.inv
  let r := min cx.radius cy.radius
  have hr : 0 < r := lt_min cx.positive cy.positive
  have hbx : ball (0 : ℂ) r ⊆ ball 0 cx.radius := ball_subset_ball (min_le_left ..)
  have hby : ball (0 : ℂ) r ⊆ ball 0 cy.radius := ball_subset_ball (min_le_right ..)
  let old (p : Base) : Base := (X p.1, Y p.2)
  have hold {p : Base} (hp : p ∈ ball 0 r ×ˢ ball 0 r) :
      old p ∈ ball s.a s.r ×ˢ ball s.b s.r :=
    ⟨cx.mapsTo (hbx hp.1), cy.mapsTo (hby hp.2)⟩
  let k := s.g ∘ old
  let dk (p : Base) := linear₂ (s.dx (old p) * (s.P (X p.1))⁻¹)
    (s.dy (old p) * s.Q (Y p.2))
  have hk (p : Base) (hp : p ∈ ball 0 r ×ˢ ball 0 r) : HasStrictFDerivAt k (dk p) p :=
    p549 (s.derivative _ (hold hp)) (cx.derivative _ (hbx hp.1))
      (by simpa only [inv_inv] using cy.derivative _ (hby hp.2))
  have hs (p : Base) (hp : p ∈ ball 0 r ×ˢ ball 0 r) : dk p (1, -1) = 0 := by
    have hsep := (div_eq_iff (s.dy_ne _ (hold hp))).mp (s.separate _ (hold hp))
    have hpne : s.P (X p.1) ≠ 0 := s.P_ne _ (hold hp).1
    change s.dx (old p) = s.P (X p.1) * s.Q (Y p.2) * s.dy (old p) at hsep
    simp only [dk, p286, mul_one, mul_neg, add_neg_eq_zero]
    rw [hsep]
    field_simp [hpne]
  have h0 : (0, 0) ∈ ball (0 : ℂ) r ×ˢ ball (0 : ℂ) r := ⟨mem_ball_self hr, mem_ball_self hr⟩
  have hver : dk (0, 0) (0, 1) ≠ 0 := by
    simp only [dk, p286, mul_zero, mul_one, zero_add]
    exact mul_ne_zero (s.dy_ne _ (hold h0)) (s.Q_ne _ (hold h0).2)
  refine p367 (F := F) (X := X) (Y := Y) (k := k) (dk := dk) hr s.openW
    (cx.continuousOn.mono hbx) (cy.continuousOn.mono hby) (cx.injective.mono hbx)
    (cy.injective.mono hby) (s.memW (old (0, 0)) (hold h0)) hver hk hs ?_
  intro p hp z hz
  exact s.equation _ (hold hp) z hz
theorem proof : p84 := by
  unfold p84
  intro F J K hF rect hJ
  obtain ⟨family⟩ := p446 hF rect
  obtain ⟨select, V, hV, hne, hsingular⟩ := p451 rect hJ family
  obtain ⟨patch⟩ := p468 rect family select hV hne hsingular
  exact straighten patch
end
end H3Campaign.T03
namespace H3Campaign.T04
open H3ElekesSzabo Filter Set MvPolynomial
open scoped Polynomial.Bivariate Topology ContDiff BigOperators
noncomputable section
private theorem p547 {F P : Tripoly} (hF : Irreducible F) (hP : P ≠ 0)
    (hdiv : F ∣ P) :
    ∃ k : ℕ, 0 < k ∧ ∃ Q : Tripoly, ¬ F ∣ Q ∧ P = F ^ k * Q := by
  obtain ⟨k, Q, hQ, h⟩ := WfDvdMonoid.max_power_factor hP hF
  have hk : k ≠ 0 := by
    rintro rfl
    apply hQ
    simpa [h] using hdiv
  exact ⟨k, Nat.pos_of_ne_zero hk, Q, hQ, h⟩
private theorem p242 {F P Q : Tripoly} {k : ℕ}
    (hk : 0 < k) (h : P = F ^ k * Q) {x y z : ℂ} (hQ : eval3 Q x y z ≠ 0) :
    eval3 P x y z = 0 ↔ eval3 F x y z = 0 := by
  simp only [eval3] at *
  rw [h, map_mul, map_pow, mul_eq_zero, or_iff_left hQ]
  exact ⟨eq_zero_of_pow_eq_zero, fun hz => by rw [hz, zero_pow hk.ne']⟩
private theorem p80 {s : Set ℂ} (hs : s.Infinite)
    {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ x ∈ s, p.eval x ≠ 0 := by
  by_contra! h
  exact hp (p.eq_zero_of_infinite_isRoot (hs.mono h))
private theorem p427 {s t : Set ℂ} (hs : s.Infinite) (ht : t.Infinite)
    {B : PlanePoly} (hB : B ≠ 0) :
    ∃ x ∈ s, ∃ y ∈ t, eval2 B (x, y) ≠ 0 := by
  let b := bivariate ℂ B
  have hb : b ≠ 0 := by simpa only [map_zero] using (bivariate ℂ).injective.ne hB
  obtain ⟨y, hy, hl⟩ := p80 ht (Polynomial.leadingCoeff_ne_zero.mpr hb)
  let g := b.map (Polynomial.evalRingHom y)
  have hg : g ≠ 0 := by
    intro hg
    apply hl
    simpa [g, Polynomial.coeff_map, Polynomial.coeff_natDegree] using
      congrArg (fun p : Polynomial ℂ => p.coeff b.natDegree) hg
  obtain ⟨x, hx, hxg⟩ := p80 hs hg
  refine ⟨x, hx, y, hy, ?_⟩
  rwa [eval2, ← p46, ← Polynomial.map_evalRingHom_eval]
private theorem p420 {F B : Tripoly} (hF : p6 F)
    (hB : ¬ F ∣ B) :
    ∃ E : PlanePoly, E ≠ 0 ∧ ∀ x y z,
      eval3 F x y z = 0 → eval3 B x y z = 0 → eval2 E (x, y) = 0 := by
  let perm : Equiv.Perm (Fin 3) := Equiv.addRight 1
  let e := (MvPolynomial.renameEquiv ℂ perm).trans (MvPolynomial.finSuccEquiv ℂ 2)
  let f := e F
  let b := e B
  have hf : Irreducible f := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hF.1
  have hdf : f.natDegree ≠ 0 := by
    have he := MvPolynomial.degreeOf_rename_of_injective (p := F) perm.injective 2
    change (MvPolynomial.rename perm F).degreeOf 0 = F.degreeOf 2 at he
    change ((MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.rename perm F)).natDegree ≠ 0
    rw [MvPolynomial.natDegree_finSuccEquiv, he]
    exact (hF.2 2).ne'
  have hnd : ¬ f ∣ b := by
    intro h
    exact hB (by simpa [f, b] using map_dvd e.symm h)
  refine ⟨f.resultant b, p141 hf hdf hnd, ?_⟩
  intro x y z hx hb
  obtain ⟨a, c, _, _, hac⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant f b le_rfl le_rfl (Or.inl hdf)
  let ev := Polynomial.evalRingHom z |>.comp (Polynomial.mapRingHom (MvPolynomial.eval ![x, y]))
  have hev (P : Tripoly) : ev (e P) = eval3 P x y z := by
    change (((MvPolynomial.finSuccEquiv ℂ 2) (MvPolynomial.rename perm P)).map
      (MvPolynomial.eval ![x, y])).eval z = _
    rw [← MvPolynomial.eval_eq_eval_mv_eval', MvPolynomial.eval_rename]
    have hp : Fin.cons z ![x, y] ∘ perm = ![x, y, z] := by
      funext i
      fin_cases i <;> rfl
    rw [hp, eval3]
  have h := congrArg ev hac
  simpa [map_mul, map_add, f, b, hev, hx, hb, ev, eval2] using h.symm
private theorem p340 {F B : Tripoly} (hF : p6 F)
    (hB : ¬ F ∣ B) (c : p19 F) :
    ∃ t : Fin 3 → ℂ, (∀ i, t i ∈ Metric.ball 0 c.radius) ∧
      t 0 + t 1 + t 2 = 0 ∧
      eval3 B (c.coord 0 (t 0)) (c.coord 1 (t 1)) (c.coord 2 (t 2)) ≠ 0 := by
  obtain ⟨E, hE, heval⟩ := p420 hF hB
  let T := Metric.ball (0 : ℂ) (c.radius / 2)
  have hr : 0 < c.radius / 2 := half_pos c.positive
  have ht : T.Infinite := infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ hr)
  have hsub : T ⊆ Metric.ball 0 c.radius := Metric.ball_subset_ball (by linarith [c.positive])
  have hinf (i : Fin 3) : (c.coord i '' T).Infinite :=
    ht.image (c.injective i |>.mono hsub)
  obtain ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hz⟩ :=
    p427 (hinf 0) (hinf 1) hE
  let w := -(u + v)
  have hw : w ∈ Metric.ball 0 c.radius := by
    have hu' : ‖u‖ < c.radius / 2 := by simpa [T, Metric.mem_ball, dist_zero_right] using hu
    have hv' : ‖v‖ < c.radius / 2 := by simpa [T, Metric.mem_ball, dist_zero_right] using hv
    rw [Metric.mem_ball, dist_zero_right, show w = -(u + v) by rfl, norm_neg]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hs : u + v + w = 0 := add_neg_cancel _
  have hzF := (c.equation u (hsub hu) v (hsub hv) w hw).mpr hs
  refine ⟨![u, v, w], ?_, hs, fun hb => hz (heval _ _ _ hzF hb)⟩
  intro i
  fin_cases i
  · exact hsub hu
  · exact hsub hv
  · exact hw
private def p38 : PlanePoly ≃+* ℂ[X][Y] :=
  (MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv.trans (bivariate ℂ)
private theorem p297 {G : PlanePoly} (h : Irreducible G) :
    Irreducible (p38 G) :=
  (MulEquiv.irreducible_iff p38.toMulEquiv).mpr h
private theorem p410 (G : PlanePoly) (x y : ℂ) :
    (p38 G).evalEval x y = MvPolynomial.eval ![x, y] G := by
  change (bivariate ℂ (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) G)).evalEval x y = _
  have h : ![y, x] ∘ Equiv.swap (0 : Fin 2) 1 = ![x, y] := by
    funext i
    fin_cases i <;> rfl
  rw [p46, MvPolynomial.eval_rename, h]
private theorem p486 {g : Polynomial ℂ} (h : Irreducible (Polynomial.C g)) :
    Irreducible g := by
  refine ⟨fun hu => h.not_isUnit (hu.map Polynomial.C), ?_⟩
  intro a b hab
  have he : Polynomial.C g = Polynomial.C a * Polynomial.C b := by rw [hab, map_mul]
  exact (h.isUnit_or_isUnit he).imp Polynomial.isUnit_C.mp Polynomial.isUnit_C.mp
private theorem p298 (G : PlanePoly) (hG : Irreducible G)
    (hd : 2 ≤ G.totalDegree) : (p38 G).natDegree ≠ 0 := by
  intro hz
  let g := (p38 G).coeff 0
  have he : p38 G = Polynomial.C g := Polynomial.eq_C_of_natDegree_eq_zero hz
  have hg : Irreducible g := p486 (he ▸ p297 hG)
  have hdeg : g.natDegree = 1 := (IsAlgClosed.splits g).natDegree_eq_one_of_irreducible hg
  obtain ⟨a, b, hab⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg.le
  have he' : p38 (MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) =
      Polynomial.C g := by
    rw [hab]
    have hX : (MvPolynomial.finSuccEquiv ℂ 1) (MvPolynomial.X (1 : Fin 2)) =
        Polynomial.C (MvPolynomial.X (0 : Fin 1)) :=
      MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
    have hC (z : ℂ) : MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.C z) =
        Polynomial.C (MvPolynomial.C z) := by simp [MvPolynomial.finSuccEquiv_apply]
    simp [p38, bivariate, hX, hC, MvPolynomial.uniqueAlgEquiv]
  have hGe := p38.injective (he.trans he'.symm)
  have hbound : (MvPolynomial.C a * MvPolynomial.X (0 : Fin 2) + MvPolynomial.C b).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le
      ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) (by simp))
  rw [hGe] at hd
  omega
private def fibre (g : ℂ[X][Y]) (x : ℂ) : Polynomial ℂ :=
  g.map (Polynomial.evalRingHom x)
private theorem eval_fibre (g : ℂ[X][Y]) (x y : ℂ) :
    (fibre g x).eval y = g.evalEval x y :=
  Polynomial.map_evalRingHom_eval x y g
private def fibreGuard (g : ℂ[X][Y]) : Polynomial ℂ :=
  g.leadingCoeff * g.resultant g.derivative
private theorem p458 {G : PlanePoly} (hG : Irreducible G) (hd : 2 ≤ G.totalDegree) :
    fibreGuard (p38 G) ≠ 0 := by
  let g := p38 G
  have hg : Irreducible g := p297 hG
  have hdeg : g.natDegree ≠ 0 := p298 G hG hd
  have hnd : ¬ g ∣ g.derivative := by
    intro h
    have hl := Polynomial.natDegree_le_of_dvd h (Polynomial.derivative_ne_zero.mpr hdeg)
    exact (Polynomial.natDegree_derivative_lt hdeg).not_ge hl
  exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hg.ne_zero)
    (p141 hg hdeg hnd)
private theorem good_fibre {g : ℂ[X][Y]} {x : ℂ} (h : (fibreGuard g).eval x ≠ 0)
    (hdeg : g.natDegree ≠ 0) :
    (fibre g x).natDegree = g.natDegree ∧
      ∀ y, (fibre g x).IsRoot y → ¬ (fibre g x).derivative.IsRoot y := by
  rw [fibreGuard, Polynomial.eval_mul, mul_ne_zero_iff] at h
  have hdeg' : (fibre g x).natDegree = g.natDegree := by
    refine le_antisymm Polynomial.natDegree_map_le (Polynomial.le_natDegree_of_ne_zero ?_)
    simpa [fibre, Polynomial.coeff_map, Polynomial.coeff_natDegree] using h.1
  refine ⟨hdeg', fun y hy hy' => h.2 ?_⟩
  exact (p135 (Polynomial.evalRingHom x) hdeg' hdeg le_rfl).mpr
    ⟨y, hy, by simpa only [Polynomial.IsRoot, fibre, Polynomial.derivative_map] using hy'⟩
private theorem p243 (P : Tripoly) (a : Fin 3 → ℂ) :
    eval3 P (a 0) (a 1) (a 2) = MvPolynomial.eval a P := by
  have he : ![a 0, a 1, a 2] = a := by
    funext i
    fin_cases i <;> rfl
  simp only [eval3, he]
private def coordGuard (i : Fin 3) (g : Polynomial ℂ) : Tripoly :=
  MvPolynomial.rename (fun _ : Fin 1 => i) ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm g)
private theorem p407 (a : Fin 3 → ℂ) (i : Fin 3) (g : Polynomial ℂ) :
    MvPolynomial.eval a (coordGuard i g) = g.eval (a i) := by
  rw [coordGuard, MvPolynomial.eval_rename, Function.comp_def]
  simpa only [MvPolynomial.eval₂_id, Polynomial.eval₂_id] using
    (MvPolynomial.eval₂_const_uniqueAlgEquiv_symm (φ := RingHom.id ℂ) (f := g) (a := a i))
private theorem p290 {F H : Tripoly} (hF : p6 F) (hH : H ≠ 0)
    {i : Fin 3} (hi : i ∉ H.vars) : ¬ F ∣ H := by
  classical
  rintro ⟨R, rfl⟩
  have hz : (F * R).degreeOf i = 0 := by
    by_contra hn
    exact hi (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
  rw [MvPolynomial.degreeOf_mul_eq hF.1.ne_zero (right_ne_zero_of_mul hH)] at hz
  have hpos := hF.2 i
  omega
private theorem p383 {F : Tripoly} (hF : p6 F)
    (i : Fin 3) {g : Polynomial ℂ} (hg : g ≠ 0) : ¬ F ∣ coordGuard i g := by
  classical
  let j : Fin 3 := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    dsimp [j]
    split_ifs with h
    · simp [h]
    · exact Ne.symm h
  have hne : coordGuard i g ≠ 0 := by
    let e := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
    have hinj : Function.Injective (fun _ : Fin 1 => i) := fun _ _ _ => Subsingleton.elim _ _
    have h := (MvPolynomial.rename_injective _ hinj).comp e.injective
    simpa only [coordGuard, Function.comp_apply, e, map_zero] using h.ne hg
  apply p290 hF hne (i := j)
  intro h
  obtain ⟨_, _, hi⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ h)
  exact hji hi.symm
private def xcoord (i : Fin 3) : Tripoly := MvPolynomial.X i
private theorem p164 {F : Tripoly} (hF : p6 F) {i j k : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) : ¬ F ∣ xcoord i - xcoord j := by
  classical
  have hne : xcoord i - xcoord j ≠ 0 := sub_ne_zero.mpr (MvPolynomial.X_injective.ne hij)
  apply p290 hF hne (i := k)
  intro hk
  have hm := MvPolynomial.vars_sub_subset (xcoord i) hk
  simp [xcoord, hki, hkj] at hm
private theorem p369 {F Q : Tripoly} (hF : p6 F)
    (hQ : ¬ F ∣ Q) (c : p19 F) (g : Fin 3 → Polynomial ℂ) (hg : ∀ i, g i ≠ 0) :
    ∃ t : Fin 3 → ℂ, (∀ i, t i ∈ Metric.ball 0 c.radius) ∧
      t 0 + t 1 + t 2 = 0 ∧
      let a := fun i => c.coord i (t i)
      Function.Injective a ∧ MvPolynomial.eval a Q ≠ 0 ∧ ∀ i, (g i).eval (a i) ≠ 0 := by
  classical
  let D₀₁ := xcoord 0 - xcoord 1
  let D₀₂ := xcoord 0 - xcoord 2
  let D₁₂ := xcoord 1 - xcoord 2
  let Q' := if Q.totalDegree = 0 then 1 else Q
  have hQ' : ¬ F ∣ Q' := by
    dsimp [Q']
    split_ifs
    · exact fun h => hF.1.not_isUnit (isUnit_of_dvd_one h)
    · exact hQ
  let B := Q' * (D₀₁ * (D₀₂ * D₁₂)) * ∏ i, coordGuard i (g i)
  have h₀₁ : ¬ F ∣ D₀₁ := p164 hF (k := 2) (by decide) (by decide) (by decide)
  have h₀₂ : ¬ F ∣ D₀₂ := p164 hF (k := 1) (by decide) (by decide) (by decide)
  have h₁₂ : ¬ F ∣ D₁₂ := p164 hF (k := 0) (by decide) (by decide) (by decide)
  have hp := hF.1.prime
  have hB : ¬ F ∣ B := by
    simp only [B, hp.dvd_mul, hp.dvd_finsetProd_iff, hQ', h₀₁, h₀₂, h₁₂, false_or]
    exact fun ⟨i, _, hi⟩ => p383 hF i (hg i) hi
  obtain ⟨t, ht, hs, htB⟩ := p340 hF hB c
  let a := fun i => c.coord i (t i)
  have ht' : MvPolynomial.eval a B ≠ 0 :=
    (p243 B a) ▸ htB
  simp only [B, D₀₁, D₀₂, D₁₂, map_mul, map_sub, xcoord, MvPolynomial.eval_X,
    mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff, p407, Finset.mem_univ,
    true_implies, sub_ne_zero] at ht'
  obtain ⟨⟨hQval, h01, h02, h12⟩, hg'⟩ := ht'
  have hQne : eval a Q ≠ 0 := by
    by_cases h : Q.totalDegree = 0
    · have hc := totalDegree_eq_zero_iff_eq_C.mp h
      have hcoef : Q.coeff 0 ≠ 0 := by
        intro hz
        apply hQ
        rw [hc, hz, map_zero]
        exact dvd_zero _
      rwa [hc, eval_C]
    · simpa only [Q', if_neg h] using hQval
  have ha : Function.Injective a := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact (h01 h).elim | exact (h01 h.symm).elim |
      exact (h02 h).elim | exact (h02 h.symm).elim |
      exact (h12 h).elim | exact (h12 h.symm).elim
  exact ⟨t, ht, hs, ha, hQne, hg'⟩
private theorem p157 (g : Polynomial ℂ) (n : ℕ∞ω) :
    ContDiff ℂ n g.eval := by
  simp only [Polynomial.eval_eq_sum_range]
  exact ContDiff.sum (fun i _ => contDiff_const.mul (contDiff_id.pow i))
private theorem p158 (g : ℂ[X][Y]) (n : ℕ∞ω) :
    ContDiff ℂ n (fun p : ℂ × ℂ => g.evalEval p.1 p.2) := by
  have he (p : ℂ × ℂ) : g.evalEval p.1 p.2 =
      ∑ i ∈ Finset.range (g.natDegree + 1), (g.coeff i).eval p.1 * p.2 ^ i := by
    simp only [Polynomial.evalEval, Polynomial.eval_eq_sum_range (p := g), Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
  simp only [he]
  refine ContDiff.sum (fun i _ => ?_)
  exact ((p157 (g.coeff i) n).comp contDiff_fst).mul (contDiff_snd.pow i)
private theorem p461 (g : ℂ[X][Y]) (x y : ℂ) :
    fderiv ℂ (fun p : ℂ × ℂ => g.evalEval p.1 p.2) (x, y) (0, 1) =
      (fibre g x).derivative.eval y := by
  let f := fun p : ℂ × ℂ => g.evalEval p.1 p.2
  have hdf : DifferentiableAt ℂ f (x, y) :=
    (p158 g 1).differentiable (by decide) _
  have hdy : HasDerivAt (fun t : ℂ => (x, t)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  have h := hdf.hasFDerivAt.comp_hasDerivAt y hdy
  have he : f ∘ (fun t : ℂ => (x, t)) = (fibre g x).eval := by
    funext t
    exact (Polynomial.map_evalRingHom_eval x t g).symm
  rw [he] at h
  exact h.unique ((fibre g x).hasDerivAt y)
private theorem p462 {g : ℂ[X][Y]} {x y : ℂ}
    (h : ¬ (fibre g x).derivative.IsRoot y) :
    (fderiv ℂ (fun p : ℂ × ℂ => g.evalEval p.1 p.2) (x, y) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  let l := fderiv ℂ (fun p : ℂ × ℂ => g.evalEval p.1 p.2) (x, y) ∘L
    ContinuousLinearMap.inr ℂ ℂ ℂ
  have hl : l 1 = (fibre g x).derivative.eval y := p461 g x y
  have hn : l 1 ≠ 0 := hl.trans_ne h
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (l 1) hn), ?_⟩
  apply ContinuousLinearMap.ext
  intro t
  change t * l 1 = l t
  simpa using (l.map_smul t (1 : ℂ)).symm
private theorem p540 {g : ℂ[X][Y]} {x y : ℂ}
    (hy : (fibre g x).IsRoot y) (hs : ¬ (fibre g x).derivative.IsRoot y) :
    ∃ b : ℂ → ℂ,
      (∀ᶠ t in 𝓝 x, ContinuousAt b t ∧ (fibre g t).IsRoot (b t)) ∧
      (∀ᶠ z : ℂ × ℂ in 𝓝 (x, y), (fibre g z.1).IsRoot z.2 ↔ b z.1 = z.2) := by
  let h := (p158 g (1 : ℕ∞ω)).contDiffAt (x := (x, y))
  let hi := p462 hs
  have h0 : (1 : ℕ∞ω) ≠ 0 := by decide
  let b := h.implicitFunction h0 hi
  have hval : g.evalEval x y = 0 := (Polynomial.map_evalRingHom_eval x y g).symm.trans hy
  have hcont := (h.contDiffAt_implicitFunction h0 hi).eventually (by decide)
  have hb := h.eventually_apply_implicitFunction h0 hi
  refine ⟨b, ?_, ?_⟩
  · filter_upwards [hcont, hb] with t ht ht'
    refine ⟨ht.continuousAt, ?_⟩
    exact (Polynomial.map_evalRingHom_eval t (b t) g).trans (ht'.trans hval)
  · filter_upwards [h.eventually_apply_eq_iff_implicitFunction h0 hi] with z hz
    simpa only [hval, b, Polynomial.IsRoot, fibre, Polynomial.map_evalRingHom_eval] using hz
private theorem p460 (g : ℂ[X][Y]) (x : ℂ)
    (hdeg : g.natDegree ≠ 0)
    (hstable : ∀ᶠ t in 𝓝 x, (fibre g t).natDegree = g.natDegree) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 x, ∀ y, (fibre g t).IsRoot y → y ∈ Metric.closedBall 0 R := by
  let n := g.natDegree
  let B := fun t : ℂ =>
    (Finset.range n).sup (fun i => ‖(g.coeff i).eval t‖₊) / ‖g.leadingCoeff.eval t‖₊ + 1
  have hnonzero : fibre g x ≠ 0 := by
    intro he
    exact hdeg (hstable.self_of_nhds.symm.trans (by rw [he, Polynomial.natDegree_zero]))
  have hlead : g.leadingCoeff.eval x ≠ 0 := by
    have h := Polynomial.leadingCoeff_ne_zero.mpr hnonzero
    rwa [← Polynomial.coeff_natDegree, hstable.self_of_nhds, fibre, Polynomial.coeff_map,
      Polynomial.coeff_natDegree] at h
  have hn (p : Polynomial ℂ) : Continuous (fun t : ℂ => ‖p.eval t‖₊) :=
    (p157 p 1).continuous.nnnorm
  have hc : ContinuousAt B x :=
    ((Continuous.finset_sup_apply (fun i _ => hn (g.coeff i))).continuousAt.div
      (hn g.leadingCoeff).continuousAt (nnnorm_ne_zero_iff.mpr hlead)).add continuousAt_const
  have hlt : ∀ᶠ t in 𝓝 x, B t < B x + 1 :=
    hc.eventually_lt continuousAt_const (by simp)
  refine ⟨((B x + 1 : NNReal) : ℝ), ?_⟩
  filter_upwards [hstable, hlt] with t ht hlt
  intro y hy
  have hne : fibre g t ≠ 0 := by
    intro he
    exact hdeg (ht.symm.trans (by rw [he, Polynomial.natDegree_zero]))
  have he : (fibre g t).cauchyBound = B t := by
    rw [Polynomial.cauchyBound, ← Polynomial.coeff_natDegree, ht]
    simp only [fibre, Polynomial.coeff_map, Polynomial.coeff_natDegree, B, n]
    rfl
  have hy' := (hy.norm_lt_cauchyBound hne).trans (show (fibre g t).cauchyBound < B x + 1 by rwa [he])
  rw [Metric.mem_closedBall, dist_zero_right]
  exact_mod_cast hy'.le
private theorem p459 (g : ℂ[X][Y]) (x : ℂ) (hdeg : g.natDegree ≠ 0)
    (hstable : ∀ᶠ t in 𝓝 x, (fibre g t).natDegree = g.natDegree)
    (hsimple : ∀ y, (fibre g x).IsRoot y → ¬ (fibre g x).derivative.IsRoot y) :
    ∃ (I : Finset ℂ) (b : I → ℂ → ℂ) (r : ℝ), 0 < r ∧
      (∀ i, ContinuousOn (b i) (Metric.ball x r)) ∧
      ∀ t ∈ Metric.ball x r, ∀ y : ℂ, (fibre g t).IsRoot y ↔ ∃ i, b i t = y := by
  classical
  let I := (fibre g x).roots.toFinset
  have hne : fibre g x ≠ 0 := by
    intro he
    exact hdeg (hstable.self_of_nhds.symm.trans (by rw [he, Polynomial.natDegree_zero]))
  have hmem (y : ℂ) : y ∈ I ↔ (fibre g x).IsRoot y := by
    simp [I, Polynomial.mem_roots hne]
  have hbranches (a : I) := p540 ((hmem a).mp a.2) (hsimple a ((hmem a).mp a.2))
  choose b hcont heq using hbranches
  have hbox (a : I) : ∃ r > 0, ∀ z ∈ Metric.ball (x, (a : ℂ)) r,
      (fibre g z.1).IsRoot z.2 ↔ b a z.1 = z.2 :=
    Metric.eventually_nhds_iff_ball.mp (heq a)
  choose r hr hball using hbox
  let V := ⋃ a : I, Metric.ball (a : ℂ) (r a)
  have hV : IsOpen V := isOpen_iUnion (fun _ => Metric.isOpen_ball)
  obtain ⟨R, hR⟩ := p460 g x hdeg hstable
  let K := Metric.closedBall (0 : ℂ) R \ V
  have hK : IsCompact K := (isCompact_closedBall _ _).diff hV
  have hnonroot (y : ℂ) (hy : y ∈ K) : ¬ (fibre g x).IsRoot y := by
    intro h
    let a : I := ⟨y, (hmem y).mpr h⟩
    exact hy.2 (Set.mem_iUnion.mpr ⟨a, Metric.mem_ball_self (hr a)⟩)
  have hnear : ∀ᶠ t in 𝓝 x, ∀ y ∈ K, ¬ (fibre g t).IsRoot y := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have hc := (p158 g 1).continuous.continuousAt (x := (x, y))
    have hn' : g.evalEval x y ≠ 0 := by
      simpa only [Polynomial.IsRoot, fibre, Polynomial.map_evalRingHom_eval] using hnonroot y hy
    simpa only [Polynomial.IsRoot, fibre, Polynomial.map_evalRingHom_eval] using hc.eventually_ne hn'
  have hlocal := Filter.eventually_all.mpr hcont
  have hsmall : ∀ᶠ t in 𝓝 x, ∀ a : I, t ∈ Metric.ball x (r a) :=
    Filter.eventually_all.mpr (fun a => Metric.ball_mem_nhds x (hr a))
  obtain ⟨s, hs, hall⟩ := Metric.eventually_nhds_iff_ball.mp
    (hlocal.and (hsmall.and (hR.and hnear)))
  refine ⟨I, b, s, hs, fun a t ht => ((hall t ht).1 a).1.continuousWithinAt, ?_⟩
  intro t ht y
  obtain ⟨hc, hm, hbound, hout⟩ := hall t ht
  constructor
  · intro hy
    have hV' : y ∈ V := by
      by_contra hn'
      exact hout y ⟨hbound y hy, hn'⟩ hy
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hV'
    have ha' : (t, y) ∈ Metric.ball (x, (a : ℂ)) (r a) := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hm a, ha⟩
    exact ⟨a, (hball a (t, y) ha').mp hy⟩
  · rintro ⟨a, rfl⟩
    exact (hc a).2
private def p36 (a b c : Fin 2 → ℂ) : ℂ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
private theorem p471 {a b c : (Fin 2 → ℂ)} (hab : a 0 ≠ b 0) :
    (∃ l, p20 l a ∧ p20 l b ∧ p20 l c) ↔
      p36 a b c = 0 := by
  constructor
  · rintro ⟨⟨s, t⟩, ha, hb, hc⟩
    unfold p20 p8 at ha hb hc
    unfold p36
    rw [← ha, ← hb, ← hc]
    ring
  · intro hh
    let s := (b 1 - a 1) / (b 0 - a 0)
    have h₁ : s * (b 0 - a 0) = b 1 - a 1 :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
    have h₂ : s * (c 0 - a 0) = c 1 - a 1 := by
      dsimp [s]
      field_simp [sub_ne_zero.mpr hab.symm]
      unfold p36 at hh
      linear_combination -hh
    refine ⟨(s, a 1 - s * a 0), ?_, ?_, ?_⟩ <;> unfold p20 p8 <;> dsimp
    · ring
    · linear_combination h₁
    · linear_combination h₂
private theorem p273 {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₀, h₁, h₂⟩ i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
private theorem p552 {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Function.Injective ![i, j, k] := by
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first | rfl | exact (hij hab).elim | exact (hij hab.symm).elim |
    exact (hik hab).elim | exact (hik hab.symm).elim |
    exact (hjk hab).elim | exact (hjk hab.symm).elim
private theorem p335 {q : (Fin 3 × ℤ) → (Fin 2 → ℂ)}
    {L : Set (Fin 3 × ℤ)}
    (h : ∀ x y z : ℤ, ((0, x) : Fin 3 × ℤ) ∈ L → ((1, y) : Fin 3 × ℤ) ∈ L →
      ((2, z) : Fin 3 × ℤ) ∈ L →
      ((∃ l, p20 l (q (0, x)) ∧ p20 l (q (1, y)) ∧
        p20 l (q (2, z))) ↔ x + y + z = 0)) :
    p58 q L := by
  intro a ha b hb c hc hab hac hbc
  let f : Fin 3 → Fin 3 × ℤ := ![a, b, c]
  have hm : ∀ i, f i ∈ L := p273.mpr ⟨ha, hb, hc⟩
  have hcol : (fun i => (f i).1) = ![a.1, b.1, c.1] := by
    funext i
    fin_cases i <;> rfl
  have hi : Function.Injective (fun i => (f i).1) := hcol ▸ p552 hab hac hbc
  let e := Equiv.ofBijective (fun i => (f i).1) ⟨hi, Finite.surjective_of_injective hi⟩
  let j : Fin 3 → ℤ := fun i => (f (e.symm i)).2
  have hj (i : Fin 3) : (i, j i) = f (e.symm i) :=
    Prod.ext (e.apply_symm_apply i).symm rfl
  have hjm (i : Fin 3) : (i, j i) ∈ L := hj i ▸ hm (e.symm i)
  have hlines : (∃ l, ∀ i, p20 l (q (f i))) ↔
      ∃ l, ∀ i, p20 l (q (i, j i)) := by
    constructor
    · rintro ⟨l, hl⟩
      exact ⟨l, fun i => hj i ▸ hl (e.symm i)⟩
    · rintro ⟨l, hl⟩
      refine ⟨l, fun i => ?_⟩
      obtain ⟨k, rfl⟩ := e.symm.surjective i
      exact hj k ▸ hl k
  have hs : j 0 + j 1 + j 2 = a.2 + b.2 + c.2 := by
    have he := e.symm.sum_comp (fun i => (f i).2)
    rw [Fin.sum_univ_three, Fin.sum_univ_three] at he
    exact he
  have hl := h (j 0) (j 1) (j 2) (hjm 0) (hjm 1) (hjm 2)
  simp only [p273] at hlines
  exact hlines.trans (hs ▸ hl)
private theorem p505 (m : ℕ) {a : Fin 3 × ℤ} (ha : a ∈ p15 m) :
    ‖(a.2 : ℂ)‖ ≤ (m : ℝ) + 5 := by
  change -(m : ℤ) - 5 ≤ a.2 ∧ a.2 ≤ (m : ℤ) + 5 at ha
  rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · have h : -((m : ℝ) + 5) ≤ (a.2 : ℝ) := by exact_mod_cast (show -((m : ℤ) + 5) ≤ a.2 by omega)
    exact h
  · exact_mod_cast ha.2
private theorem p485 (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℂ, δ ≠ 0 ∧ ∀ a ∈ p15 m, (a.2 : ℂ) * δ ∈ Metric.ball 0 r := by
  let t : ℝ := r / ((m : ℝ) + 6)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨(t : ℂ), by exact_mod_cast ht.ne', fun a ha => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
  calc
    ‖(a.2 : ℂ)‖ * t ≤ ((m : ℝ) + 5) * t := mul_le_mul_of_nonneg_right (p505 m ha) ht.le
    _ < ((m : ℝ) + 6) * t := mul_lt_mul_of_pos_right (by linarith) ht
    _ = r := by dsimp [t]; field_simp
private theorem p562 (G : Fin 3 → MvPolynomial (Fin 2) ℂ)
    {r : ℝ} (hr : 0 < r) (p : Fin 3 → ℂ → (Fin 2 → ℂ))
    (hsep : Set.InjOn (fun a : Fin 3 × ℂ => p a.1 a.2 0) {a | a.2 ∈ Metric.ball 0 r})
    (hcurve : ∀ i u, u ∈ Metric.ball 0 r → eval (p i u) (G i) = 0)
    (hdet : ∀ u ∈ Metric.ball 0 r, ∀ v ∈ Metric.ball 0 r, ∀ w ∈ Metric.ball 0 r,
      p36 (p 0 u) (p 1 v) (p 2 w) = 0 ↔ u + v + w = 0) (m : ℕ) :
    ∃ q : (Fin 3 × ℤ) → (Fin 2 → ℂ), p58 q (p15 m) ∧
      Set.InjOn (fun a => q a 0) (p15 m) ∧
      ∀ a ∈ p15 m, eval (q a) (G a.1) = 0 := by
  obtain ⟨δ, hδ, hstep⟩ := p485 m hr
  let label (a : Fin 3 × ℤ) : Fin 3 × ℂ := (a.1, (a.2 : ℂ) * δ)
  let q (a : Fin 3 × ℤ) : (Fin 2 → ℂ) := p (label a).1 (label a).2
  have hq : Set.InjOn (fun a => q a 0) (p15 m) := by
    intro a ha b hb heq
    have he : label a = label b := hsep (hstep a ha) (hstep b hb) heq
    refine Prod.ext (congrArg (fun a : Fin 3 × ℂ => a.1) he) ?_
    have hh := mul_right_cancel₀ hδ (congrArg (fun a : Fin 3 × ℂ => a.2) he)
    exact_mod_cast hh
  refine ⟨q, p335 ?_, hq, fun a ha => hcurve a.1 _ (hstep a ha)⟩
  intro x y z hx hy hz
  have hxy : q (0, x) 0 ≠ q (1, y) 0 := by
    intro he
    have hh : (0 : Fin 3) = 1 := congrArg Prod.fst (hq hx hy he)
    exact (by decide : (0 : Fin 3) ≠ 1) hh
  rw [p471 hxy]
  change p36 (p 0 ((x : ℂ) * δ)) (p 1 ((y : ℂ) * δ)) (p 2 ((z : ℂ) * δ)) = 0 ↔ _
  rw [hdet _ (hstep (0, x) hx) _ (hstep (1, y) hy) _ (hstep (2, z) hz),
    ← add_mul, ← add_mul, mul_eq_zero, or_iff_left hδ]
  norm_cast
private def p23 (z : ℂ × ℂ) : Fin 3 → ℂ := ![z.1, z.2, -(z.1 + z.2)]
private theorem p231 (i : Fin 3) :
    Continuous (fun z : ℂ × ℂ => p23 z i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_snd
  · exact (continuous_fst.add continuous_snd).neg
private theorem p301 (z : ℂ × ℂ) :
    p23 z 0 + p23 z 1 + p23 z 2 = 0 := by
  change z.1 + z.2 + -(z.1 + z.2) = 0
  exact add_neg_cancel _
private theorem p511 {a : Fin 3 → ℂ} (ha : a 0 + a 1 + a 2 = 0) :
    p23 (a 0, a 1) = a := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change -(a 0 + a 1) = a 2
    linear_combination -ha
private theorem p423 {I : Fin 3 → Type} [∀ i, Fintype (I i)]
    {t : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r) (ht : t 0 + t 1 + t 2 = 0)
    (p : ∀ i, I i → ℂ → (Fin 2 → ℂ))
    (hcont : ∀ i j, ContinuousOn (p i j) (Metric.ball (t i) r))
    (hcover : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (t i) r) →
      a 0 + a 1 + a 2 = 0 → ∃ j : ∀ i, I i,
        p36 (p 0 (j 0) (a 0)) (p 1 (j 1) (a 1)) (p 2 (j 2) (a 2)) = 0) :
    ∃ (j : ∀ i, I i) (U : Set (ℂ × ℂ)), IsOpen U ∧ U.Nonempty ∧ ∀ z ∈ U,
      (∀ i, p23 z i ∈ Metric.ball (t i) r) ∧
      p36 (p 0 (j 0) z.1) (p 1 (j 1) z.2) (p 2 (j 2) (-(z.1 + z.2))) = 0 := by
  classical
  let D : Set (ℂ × ℂ) := {z | ∀ i, p23 z i ∈ Metric.ball (t i) r}
  have hD : IsOpen D := by
    suffices D = ⋂ i, (fun z => p23 z i) ⁻¹' Metric.ball (t i) r by
      rw [this]
      exact isOpen_iInter_of_finite
        (fun i => Metric.isOpen_ball.preimage (p231 i))
    ext z
    simp [D]
  have hbase : (t 0, t 1) ∈ D := by
    change ∀ i, p23 (t 0, t 1) i ∈ Metric.ball (t i) r
    rw [p511 ht]
    exact fun i => Metric.mem_ball_self hr
  let v (j : ∀ i, I i) (i : Fin 3) (z : D) := p i (j i) (p23 z.1 i)
  have hv (j : ∀ i, I i) (i : Fin 3) (k : Fin 2) : Continuous (fun z => v j i z k) := by
    apply (continuous_apply k).comp
    exact (hcont i (j i)).comp_continuous
      ((p231 i).comp continuous_subtype_val) (fun z => z.2 i)
  let branch (j : ∀ i, I i) : Set D := {z | p36 (v j 0 z) (v j 1 z) (v j 2 z) = 0}
  have hclosed (j : ∀ i, I i) : IsClosed (branch j) := by
    apply isClosed_eq _ continuous_const
    unfold p36
    exact (((hv j 1 0).sub (hv j 0 0)).mul ((hv j 2 1).sub (hv j 0 1))).sub
      (((hv j 1 1).sub (hv j 0 1)).mul ((hv j 2 0).sub (hv j 0 0)))
  have hc : ∀ z ∈ (univ : Set D), ∃ j ∈ (Finset.univ : Finset (∀ i, I i)), z ∈ branch j := by
    intro z _
    obtain ⟨j, hj⟩ := hcover (p23 z.1) z.2 (p301 z.1)
    exact ⟨j, Finset.mem_univ j, hj⟩
  obtain ⟨j, _, W, hW, hWne, hsub⟩ :=
    p174 Finset.univ branch (fun j _ => hclosed j)
      isOpen_univ ⟨⟨(t 0, t 1), hbase⟩, trivial⟩ hc
  refine ⟨j, Subtype.val '' W, hD.isOpenMap_subtype_val _ hW, hWne.image _, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z.2, (hsub hz).2⟩
private structure p29 {d n : ℕ} (p : p17 d n)
    {F : Tripoly} (c : p19 F) (Q : Tripoly) where
  center : Fin 3 → ℂ
  sum_center : center 0 + center 1 + center 2 = 0
  radius : ℝ
  positive : 0 < radius
  labels : Fin 3 → Finset ℂ
  ordinate : ∀ i, labels i → ℂ → ℂ
  continuous : ∀ i j, ContinuousOn (ordinate i j) (Metric.ball (center i) radius)
  chart : ∀ i, Metric.ball (center i) radius ⊆ Metric.ball 0 c.radius
  cofactor : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (center i) radius) →
    eval3 Q (c.coord 0 (a 0)) (c.coord 1 (a 1)) (c.coord 2 (a 2)) ≠ 0
  separates : ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (center i) radius) →
    Function.Injective (fun i => c.coord i (a i))
  roots : ∀ i u, u ∈ Metric.ball (center i) radius → ∀ y : ℂ,
    eval ![c.coord i u, y] (p.curves i) = 0 ↔ ∃ j, ordinate i j u = y
private theorem chart_box {F Q : Tripoly} (c : p19 F)
    {t : Fin 3 → ℂ} (ht : ∀ i, t i ∈ Metric.ball 0 c.radius)
    (hsep : Function.Injective (fun i => c.coord i (t i)))
    (hQ : eval (fun i => c.coord i (t i)) Q ≠ 0)
    (s : Fin 3 → ℝ) (hs : ∀ i, 0 < s i) :
    ∃ r > 0, (∀ i, Metric.ball (t i) r ⊆ Metric.ball 0 c.radius) ∧
      (∀ i u, u ∈ Metric.ball (t i) r → c.coord i u ∈ Metric.ball (c.coord i (t i)) (s i)) ∧
      ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (t i) r) →
        eval (fun i => c.coord i (a i)) Q ≠ 0 ∧ Function.Injective (fun i => c.coord i (a i)) := by
  let ab (a : Fin 3 → ℂ) (i : Fin 3) := c.coord i (a i)
  have hc (i : Fin 3) : ContinuousAt (c.coord i) (t i) :=
    (c.continuous i (t i) (ht i)).continuousAt (Metric.isOpen_ball.mem_nhds (ht i))
  have hv (i : Fin 3) : ContinuousAt (fun a => ab a i) t :=
    (hc i).comp' (f := fun a : Fin 3 → ℂ => a i) (continuous_apply i).continuousAt
  have hab : ContinuousAt ab t := continuousAt_pi.mpr hv
  have hq := ((MvPolynomial.continuous_eval Q).continuousAt.comp hab).eventually_ne hQ
  have hn : ∀ᶠ a in 𝓝 t, ∀ i j, i ≠ j → ab a i ≠ ab a j := by
    refine Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr (fun j => ?_))
    by_cases h : i = j
    · exact Filter.Eventually.of_forall (fun _ hn => (hn h).elim)
    · have hne := ((hv i).sub (hv j)).eventually_ne (sub_ne_zero.mpr (hsep.ne h))
      filter_upwards [hne] with a ha _
      exact sub_ne_zero.mp ha
  have he₁ : ∀ᶠ a in 𝓝 t, ∀ i, a i ∈ Metric.ball 0 c.radius :=
    Filter.eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually_mem
      (Metric.isOpen_ball.mem_nhds (ht i)))
  have he₂ : ∀ᶠ a in 𝓝 t, ∀ i, ab a i ∈ Metric.ball (ab t i) (s i) :=
    Filter.eventually_all.mpr (fun i => (hv i).eventually_mem (Metric.ball_mem_nhds _ (hs i)))
  obtain ⟨r, hr, hm⟩ := Metric.eventually_nhds_iff_ball.mp (he₁.and (he₂.and (hq.and hn)))
  have hbox (a : Fin 3 → ℂ) (ha : ∀ i, a i ∈ Metric.ball (t i) r) : a ∈ Metric.ball t r :=
    (dist_pi_lt_iff hr).mpr ha
  have hu (i : Fin 3) {u : ℂ} (hu : u ∈ Metric.ball (t i) r) :
      Function.update t i u ∈ Metric.ball t r := by
    apply hbox
    intro j
    by_cases h : j = i
    · subst j
      simpa only [Function.update_self] using hu
    · rw [Function.update_of_ne h]
      exact Metric.mem_ball_self hr
  refine ⟨r, hr, ?_, ?_, fun a ha => ?_⟩
  · intro i u huh
    simpa only [Function.update_self] using (hm _ (hu i huh)).1 i
  · intro i u huh
    simpa only [ab, Function.update_self] using (hm _ (hu i huh)).2.1 i
  · obtain ⟨_, _, hq', hn'⟩ := hm a (hbox a ha)
    exact ⟨hq', fun i j he => not_ne_iff.mp (fun h => hn' i j h he)⟩
private theorem p453 {d n : ℕ} (p : p17 d n)
    {F Q : Tripoly} (c : p19 F) (hF : p6 F) (hQ : ¬ F ∣ Q) :
    Nonempty (p29 p c Q) := by
  let g := fun i => p38 (p.curves i)
  let guard := fun i => fibreGuard (g i)
  have hg (i : Fin 3) : (g i).natDegree ≠ 0 :=
    p298 _ (p.irreducible i) (p.minDegree i)
  have hguard (i : Fin 3) : guard i ≠ 0 := p458 (p.irreducible i) (p.minDegree i)
  obtain ⟨t, ht, hsum, hsep, hq, hx⟩ := p369 hF hQ c guard hguard
  let x := fun i => c.coord i (t i)
  have hbranch (i : Fin 3) :
      ∃ (I : Finset ℂ) (b : I → ℂ → ℂ) (s : ℝ), 0 < s ∧
        (∀ j, ContinuousOn (b j) (Metric.ball (x i) s)) ∧
        ∀ u ∈ Metric.ball (x i) s, ∀ y : ℂ, (fibre (g i) u).IsRoot y ↔ ∃ j, b j u = y := by
    have hstable : ∀ᶠ u in 𝓝 (x i), (fibre (g i) u).natDegree = (g i).natDegree := by
      filter_upwards [(p157 (guard i) 1).continuous.continuousAt.eventually_ne (hx i)]
        with u hu
      exact (good_fibre hu (hg i)).1
    exact p459 (g i) (x i) (hg i) hstable (good_fibre (hx i) (hg i)).2
  choose I b s hs hb hroots using hbranch
  obtain ⟨r, hr, hchart, hbox, hgood⟩ := chart_box c ht hsep hq s hs
  refine ⟨⟨t, hsum, r, hr, I, fun i j u => b i j (c.coord i u), ?_, hchart, ?_, ?_, ?_⟩⟩
  · intro i j
    exact (hb i j).comp ((c.continuous i).mono (hchart i)) (hbox i)
  · intro a ha
    exact (p243 Q (fun i => c.coord i (a i))) ▸ (hgood a ha).1
  · exact fun a ha => (hgood a ha).2
  · intro i u hu y
    rw [← p410, ← eval_fibre]
    exact hroots i _ (hbox i u hu) y
private def p29.point {d n : ℕ} {p : p17 d n} {F Q : Tripoly}
  {c : p19 F} (b : p29 p c Q) (i : Fin 3) (j : b.labels i)
  (u : ℂ) : Fin 2 → ℂ := ![c.coord i u, b.ordinate i j u]
private theorem p29.point_continuous {d n : ℕ} {p : p17 d n}
    {F Q : Tripoly} {c : p19 F} (b : p29 p c Q)
    (i : Fin 3) (j : b.labels i) : ContinuousOn (b.point i j) (Metric.ball (b.center i) b.radius) := by
  apply continuousOn_pi.mpr
  intro k
  fin_cases k
  · exact (c.continuous i).mono (b.chart i)
  · exact b.continuous i j
private theorem p29.point_on_curve {d n : ℕ} {p : p17 d n}
    {F Q : Tripoly} {c : p19 F} (b : p29 p c Q)
    (i : Fin 3) (j : b.labels i) {u : ℂ} (hu : u ∈ Metric.ball (b.center i) b.radius) :
    eval (b.point i j u) (p.curves i) = 0 :=
  (b.roots i u hu (b.ordinate i j u)).mpr ⟨j, rfl⟩
private theorem p29.distinct_abscissae {d n : ℕ} {p : p17 d n}
    {F Q : Tripoly} {c : p19 F} (b : p29 p c Q)
    {i j : Fin 3} (hij : i ≠ j) {u v : ℂ} (hu : u ∈ Metric.ball (b.center i) b.radius)
    (hv : v ∈ Metric.ball (b.center j) b.radius) : c.coord i u ≠ c.coord j v := by
  classical
  let a (k : Fin 3) := if k = i then u else if k = j then v else b.center k
  have hmem (k : Fin 3) : a k ∈ Metric.ball (b.center k) b.radius := by
    dsimp [a]
    split_ifs with hi hj
    · exact hi.symm ▸ hu
    · exact hj.symm ▸ hv
    · exact Metric.mem_ball_self b.positive
  simpa only [a, if_pos rfl, if_neg hij.symm, if_true] using (b.separates a hmem).ne hij
private theorem p29.determinant_cover {d n : ℕ} {p : p17 d n}
    {F Q : Tripoly} {k : ℕ} {c : p19 F} (b : p29 p c Q)
    (hk : 0 < k) (hfactor : p.projection = F ^ k * Q)
    (a : Fin 3 → ℂ) (ha : ∀ i, a i ∈ Metric.ball (b.center i) b.radius)
    (hs : a 0 + a 1 + a 2 = 0) : ∃ j : ∀ i, b.labels i,
      p36 (b.point 0 (j 0) (a 0)) (b.point 1 (j 1) (a 1)) (b.point 2 (j 2) (a 2)) = 0 := by
  let x (i : Fin 3) := c.coord i (a i)
  have hF := (c.equation _ (b.chart 0 (ha 0)) _ (b.chart 1 (ha 1)) _
    (b.chart 2 (ha 2))).mpr hs
  have hP : eval3 p.projection (x 0) (x 1) (x 2) = 0 :=
    (p242 hk hfactor (b.cofactor a ha)).mpr hF
  obtain ⟨y₀, y₁, y₂, h₀, h₁, h₂, hdet⟩ := (p.exactProjection _ _ _).mp hP
  let y : Fin 3 → ℂ := ![y₀, y₁, y₂]
  have hy (i : Fin 3) : eval ![x i, y i] (p.curves i) = 0 := by
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
  choose j hj using fun i => (b.roots i _ (ha i) _).mp (hy i)
  refine ⟨j, ?_⟩
  change (x 1 - x 0) * (b.ordinate 2 (j 2) (a 2) - b.ordinate 0 (j 0) (a 0)) -
    (b.ordinate 1 (j 1) (a 1) - b.ordinate 0 (j 0) (a 0)) * (x 2 - x 0) = 0
  rw [hj 0, hj 1, hj 2]
  exact hdet
private theorem p29.sum_of_determinant {d n : ℕ} {p : p17 d n}
    {F Q : Tripoly} {k : ℕ} {c : p19 F} (b : p29 p c Q)
    (hk : 0 < k) (hfactor : p.projection = F ^ k * Q) (j : ∀ i, b.labels i)
    (a : Fin 3 → ℂ) (ha : ∀ i, a i ∈ Metric.ball (b.center i) b.radius)
    (hdet : p36 (b.point 0 (j 0) (a 0)) (b.point 1 (j 1) (a 1))
      (b.point 2 (j 2) (a 2)) = 0) : a 0 + a 1 + a 2 = 0 := by
  have hP := (p.exactProjection (c.coord 0 (a 0)) (c.coord 1 (a 1)) (c.coord 2 (a 2))).mpr
    ⟨_, _, _, b.point_on_curve 0 (j 0) (ha 0), b.point_on_curve 1 (j 1) (ha 1),
      b.point_on_curve 2 (j 2) (ha 2), hdet⟩
  have hF := (p242 hk hfactor (b.cofactor a ha)).mp hP
  exact (c.equation _ (b.chart 0 (ha 0)) _ (b.chart 1 (ha 1)) _ (b.chart 2 (ha 2))).mp hF
private theorem patch_box {t : Fin 3 → ℂ} {r : ℝ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {z : ℂ × ℂ} (hz : z ∈ U) (hb : ∀ i, p23 z i ∈ Metric.ball (t i) r) :
    ∃ s > 0, ∀ a : Fin 3 → ℂ, (∀ i, a i ∈ Metric.ball (p23 z i) s) →
      (∀ i, a i ∈ Metric.ball (t i) r) ∧ (a 0, a 1) ∈ U := by
  have he₁ : ∀ᶠ a : Fin 3 → ℂ in 𝓝 (p23 z), ∀ i, a i ∈ Metric.ball (t i) r :=
    Filter.eventually_all.mpr (fun i => (continuous_apply i).continuousAt.eventually_mem
      (Metric.isOpen_ball.mem_nhds (hb i)))
  have hp : Continuous (fun a : Fin 3 → ℂ => (a 0, a 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have he₂ : ∀ᶠ a : Fin 3 → ℂ in 𝓝 (p23 z), (a 0, a 1) ∈ U :=
    hp.continuousAt.eventually_mem (hU.mem_nhds (show (z.1, z.2) ∈ U from hz))
  obtain ⟨s, hs, he⟩ := Metric.eventually_nhds_iff_ball.mp (he₁.and he₂)
  exact ⟨s, hs, fun a ha => he a ((dist_pi_lt_iff hs).mpr ha)⟩
private theorem p328 {a u : ℂ} {s : ℝ} (h : u ∈ Metric.ball 0 s) :
    a + u ∈ Metric.ball a s := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  simpa only [Metric.mem_ball, dist_zero_right] using h
private theorem p563 {d n : ℕ} {p : p17 d n}
    {F Q : Tripoly} {k : ℕ} {c : p19 F} (b : p29 p c Q)
    (hk : 0 < k) (hfactor : p.projection = F ^ k * Q)
    (j : ∀ i, b.labels i) {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hpatch : ∀ z ∈ U, (∀ i, p23 z i ∈ Metric.ball (b.center i) b.radius) ∧
      p36 (b.point 0 (j 0) z.1) (b.point 1 (j 1) z.2)
        (b.point 2 (j 2) (-(z.1 + z.2))) = 0) (m : ℕ) :
    ∃ q : (Fin 3 × ℤ) → (Fin 2 → ℂ), p58 q (p15 m) ∧
      Set.InjOn (fun a => q a 0) (p15 m) ∧
      ∀ a ∈ p15 m, eval (q a) (p.curves a.1) = 0 := by
  obtain ⟨z, hz⟩ := hne
  let t := p23 z
  obtain ⟨s, hs, hsmall⟩ := patch_box hU hz (hpatch z hz).1
  let P (i : Fin 3) (u : ℂ) := b.point i (j i) (t i + u)
  have hmem (i : Fin 3) {u : ℂ} (hu : u ∈ Metric.ball 0 s) :
      t i + u ∈ Metric.ball (b.center i) b.radius := by
    let a := Function.update t i (t i + u)
    have ha (k : Fin 3) : a k ∈ Metric.ball (t k) s := by
      by_cases h : k = i
      · subst k
        simpa only [a, Function.update_self] using p328 (a := t i) hu
      · simpa only [a, Function.update_of_ne h] using Metric.mem_ball_self (x := t k) hs
    simpa only [a, Function.update_self] using (hsmall a ha).1 i
  refine p562 p.curves hs P ?_ (fun i _ hu => b.point_on_curve i (j i) (hmem i hu)) ?_ m
  · intro a ha a' ha' he
    have h := hmem a.1 ha
    have h' := hmem a'.1 ha'
    have hi : a.1 = a'.1 := by
      by_contra hn
      exact b.distinct_abscissae hn h h' he
    refine Prod.ext hi ?_
    change c.coord a.1 (t a.1 + a.2) = c.coord a'.1 (t a'.1 + a'.2) at he
    have hh : c.coord a.1 (t a.1 + a.2) = c.coord a.1 (t a.1 + a'.2) := by
      simpa only [hi] using he
    have h'' : t a.1 + a'.2 ∈ Metric.ball (b.center a.1) b.radius := by
      simpa only [hi] using h'
    exact add_left_cancel (c.injective a.1 (b.chart _ h) (b.chart _ h'') hh)
  · intro u hu v hv w hw
    let a : Fin 3 → ℂ := fun i => t i + ![u, v, w] i
    have ha (i : Fin 3) : a i ∈ Metric.ball (t i) s := by
      apply p328
      fin_cases i
      · exact hu
      · exact hv
      · exact hw
    have hsum : a 0 + a 1 + a 2 = u + v + w := by
      change (t 0 + u) + (t 1 + v) + (t 2 + w) = u + v + w
      linear_combination p301 z
    obtain ⟨hbox, hpair⟩ := hsmall a ha
    constructor
    · intro hd
      exact hsum ▸ b.sum_of_determinant hk hfactor j a hbox hd
    · intro hadd
      have he : a 0 + a 1 + a 2 = 0 := hsum.trans hadd
      have h := (hpatch (a 0, a 1) hpair).2
      have hthird : -(a 0 + a 1) = a 2 := by linear_combination -he
      rw [hthird] at h
      exact h
theorem proof : H3Campaign.p87 := by
  unfold H3Campaign.p87
  intro d n p F hF hdiv c m
  obtain ⟨k, hk, Q, hQ, hfactor⟩ := p547 hF.1 p.projection_ne hdiv
  obtain ⟨b⟩ := p453 p c hF hQ
  obtain ⟨j, U, hU, hne, hpatch⟩ := p423 b.positive b.sum_center b.point
    b.point_continuous (b.determinant_cover hk hfactor)
  exact p563 b hk hfactor j hU hne hpatch m
end
end H3Campaign.T04
namespace H3Campaign.T05
noncomputable section
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators
private def p26 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) : Polynomial ℂ :=
  (finSuccEquiv ℂ n P).map (eval a)
private theorem p79 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) (t : ℂ) :
    (p26 P a).eval t = eval (Fin.cons t a) P :=
  (eval_eq_eval_mv_eval' a t P).symm
private theorem p180 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) :
    (finSuccEquiv ℂ n P).coeff (P.degreeOf 0) ≠ 0 := by
  rw [← natDegree_finSuccEquiv, Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr ((finSuccEquiv ℂ n).injective.ne (by simpa using hP))
private theorem p316 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {a : Fin n → ℂ}
    (ha : eval a ((finSuccEquiv ℂ n P).coeff (P.degreeOf 0)) ≠ 0) :
    (p26 P a).natDegree = P.degreeOf 0 := by
  apply le_antisymm (Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv P))
  apply Polynomial.le_natDegree_of_ne_zero
  simpa only [p26, Polynomial.coeff_map] using ha
private theorem pderiv_ne {F : Tripoly} {i : Fin 3} (hi : 0 < F.degreeOf i) :
    pderiv i F ≠ 0 := by
  obtain ⟨m, hm, hmi⟩ := (mem_vars_iff_mem_support i).mp
    (mem_vars_iff_degreeOf_ne_zero.mpr hi.ne')
  have hmi' := Finsupp.mem_support_iff.mp hmi
  intro he
  have h := congrArg (coeff (m - Finsupp.single i 1)) he
  rw [coeff_pderiv, Finsupp.sub_add_single_one_cancel hmi', coeff_zero] at h
  let m' : Fin 3 →₀ ℕ := m - Finsupp.single i 1
  have hfactor : (m' i : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (m' i))
  exact (mul_ne_zero (mem_support_iff.mp hm) hfactor) h
private theorem p324 {F : Tripoly} {i : Fin 3} (hi : 0 < F.degreeOf i) :
    (pderiv i F).totalDegree < F.totalDegree := by
  have hF : 0 < F.totalDegree := hi.trans_le (degreeOf_le_totalDegree F i)
  apply (Nat.lt_of_le_pred hF)
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ F.support := by
    apply mem_support_iff.mpr
    intro h
    exact (mem_support_iff.mp hm) (by rw [coeff_pderiv, h, zero_mul])
  have h := le_totalDegree hm'
  change (m + Finsupp.single i 1).degree ≤ F.totalDegree at h
  rw [map_add, Finsupp.degree_single] at h
  change m.degree ≤ F.totalDegree - 1
  omega
private def xLeading (F : Tripoly) : PlanePoly :=
  (finSuccEquiv ℂ 2 F).coeff (F.degreeOf 0)
private def p187 (F : Tripoly) (i : Fin 3) : PlanePoly :=
  p31 F (pderiv i F) (F.degreeOf 0) ((pderiv i F).degreeOf 0)
private def p13 (F : Tripoly) : PlanePoly :=
  xLeading F * ∏ i : Fin 3, p187 F i
private def p140 (D : ℕ) : ℕ := (D + D) * D
private def guardBound (D : ℕ) : ℕ := D + 3 * p140 D
private theorem p153 {F : Tripoly} (hF : p6 F) :
    p13 F ≠ 0 := by
  refine mul_ne_zero (p180 hF.1.ne_zero) (prod_ne_zero_iff.mpr ?_)
  intro i _
  exact p166 hF.1 (hF.2 0).ne'
    (pderiv_ne (hF.2 i)) (p324 (hF.2 i))
private theorem p515 {F : Tripoly} {D : ℕ} (hF : p6 F)
    (hD : F.totalDegree ≤ D) (i : Fin 3) :
    (p187 F i).totalDegree ≤ p140 D := by
  have hi : (pderiv i F).totalDegree ≤ D := (p324 (hF.2 i)).le.trans hD
  refine (p322 _ _ _ _).trans ?_
  exact Nat.mul_le_mul
    (Nat.add_le_add ((degreeOf_le_totalDegree F 0).trans hD)
      ((degreeOf_le_totalDegree (pderiv i F) 0).trans hi)) (max_le hD hi)
private theorem p152 {F : Tripoly} {D : ℕ} (hF : p6 F)
    (hD : F.totalDegree ≤ D) :
    (p13 F).totalDegree ≤ guardBound D := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add
    ((p51 F _).trans hD) ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa [guardBound] using (Finset.sum_le_sum
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => p515 hF hD i))
private theorem p170 {F : Tripoly} {y z : ℂ}
    (hg : eval2 (p13 F) (y, z) ≠ 0) :
    eval ![y, z] (xLeading F) ≠ 0 := by
  intro h
  exact hg (by simp [eval2, p13, h])
private theorem p154 {F : Tripoly} (hF : p6 F) {x y z : ℂ}
    (hg : eval2 (p13 F) (y, z) ≠ 0) (hx : eval3 F x y z = 0) :
    p9 F x y z := by
  refine ⟨hx, fun i hi => hg ?_⟩
  have hz : eval ![y, z] (p187 F i) = 0 :=
    (p168 le_rfl le_rfl (hF.2 0).ne' ![y, z]
      (p170 hg)).mpr ⟨x, hx, hi⟩
  unfold eval2 p13
  rw [map_mul, map_prod,
    Finset.prod_eq_zero (Finset.mem_univ i) hz, mul_zero]
private def liftPair (f : Fin 2 → Fin 4) (F : Tripoly) : Polynomial FourPoly :=
  (finSuccEquiv ℂ 2 F).map (rename f).toRingHom
private def p24 (F : Tripoly) : FourPoly :=
  (liftPair ![0, 2] F).resultant (liftPair ![1, 3] F) (F.degreeOf 0) (F.degreeOf 0)
private theorem p374 {F : Tripoly} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (p24 F).totalDegree ≤ p140 D := by
  have hc (f : Fin 2 → Fin 4) (i : ℕ) : ((liftPair f F).coeff i).totalDegree ≤ D := by
    rw [liftPair, Polynomial.coeff_map]
    exact (totalDegree_rename_le _ _).trans ((p51 F i).trans hD)
  refine (p105 _ _ _ _ D (hc _) (hc _)).trans ?_
  exact Nat.mul_le_mul_right D (Nat.add_le_add
    ((degreeOf_le_totalDegree F 0).trans hD) ((degreeOf_le_totalDegree F 0).trans hD))
private theorem p182 (F : Tripoly) (f : Fin 2 → Fin 4) (p : Fin 4 → ℂ) :
    (liftPair f F).map (eval p) = p26 F (p ∘ f) := by
  simp only [liftPair, p26, Polynomial.map_map]
  congr 1
  exact RingHom.ext (fun q => eval_rename _ _ _)
private theorem p151 {F : Tripoly} (hF : p6 F) (b c : ℂ × ℂ)
    (h₁ : eval2 (p13 F) (b.1, c.1) ≠ 0)
    (h₂ : eval2 (p13 F) (b.2, c.2) ≠ 0) :
    eval4 (p24 F) b c = 0 ↔
      ∃ x, p9 F x b.1 c.1 ∧ p9 F x b.2 c.2 := by
  let p : Fin 4 → ℂ := ![b.1, b.2, c.1, c.2]
  have hp₁ : p ∘ ![0, 2] = ![b.1, c.1] := by funext i; fin_cases i <;> rfl
  have hp₂ : p ∘ ![1, 3] = ![b.2, c.2] := by funext i; fin_cases i <;> rfl
  have hm : ((liftPair ![0, 2] F).map (eval p)).natDegree = F.degreeOf 0 := by
    rw [p182, hp₁]
    exact p316 (p170 h₁)
  have hn : (liftPair ![1, 3] F).natDegree ≤ F.degreeOf 0 :=
    Polynomial.natDegree_map_le.trans_eq (natDegree_finSuccEquiv F)
  have he := p135 (eval p) hm (hF.2 0).ne' hn
  rw [p182, p182, hp₁, hp₂] at he
  simp only [p79] at he
  change eval4 (p24 F) b c = 0 ↔
    ∃ x, p9 F x b.1 c.1 ∧ p9 F x b.2 c.2
  change eval4 (p24 F) b c = 0 ↔
    (∃ x, eval3 F x b.1 c.1 = 0 ∧ eval3 F x b.2 c.2 = 0) at he
  exact he.trans ⟨fun ⟨x, hx, hy⟩ => ⟨x, p154 hF h₁ hx,
    p154 hF h₂ hy⟩, fun ⟨x, hx, hy⟩ => ⟨x, hx.1, hy.1⟩⟩
private theorem p80 {P : Polynomial ℂ} (hP : P ≠ 0) :
    ∃ t, P.eval t ≠ 0 := by
  by_contra! h
  exact hP (Polynomial.funext (fun t => by simpa using h t))
private def p120 (D : ℕ) : ℕ := D * (2 * D ^ 3)
private theorem p236 {P : Tripoly} {D : ℕ} (hP : Irreducible P)
    (hpos : 0 < P.degreeOf 0) (hD : P.totalDegree ≤ D)
    (S : Finset (Fin 2 → ℂ)) (hS : ∀ a ∈ S, p26 P a = 0) :
    S.card ≤ p120 D := by
  let Q := finSuccEquiv ℂ 2 P
  let family := Q.support.image Q.coeff
  have hQ : Irreducible Q := hP.map (finSuccEquiv ℂ 2).toMulEquiv
  have hprim : Q.IsPrimitive := hQ.isPrimitive (by simpa [Q, natDegree_finSuccEquiv] using hpos.ne')
  have hcoeff (a : Fin 2 → ℂ) (ha : a ∈ S) (i : ℕ) : eval a (Q.coeff i) = 0 := by
    simpa only [p26, Polynomial.coeff_map, Polynomial.coeff_zero, Q] using
      congrArg (fun p : Polynomial ℂ => p.coeff i) (hS a ha)
  have hbound := p149 (xLeading P) D
    (p180 hP.ne_zero) ((p51 P _).trans hD)
    family ?_ S (fun a ha => hcoeff a ha _) ?_ ?_
  · exact hbound.trans (Nat.mul_le_mul_right _ ((p51 P _).trans hD))
  · intro g hg
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    exact (p51 P _).trans hD
  · intro g hg a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp hg
    exact hcoeff a ha i
  · intro q hq _ hall
    exfalso
    apply hq.not_isUnit
    apply Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hprim q
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : i ∈ Q.support
    · exact hall _ (mem_image_of_mem Q.coeff hi)
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact dvd_zero q
private theorem p258 {P : Tripoly} {D : ℕ} (hP : Irreducible P)
    (hpos : 0 < P.degreeOf 0) (hD : P.totalDegree ≤ D) (i : Fin 2) :
    ∃ E : Finset ℂ, E.card ≤ p120 D ∧
      ∀ a : Fin 2 → ℂ, a i ∉ E → ∃ t, eval (Fin.cons t a) P ≠ 0 := by
  let W : Set (Fin 2 → ℂ) := {a | p26 P a = 0}
  have hW : W.Finite := by
    by_contra! hinf
    obtain ⟨U, hU, hc⟩ := hinf.exists_subset_card_eq (p120 D + 1)
    have hh := p236 hP hpos hD U (fun a ha => hU ha)
    omega
  refine ⟨hW.toFinset.image (fun a => a i), card_image_le.trans
    (p236 hP hpos hD _ (fun a ha => hW.mem_toFinset.mp ha)), ?_⟩
  intro a ha
  have hnonzero : p26 P a ≠ 0 := fun hz =>
    ha (mem_image_of_mem _ (hW.mem_toFinset.mpr hz))
  obtain ⟨t, ht⟩ := p80 hnonzero
  exact ⟨t, by simpa only [p79] using ht⟩
private theorem p390 (P : MvPolynomial (Fin 1) ℂ) :
    (p26 P Fin.elim0).natDegree ≤ P.totalDegree :=
  Polynomial.natDegree_map_le.trans ((natDegree_finSuccEquiv P).le.trans
    (degreeOf_le_totalDegree P 0))
private theorem p251 (P : MvPolynomial (Fin 1) ℂ) (t : ℂ) :
    (p26 P Fin.elim0).eval t = eval ![t] P :=
  p79 P Fin.elim0 t
private theorem p262 {G : PlanePoly} (hG : G ≠ 0) :
    ∃ E : Finset ℂ, E.card ≤ G.totalDegree ∧
      ∀ z ∉ E, ∃ y, eval2 G (y, z) ≠ 0 := by
  let Q := (finSuccEquiv ℂ 1 G).coeff (G.degreeOf 0)
  let R := p26 Q Fin.elim0
  have hR : R ≠ 0 := by
    intro hz
    apply p180 hG
    apply MvPolynomial.funext
    intro a
    have ha : ![a 0] = a := by funext i; fin_cases i; rfl
    have he := p251 Q (a 0)
    rw [ha, show p26 Q Fin.elim0 = 0 from hz, Polynomial.eval_zero] at he
    simpa only [map_zero] using he.symm
  refine ⟨R.roots.toFinset, (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' R).trans ((p390 Q).trans
      (p51 G _))), ?_⟩
  intro z hz
  have hQz : eval ![z] Q ≠ 0 := by
    intro he
    apply hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR).mpr
      ((p251 Q z).trans he))
  have hnonzero : p26 G ![z] ≠ 0 := by
    intro hzero
    have h := congrArg (fun p : Polynomial ℂ => p.coeff (G.degreeOf 0)) hzero
    exact hQz (by simpa only [p26, Polynomial.coeff_map, Polynomial.coeff_zero] using h)
  obtain ⟨y, hy⟩ := p80 hnonzero
  refine ⟨y, ?_⟩
  rw [eval2, ← show Fin.cons y ![z] = ![y, z] by funext i; fin_cases i <;> rfl,
    ← p79]
  exact hy
private def p67 (D : ℕ) : ℕ := p120 D + guardBound D
private theorem p429 {F : Tripoly} {D : ℕ} (hF : p6 F)
    (hD : F.totalDegree ≤ D) :
    ∃ B : Finset ℂ, B.card ≤ p67 D ∧ ∀ y ∉ B,
      (∃ z, eval2 (p13 F) (y, z) ≠ 0) ∧ ∀ x, ∃ z, eval3 F x y z ≠ 0 := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  let τ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let P := renameEquiv ℂ σ F
  let G := renameEquiv ℂ τ (p13 F)
  have hP : Irreducible P := hF.1.map (renameEquiv ℂ σ).toMulEquiv
  have hd : 0 < P.degreeOf 0 := by
    have he := degreeOf_rename_of_injective (p := F) σ.injective 2
    rw [show σ 2 = 0 from rfl] at he
    exact he.symm ▸ hF.2 2
  obtain ⟨E, hE, hgood⟩ := p258 hP hd
    ((totalDegree_renameEquiv σ F).le.trans hD) 0
  have hG : G ≠ 0 := (renameEquiv ℂ τ).injective.ne (by simpa using p153 hF)
  obtain ⟨U, hU, hguard⟩ := p262 hG
  refine ⟨E ∪ U, (card_union_le _ _).trans (Nat.add_le_add hE
    (hU.trans ((totalDegree_renameEquiv τ (p13 F)).le.trans (p152 hF hD)))),
    ?_⟩
  intro y hy
  have hEy : y ∉ E := fun h => hy (mem_union_left _ h)
  have hUy : y ∉ U := fun h => hy (mem_union_right _ h)
  constructor
  · obtain ⟨z, hz⟩ := hguard y hUy
    refine ⟨z, ?_⟩
    change eval ![z, y] (rename τ (p13 F)) ≠ 0 at hz
    rwa [eval_rename, show ![z, y] ∘ τ = ![y, z] by funext i; fin_cases i <;> rfl] at hz
  · intro x
    obtain ⟨z, hz⟩ := hgood ![y, x] hEy
    refine ⟨z, ?_⟩
    change eval ![z, y, x] (rename σ F) ≠ 0 at hz
    rwa [eval_rename, show ![z, y, x] ∘ σ = ![x, y, z] by funext i; fin_cases i <;> rfl] at hz
private theorem p430 {F : Tripoly} {D : ℕ} (hF : p6 F)
    (hD : F.totalDegree ≤ D) :
    ∃ B : Finset ℂ, B.card ≤ p67 D ∧ ∀ z ∉ B,
      (∃ y, eval2 (p13 F) (y, z) ≠ 0) ∧ ∀ x, ∃ y, eval3 F x y z ≠ 0 := by
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let P := renameEquiv ℂ σ F
  have hP : Irreducible P := hF.1.map (renameEquiv ℂ σ).toMulEquiv
  have hd : 0 < P.degreeOf 0 := by
    have he := degreeOf_rename_of_injective (p := F) σ.injective 1
    rw [show σ 1 = 0 from rfl] at he
    exact he.symm ▸ hF.2 1
  obtain ⟨E, hE, hgood⟩ := p258 hP hd
    ((totalDegree_renameEquiv σ F).le.trans hD) 1
  obtain ⟨U, hU, hguard⟩ := p262 (p153 hF)
  refine ⟨E ∪ U, (card_union_le _ _).trans (Nat.add_le_add hE
    (hU.trans (p152 hF hD))), ?_⟩
  intro z hz
  refine ⟨hguard z (fun h => hz (mem_union_right _ h)), fun x => ?_⟩
  have hEz : z ∉ E := fun h => hz (mem_union_left _ h)
  obtain ⟨y, hy⟩ := hgood ![x, z] hEz
  refine ⟨y, ?_⟩
  change eval ![y, x, z] (rename σ F) ≠ 0 at hy
  rwa [eval_rename, show ![y, x, z] ∘ σ = ![x, y, z] by funext i; fin_cases i <;> rfl] at hy
private theorem p327 {σ τ : Type*} (P : MvPolynomial σ ℂ)
    (v : σ → MvPolynomial τ ℂ) (hv : ∀ i, (v i).totalDegree ≤ 1) :
    (aeval v P).totalDegree ≤ P.totalDegree := by
  nth_rewrite 1 [P.as_sum]
  rw [map_sum]
  apply (totalDegree_finsetSum _ _).trans
  apply Finset.sup_le_iff.mpr
  intro m hm
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  change (∏ i ∈ m.support, v i ^ m i).totalDegree ≤ P.totalDegree
  refine (totalDegree_finsetProd _ _).trans ?_
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans (le_totalDegree hm)
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))
private def p188 (b : ℂ × ℂ) : Fin 4 → PlanePoly :=
  ![C b.1, C b.2, X 0, X 1]
private def p165 (c : ℂ × ℂ) : Fin 4 → PlanePoly :=
  ![X 0, X 1, C c.1, C c.2]
private def p103 (F : Tripoly) (b : ℂ × ℂ) : PlanePoly :=
  aeval (p188 b) (p24 F)
private def dualSlice (F : Tripoly) (c : ℂ × ℂ) : PlanePoly :=
  aeval (p165 c) (p24 F)
private theorem p252 {σ τ : Type*} (P : MvPolynomial σ ℂ)
    (v : σ → MvPolynomial τ ℂ) (a : τ → ℂ) :
    eval a (aeval v P) = eval (fun i => eval a (v i)) P := by
  exact MvPolynomial.comp_aeval_apply (aeval a : MvPolynomial τ ℂ →ₐ[ℂ] ℂ) (f := v) P
private theorem p307 (F : Tripoly) (b c : ℂ × ℂ) :
    eval2 (p103 F b) c = eval4 (p24 F) b c := by
  rw [eval2, eval4, p103, p252]
  apply congrArg (fun a => eval a (p24 F))
  funext i
  fin_cases i <;> simp [p188]
private theorem p240 (F : Tripoly) (b c : ℂ × ℂ) :
    eval2 (dualSlice F c) b = eval4 (p24 F) b c := by
  rw [eval2, eval4, dualSlice, p252]
  apply congrArg (fun a => eval a (p24 F))
  funext i
  fin_cases i <;> simp [p165]
private theorem p521 (F : Tripoly) (b : ℂ × ℂ) :
    (p103 F b).totalDegree ≤ (p24 F).totalDegree :=
  p327 _ _ (by intro i; fin_cases i <;> simp [p188])
private theorem p393 (F : Tripoly) (c : ℂ × ℂ) :
    (dualSlice F c).totalDegree ≤ (p24 F).totalDegree :=
  p327 _ _ (by intro i; fin_cases i <;> simp [p165])
private theorem p256 {P G : Polynomial ℂ} (Q : ℂ → Polynomial ℂ)
    (hP : P ≠ 0) (hG : G ≠ 0) (hQ : ∀ x, Q x ≠ 0) :
    ∃ t, G.eval t ≠ 0 ∧ ∀ x, P.eval x = 0 → (Q x).eval t ≠ 0 := by
  let S := P.roots.toFinset
  have hprod : ∏ x ∈ S, Q x ≠ 0 := prod_ne_zero_iff.mpr (fun x _ => hQ x)
  obtain ⟨t, ht⟩ := p80 (mul_ne_zero hG hprod)
  change (G * ∏ x ∈ S, Q x).eval t ≠ 0 at ht
  simp only [Polynomial.eval_mul, mul_ne_zero_iff] at ht
  refine ⟨t, ht.1, fun x hx hqx => ht.2 ?_⟩
  have hxS : x ∈ S := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr hx)
  change Polynomial.evalRingHom t (∏ x ∈ S, Q x) = 0
  rw [map_prod]
  exact Finset.prod_eq_zero hxS hqx
private theorem p125 {σ : Type*} (P : MvPolynomial σ ℂ)
    (v : σ → Polynomial ℂ) (t : ℂ) :
    (aeval v P).eval t = eval (fun i => (v i).eval t) P := by
  simpa only [Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] using
    (comp_aeval_apply (Polynomial.aeval t) (f := v) P)
private theorem p329 {F : Tripoly} (hF : p6 F) {y z : ℂ}
    (hg : eval2 (p13 F) (y, z) ≠ 0) :
    p26 F ![y, z] ≠ 0 := by
  intro h
  have he := p316 (p170 hg)
  rw [h, Polynomial.natDegree_zero] at he
  exact (hF.2 0).ne' he.symm
private theorem p522 {F : Tripoly} (hF : p6 F) (b : ℂ × ℂ)
    (h₁ : ∃ z, eval2 (p13 F) (b.1, z) ≠ 0)
    (h₂ : ∃ z, eval2 (p13 F) (b.2, z) ≠ 0)
    (hfree : ∀ x, ∃ z, eval3 F x b.2 z ≠ 0) :
    p103 F b ≠ 0 := by
  let G : Polynomial ℂ := aeval ![Polynomial.C b.2, Polynomial.X] (p13 F)
  let Q (x : ℂ) : Polynomial ℂ := aeval ![Polynomial.C x, Polynomial.C b.2, Polynomial.X] F
  have hG (t : ℂ) : G.eval t = eval2 (p13 F) (b.2, t) := by
    dsimp only [G]
    rw [p125, eval2]
    apply congrArg (fun a => eval a (p13 F))
    funext i
    fin_cases i <;> simp
  have hQ (x t : ℂ) : (Q x).eval t = eval3 F x b.2 t := by
    dsimp only [Q]
    rw [p125, eval3]
    apply congrArg (fun a => eval a (F))
    funext i
    fin_cases i <;> simp
  obtain ⟨z, hz⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  have hG₀ : G ≠ 0 := fun h => ht (by simpa [h] using (hG t).symm)
  have hQ₀ (x : ℂ) : Q x ≠ 0 := by
    obtain ⟨u, hu⟩ := hfree x
    exact fun h => hu (by simpa [h] using (hQ x u).symm)
  obtain ⟨u, hu, havoid⟩ := p256 Q (p329 hF hz) hG₀ hQ₀
  intro hs
  have he : eval4 (p24 F) b (z, u) = 0 := by
    rw [← p307, hs, eval2, map_zero]
  obtain ⟨x, hx, hx'⟩ := (p151 hF b (z, u) hz ((hG u) ▸ hu)).mp he
  exact havoid x ((p79 F _ x).trans hx.1) ((hQ x u).trans hx'.1)
private theorem p394 {F : Tripoly} (hF : p6 F) (c : ℂ × ℂ)
    (h₁ : ∃ y, eval2 (p13 F) (y, c.1) ≠ 0)
    (h₂ : ∃ y, eval2 (p13 F) (y, c.2) ≠ 0)
    (hfree : ∀ x, ∃ y, eval3 F x y c.2 ≠ 0) :
    dualSlice F c ≠ 0 := by
  let G : Polynomial ℂ := aeval ![Polynomial.X, Polynomial.C c.2] (p13 F)
  let Q (x : ℂ) : Polynomial ℂ := aeval ![Polynomial.C x, Polynomial.X, Polynomial.C c.2] F
  have hG (t : ℂ) : G.eval t = eval2 (p13 F) (t, c.2) := by
    dsimp only [G]
    rw [p125, eval2]
    apply congrArg (fun a => eval a (p13 F))
    funext i
    fin_cases i <;> simp
  have hQ (x t : ℂ) : (Q x).eval t = eval3 F x t c.2 := by
    dsimp only [Q]
    rw [p125, eval3]
    apply congrArg (fun a => eval a (F))
    funext i
    fin_cases i <;> simp
  obtain ⟨y, hy⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  have hG₀ : G ≠ 0 := fun h => ht (by simpa [h] using (hG t).symm)
  have hQ₀ (x : ℂ) : Q x ≠ 0 := by
    obtain ⟨u, hu⟩ := hfree x
    exact fun h => hu (by simpa [h] using (hQ x u).symm)
  obtain ⟨u, hu, havoid⟩ := p256 Q (p329 hF hy) hG₀ hQ₀
  intro hs
  have he : eval4 (p24 F) (y, u) c = 0 := by
    rw [← p240, hs, eval2, map_zero]
  obtain ⟨x, hx, hx'⟩ := (p151 hF (y, u) c hy ((hG u) ▸ hu)).mp he
  exact havoid x ((p79 F _ x).trans hx.1) ((hQ x u).trans hx'.1)
private def p121 (D : ℕ) : ℕ :=
  p67 D + p67 D + (guardBound D + guardBound D)
private def pairKey (t : Triple) : ℂ × ℂ :=
  (t.2.1, t.2.2)
private theorem p357 {T U : Finset Triple} {d : ℕ}
    (hUT : U ⊆ T) (hfib : p16 T d) (p : ℂ × ℂ) :
    (U.filter fun t => pairKey t = p).card ≤ d := by
  by_cases h : ∃ t ∈ U, pairKey t = p
  · obtain ⟨t, _, ht⟩ := h
    refine (card_le_card ?_).trans (hfib.2.2 t.2.1 t.2.2)
    intro s hs
    obtain ⟨hsU, hsp⟩ := mem_filter.mp hs
    have e := hsp.trans ht.symm
    exact mem_filter.mpr ⟨hUT hsU, Complex.ofReal_injective (congrArg Prod.fst e),
      Complex.ofReal_injective (congrArg Prod.snd e)⟩
  · have he : (U.filter fun t => pairKey t = p) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      exact h ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩
    simp [he]
private theorem p463 {F : Tripoly} {K D : ℕ} (w : p11 F K)
    (hY : w.badY.card ≤ p67 D) (hZ : w.badZ.card ≤ p67 D)
    (hG : w.guard.totalDegree ≤ guardBound D) (hK : p121 D ≤ K)
    (d n : ℕ) (A B C : Finset ℝ) (T : Finset Triple)
    (hB : B.card ≤ n) (hC : C.card ≤ n) (hprod : T ⊆ A ×ˢ (B ×ˢ C))
    (hfib : p16 T d) (hF : ∀ t ∈ T, p52 F t) :
    ∃ S ⊆ T, T.card ≤ K * d * n + S.card ∧ Admissible w S := by
  let good (t : Triple) : Prop := (t.2.1 : ℂ) ∉ w.badY ∧ (t.2.2 : ℂ) ∉ w.badZ ∧
    eval2 w.guard (pairKey t) ≠ 0
  let S := T.filter good
  let U := T.filter fun t => ¬ good t
  let Bc := B.image ((↑) : ℝ → ℂ)
  let Cc := C.image ((↑) : ℝ → ℂ)
  let Z := (Bc ×ˢ Cc).filter fun p => eval2 w.guard p = 0
  let V := ((w.badY ×ˢ Cc) ∪ (Bc ×ˢ w.badZ)) ∪ Z
  have hBc : Bc.card ≤ n := card_image_le.trans hB
  have hCc : Cc.card ≤ n := card_image_le.trans hC
  have hZc : Z.card ≤ (guardBound D + guardBound D) * n := by
    refine (H3Polynomial.p204 w.guard_ne Bc Cc).trans ?_
    calc
      _ ≤ guardBound D * (n + n) :=
        Nat.mul_le_mul hG (Nat.add_le_add hBc hCc)
      _ = _ := by ring
  have hV : V.card ≤ p121 D * n := by
    refine (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl) |>.trans ?_
    rw [card_product, card_product, p121, Nat.add_mul, Nat.add_mul (p67 D)]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hY hCc) (by
      rw [Nat.mul_comm Bc.card]
      exact Nat.mul_le_mul hZ hBc)) hZc
  have hmap (t : Triple) (ht : t ∈ U) : pairKey t ∈ V := by
    obtain ⟨htT, hbad⟩ := mem_filter.mp ht
    obtain ⟨hy, hz⟩ := mem_product.mp (mem_product.mp (hprod htT)).2
    have hyc : (t.2.1 : ℂ) ∈ Bc := mem_image_of_mem _ hy
    have hzc : (t.2.2 : ℂ) ∈ Cc := mem_image_of_mem _ hz
    change ¬ ((t.2.1 : ℂ) ∉ w.badY ∧ (t.2.2 : ℂ) ∉ w.badZ ∧
      eval2 w.guard (pairKey t) ≠ 0) at hbad
    by_cases hybad : (t.2.1 : ℂ) ∈ w.badY
    · exact mem_union_left _ (mem_union_left _ (mem_product.mpr ⟨hybad, hzc⟩))
    by_cases hzbad : (t.2.2 : ℂ) ∈ w.badZ
    · exact mem_union_left _ (mem_union_right _ (mem_product.mpr ⟨hyc, hzbad⟩))
    have hguard : eval2 w.guard (pairKey t) = 0 := by
      by_contra hn
      exact hbad ⟨hybad, hzbad, hn⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hyc, hzc⟩, hguard⟩)
  have hU : U.card ≤ K * d * n := by
    refine (card_le_mul_card_image_of_maps_to hmap d (fun p _ =>
      p357 (filter_subset _ _) hfib p)).trans ?_
    calc
      _ ≤ d * (K * n) := Nat.mul_le_mul_left _ (hV.trans (Nat.mul_le_mul_right _ hK))
      _ = _ := by ring
  refine ⟨S, filter_subset _ _, ?_, fun t ht => ?_⟩
  · have hc : S.card + U.card = T.card := card_filter_add_card_filter_not good
    omega
  · obtain ⟨htT, htgood⟩ := mem_filter.mp ht
    exact ⟨hF t htT, htgood⟩
theorem proof : p107 := by
  unfold p107
  intro D
  let K := p140 D + p121 D
  refine ⟨K, fun F hF hD => ?_⟩
  obtain ⟨badY, hY, goodY⟩ := p429 hF hD
  obtain ⟨badZ, hZ, goodZ⟩ := p430 hF hD
  have hdeg : (p24 F).totalDegree ≤ K :=
    (p374 hD).trans (Nat.le_add_right _ _)
  let w : p11 F K := {
    equation := p24 F
    degree := hdeg
    guard := p13 F
    guard_ne := p153 hF
    badY := badY
    badZ := badZ
    regular := fun _ _ _ => p154 hF
    exact := p151 hF
    goodY := goodY
    goodZ := goodZ
    primal := p103 F
    primal_eval := p307 F
    primal_degree := fun b => (p521 F b).trans hdeg
    primal_ne := fun b h₁ h₂ =>
      p522 hF b (goodY b.1 h₁).1 (goodY b.2 h₂).1 (goodY b.2 h₂).2
    dual := dualSlice F
    dual_eval := p240 F
    dual_degree := fun c => (p393 F c).trans hdeg
    dual_ne := fun c h₁ h₂ =>
      p394 hF c (goodZ c.1 h₁).1 (goodZ c.2 h₂).1 (goodZ c.2 h₂).2
  }
  exact ⟨w, fun d n A B C T _ =>
    p463 w hY hZ (p152 hF hD) (Nat.le_add_left _ _) d n A B C T⟩
end
end H3Campaign.T05
namespace H3Campaign.T06
open Set Filter MvPolynomial
open scoped Topology BigOperators ContDiff
noncomputable section
private theorem p138 {σ E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {n : ℕ∞ω} (P : MvPolynomial σ ℂ) (v : σ → E → ℂ)
    (hv : ∀ i, ContDiff ℂ n (v i)) :
    ContDiff ℂ n (fun t => eval (fun i => v i t) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (contDiff_const (c := a) : ContDiff ℂ n (fun _ : E => a))
  | add P Q hP hQ => simpa only [map_add, Pi.add_def] using hP.add hQ
  | mul_X P i hP => simpa only [map_mul, eval_X, Pi.mul_def] using hP.mul (hv i)
private theorem p306 {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℂ)
    {v : σ → ℂ → ℂ} {v' : σ → ℂ} {t : ℂ}
    (hv : ∀ i, HasDerivAt (v i) (v' i) t) :
    HasDerivAt (fun s => eval (fun i => v i s) P)
      (∑ i, eval (fun j => v j t) (pderiv i P) * v' i) t := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (hasDerivAt_const t a)
  | add P Q hP hQ =>
    simpa only [map_add, add_mul, Finset.sum_add_distrib, Pi.add_def] using hP.add hQ
  | mul_X P i hP =>
    have h (j : σ) :
        eval (fun k => v k t) (pderiv j (P * X i)) * v' j =
          v i t * (eval (fun k => v k t) (pderiv j P) * v' j) +
            (if j = i then eval (fun k => v k t) P * v' i else 0) := by
      by_cases e : j = i
      · subst j
        simp
        ring
      · simp [e]
        ring
    simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]
    simpa [Pi.mul_def, mul_comm, add_comm] using hP.mul (hv i)
private theorem p263 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : E × ℂ → ℂ} {u : E} {v b : ℂ}
    (hf : ContDiff ℂ 1 f) (hb : b ≠ 0)
    (hd : HasDerivAt (fun t => f (u, t)) b v) :
    ∃ (g : E → ℂ) (U : Set E), IsOpen U ∧ u ∈ U ∧ g u = v ∧
      ∀ p ∈ U, ContDiffAt ℂ 1 g p ∧ f (p, g p) = f (u, v) := by
  let u' : E × ℂ := (u, v)
  have hc : ContDiffAt ℂ 1 f u' := hf.contDiffAt
  have hcomp : fderiv ℂ f u' ∘L ContinuousLinearMap.inr ℂ E ℂ =
      ContinuousLinearMap.toSpanSingleton ℂ b := by
    have hparam : HasFDerivAt (fun t : ℂ => (u, t)) (ContinuousLinearMap.inr ℂ E ℂ) v := by
      simpa [ContinuousLinearMap.inr] using
        (hasFDerivAt_const (𝕜 := ℂ) u v).prodMk (hasFDerivAt_id (𝕜 := ℂ) v)
    exact ((hc.differentiableAt one_ne_zero).hasFDerivAt.comp v hparam).unique hd.hasFDerivAt
  have hi : (fderiv ℂ f u' ∘L ContinuousLinearMap.inr ℂ E ℂ).IsInvertible := by
    rw [hcomp]
    refine ⟨ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := ℂ) (Units.mk0 b hb), ?_⟩
    ext
    simp [mul_comm]
  let g := hc.implicitFunction one_ne_zero hi
  have hs : g u = v := hc.implicitFunction_apply_self one_ne_zero hi
  have he := hc.eventually_apply_implicitFunction one_ne_zero hi
  have hg := (hc.contDiffAt_implicitFunction one_ne_zero hi).eventually (by simp)
  obtain ⟨U, hU, hUopen, hu⟩ := mem_nhds_iff.mp (he.and hg)
  refine ⟨g, U, hUopen, hu, hs, fun p hp => ?_⟩
  exact ⟨(hU hp).2, (hU hp).1⟩
private def p81 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) : Polynomial ℂ :=
  (finSuccEquiv ℂ n P).map (eval a)
private theorem p270 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (a : Fin n → ℂ) (t : ℂ) :
    (p81 P a).eval t = eval (Fin.cons t a) P :=
  (eval_eq_eval_mv_eval' a t P).symm
private def p47 {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) :
    MvPolynomial (Fin n) ℂ :=
  (finSuccEquiv ℂ n P).leadingCoeff
private theorem p269 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ≠ 0) : p47 P ≠ 0 := by
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro hz
  exact hP ((finSuccEquiv ℂ n).injective (hz.trans (map_zero _).symm))
private theorem p271 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {a : Fin n → ℂ} (h : eval a (p47 P) ≠ 0) :
    (p81 P a).natDegree = P.degreeOf 0 := by
  rw [p81, Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ h,
    natDegree_finSuccEquiv]
private theorem p516 {σ : Type*} {P : MvPolynomial σ ℂ} {i : σ}
    (h : 0 < P.degreeOf i) : pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm, hmi⟩ : ∃ m ∈ P.support, 0 < m i := by
    by_contra! hn
    exact h.not_ge (degreeOf_le_iff.mpr (by simpa using hn))
  have hle : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa using Nat.succ_le_of_lt hmi
    · simp [hji]
  let a := m - Finsupp.single i 1
  have ha : a + Finsupp.single i 1 = m := tsub_add_cancel_of_le hle
  have hn : coeff a (pderiv i P) ≠ 0 := by
    rw [coeff_pderiv, ha]
    exact mul_ne_zero (mem_support_iff.mp hm) (by exact_mod_cast Nat.succ_ne_zero (a i))
  exact fun hp => hn (by simp [hp])
private theorem p517 {σ : Type*} {P : MvPolynomial σ ℂ} {i : σ}
    (h : 0 < P.degreeOf i) : (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hpos := h.trans_le (degreeOf_le_totalDegree P i)
  rw [totalDegree_eq]
  apply lt_of_le_of_lt (Finset.sup_le (f := fun m => Multiset.card (Finsupp.toMultiset m)) ?_)
    (Nat.sub_lt hpos Nat.one_pos)
  intro m hm
  have hc : coeff (m + Finsupp.single i 1) P ≠ 0 := by
    intro hc
    exact (mem_support_iff.mp hm) (by simp [coeff_pderiv, hc])
  have hd : (Finsupp.toMultiset (m + Finsupp.single i 1)).card ≤ P.totalDegree :=
    (Finsupp.card_toMultiset _).trans_le (le_totalDegree (mem_support_iff.mpr hc))
  rw [Finsupp.toMultiset_add, Multiset.card_add,
    Finsupp.toMultiset_single] at hd
  simpa using (Nat.le_sub_of_add_le (by simpa using hd) :
    Multiset.card (Finsupp.toMultiset m) ≤ P.totalDegree - 1)
private theorem p179 {f : ℂ → ℂ} {x d : ℂ} {U : Set ℂ}
    (h : HasDerivAt f d x) (hd : d ≠ 0) (hU : U ∈ 𝓝 x) : (f '' U).Infinite := by
  intro hf
  have hn : ∀ᶠ t in 𝓝[≠] x, f t ∉ f '' U :=
    h.eventually_notMem hd _ (fun ha => Set.Infinite.of_accPt ha hf)
  have hu : ∀ᶠ t in 𝓝[≠] x, t ∈ U := nhdsWithin_le_nhds hU
  obtain ⟨t, ht, hn⟩ := (hu.and hn).exists
  exact hn ⟨t, ht, rfl⟩
private theorem p92 (P : PlanePoly) : Continuous (eval2 P) := by
  apply (p138 (n := 1) P (fun i (p : ℂ × ℂ) => ![p.1, p.2] i) ?_).continuous
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd
private theorem p382 (F : Tripoly) :
    Continuous (fun p : ℂ × ℂ × ℂ => eval3 F p.1 p.2.1 p.2.2) := by
  apply (p138 (n := 1) F
    (fun i (p : ℂ × ℂ × ℂ) => ![p.1, p.2.1, p.2.2] i) ?_).continuous
  intro i
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_fst.comp contDiff_snd
  · exact contDiff_snd.comp contDiff_snd
private theorem p278 (P : PlanePoly) {a b : ℂ → ℂ} {x da db : ℂ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) :
    HasDerivAt (fun t => eval2 P (a t, b t))
      (eval2 (pderiv 0 P) (a x, b x) * da + eval2 (pderiv 1 P) (a x, b x) * db) x := by
  have h (i : Fin 2) : HasDerivAt (fun t => ![a t, b t] i) (![da, db] i) x := by
    fin_cases i
    · exact ha
    · exact hb
  simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, eval2] using
    p306 P h
private theorem p133 (F : Tripoly) {a b c : ℂ → ℂ} {x da db dc : ℂ}
    (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) (hc : HasDerivAt c dc x) :
    HasDerivAt (fun t => eval3 F (a t) (b t) (c t))
      (eval3 (pderiv 0 F) (a x) (b x) (c x) * da +
        eval3 (pderiv 1 F) (a x) (b x) (c x) * db +
        eval3 (pderiv 2 F) (a x) (b x) (c x) * dc) x := by
  have h (i : Fin 3) : HasDerivAt (fun t => ![a t, b t, c t] i) (![da, db, dc] i) x := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have htwo : ![da, db, dc] (2 : Fin 3) = dc := rfl
  simpa only [Fin.sum_univ_three, htwo, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, add_assoc, eval3] using p306 F h
private theorem p296 {U : Set (ℂ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ V W : Set ℂ, IsOpen V ∧ IsOpen W ∧ V.Nonempty ∧ W.Nonempty ∧ V ×ˢ W ⊆ U := by
  obtain ⟨⟨x, y⟩, hp⟩ := hne
  obtain ⟨V, W, hVo, hx, hWo, hy, hsub⟩ := mem_nhds_prod_iff'.mp (hU.mem_nhds hp)
  exact ⟨V, W, hVo, hWo, ⟨x, hx⟩, ⟨y, hy⟩, hsub⟩
private theorem p186 {U : Set ℂ} (ho : IsOpen U) (hn : U.Nonempty) :
    U.Infinite := by
  obtain ⟨x, hx⟩ := hn
  exact infinite_of_mem_nhds x (ho.mem_nhds hx)
private theorem p185 {P : PlanePoly} (hP : P ≠ 0) {U V : Set ℂ}
    (hU : U.Infinite) (hV : V.Infinite) :
    ∃ x ∈ U, ∃ y ∈ V, eval2 P (x, y) ≠ 0 := by
  classical
  by_contra! h
  apply hP
  let S : Fin 2 → Set ℂ := ![U, V]
  have hs (i : Fin 2) : (S i).Infinite := by
    fin_cases i
    · exact hU
    · exact hV
  apply MvPolynomial.funext_set S hs
  intro p hp
  have he : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> rfl
  rw [map_zero, ← he]
  exact h (p 0) (hp 0 (mem_univ _)) (p 1) (hp 1 (mem_univ _))
private theorem p466 {n : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    {a : Fin n → ℂ} (h : eval a (p47 P) ≠ 0) (hd : 0 < P.degreeOf 0) :
    ∃ x, eval (Fin.cons x a) P = 0 := by
  have hpos : 0 < (p81 P a).natDegree := (p271 h).symm ▸ hd
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p81 P a)
    (Polynomial.natDegree_pos_iff_degree_pos.mp hpos).ne'
  exact ⟨x, (p270 P a x).symm.trans hx⟩
private theorem p452 {P : PlanePoly} (hP : NonAxis P) :
    ∃ a : ℂ × ℂ, eval2 P a = 0 ∧ ∀ i : Fin 2, eval2 (pderiv i P) a ≠ 0 := by
  let R (i : Fin 2) := H3ElekesSzabo.p31 P (pderiv i P)
    (P.degreeOf 0) ((pderiv i P).degreeOf 0)
  have hp (i : Fin 2) : 0 < P.degreeOf i := by
    fin_cases i
    · exact hP.2.1
    · exact hP.2.2
  have hR (i : Fin 2) : R i ≠ 0 :=
    H3ElekesSzabo.p166 hP.1 (hp 0).ne'
      (p516 (hp i)) (p517 (hp i))
  have hQ : p47 P * R 0 * R 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (p269 hP.1.ne_zero) (hR 0)) (hR 1)
  obtain ⟨a, ha⟩ : ∃ a : Fin 1 → ℂ, eval a (p47 P * R 0 * R 1) ≠ 0 := by
    by_contra! h
    exact hQ (MvPolynomial.funext (by simpa using h))
  rw [map_mul, map_mul, mul_ne_zero_iff, mul_ne_zero_iff] at ha
  obtain ⟨x, hx⟩ := p466 ha.1.1 (hp 0)
  have he : Fin.cons x a = ![x, a 0] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨(x, a 0), by simpa [eval2, he] using hx, fun i hi => ?_⟩
  have hlead : eval a ((finSuccEquiv ℂ 1 P).coeff (P.degreeOf 0)) ≠ 0 := by
    simpa [p47, Polynomial.leadingCoeff, natDegree_finSuccEquiv] using ha.1.1
  have hz : eval a (R i) = 0 :=
    (H3ElekesSzabo.p168 le_rfl le_rfl (hp 0).ne' a hlead).mpr
      ⟨x, hx, by simpa [eval2, he] using hi⟩
  fin_cases i
  · exact ha.1.2 hz
  · exact ha.2 hz
private theorem p264 {P : PlanePoly} (hP : NonAxis P) :
    ∃ (U : Set ℂ) (g : ℂ → ℂ), IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, eval2 P (y, g y) = 0 ∧ ∃ d ≠ 0, HasDerivAt g d y := by
  obtain ⟨⟨a, b⟩, hroot, hregular⟩ := p452 hP
  have hd : HasDerivAt (fun t => eval2 P (a, t)) (eval2 (pderiv 1 P) (a, b)) b := by
    simpa using p278 P (hasDerivAt_const b a) (hasDerivAt_id b)
  obtain ⟨g, U, hU, ha, hg, hchart⟩ :=
    p263 ((p138 (n := 1) P
      (fun i (p : ℂ × ℂ) => ![p.1, p.2] i) (fun i => by
        fin_cases i
        · exact contDiff_fst
        · exact contDiff_snd))) (hregular 1) hd
  have hc : ContinuousAt (fun y => (y, g y)) a :=
    continuousAt_id.prodMk (hchart a ha).1.continuousAt
  have hn (i : Fin 2) : ∀ᶠ y in 𝓝 a, eval2 (pderiv i P) (y, g y) ≠ 0 :=
    ((p92 (pderiv i P)).continuousAt.comp hc).eventually_ne
      (by simpa [hg] using hregular i)
  have hu : ∀ᶠ y in 𝓝 a, y ∈ U := hU.mem_nhds ha
  obtain ⟨V, hsub, hV, haV⟩ := mem_nhds_iff.mp (hu.and ((hn 0).and (hn 1)))
  refine ⟨V, g, hV, ⟨a, haV⟩, fun y hy => ?_⟩
  have hyU : y ∈ U := (hsub hy).1
  have hgy : HasDerivAt g (deriv g y) y :=
    ((hchart y hyU).1.differentiableAt one_ne_zero).hasDerivAt
  have hgzero (t : ℂ) (ht : t ∈ U) : eval2 P (t, g t) = 0 :=
    (hchart t ht).2.trans hroot
  have hderiv := p278 P (hasDerivAt_id y) hgy
  have heq : (fun t => eval2 P (t, g t)) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hyU] with t ht
    exact hgzero t ht
  have he := hderiv.unique ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq heq)
  refine ⟨hgzero y hyU, deriv g y, ?_, hgy⟩
  intro hz
  exact (hsub hy).2.1 (by simpa [hz] using he)
private theorem p541 (p : Polynomial ℂ) (hp : p ≠ 0)
    (hs : ∀ x, p.IsRoot x → p.derivative.eval x ≠ 0) :
    p.roots.toFinset.card = p.natDegree := by
  classical
  have hn : p.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun x => by
    rw [Polynomial.count_roots]
    by_contra! h
    obtain ⟨h₀, h₁⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mp h
    exact hs x h₀ h₁
  rw [Multiset.toFinset_card_of_nodup hn, IsAlgClosed.card_roots_eq_natDegree]
private theorem p447 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (P : E → Polynomial ℂ) {u : E} {n : ℕ}
    (hdegree : ∀ᶠ p in 𝓝 u, (P p).natDegree = n) (hn : 0 < n)
    (hf : ContDiff ℂ 1 (fun q : E × ℂ => (P q.1).eval q.2))
    (hs : ∀ x, (P u).IsRoot x → (P u).derivative.eval x ≠ 0) :
    ∃ (R : Finset ℂ) (g : R → E → ℂ) (U : Set E), IsOpen U ∧ u ∈ U ∧
      ∀ p ∈ U, (∀ i, ContDiffAt ℂ 1 (g i) p ∧ (P p).IsRoot (g i p)) ∧
        ∀ x, (P p).IsRoot x → ∃ i, g i p = x := by
  classical
  let R := (P u).roots.toFinset
  have hne {q : E} (hq : (P q).natDegree = n) : P q ≠ 0 := by
    intro hz
    exact hn.ne' (by simpa [hz] using hq.symm)
  have hcard : R.card = n :=
    (p541 _ (hne hdegree.self_of_nhds) hs).trans hdegree.self_of_nhds
  have hR (i : R) : (P u).IsRoot i :=
    Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.mp i.property)
  choose g V hVo hVu hgu hV using fun i : R =>
    p263 hf (hs i (hR i)) ((P u).hasDerivAt i)
  have hnear : ∀ᶠ p in 𝓝 u, ∀ i, ContDiffAt ℂ 1 (g i) p ∧ (P p).IsRoot (g i p) :=
    eventually_all.mpr fun i => by
      filter_upwards [(hVo i).mem_nhds (hVu i)] with p hp
      exact ⟨(hV i p hp).1, (hV i p hp).2.trans (hR i)⟩
  have hinj : ∀ᶠ p in 𝓝 u, Function.Injective (fun i : R => g i p) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases e : i = j
    · exact Eventually.of_forall (fun _ _ => e)
    · have hcont (k : R) := (hV k u (hVu k)).1.continuousAt
      have hd : g i u ≠ g j u := by
        rw [hgu, hgu]
        exact fun h => e (Subtype.ext h)
      filter_upwards [((hcont i).ne_iff_eventually_ne (hcont j)).mp hd] with p hp he
      exact (hp he).elim
  obtain ⟨U, hsub, hUo, hUu⟩ := mem_nhds_iff.mp (hdegree.and (hnear.and hinj))
  refine ⟨R, g, U, hUo, hUu, fun p hp => ⟨(hsub hp).2.1, fun x hx => ?_⟩⟩
  let T := Finset.univ.image fun i : R => g i p
  have hcT : T.card = n := by
    rw [Finset.card_image_of_injective _ (hsub hp).2.2, Finset.card_univ,
      Fintype.card_coe, hcard]
  have hT : T ⊆ (P p).roots.toFinset := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hne (hsub hp).1)).mpr ((hsub hp).2.1 i).2)
  have he : T = (P p).roots.toFinset := Finset.eq_of_subset_of_card_le hT (by
    simpa only [hcT, ← (hsub hp).1, IsAlgClosed.card_roots_eq_natDegree] using
      (Multiset.toFinset_card_le (P p).roots))
  have hm : x ∈ T := he.symm ▸ Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (hne (hsub hp).1)).mpr hx)
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
  exact ⟨i, hi⟩
private def xSection (F : Tripoly) (p : ℂ × ℂ) : Polynomial ℂ :=
  p81 F ![p.1, p.2]
private theorem p106 (F : Tripoly) (p : ℂ × ℂ) (x : ℂ) :
    (xSection F p).eval x = eval3 F x p.1 p.2 := by
  rw [xSection, p270]
  rfl
private theorem p564 (F : Tripoly) :
    ContDiff ℂ 1 (fun q : (ℂ × ℂ) × ℂ => (xSection F q.1).eval q.2) := by
  simp only [p106]
  apply p138 F
  intro i
  fin_cases i
  · exact contDiff_snd
  · exact contDiff_fst.comp contDiff_fst
  · exact contDiff_snd.comp contDiff_fst
private theorem p565 (F : Tripoly) (p : ℂ × ℂ) (x : ℂ) :
    (xSection F p).derivative.eval x = eval3 (pderiv 0 F) x p.1 p.2 := by
  have h₁ : HasDerivAt (fun s => eval3 F s p.1 p.2) ((xSection F p).derivative.eval x) x :=
    by simpa only [p106] using (xSection F p).hasDerivAt x
  have h₂ : HasDerivAt (fun s => eval3 F s p.1 p.2) (eval3 (pderiv 0 F) x p.1 p.2) x :=
    by
      simpa using p133 F (hasDerivAt_id x) (hasDerivAt_const x p.1)
        (hasDerivAt_const x p.2)
  exact h₁.unique h₂
private theorem p433 {F : Tripoly} {K : ℕ} (w : p11 F K)
    (hF : F ≠ 0) {U V : Set ℂ} {ρ h : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty)
    (hρ : ∀ y ∈ U, ∃ d ≠ 0, HasDerivAt ρ d y)
    (hh : ∀ z ∈ V, ∃ d ≠ 0, HasDerivAt h d z) :
    ∃ p ∈ U ×ˢ V, eval2 (p47 F) p ≠ 0 ∧
      eval2 w.guard p ≠ 0 ∧ eval2 w.guard (ρ p.1, h p.2) ≠ 0 := by
  let G := p47 F * w.guard
  obtain ⟨y, hy, z, hz, hG⟩ := p185
    (mul_ne_zero (p269 hF) w.guard_ne) (p186 hU hUn) (p186 hV hVn)
  let S := (U ×ˢ V) ∩ {p | eval2 G p ≠ 0}
  have hSo : IsOpen S := (hU.prod hV).inter
    ((p92 G).isOpen_preimage _ isOpen_compl_singleton)
  obtain ⟨A, B, hA, hB, hAn, hBn, hAB⟩ := p296 hSo ⟨(y, z), ⟨hy, hz⟩, hG⟩
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hBn
  have hab := hAB (show (a, b) ∈ A ×ˢ B from ⟨ha, hb⟩)
  obtain ⟨d, hd, had⟩ := hρ a hab.1.1
  obtain ⟨e, he, hbe⟩ := hh b hab.1.2
  obtain ⟨_, ⟨y', hy', rfl⟩, _, ⟨z', hz', rfl⟩, hg₂⟩ :=
    p185 w.guard_ne (p179 had hd (hA.mem_nhds ha))
      (p179 hbe he (hB.mem_nhds hb))
  have hp := hAB (show (y', z') ∈ A ×ˢ B from ⟨hy', hz'⟩)
  have hgood : eval2 (p47 F) (y', z') ≠ 0 ∧ eval2 w.guard (y', z') ≠ 0 := by
    have hne : eval2 G (y', z') ≠ 0 := hp.2
    simpa only [G, eval2, map_mul, mul_ne_zero_iff] using hne
  exact ⟨(y', z'), hp.1, hgood.1, hgood.2, hg₂⟩
private theorem p455 {X I : Type*} [TopologicalSpace X] [Fintype I]
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) (f : I → X → ℂ)
    (hc : ∀ i, ContinuousOn (f i) U) (hcover : ∀ p ∈ U, ∃ i, f i p = 0) :
    ∃ (i : I) (V : Set X), IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ ∀ p ∈ V, f i p = 0 := by
  classical
  let zeroSet (i : I) : Set U := {p | f i p = 0}
  have hclosed (i : I) : IsClosed (zeroSet i) :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp (hc i)) continuous_const
  have hcov (p : U) (_ : p ∈ (univ : Set U)) :
      ∃ i ∈ (Finset.univ : Finset I), p ∈ zeroSet i := by
    obtain ⟨i, hi⟩ := hcover p p.property
    exact ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨i, _, W, hWo, hWn, hsub⟩ :=
    H3ElekesSzabo.p174 Finset.univ zeroSet
      (fun i _ => hclosed i) isOpen_univ ⟨⟨p, hp⟩, mem_univ _⟩ hcov
  refine ⟨i, Subtype.val '' W, hU.isOpenMap_subtype_val _ hWo, hWn.image _, ?_, ?_⟩
  · rintro _ ⟨q, _, rfl⟩
    exact q.property
  · rintro _ ⟨q, hq, rfl⟩
    exact (hsub hq).2
private theorem p381 {F : Tripoly} {U : Set (ℂ × ℂ)}
    {g : ℂ × ℂ → ℂ} {ρ h : ℂ → ℂ} (hg : ContinuousOn g U)
    (hp : ContinuousOn (fun q : ℂ × ℂ => (ρ q.1, h q.2)) U) :
    ContinuousOn (fun q : ℂ × ℂ => eval3 F (g q) (ρ q.1) (h q.2)) U := by
  let combine (q : ℂ × ℂ) : ℂ × ℂ × ℂ := (g q, (ρ q.1, h q.2))
  change ContinuousOn ((fun p : ℂ × ℂ × ℂ => eval3 F p.1 p.2.1 p.2.2) ∘ combine) U
  exact (p382 F).comp_continuousOn (hg.prodMk hp)
private theorem p424 {F : Tripoly} {K : ℕ} (w : p11 F K)
    (hF : p6 F) {U V : Set ℂ} {ρ h : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty)
    (hρ : ∀ y ∈ U, ∃ d ≠ 0, HasDerivAt ρ d y)
    (hh : ∀ z ∈ V, ∃ d ≠ 0, HasDerivAt h d z)
    (hcollision : ∀ q ∈ U ×ˢ V, eval4 w.equation (q.1, ρ q.1) (q.2, h q.2) = 0) :
    ∃ (S : Set (ℂ × ℂ)) (g : ℂ × ℂ → ℂ), IsOpen S ∧ S.Nonempty ∧ S ⊆ U ×ˢ V ∧
      ∀ q ∈ S, ContDiffAt ℂ 1 g q ∧ p9 F (g q) q.1 q.2 ∧
        p9 F (g q) (ρ q.1) (h q.2) := by
  obtain ⟨p, hp, hleading, hguard, hguard'⟩ :=
    p433 w hF.1.ne_zero hU hV hUn hVn hρ hh
  have hdegree : ∀ᶠ q in 𝓝 p, (xSection F q).natDegree = F.degreeOf 0 := by
    filter_upwards [(p92 (p47 F)).continuousAt.eventually_ne hleading]
      with q hq
    exact p271 hq
  have hsimple (x : ℂ) (hx : (xSection F p).IsRoot x) :
      (xSection F p).derivative.eval x ≠ 0 := by
    have hz : eval3 F x p.1 p.2 = 0 := (p106 F p x).symm.trans hx
    rw [p565]
    exact (w.regular _ _ _ hguard hz).2 0
  obtain ⟨R, g, W, hW, hpW, hlist⟩ :=
    p447 (xSection F) hdegree (hF.2 0) (p564 F) hsimple
  have hcρ : ContinuousOn ρ U := fun y hy => by
    obtain ⟨d, _, hd⟩ := hρ y hy
    exact hd.continuousAt.continuousWithinAt
  have hch : ContinuousOn h V := fun z hz => by
    obtain ⟨d, _, hd⟩ := hh z hz
    exact hd.continuousAt.continuousWithinAt
  let B := ((U ×ˢ V) ∩ W) ∩ {q | eval2 w.guard q ≠ 0}
  have hB : IsOpen B := ((hU.prod hV).inter hW).inter
    ((p92 w.guard).isOpen_preimage _ isOpen_compl_singleton)
  let A := B ∩ {q | eval2 w.guard (ρ q.1, h q.2) ≠ 0}
  have hpair : ContinuousOn (fun q : ℂ × ℂ => (ρ q.1, h q.2)) (U ×ˢ V) :=
    hcρ.prodMap hch
  have hAc : ContinuousOn (fun q => eval2 w.guard (ρ q.1, h q.2)) B :=
    ((p92 w.guard).comp_continuousOn hpair).mono fun _ hq => hq.1.1
  have hAo : IsOpen A := hAc.isOpen_inter_preimage hB isOpen_compl_singleton
  have hpA : p ∈ A := ⟨⟨⟨hp, hpW⟩, hguard⟩, hguard'⟩
  let test (i : R) (q : ℂ × ℂ) := eval3 F (g i q) (ρ q.1) (h q.2)
  have hc (i : R) : ContinuousOn (test i) A := by
    have hcg : ContinuousOn (g i) A :=
      fun p hp => ((hlist p hp.1.1.2).1 i).1.continuousAt.continuousWithinAt
    have hpairA : ContinuousOn (fun q : ℂ × ℂ => (ρ q.1, h q.2)) A :=
      hpair.mono fun _ hq => hq.1.1.1
    exact p381 (F := F) hcg hpairA
  have hcover (q : ℂ × ℂ) (hq : q ∈ A) : ∃ i, test i q = 0 := by
    obtain ⟨x, hx, hx'⟩ := (w.exact (q.1, ρ q.1) (q.2, h q.2) hq.1.2 hq.2).mp
      (hcollision q hq.1.1.1)
    have hx0 : (xSection F q).IsRoot x := (p106 F q x).trans hx.1
    obtain ⟨i, hi⟩ := (hlist q hq.1.1.2).2 x hx0
    exact ⟨i, by simpa [test, hi] using hx'.1⟩
  obtain ⟨i, S, hS, hSn, hSA, htest⟩ := p455 hAo ⟨p, hpA⟩ test hc hcover
  refine ⟨S, g i, hS, hSn, fun q hq => (hSA hq).1.1.1, fun q hq => ?_⟩
  have hqA := hSA hq
  obtain ⟨hcont, hz⟩ := (hlist q hqA.1.1.2).1 i
  refine ⟨hcont, w.regular _ _ _ hqA.1.2 ?_, w.regular _ _ _ hqA.2 (htest q hq)⟩
  exact (p106 F q (g i q)).symm.trans hz
private theorem p163 {f : ℂ → ℂ} {d x : ℂ}
    (hf : HasDerivAt f d x) (hz : f =ᶠ[𝓝 x] fun _ => 0) : d = 0 :=
  hf.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hz)
private theorem p510 {F : Tripoly} {g ρ : ℂ → ℂ} {y z z' d : ℂ}
    (hg : DifferentiableAt ℂ g y) (hρ : HasDerivAt ρ d y)
    (hr : ∀ᶠ t in 𝓝 y, p9 F (g t) t z ∧ p9 F (g t) (ρ t) z') :
    eval3 (pderiv 1 F) (g y) (ρ y) z' / eval3 (pderiv 0 F) (g y) (ρ y) z' * d =
      eval3 (pderiv 1 F) (g y) y z / eval3 (pderiv 0 F) (g y) y z := by
  have h₁ := p163
    (p133 F hg.hasDerivAt (hasDerivAt_id y) (hasDerivAt_const y z))
    (hr.mono fun _ h => h.1.1)
  have h₂ := p163
    (p133 F hg.hasDerivAt hρ (hasDerivAt_const y z'))
    (hr.mono fun _ h => h.2.1)
  simp only [id_eq, mul_one, mul_zero, add_zero] at h₁ h₂
  have hReg := hr.self_of_nhds
  field_simp [hReg.1.2 0, hReg.2.2 0]
  linear_combination eval3 (pderiv 0 F) (g y) y z * h₂ -
    eval3 (pderiv 0 F) (g y) (ρ y) z' * h₁
private theorem p536 {F : Tripoly} {g : ℂ → ℂ} {V : Set ℂ} {y z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hV : V ∈ 𝓝 z)
    (hr : ∀ t ∈ V, p9 F (g t) y t) :
    (g '' V).Infinite := by
  have hz : (fun t => eval3 F (g t) y t) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hV] with t ht
    exact (hr t ht).1
  have hd := p163
    (p133 F hg.hasDerivAt (hasDerivAt_const z y) (hasDerivAt_id z))
    hz
  apply p179 hg.hasDerivAt _ hV
  intro hzero
  exact (hr z (mem_of_mem_nhds hV)).2 2 (by simpa [hzero] using hd)
private theorem p370 {ax ay bx by_ cx cy dx dy d : ℂ}
    (hd : d ≠ 0) (hax : ax ≠ 0) (hbx : bx ≠ 0) (hcx : cx ≠ 0) (hdx : dx ≠ 0)
    (hb : by_ / bx * d = ay / ax) (he : dy / dx * d = cy / cx) :
    ay * bx * cx * dy = ax * by_ * cy * dx := by
  have hdet := H3ElekesSzabo.p527
    (ax := 1) (bx := 1) (cx := 1) (dx := 1) (h₁ := 1) (h₂ := 1)
    hd (by simp) (by simpa using hb) (by simp) (by simpa using he)
  rw [H3ElekesSzabo.p139, sub_eq_zero] at hdet
  simp only [one_mul, mul_one] at hdet
  field_simp [hax, hbx, hcx, hdx] at hdet
  linear_combination hdet
private theorem p529 {F : Tripoly} {J : FourPoly}
    (hforward : p88 F J) {x x' y y' z z' t t' d : ℂ} (hd : d ≠ 0)
    (ha : p9 F x y z) (hb : p9 F x y' z')
    (hc : p9 F x' y t) (he : p9 F x' y' t')
    (hs : eval3 (pderiv 1 F) x y' z' / eval3 (pderiv 0 F) x y' z' * d =
      eval3 (pderiv 1 F) x y z / eval3 (pderiv 0 F) x y z)
    (hs' : eval3 (pderiv 1 F) x' y' t' / eval3 (pderiv 0 F) x' y' t' * d =
      eval3 (pderiv 1 F) x' y t / eval3 (pderiv 0 F) x' y t) :
    eval4 J (x, x') (y, y') = 0 := by
  apply hforward (x, x') (y, y') (![z, z', t, t'])
  · exact ⟨ha, hb, hc, he⟩
  · exact p370 hd (ha.2 0) (hb.2 0) (hc.2 0) (he.2 0) hs hs'
private theorem p330 (J : FourPoly) (p b : ℂ × ℂ) :
    eval2 (eval₂ C (![X 0, X 1, C b.1, C b.2] : Fin 4 → PlanePoly) J) p = eval4 J p b := by
  unfold eval2 eval4
  rw [eval_eval₂]
  have hc : (eval ![p.1, p.2]).comp (C : ℂ →+* PlanePoly) = RingHom.id ℂ := by ext; simp
  rw [hc, eval₂_id]
  have he : (fun i : Fin 4 => eval ![p.1, p.2] (![X 0, X 1, C b.1, C b.2] i)) =
      ![p.1, p.2, b.1, b.2] := by
    funext i
    fin_cases i
    · exact eval_X _
    · exact eval_X _
    · exact eval_C _
    · exact eval_C _
  rw [he]
private theorem p531 {J : FourPoly} {T : Set ℂ} (hT : T.Infinite) {b : ℂ × ℂ}
    (hz : ∀ x ∈ T, ∀ x' ∈ T, eval4 J (x, x') b = 0) :
    ∀ a, eval4 J a b = 0 := by
  let P : PlanePoly := eval₂ C (![X 0, X 1, C b.1, C b.2] : Fin 4 → PlanePoly) J
  have hP : P = 0 := by
    by_contra hn
    obtain ⟨x, hx, x', hx', hne⟩ := p185 hn hT hT
    exact hne ((p330 J (x, x') b).trans (hz x hx x' hx'))
  intro a
  rw [← p330, show eval₂ C (![X 0, X 1, C b.1, C b.2] : Fin 4 → PlanePoly) J = P from rfl,
    hP, eval2, map_zero]
private theorem arc_dvd {P E : PlanePoly} {U : Set ℂ} {ρ : ℂ → ℂ}
    (hP : Irreducible P) (hU : U.Infinite)
    (hz : ∀ y ∈ U, eval2 P (y, ρ y) = 0 ∧ eval2 E (y, ρ y) = 0) : P ∣ E := by
  classical
  by_contra hn
  let m := (P.totalDegree + E.totalDegree) * max P.totalDegree E.totalDegree * P.totalDegree
  let point (y : ℂ) : Fin 2 → ℂ := ![y, ρ y]
  have hi : Function.Injective point := fun x y h => congrFun h 0
  obtain ⟨S, hS, hcard⟩ := (hU.image hi.injOn).exists_subset_card_eq (m + 1)
  have hb := H3ElekesSzabo.p148 hP hn S (by
    intro p hp
    obtain ⟨y, hy, rfl⟩ := hS hp
    exact hz y hy)
  change S.card ≤ m at hb
  omega
private theorem p543 {F : Tripoly} {J : FourPoly} {E : PlanePoly}
    {a : ℂ × ℂ} (hforward : p88 F J) (hslice : Slice J a E)
    {U V : Set ℂ} {ρ h : ℂ → ℂ} {g : ℂ × ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hVn : V.Nonempty)
    (hρ : ∀ y ∈ U, ∃ d ≠ 0, HasDerivAt ρ d y)
    (hg : ∀ y ∈ U, ∀ z ∈ V, ContDiffAt ℂ 1 g (y, z) ∧
      p9 F (g (y, z)) y z ∧ p9 F (g (y, z)) (ρ y) (h z)) :
    ∀ y ∈ U, eval2 E (y, ρ y) = 0 := by
  intro y hy
  obtain ⟨z₀, hz₀⟩ := hVn
  have hparam₁ : DifferentiableAt ℂ (fun t : ℂ => (y, t)) z₀ := by fun_prop
  have hdiff₁ : DifferentiableAt ℂ (fun t => g (y, t)) z₀ :=
    ((hg y hy z₀ hz₀).1.differentiableAt one_ne_zero).comp z₀ hparam₁
  have hi : ((fun t => g (y, t)) '' V).Infinite :=
    p536 hdiff₁ (hV.mem_nhds hz₀) (fun z hz => (hg y hy z hz).2.1)
  obtain ⟨d, hd, hdy⟩ := hρ y hy
  have hs (z : ℂ) (hz : z ∈ V) :
      eval3 (pderiv 1 F) (g (y, z)) (ρ y) (h z) / eval3 (pderiv 0 F) (g (y, z)) (ρ y) (h z) * d =
        eval3 (pderiv 1 F) (g (y, z)) y z / eval3 (pderiv 0 F) (g (y, z)) y z := by
    have hparam₂ : DifferentiableAt ℂ (fun t : ℂ => (t, z)) y := by fun_prop
    have hdiff₂ : DifferentiableAt ℂ (fun t => g (t, z)) y :=
      ((hg y hy z hz).1.differentiableAt one_ne_zero).comp y hparam₂
    apply p510 hdiff₂ hdy
    filter_upwards [hU.mem_nhds hy] with t ht
    exact (hg t ht z hz).2
  rw [hslice (y, ρ y)]
  apply p531 hi
  rintro _ ⟨z, hz, rfl⟩ _ ⟨t, ht, rfl⟩
  exact p529 hforward hd
    (hg y hy z hz).2.1 (hg y hy z hz).2.2 (hg y hy t ht).2.1 (hg y hy t ht).2.2
    (hs z hz) (hs t ht)
theorem proof : H3Campaign.p112 := by
  unfold p112 p66
  intro F K w J hF hforward a E hslice γ δ hγ hδ hproduct
  obtain ⟨U, ρ, hU, hUn, hρ⟩ := p264 hγ
  obtain ⟨V, h, hV, hVn, hh⟩ := p264 hδ
  have hcollision (p : ℂ × ℂ) (hp : p ∈ U ×ˢ V) :
      eval4 w.equation (p.1, ρ p.1) (p.2, h p.2) = 0 :=
    hproduct _ _ (hρ p.1 hp.1).1 (hh p.2 hp.2).1
  obtain ⟨S, g, hS, hSn, hSsub, hg⟩ := p424 w hF hU hV hUn hVn
    (fun y hy => (hρ y hy).2) (fun z hz => (hh z hz).2) hcollision
  obtain ⟨U', V', hU', hV', hU'n, hV'n, hsub⟩ := p296 hS hSn
  obtain ⟨z₀, hz₀⟩ := hV'n
  have hy_mem (y : ℂ) (hy : y ∈ U') : y ∈ U :=
    (hSsub (hsub (show (y, z₀) ∈ U' ×ˢ V' from ⟨hy, hz₀⟩))).1
  have hEg := p543 hforward hslice hU' hV' ⟨z₀, hz₀⟩
    (fun y hy => (hρ y (hy_mem y hy)).2)
    (fun y hy z hz => hg (y, z) (hsub (show (y, z) ∈ U' ×ˢ V' from ⟨hy, hz⟩)))
  exact arc_dvd hγ.1 (p186 hU' hU'n)
    (fun y hy => ⟨(hρ y (hy_mem y hy)).1, hEg y hy⟩)
end
end H3Campaign.T06
namespace H3Campaign.T07
open Finset MvPolynomial H3ElekesSzabo Erdos101.Hypergraph
open scoped Classical BigOperators Polynomial Polynomial.Bivariate
noncomputable section
private theorem p155 : Function.Injective p3 := by
  intro a b h
  exact Prod.ext (Complex.ofReal_injective (congrArg Prod.fst h))
    (Complex.ofReal_injective (congrArg Prod.snd h))
private def coords (p : ℂ × ℂ) : Fin 2 → ℂ := ![p.1, p.2]
private theorem p232 : Function.Injective coords := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)
private theorem p304 {P Q : PlanePoly} (h : ∀ p, eval2 P p = eval2 Q p) :
    P = Q := by
  apply MvPolynomial.funext
  intro v
  have hv : coords (v 0, v 1) = v := by funext i; fin_cases i <;> rfl
  have he := h (v 0, v 1)
  change eval (coords (v 0, v 1)) P = eval (coords (v 0, v 1)) Q at he
  rwa [hv] at he
private theorem p124 {P Q : PlanePoly} {p : ℂ × ℂ}
    (h : P ∣ Q) (hp : eval2 P p = 0) : eval2 Q p = 0 := by
  obtain ⟨R, rfl⟩ := h
  change eval (coords p) P = 0 at hp
  change eval (coords p) (P * R) = 0
  rw [map_mul, hp, zero_mul]
private theorem p114 {P : PlanePoly} (hP : P ≠ 0)
    (B : Finset ℝ) (S : Finset Pair) (hS : S ⊆ B ×ˢ B)
    (hz : ∀ b ∈ S, eval2 P (p3 b) = 0) :
    S.card ≤ P.totalDegree * (B.card + B.card) := by
  classical
  let D := B.image Complex.ofReal
  have hd : D.card = B.card := card_image_of_injective _ Complex.ofReal_injective
  rw [← hd]
  refine (card_le_card_of_injOn p3 ?_ p155.injOn).trans
    (H3Polynomial.p204 hP D D)
  intro b hb
  have hb' := mem_product.mp (hS hb)
  exact mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_image_of_mem _ hb'.1, mem_image_of_mem _ hb'.2⟩, hz b hb⟩
theorem p391 {F : Tripoly} {K L n : ℕ} (w : p11 F K)
    (E : PlanePoly) (hE : E ≠ 0) (hEL : E.totalDegree ≤ L)
    {A B C : Finset ℝ} {T : Finset Triple} (hB : B.card ≤ n) (hC : C.card ≤ n)
    (hT : Admissible w T) :
    incidences (B ×ˢ B) (p18 A C T) ≤
      (4 * L * K) * n ^ 2 + incidences (p61 B E) (p18 A C T) := by
  classical
  let row := p18 A C T
  let deleted := (B ×ˢ B).filter fun b => eval2 E (p3 b) = 0
  have hcount : deleted.card ≤ L * (n + n) :=
    (p114 hE B deleted (filter_subset ..)
      (fun _ hb => (mem_filter.mp hb).2)).trans
      (Nat.mul_le_mul hEL (Nat.add_le_add hB hB))
  have hrow (b : Pair) : (row b).card ≤ K * (n + n) := by
    rcases (row b).eq_empty_or_nonempty with he | hn
    · simp [he]
    obtain ⟨P, hP, hPd, hz⟩ := p223 w hT hn
    exact (p114 hP C (row b)
      (fun _ hc => (p82.mp hc).1) hz).trans
      (Nat.mul_le_mul hPd (Nat.add_le_add hC hC))
  have hsplit : incidences deleted row + incidences (p61 B E) row =
      incidences (B ×ˢ B) row := by
    exact sum_filter_add_sum_filter_not (B ×ˢ B)
      (fun b => eval2 E (p3 b) = 0) (fun b => (row b).card)
  rw [← hsplit]
  apply Nat.add_le_add_right
  calc
    incidences deleted row ≤ ∑ _b ∈ deleted, K * (n + n) :=
      sum_le_sum (fun b _ => hrow b)
    _ = deleted.card * (K * (n + n)) := by simp
    _ ≤ (L * (n + n)) * (K * (n + n)) := Nat.mul_le_mul_right _ hcount
    _ = (4 * L * K) * n ^ 2 := by ring
private theorem p215 {T : Finset Triple} {d : ℕ}
    (hf : p16 T d) (S : Finset ℝ) (y z zp : ℝ)
    (hS : ∀ yp ∈ S, ∃ x, (x, y, z) ∈ T ∧ (x, yp, zp) ∈ T) :
    S.card ≤ d ^ 2 := by
  classical
  let X := (T.filter fun t => t.2.1 = y ∧ t.2.2 = z).image Prod.fst
  let fibre (x : ℝ) := (T.filter fun t => t.1 = x ∧ t.2.2 = zp).image fun t => t.2.1
  have hX : X.card ≤ d := card_image_le.trans (hf.2.2 y z)
  have hsub : S ⊆ X.biUnion fibre := by
    intro yp hyp
    obtain ⟨x, hx, hxp⟩ := hS yp hyp
    exact mem_biUnion.mpr ⟨x, mem_image_of_mem _ (mem_filter.mpr ⟨hx, rfl, rfl⟩),
      mem_image_of_mem _ (mem_filter.mpr ⟨hxp, rfl, rfl⟩)⟩
  calc
    S.card ≤ (X.biUnion fibre).card := card_le_card hsub
    _ ≤ X.card * d := card_biUnion_le_card_mul _ _ _ (fun x _ =>
      card_image_le.trans (hf.2.1 x zp))
    _ ≤ d ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right d hX
theorem p345 {A C : Finset ℝ} {T : Finset Triple} {d : ℕ}
    (hf : p16 T d) (S : Finset Pair) (c : Pair)
    (hrow : ∀ b ∈ S, c ∈ p18 A C T b) :
    (∀ y : ℂ, (∀ b ∈ S, (b.1 : ℂ) = y) → S.card ≤ d ^ 2) ∧
      (∀ y : ℂ, (∀ b ∈ S, (b.2 : ℂ) = y) → S.card ≤ d ^ 2) := by
  classical
  rcases S.eq_empty_or_nonempty with he | ⟨b₀, hb₀⟩
  · simp [he]
  constructor
  · intro y hy
    have hfix (b : Pair) (hb : b ∈ S) : b.1 = b₀.1 :=
      Complex.ofReal_injective ((hy b hb).trans (hy b₀ hb₀).symm)
    rw [← card_image_of_injOn (f := Prod.snd) (s := S)
      (fun b hb b' hb' e => Prod.ext ((hfix b hb).trans (hfix b' hb').symm) e)]
    apply p215 hf _ b₀.1 c.1 c.2
    intro yp hyp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hyp
    obtain ⟨_, x, _, h₁, h₂⟩ := p82.mp (hrow b hb)
    exact ⟨x, hfix b hb ▸ h₁, h₂⟩
  · intro y hy
    have hfix (b : Pair) (hb : b ∈ S) : b.2 = b₀.2 :=
      Complex.ofReal_injective ((hy b hb).trans (hy b₀ hb₀).symm)
    rw [← card_image_of_injOn (f := Prod.fst) (s := S)
      (fun b hb b' hb' e => Prod.ext e ((hfix b hb).trans (hfix b' hb').symm))]
    apply p215 hf _ b₀.2 c.2 c.1
    intro yp hyp
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hyp
    obtain ⟨_, x, _, h₁, h₂⟩ := p82.mp (hrow b hb)
    exact ⟨x, hfix b hb ▸ h₂, h₁⟩
private theorem p91 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {A C : Finset ℝ} {T : Finset Triple} (hT : Admissible w T) {b c : Pair}
    (hc : c ∈ p18 A C T b) :
    (p3 c).1 ∉ w.badZ ∧ (p3 c).2 ∉ w.badZ ∧
      eval2 (w.dual (p3 c)) (p3 b) = 0 := by
  obtain ⟨_, x, _, h₁, h₂⟩ := p82.mp hc
  have h₁' := hT (x, b.1, c.1) h₁
  have h₂' := hT (x, b.2, c.2) h₂
  refine ⟨h₁'.2.2.1, h₂'.2.2.1, ?_⟩
  rw [w.dual_eval]
  exact (w.exact (p3 b) (p3 c) h₁'.2.2.2 h₂'.2.2.2).mpr
    ⟨(x : ℂ), w.regular x b.1 c.1 h₁'.2.2.2 h₁'.1,
      w.regular x b.2 c.2 h₂'.2.2.2 h₂'.1⟩
private def swapPlane : PlanePoly ≃ₐ[ℂ] PlanePoly :=
  renameEquiv ℂ (Equiv.swap 0 1)
private theorem p128 (P : PlanePoly) (x y : ℂ) :
    eval2 (swapPlane P) (x, y) = eval2 P (y, x) := by
  change eval (coords (x, y)) (rename (Equiv.swap 0 1) P) = eval (coords (y, x)) P
  rw [eval_rename]
  have h : coords (x, y) ∘ Equiv.swap 0 1 = coords (y, x) := by
    funext i
    fin_cases i <;> rfl
  rw [h]
private theorem p162 (P : PlanePoly) :
    (swapPlane P).degreeOf 0 = P.degreeOf 1 := by
  have h := degreeOf_rename_of_injective (p := P) (Equiv.swap (0 : Fin 2) 1).injective 1
  exact h
private def sectionX (P : PlanePoly) (y : ℂ) : ℂ[X] :=
  (bivariate ℂ P).map (Polynomial.evalRingHom y)
private theorem p96 (P : PlanePoly) (x y : ℂ) :
    (sectionX P y).eval x = eval2 P (x, y) := by
  exact (Polynomial.map_evalRingHom_eval y x (bivariate ℂ P)).trans (p46 P y x)
private theorem p537 {P : PlanePoly} (hP : Irreducible P)
    (hd : P.degreeOf 0 ≠ 0) (y : ℂ) : sectionX P y ≠ 0 :=
  p319 (hP.map (bivariate ℂ).toMulEquiv)
    ((p83 P).trans_ne hd) y
private theorem p126 {p : ℂ[X]} (hp : p ≠ 0) {x : ℂ}
    (hx : x ∉ p.roots.toFinset) : p.eval x ≠ 0 :=
  fun h => hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h))
theorem p257 {P : PlanePoly} (hP : NonAxis P) (S U : Finset ℂ) :
    ∃ b : ℂ × ℂ, eval2 P b = 0 ∧ b.1 ∉ S ∧ b.2 ∉ U := by
  classical
  let p := bivariate ℂ P
  have hd : p.natDegree ≠ 0 := (p83 P).trans_ne hP.2.1.ne'
  let q := sectionX (swapPlane P)
  have hq (x : ℂ) : q x ≠ 0 :=
    p537 (hP.1.map swapPlane.toMulEquiv)
      ((p162 P).trans_ne hP.2.2.ne') x
  let bad := (U ∪ p.leadingCoeff.roots.toFinset) ∪ S.biUnion fun x => (q x).roots.toFinset
  obtain ⟨y, hy⟩ := bad.finite_toSet.exists_notMem
  have hp : p ≠ 0 := (hP.1.map (bivariate ℂ).toMulEquiv).ne_zero
  have hlead : p.leadingCoeff.eval y ≠ 0 := p126
    (Polynomial.leadingCoeff_ne_zero.mpr hp)
    (fun hy' => hy (mem_union_left _ (mem_union_right _ hy')))
  have hdegree : (sectionX P y).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_iff.mpr (Or.inl hlead)
  have hdegree' : (sectionX P y).degree ≠ 0 := by
    intro h
    exact hd (hdegree.symm.trans (by simp [Polynomial.natDegree, h]))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (sectionX P y) hdegree'
  have hz : eval2 P (x, y) = 0 := (p96 P x y).symm.trans hx
  refine ⟨(x, y), hz, ?_, fun hy' => hy (mem_union_left _ (mem_union_left _ hy'))⟩
  intro hxS
  have hx' : (q x).eval y = 0 :=
    (p96 (swapPlane P) y x).trans ((p128 P y x).trans hz)
  exact hy (mem_union_right _
    (mem_biUnion.mpr ⟨x, hxS, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hq x)).mpr hx')⟩))
private theorem p211 {P : PlanePoly} (hi : Irreducible P)
    (hd : P.degreeOf 0 = 0) : ∃ y : ℂ, ∀ b : ℂ × ℂ, eval2 P b = 0 ↔ b.2 = y := by
  let p := bivariate ℂ P
  let q := p.coeff 0
  have he : p = Polynomial.C q :=
    Polynomial.eq_C_of_natDegree_eq_zero ((p83 P).trans hd)
  have hp : Irreducible (Polynomial.C q) := he ▸ hi.map (bivariate ℂ).toMulEquiv
  have hq : Irreducible q := by
    refine ⟨fun hu => hp.not_isUnit (hu.map Polynomial.C), ?_⟩
    intro a b hab
    have h : Polynomial.C q = Polynomial.C a * Polynomial.C b := by rw [← map_mul, hab]
    simpa only [Polynomial.isUnit_C] using hp.isUnit_or_isUnit h
  have hs (x y : ℂ) : eval2 P (x, y) = q.eval y := by
    change eval ![x, y] P = q.eval y
    rw [← p46 P y x]
    change p.evalEval y x = _
    rw [he, Polynomial.evalEval_C]
  refine ⟨-(q.coeff 0) / q.leadingCoeff, fun b => ?_⟩
  have hlead := Polynomial.leadingCoeff_ne_zero.mpr hq.ne_zero
  have hlin : q.eval b.2 = q.leadingCoeff * b.2 + q.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_eq_one (IsAlgClosed.degree_eq_one_of_irreducible ℂ hq)]
    simp
  rw [show b = (b.1, b.2) from rfl, hs, hlin, eq_div_iff hlead]
  constructor <;> intro h <;> linear_combination h
theorem p217 {P : PlanePoly} (hi : Irreducible P) (ha : ¬ NonAxis P) :
    (∃ y : ℂ, ∀ b : ℂ × ℂ, eval2 P b = 0 ↔ b.1 = y) ∨
    (∃ y : ℂ, ∀ b : ℂ × ℂ, eval2 P b = 0 ↔ b.2 = y) := by
  by_cases h : P.degreeOf 0 = 0
  · exact Or.inr (p211 hi h)
  have hd : P.degreeOf 1 = 0 := by
    by_contra hn
    exact ha ⟨hi, Nat.pos_of_ne_zero h, Nat.pos_of_ne_zero hn⟩
  obtain ⟨y, hy⟩ := p211 (P := swapPlane P) (hi.map swapPlane.toMulEquiv)
    ((p162 P).trans hd)
  exact Or.inl ⟨y, fun b => by simpa only [p128] using hy (b.2, b.1)⟩
private def p137 : Fin 4 → MvPolynomial (Fin 2) PlanePoly :=
  ![C (X 0), C (X 1), X 0, X 1]
private def p55 : FourPoly →+* MvPolynomial (Fin 2) PlanePoly :=
  eval₂Hom (C.comp C) p137
private theorem p512 (P : FourPoly) :
    (p55 P).totalDegree ≤ P.totalDegree := by
  have hv (i : Fin 4) : (p137 i).totalDegree ≤ 1 := by
    fin_cases i <;> simp [p137]
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [p55, eval₂Hom_monomial, RingHom.comp_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((sum_le_sum ?_).trans (le_totalDegree hm))
  intro i _
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hv i))
private theorem p513 (P : FourPoly) (b c : ℂ × ℂ) :
    eval2 (eval (fun i => C (coords c i)) (p55 P)) b = eval4 P b c := by
  let φ : FourPoly →+* ℂ :=
    (eval (coords b)).comp ((eval (fun i => C (coords c i))).comp p55)
  have hφ : φ = eval ![b.1, b.2, c.1, c.2] := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [φ, p55]
    · intro i
      fin_cases i <;> simp [φ, p55, p137, coords]
  exact RingHom.congr_fun hφ P
private theorem p397 {F : Tripoly} {K : ℕ} (w : p11 F K)
    (c : ℂ × ℂ) :
    eval (fun i => C (coords c i)) (p55 w.equation) = w.dual c := by
  apply p304
  intro b
  exact (p513 w.equation b c).trans (w.dual_eval b c).symm
private theorem p395 {F : Tripoly} {K : ℕ} (w : p11 F K)
    (γ : PlanePoly) :
    ∃ Q : Finset PlanePoly, (∀ q ∈ Q, q.totalDegree ≤ K) ∧
      ∀ c : ℂ × ℂ, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0 := by
  obtain ⟨Q, hdeg, hQ⟩ :=
    p449 (K := ℂ) γ (p55 w.equation)
  refine ⟨Q, fun q hq => (hdeg q hq).trans ((p512 w.equation).trans w.degree), ?_⟩
  intro c
  have hc := hQ (coords c)
  change (γ ∣ eval (fun i => C (coords c i)) (p55 w.equation)) ↔
    ∀ q ∈ Q, eval2 q c = 0 at hc
  rwa [p397] at hc
private theorem p440 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {γ : PlanePoly} (hγ : NonAxis γ) (Q : Finset PlanePoly)
    (hQ : ∀ c, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0) :
    ∃ q ∈ Q, q ≠ 0 := by
  by_contra! h
  obtain ⟨b, hb, hy, hyp⟩ := p257 hγ w.badY w.badY
  apply w.primal_ne b hy hyp
  apply p304
  intro c
  have hdvd : γ ∣ w.dual c := (hQ c).mpr (fun q hq => by simp [h q hq, eval2])
  rw [w.primal_eval, ← w.dual_eval, p124 hdvd hb]
  exact (map_zero (eval (coords c))).symm
private theorem p566 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {γ δ : PlanePoly} {Q : Finset PlanePoly}
    (hQ : ∀ c, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0)
    (hδ : ∀ q ∈ Q, δ ∣ q) :
    ∀ b c, eval2 γ b = 0 → eval2 δ c = 0 → eval4 w.equation b c = 0 := by
  intro b c hb hc
  have hd : γ ∣ w.dual c :=
    (hQ c).mpr (fun q hq => p124 (hδ q hq) hc)
  rw [← w.dual_eval]
  exact p124 hd hb
private theorem p129 (F : Tripoly) (p q r : ℂ[X]) (t : ℂ) :
    (MvPolynomial.aeval ![p, q, r] F).eval t = eval3 F (p.eval t) (q.eval t) (r.eval t) := by
  let φ : Tripoly →+* ℂ :=
    (Polynomial.evalRingHom t).comp (MvPolynomial.aeval ![p, q, r]).toRingHom
  have hφ : φ = eval ![p.eval t, q.eval t, r.eval t] := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [φ, Polynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [φ]
  exact RingHom.congr_fun hφ F
private theorem p260 {F : Tripoly} {K : ℕ}
    (w : p11 F K) {γ : PlanePoly} (hγ : NonAxis γ) (z : ℂ) (hz : z ∉ w.badZ) :
    ∃ b : ℂ × ℂ, eval2 γ b = 0 ∧ b.2 ∉ w.badY ∧ eval2 w.guard (b.1, z) ≠ 0 ∧
      (MvPolynomial.aeval ![Polynomial.X, Polynomial.C b.1, Polynomial.C z] F : ℂ[X]) ≠ 0 := by
  classical
  let g := sectionX w.guard z
  let p : ℂ[X] := MvPolynomial.aeval ![Polynomial.C (0 : ℂ), Polynomial.X, Polynomial.C z] F
  have hg : g ≠ 0 := by
    obtain ⟨y, hy⟩ := (w.goodZ z hz).1
    intro h
    apply hy
    rw [← p96]
    change g.eval y = 0
    simp [h]
  have hp : p ≠ 0 := by
    obtain ⟨y, hy⟩ := (w.goodZ z hz).2 0
    intro h
    have hh : p.eval y = 0 := by simp [h]
    exact hy (by simpa only [p, p129, Polynomial.eval_X, Polynomial.eval_C] using hh)
  obtain ⟨b, hb, hbf, hby⟩ := p257 hγ
    (w.badY ∪ (g.roots.toFinset ∪ p.roots.toFinset)) w.badY
  have hg' : g.eval b.1 ≠ 0 :=
    p126 hg (fun h => hbf (mem_union_right _ (mem_union_left _ h)))
  have hp' : p.eval b.1 ≠ 0 :=
    p126 hp (fun h => hbf (mem_union_right _ (mem_union_right _ h)))
  refine ⟨b, hb, hby, (p96 w.guard b.1 z) ▸ hg', ?_⟩
  intro h
  apply hp'
  have hh := congrArg (Polynomial.eval (0 : ℂ)) h
  simpa only [p, p129, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero]
    using hh
private theorem p261 {F : Tripoly} {K : ℕ}
    (w : p11 F K) (b : ℂ × ℂ) (hy : b.2 ∉ w.badY) (z : ℂ)
    (hx : (MvPolynomial.aeval ![Polynomial.X, Polynomial.C b.1, Polynomial.C z] F : ℂ[X]) ≠ 0) :
    ∃ zp : ℂ, eval2 w.guard (b.2, zp) ≠ 0 ∧
      ¬ ∃ x, eval3 F x b.1 z = 0 ∧ eval3 F x b.2 zp = 0 := by
  classical
  let p : ℂ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C b.1, Polynomial.C z] F
  let q (x : ℂ) : ℂ[X] := MvPolynomial.aeval ![Polynomial.C x, Polynomial.C b.2, Polynomial.X] F
  let g := sectionX (swapPlane w.guard) b.2
  have hg_eval (zp : ℂ) : g.eval zp = eval2 w.guard (b.2, zp) :=
    (p96 _ _ _).trans (p128 _ _ _)
  have hg : g ≠ 0 := by
    obtain ⟨zp, hzp⟩ := (w.goodY b.2 hy).1
    intro h
    apply hzp
    rw [← hg_eval, h, Polynomial.eval_zero]
  have hq_eval (x zp : ℂ) : (q x).eval zp = eval3 F x b.2 zp := by
    simp only [q, p129, Polynomial.eval_X, Polynomial.eval_C]
  have hq (x : ℂ) : q x ≠ 0 := by
    obtain ⟨zp, hzp⟩ := (w.goodY b.2 hy).2 x
    intro h
    apply hzp
    rw [← hq_eval, h, Polynomial.eval_zero]
  let S := g.roots.toFinset ∪ p.roots.toFinset.biUnion (fun x => (q x).roots.toFinset)
  obtain ⟨zp, hzp⟩ := S.finite_toSet.exists_notMem
  refine ⟨(zp : ℂ), hg_eval zp ▸ p126 hg
    (fun h => hzp (mem_union_left _ h)), ?_⟩
  rintro ⟨x, h₁, h₂⟩
  have hr₁ : p.eval x = 0 := by
    simpa only [p, p129, Polynomial.eval_X, Polynomial.eval_C] using h₁
  have hr₂ : (q x).eval zp = 0 := (hq_eval x zp).trans h₂
  exact hzp (mem_union_right _ (mem_biUnion.mpr ⟨x,
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hx).mpr hr₁),
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hq x)).mpr hr₂)⟩))
theorem p212 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {γ : PlanePoly} (hγ : NonAxis γ) (z : ℂ) (hz : z ∉ w.badZ) :
    (∃ b zp, eval2 γ b = 0 ∧ eval4 w.equation b (z, zp) ≠ 0) ∧
    (∃ b zp, eval2 γ b = 0 ∧ eval4 w.equation b (zp, z) ≠ 0) := by
  constructor
  · obtain ⟨b, hb, hy, hg, hf⟩ := p260 w hγ z hz
    obtain ⟨zp, hgp, hn⟩ := p261 w b hy z hf
    refine ⟨b, zp, hb, fun he => hn ?_⟩
    obtain ⟨x, hx, hxp⟩ := (w.exact b (z, zp) hg hgp).mp he
    exact ⟨x, hx.1, hxp.1⟩
  · have hswap : NonAxis (swapPlane γ) := by
      refine ⟨hγ.1.map swapPlane.toMulEquiv, (p162 γ).symm ▸ hγ.2.2, ?_⟩
      have e := degreeOf_rename_of_injective (p := γ) (Equiv.swap (0 : Fin 2) 1).injective 0
      change (swapPlane γ).degreeOf 1 = γ.degreeOf 0 at e
      exact e.symm ▸ hγ.2.1
    obtain ⟨b, hb, hy, hg, hf⟩ := p260 w hswap z hz
    obtain ⟨zp, hgp, hn⟩ := p261 w b hy z hf
    refine ⟨(b.2, b.1), zp, ?_, fun he => hn ?_⟩
    · rw [p128] at hb
      exact hb
    obtain ⟨x, hxp, hx⟩ := (w.exact (b.2, b.1) (zp, z) hgp hg).mp he
    exact ⟨x, hx.1, hxp.1⟩
private theorem p339 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {E γ δ : PlanePoly} (hsep : p66 w E) (hγ : NonAxis γ) (hne : ¬ γ ∣ E)
    {Q : Finset PlanePoly} (hQ : ∀ c, (γ ∣ w.dual c) ↔ ∀ q ∈ Q, eval2 q c = 0)
    (hi : Irreducible δ) (hδ : ∀ q ∈ Q, δ ∣ q) (c : ℂ × ℂ)
    (hc₁ : c.1 ∉ w.badZ) (hc₂ : c.2 ∉ w.badZ) :
    eval2 δ c ≠ 0 := by
  intro hc
  have hprod := p566 w hQ hδ
  by_cases hδa : NonAxis δ
  · exact hne (hsep γ δ hγ hδa hprod)
  rcases p217 hi hδa with ⟨z, hz⟩ | ⟨z, hz⟩
  · have hzgood : z ∉ w.badZ := (hz c).mp hc ▸ hc₁
    obtain ⟨b, zp, hb, he⟩ := (p212 w hγ z hzgood).1
    exact he (hprod b (z, zp) hb ((hz (z, zp)).mpr rfl))
  · have hzgood : z ∉ w.badZ := (hz c).mp hc ▸ hc₂
    obtain ⟨b, zp, hb, he⟩ := (p212 w hγ z hzgood).2
    exact he (hprod b (zp, z) hb ((hz (zp, z)).mpr rfl))
theorem p344 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {E γ : PlanePoly} (hsep : p66 w E) (hγ : NonAxis γ) (hne : ¬ γ ∣ E)
    (S : Finset Pair)
    (hS : ∀ c ∈ S, (p3 c).1 ∉ w.badZ ∧ (p3 c).2 ∉ w.badZ ∧
      γ ∣ w.dual (p3 c)) :
    S.card ≤ K * (2 * K ^ 3) := by
  classical
  obtain ⟨Q, hd, hQ⟩ := p395 w γ
  obtain ⟨q, hq, hqn⟩ := p440 w hγ Q hQ
  let f := coords ∘ p3
  let V := S.image f
  have hzero (g : PlanePoly) (hg : g ∈ Q) (v : Fin 2 → ℂ) (hv : v ∈ V) : eval v g = 0 := by
    obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
    exact ((hQ _).mp (hS c hc).2.2) g hg
  have hbound := p149 q K hqn (hd q hq) Q hd V
    (hzero q hq) hzero (by
      intro δ hi _ hdiv v hv
      obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
      exact p339 w hsep hγ hne hQ hi hdiv (p3 c)
        (hS c hc).1 (hS c hc).2.1)
  rw [show V.card = S.card from
    card_image_of_injective _ (p232.comp p155)] at hbound
  exact hbound.trans (Nat.mul_le_mul_right _ (hd q hq))
private theorem p173 (P : PlanePoly) (hP : P ≠ 0) :
    ∃ fs : Finset PlanePoly, fs.card ≤ P.totalDegree ∧
      (∀ q ∈ fs, Irreducible q ∧ q ∣ P) ∧
      ∀ p : ℂ × ℂ, eval2 P p = 0 → ∃ q ∈ fs, eval2 q p = 0 := by
  classical
  by_cases hu : IsUnit P
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro p hp
    exact ((hu.map (eval (coords p))).ne_zero hp).elim
  obtain ⟨q, hq, R, hPR⟩ := WfDvdMonoid.exists_irreducible_factor hu hP
  have hR : R ≠ 0 := fun h => hP (by simp [hPR, h])
  have hd : P.totalDegree = q.totalDegree + R.totalDegree := by
    rw [hPR, totalDegree_mul_of_isDomain hq.ne_zero hR]
  have hpos : 0 < q.totalDegree := by
    by_contra! hn
    have he := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
    apply hq.not_isUnit
    rw [he]
    apply IsUnit.map (MvPolynomial.C : ℂ →+* PlanePoly)
    rw [isUnit_iff_ne_zero]
    intro hc
    exact hq.ne_zero (he.trans (by rw [hc, map_zero]))
  obtain ⟨fs, hcard, hfs, hz⟩ := p173 R hR
  refine ⟨insert q fs, (card_insert_le _ _).trans (by omega), ?_, ?_⟩
  · intro f hf
    rcases mem_insert.mp hf with rfl | hf'
    · exact ⟨hq, R, hPR⟩
    exact ⟨(hfs f hf').1, (hfs f hf').2.trans (hPR ▸ dvd_mul_left R q)⟩
  intro p hp
  change eval (coords p) P = 0 at hp
  rw [hPR, map_mul] at hp
  rcases mul_eq_zero.mp hp with hqp | hRp
  · exact ⟨q, mem_insert_self _ _, hqp⟩
  obtain ⟨f, hf, hfp⟩ := hz p hRp
  exact ⟨f, mem_insert_of_mem hf, hfp⟩
termination_by P.totalDegree
decreasing_by omega
private theorem p359 {P Q : PlanePoly} {K : ℕ} (hP : Irreducible P)
    (hQ : Irreducible Q) (hne : ¬ Associated P Q) (hPd : P.totalDegree ≤ K)
    (hQd : Q.totalDegree ≤ K)
    (S : Finset Pair)
    (hS : ∀ b ∈ S, eval2 P (p3 b) = 0 ∧ eval2 Q (p3 b) = 0) :
    S.card ≤ K * K := by
  classical
  let f := coords ∘ p3
  have h := p351 hP hQ hne (S.image f) (by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
    exact hS b hb)
  rw [card_image_of_injective _ (p232.comp p155)] at h
  exact h.trans (Nat.mul_le_mul hPd hQd)
private theorem p360 {P Q : PlanePoly} {K : ℕ} (hP : Irreducible P)
    (hQ : Q ≠ 0) (hdiv : ¬ P ∣ Q) (hPd : P.totalDegree ≤ K) (hQd : Q.totalDegree ≤ K)
    (S : Finset Pair)
    (hS : ∀ b ∈ S, eval2 P (p3 b) = 0 ∧ eval2 Q (p3 b) = 0) :
    S.card ≤ K ^ 3 := by
  classical
  obtain ⟨fs, hcount, hfs, hcover⟩ := p173 Q hQ
  let hits (q : PlanePoly) := S.filter fun b => eval2 q (p3 b) = 0
  have hsub : S ⊆ fs.biUnion hits := by
    intro b hb
    obtain ⟨q, hq, hqb⟩ := hcover (p3 b) (hS b hb).2
    exact mem_biUnion.mpr ⟨q, hq, mem_filter.mpr ⟨hb, hqb⟩⟩
  have hhits (q : PlanePoly) (hq : q ∈ fs) : (hits q).card ≤ K * K := by
    obtain ⟨hi, hdvd⟩ := hfs q hq
    have hne : ¬ Associated P q := fun ha => hdiv (ha.dvd.trans hdvd)
    have hqd := (totalDegree_le_of_dvd_of_isDomain hdvd hQ).trans hQd
    apply p359 hP hi hne hPd hqd (hits q)
    intro b hb
    obtain ⟨hbS, hbq⟩ := mem_filter.mp hb
    exact ⟨(hS b hbS).1, hbq⟩
  calc
    S.card ≤ (fs.biUnion hits).card := card_le_card hsub
    _ ≤ fs.card * (K * K) := card_biUnion_le_card_mul _ _ _ hhits
    _ ≤ K ^ 3 := by
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
        Nat.mul_le_mul_right (K * K) (hcount.trans hQd)
private theorem p396 {F : Tripoly} {K : ℕ} (w : p11 F K) (c : Pair) :
    ∃ fs : Finset PlanePoly, fs.card ≤ K ∧ (∀ γ ∈ fs, Irreducible γ ∧ γ.totalDegree ≤ K) ∧
      (w.dual (p3 c) ≠ 0 → ∀ b, eval2 (w.dual (p3 c)) b = 0 →
        ∃ γ ∈ fs, eval2 γ b = 0) := by
  by_cases h : w.dual (p3 c) = 0
  · exact ⟨∅, by simp, by simp, fun hn => (hn h).elim⟩
  obtain ⟨fs, hc, hfs, hz⟩ := p173 _ h
  refine ⟨fs, hc.trans (w.dual_degree _), ?_, fun _ => hz⟩
  intro γ hγ
  obtain ⟨hi, hd⟩ := hfs γ hγ
  exact ⟨hi, (totalDegree_le_of_dvd_of_isDomain hd h).trans (w.dual_degree _)⟩
private def p193 {F : Tripoly} {K : ℕ} (w : p11 F K) (E : PlanePoly)
    (I P : Finset Pair) (row : Pair → Finset Pair) (γ : PlanePoly) : Finset Pair :=
  P.filter fun c => NonAxis γ ∧ ¬ γ ∣ E ∧ (∃ b ∈ I, c ∈ row b) ∧ γ ∣ w.dual (p3 c)
private theorem p364 {F : Tripoly} {K : ℕ} (w : p11 F K)
    {E : PlanePoly} (hsep : p66 w E) {A C : Finset ℝ} {T : Finset Triple}
    (hT : Admissible w T) (I : Finset Pair) (γ : PlanePoly) :
    (p193 w E I (C ×ˢ C) (p18 A C T) γ).card ≤ K * (2 * K ^ 3) := by
  classical
  let S := p193 w E I (C ×ˢ C) (p18 A C T) γ
  rcases S.eq_empty_or_nonempty with he | ⟨c, hc⟩
  · change S.card ≤ _
    simp [he]
  obtain ⟨_, hγ, hne, _, _⟩ := mem_filter.mp hc
  refine p344 w hsep hγ hne S ?_
  intro c' hc'
  obtain ⟨_, _, _, ⟨b, _, hb⟩, hd⟩ := mem_filter.mp hc'
  obtain ⟨hz₁, hz₂, _⟩ := p91 w hT hb
  exact ⟨hz₁, hz₂, hd⟩
private theorem p352 {F : Tripoly} {K d : ℕ} (w : p11 F K)
    {E γ : PlanePoly} (hγ : Irreducible γ) (hdeg : γ.totalDegree ≤ K)
    {A B C : Finset ℝ} {T : Finset Triple} (hf : p16 T d)
    (hT : Admissible w T) (S : Finset Pair) (c cp : Pair)
    (hS : ∀ b ∈ S, b ∈ p61 B E ∧ c ∈ p18 A C T b ∧
      cp ∈ p18 A C T b ∧ eval2 γ (p3 b) = 0)
    (hshare : NonAxis γ → (¬ γ ∣ E) → ¬ γ ∣ w.dual (p3 cp)) :
    S.card ≤ d ^ 2 + K ^ 3 := by
  classical
  by_cases he : γ ∣ E
  · have hS0 : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      have h := hS b hb
      exact (mem_filter.mp h.1).2 (p124 he h.2.2.2)
    simp [hS0]
  by_cases ha : NonAxis γ
  · rcases S.eq_empty_or_nonempty with hS0 | ⟨b₀, hb₀⟩
    · simp [hS0]
    obtain ⟨hz₁, hz₂, _⟩ := p91 w hT (hS b₀ hb₀).2.2.1
    have hn := w.dual_ne (p3 cp) hz₁ hz₂
    apply le_trans ?_ (Nat.le_add_left _ _)
    apply p360 hγ hn (hshare ha he) hdeg (w.dual_degree _) S
    intro b hb
    have h := hS b hb
    exact ⟨h.2.2.2, (p91 w hT h.2.2.1).2.2⟩
  have haxis := p345 hf S c (fun b hb => (hS b hb).2.1)
  apply le_trans ?_ (Nat.le_add_right _ _)
  rcases p217 hγ ha with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact haxis.1 y (fun b hb => (hy _).mp (hS b hb).2.2.2)
  · exact haxis.2 y (fun b hb => (hy _).mp (hS b hb).2.2.2)
theorem p343 {F : Tripoly} {K d : ℕ} (w : p11 F K)
    {E : PlanePoly} (hsep : p66 w E)
    {A B C : Finset ℝ} {T : Finset Triple} (hf : p16 T d) (hT : Admissible w T) :
    p85 (p61 B E) (C ×ˢ C) (p18 A C T)
      (K * (K * (2 * K ^ 3)) + 1) (K * (d ^ 2 + K ^ 3)) := by
  classical
  let I := p61 B E
  let P := C ×ˢ C
  let row := p18 A C T
  choose factors hcount hfactors hcover using p396 w
  let sharing := p193 w E I P row
  let bad (c : Pair) := insert c ((factors c).biUnion sharing)
  refine ⟨bad, ?_, ?_⟩
  · intro c _
    have h := card_biUnion_le_card_mul (factors c) sharing (K * (2 * K ^ 3))
      (fun γ _ => p364 w hsep hT I γ)
    exact (card_insert_le _ _).trans (Nat.add_le_add_right
      (h.trans (Nat.mul_le_mul_right _ (hcount c))) _)
  intro c _ cp hcp hbad
  let S := I.filter fun b => c ∈ row b ∧ cp ∈ row b
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hS | ⟨b₀, hb₀⟩
  · simp [hS]
  obtain ⟨hb₀I, hc₀, hcp₀⟩ := mem_filter.mp hb₀
  obtain ⟨hz₁, hz₂, _⟩ := p91 w hT hc₀
  have hdual := w.dual_ne (p3 c) hz₁ hz₂
  let hits (γ : PlanePoly) := S.filter fun b => eval2 γ (p3 b) = 0
  have hSsub : S ⊆ (factors c).biUnion hits := by
    intro b hb
    have h := (p91 w hT (mem_filter.mp hb).2.1).2.2
    obtain ⟨γ, hγ, hγb⟩ := hcover c hdual (p3 b) h
    exact mem_biUnion.mpr ⟨γ, hγ, mem_filter.mpr ⟨hb, hγb⟩⟩
  have hhit (γ : PlanePoly) (hγ : γ ∈ factors c) :
      (hits γ).card ≤ d ^ 2 + K ^ 3 := by
    refine p352 (E := E) (A := A) (B := B) (C := C)
      w (hfactors c γ hγ).1 (hfactors c γ hγ).2
      hf hT (hits γ) c cp ?_ ?_
    · intro b hb
      obtain ⟨hbS, hbγ⟩ := mem_filter.mp hb
      obtain ⟨hbI, hbc, hbcp⟩ := mem_filter.mp hbS
      exact ⟨hbI, hbc, hbcp, hbγ⟩
    · intro hna hne hd
      apply hbad
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨γ, hγ,
        mem_filter.mpr ⟨hcp, hna, hne, ⟨b₀, hb₀I, hcp₀⟩, hd⟩⟩)
  exact (card_le_card hSsub).trans ((card_biUnion_le_card_mul _ _ _ hhit).trans
    (Nat.mul_le_mul_right _ (hcount c)))
theorem proof : p110 := by
  unfold p110
  intro d K L
  refine ⟨K * (K * (2 * K ^ 3)) + 1, K * (d ^ 2 + K ^ 3), 4 * L * K, ?_⟩
  intro F w E hE hEL hsep n A B C T _ hB hC _ hf hT
  exact ⟨p343 w hsep hf hT, p391 w E hE hEL hB hC hT⟩
end
end H3Campaign.T07
namespace H3Campaign.T08
noncomputable section
open Finset MvPolynomial Erdos101Incidence
open scoped Classical BigOperators
abbrev RealPoly := MvPolynomial (Fin 2) ℝ
def realEval (F : RealPoly) (p : Pair) : ℝ := eval ![p.1, p.2] F
def coeffPart (f : ℂ →+ ℝ) (P : PlanePoly) : RealPoly :=
  AddMonoidAlgebra.map f P
lemma p219 (f : ℂ →+ ℝ) (P : PlanePoly) :
    (coeffPart f P).totalDegree ≤ P.totalDegree := by
  apply Finset.sup_mono
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro hz
  exact hm (by simp [coeffPart, hz])
lemma p371 (P : PlanePoly) :
    P = MvPolynomial.map Complex.ofRealHom (coeffPart Complex.reAddGroupHom P) +
      C Complex.I * MvPolynomial.map Complex.ofRealHom (coeffPart Complex.imAddGroupHom P) := by
  ext m
  apply Complex.ext <;>
    simp [coeffPart, coeff_map, Complex.mul_re, Complex.mul_im]
lemma p249 (F : RealPoly) (p : Pair) :
    eval2 (MvPolynomial.map Complex.ofRealHom F) (p3 p) =
      (realEval F p : ℂ) := by
  unfold eval2 realEval
  change _ = Complex.ofRealHom (eval ![p.1, p.2] F)
  rw [map_eval]
  have hv : ![(p3 p).1, (p3 p).2] =
      Complex.ofRealHom ∘ ![p.1, p.2] := by
    funext i
    fin_cases i <;> rfl
  rw [hv]
lemma p443 (P : PlanePoly) (hP : P ≠ 0) :
    ∃ F : RealPoly, F ≠ 0 ∧ F.totalDegree ≤ P.totalDegree ∧
      ∀ p : Pair, eval2 P (p3 p) = 0 → realEval F p = 0 := by
  let R := coeffPart Complex.reAddGroupHom P
  let J := coeffPart Complex.imAddGroupHom P
  have he : P = MvPolynomial.map Complex.ofRealHom R +
      C Complex.I * MvPolynomial.map Complex.ofRealHom J := p371 P
  have hz (p : Pair) (hp : eval2 P (p3 p) = 0) :
      realEval R p = 0 ∧ realEval J p = 0 := by
    rw [he] at hp
    simp only [eval2, map_add, map_mul, eval_C] at hp
    change eval2 (MvPolynomial.map Complex.ofRealHom R) (p3 p) +
      Complex.I * eval2 (MvPolynomial.map Complex.ofRealHom J) (p3 p) = 0 at hp
    rw [p249, p249] at hp
    exact ⟨by simpa using congrArg Complex.re hp, by simpa using congrArg Complex.im hp⟩
  by_cases hR : R = 0
  · have hJ : J ≠ 0 := by
      intro hJ
      exact hP (by rw [he, hR, hJ]; simp)
    exact ⟨J, hJ, p219 _ _, fun p hp => (hz p hp).2⟩
  · exact ⟨R, hR, p219 _ _, fun p hp => (hz p hp).1⟩
lemma p428 (F : RealPoly) (hF : F ≠ 0) :
    ∃ factors : Finset RealPoly, (∀ G ∈ factors, Irreducible G) ∧
      (∑ G ∈ factors, G.totalDegree) ≤ F.totalDegree ∧
      ∀ p : Pair, realEval F p = 0 → ∃ G ∈ factors, realEval G p = 0 := by
  induction F using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hF rfl).elim
  | unit F hu =>
    refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
    exact ((hu.map (eval ![p.1, p.2])).ne_zero hp).elim
  | mul F G hF' hG ih =>
    obtain ⟨factors, hirr, hdeg, hcover⟩ := ih hF'
    refine ⟨insert G factors, ?_, ?_, ?_⟩
    · intro P hP
      rcases mem_insert.mp hP with rfl | hP
      · exact hG
      · exact hirr _ hP
    · rw [totalDegree_mul_of_isDomain hG.ne_zero hF']
      by_cases hmem : G ∈ factors
      · rw [insert_eq_of_mem hmem]
        omega
      · rw [sum_insert hmem]
        omega
    · intro p hp
      change eval ![p.1, p.2] (G * F) = 0 at hp
      rw [map_mul, mul_eq_zero] at hp
      rcases hp with h | h
      · exact ⟨G, mem_insert_self _ _, h⟩
      · obtain ⟨P, hP, hp⟩ := hcover p h
        exact ⟨P, mem_insert_of_mem hP, hp⟩
def gridBucket {r : ℕ} (C : Finset ℝ) (cut : Fin (r + 1) → ℝ) (i : Fin r) :
  Finset ℝ := C.filter fun x => x ∈ Set.Ioo (cut i.castSucc) (cut i.succ)
lemma p442 {k : ℕ} (hk : 0 < k) (x : Fin k ↪o ℝ) (bad : Finset ℝ) (m : ℕ) :
    ∃ z ∉ bad, (∀ j : Fin k, j.val < m → x j < z) ∧
      ∀ j : Fin k, m ≤ j.val → z < x j := by
  by_cases hm : m < k
  · let right : Fin k := ⟨m, hm⟩
    by_cases hp : m = 0
    · obtain ⟨z, hz, hb⟩ := (Set.Ioo_infinite (sub_lt_self (x right) zero_lt_one)).exists_notMem_finset bad
      refine ⟨z, hb, fun j hj => by omega, fun j hj => hz.2.trans_le (x.monotone ?_)⟩
      exact hj
    · let left : Fin k := ⟨m - 1, by omega⟩
      have hlt : left < right := by
        change m - 1 < m
        omega
      obtain ⟨z, hz, hb⟩ := (Set.Ioo_infinite (x.strictMono hlt)).exists_notMem_finset bad
      refine ⟨z, hb, fun j hj => (x.monotone ?_).trans_lt hz.1,
        fun j hj => hz.2.trans_le (x.monotone ?_)⟩
      · change j.val ≤ m - 1
        omega
      · exact hj
  · let left : Fin k := ⟨k - 1, by omega⟩
    obtain ⟨z, hz, hb⟩ := (Set.Ioo_infinite (lt_add_of_pos_right (x left) zero_lt_one)).exists_notMem_finset bad
    refine ⟨z, hb, fun j _ => (x.monotone ?_).trans_lt hz.1, fun j hj => by omega⟩
    change j.val ≤ k - 1
    have := j.isLt
    omega
lemma p147 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) {x : ℝ} {i j : Fin r}
    (hi : x ∈ Set.Ioo (cut i.castSucc) (cut i.succ))
    (hj : x ∈ Set.Ioo (cut j.castSucc) (cut j.succ)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have hle : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hj.1.trans hi.2) |>.elim
  · exact h
  · have hle : j.succ ≤ i.castSucc := by
      change j.val + 1 ≤ i.val
      exact h
    exact (not_lt_of_ge (hcut.monotone hle)) (hi.1.trans hj.2) |>.elim
lemma p341 {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    ∃ w : ℕ, 0 < w ∧ n ≤ w * s ∧ w * s ≤ 2 * n := by
  let w := (n - 1) / s + 1
  have hn : 0 < n := hs.trans hsn
  have hdiv := Nat.div_add_mod' (n - 1) s
  have hrem := Nat.mod_lt (n - 1) (show 0 < s from hs)
  refine ⟨w, Nat.succ_pos _, ?_, ?_⟩ <;>
    dsimp [w] <;> rw [Nat.add_mul] <;> simp only [Nat.one_mul] <;> omega
lemma p422 {s w : ℕ} (hw : 0 < w) (C bad : Finset ℝ)
    (hC : C.Nonempty) (hsize : C.card ≤ s * w) :
    ∃ (r : ℕ) (cut : Fin (r + 1) → ℝ),
      r ≤ s ∧ StrictMono cut ∧ (∀ i, cut i ∉ bad) ∧
      (∀ i, (gridBucket C cut i).card ≤ w) ∧
      (∀ x ∈ C, ∃ i, x ∈ gridBucket C cut i) := by
  have hk := card_pos.mpr hC
  let r := (C.card - 1) / w + 1
  have hr (i : ℕ) : i < r ↔ i * w < C.card := by
    change i < (C.card - 1) / w + 1 ↔ _
    rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hw]
    omega
  have hrs : r ≤ s := by
    by_contra! h
    exact (not_lt_of_ge hsize) ((hr s).mp h)
  let x := C.orderEmbOfFin rfl
  choose cut hbad hleft hright using
    fun i : Fin (r + 1) => p442 hk x bad (i.val * w)
  have hc : StrictMono cut := by
    intro i j hij
    have hi : i.val < r := by
      have h := j.isLt
      change i.val < j.val at hij
      omega
    let k : Fin C.card := ⟨i.val * w, (hr i.val).mp hi⟩
    have hkj : k.val < j.val * w := Nat.mul_lt_mul_of_pos_right hij hw
    exact (hright i k le_rfl).trans (hleft j k hkj)
  have hmem (i : Fin r) (j : Fin C.card) :
      x j ∈ gridBucket C cut i ↔ i.val * w ≤ j.val ∧ j.val < (i.val + 1) * w := by
    have hj : x j ∈ C := Finset.orderEmbOfFin_mem _ _ _
    change x j ∈ C.filter _ ↔ _
    rw [mem_filter]
    refine ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨hj, hright i.castSucc j h.1, hleft i.succ j h.2⟩⟩
    · by_contra! h'
      exact (not_lt_of_ge (hleft i.castSucc j h').le) h.2.1
    · by_contra! h'
      exact (not_lt_of_ge (hright i.succ j h').le) h.2.2
  let rank (z : ℝ) : Fin C.card := if hz : z ∈ C then (C.orderIsoOfFin rfl).symm ⟨z, hz⟩ else ⟨0, hk⟩
  have hrank (z : ℝ) (hz : z ∈ C) : x (rank z) = z := by
    rw [show rank z = (C.orderIsoOfFin rfl).symm ⟨z, hz⟩ from dif_pos hz]
    exact congrArg Subtype.val ((C.orderIsoOfFin rfl).apply_symm_apply ⟨z, hz⟩)
  refine ⟨r, cut, hrs, hc, hbad, fun i => ?_, fun z hz => ?_⟩
  · have hcard : (gridBucket C cut i).card ≤
        (Finset.Ico (i.val * w) ((i.val + 1) * w)).card := by
      apply card_le_card_of_injOn (fun z => (rank z).val)
      · intro z hz
        have h := hrank z (mem_filter.mp hz).1
        exact Finset.mem_Ico.mpr ((hmem i (rank z)).mp (h.symm ▸ hz))
      · intro u hu v hv huv
        rw [← hrank u (mem_filter.mp hu).1, ← hrank v (mem_filter.mp hv).1, Fin.ext huv]
    rwa [Nat.card_Ico, Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left] at hcard
  · let j := rank z
    have hi : j.val / w < r := (hr _).mpr
      ((Nat.div_mul_le_self _ _).trans_lt j.isLt)
    let i : Fin r := ⟨j.val / w, hi⟩
    have hm : x j ∈ gridBucket C cut i := (hmem i j).mpr
      ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)⟩
    exact ⟨i, hrank z hz ▸ hm⟩
abbrev Cell (r : ℕ) := Fin r × Fin r
def gridLower {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.castSucc, cut i.2.castSucc)
def gridUpper {r : ℕ} (cut : Fin (r + 1) → ℝ) (i : Cell r) : Pair :=
  (cut i.1.succ, cut i.2.succ)
def gridCuts {r : ℕ} (cut : Fin (r + 1) → ℝ) : Finset ℝ := univ.image cut
lemma p277 {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut)
    {p : Pair} {i j : Cell r}
    (hi : p ∈ p33 (gridLower cut i) (gridUpper cut i))
    (hj : p ∈ p33 (gridLower cut j) (gridUpper cut j)) : i = j :=
  Prod.ext (p147 hcut hi.1 hj.1)
    (p147 hcut hi.2 hj.2)
lemma p218 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (x : ℝ) :
    (univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)).card ≤ 2 := by
  let S := univ.filter fun i : Fin r => x ∈ Set.Icc (cut i.castSucc) (cut i.succ)
  change S.card ≤ 2
  rcases S.eq_empty_or_nonempty with he | hS
  · simp [he]
  let first := S.min' hS
  have hfirst := (mem_filter.mp (S.min'_mem hS)).2
  have hj (j : Fin r) (h : j ∈ S) : first.val ≤ j.val ∧ j.val ≤ first.val + 1 := by
    refine ⟨S.min'_le j h, ?_⟩
    by_contra! hn
    have hs : first.succ < j.castSucc := hn
    exact (not_lt_of_ge ((mem_filter.mp h).2.1.trans hfirst.2)) (hcut hs)
  calc
    S.card ≤ (range 2).card := by
      apply card_le_card_of_injOn (fun j => j.val - first.val)
      · intro j h
        have hle := (hj j h).2
        apply mem_range.mpr
        change j.val - first.val < 2
        omega
      · intro i hi j hmem e
        have h₁ := (hj i hi).1
        have h₂ := (hj j hmem).1
        change i.val - first.val = j.val - first.val at e
        apply Fin.ext
        omega
    _ = 2 := card_range _
lemma p473 {r : ℕ} {cut : Fin (r + 1) → ℝ} (hcut : StrictMono cut) (p : Pair) :
    (univ.filter fun i : Cell r => p ∈ p43 (gridLower cut i) (gridUpper cut i)).card ≤ 4 := by
  have he :
      (univ.filter fun i : Cell r => p ∈ p43 (gridLower cut i) (gridUpper cut i)) =
      (univ.filter fun i : Fin r => p.1 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) ×ˢ
      (univ.filter fun i : Fin r => p.2 ∈ Set.Icc (cut i.castSucc) (cut i.succ)) := by
    ext i
    simp only [mem_filter, mem_product, mem_univ, true_and, p43,
      Set.mem_prod, Set.mem_Icc, gridLower, gridUpper]
  rw [he, card_product]
  exact Nat.mul_le_mul (p218 hcut p.1) (p218 hcut p.2)
lemma p474 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (S : Finset (Cell r)) (p : Pair) :
    (univ.filter fun i : S => p ∈
      p43 (gridLower cut i.val) (gridUpper cut i.val)).card ≤ 4 := by
  refine (card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ e => Subtype.ext e)).trans
    (p473 hcut p)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2⟩
def gridHits {r : ℕ} (cut : Fin (r + 1) → ℝ) (F : RealPoly) : Finset (Cell r) :=
  univ.filter fun i => ∃ p ∈ p33 (gridLower cut i) (gridUpper cut i), realEval F p = 0
lemma p421 (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F) :
    ∃ bad : Finset ℝ, ∀ F ∈ factors, ∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0 := by
  have h (F : RealPoly) : ∃ bad : Finset ℝ, F ∉ factors ∨ (∀ x ∉ bad,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) := by
    by_cases hm : F ∈ factors
    · have hb : bivariate F ≠ 0 := fun hzero =>
        (hirr F hm).ne_zero (p27.injective (hzero.trans (map_zero _).symm))
      have hswap : Polynomial.Bivariate.swap (bivariate F) ≠ 0 := fun hzero =>
        hb (Polynomial.Bivariate.swap.injective (hzero.trans (map_zero _).symm))
      obtain ⟨V, hV⟩ := p259 _ hb
      obtain ⟨H, hH⟩ := p259 _ hswap
      exact ⟨V ∪ H, Or.inr (fun x hx => ⟨hV x (fun hv => hx (mem_union_left _ hv)),
        hH x (fun hh => hx (mem_union_right _ hh))⟩)⟩
    · exact ⟨∅, Or.inl hm⟩
  choose B hB using h
  exact ⟨factors.biUnion B, fun F hF x hx => (hB F).resolve_left (fun hn => hn hF) x
    (fun h => hx (mem_biUnion.mpr ⟨F, hF, h⟩))⟩
lemma p477 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : F ≠ 0) (hD : pderiv 1 F = 0) :
    (gridHits cut F).card ≤ F.totalDegree * r := by
  have hderiv : (bivariate F).derivative = 0 := by
    have he := Polynomial.Bivariate.pderiv_one_equivMvPolynomial (bivariate F)
    change pderiv 1 (p27.symm (bivariate F)) =
      p27.symm (bivariate F).derivative at he
    rw [p27.symm_apply_apply, hD] at he
    exact p27.symm.injective (he.symm.trans (map_zero _).symm)
  let f := (bivariate F).coeff 0
  have he : bivariate F = Polynomial.C f := Polynomial.eq_C_of_derivative_eq_zero hderiv
  have hf : f ≠ 0 := by
    intro h
    have hz : bivariate F = 0 := by simpa [h] using he
    exact hF (p27.injective (hz.trans (map_zero _).symm))
  have hhit (i : Cell r) (hi : i ∈ gridHits cut F) :
      ∃ p ∈ p33 (gridLower cut i) (gridUpper cut i), f.IsRoot p.1 := by
    obtain ⟨p, hp, hz⟩ := (mem_filter.mp hi).2
    refine ⟨p, hp, ?_⟩
    change f.eval p.1 = 0
    rw [← Polynomial.evalEval_C _ p.2, ← he, p46]
    exact hz
  choose p hp hz using hhit
  let witness (i : gridHits cut F) : ℝ × Fin r := ((p i.val i.property).1, i.val.2)
  have hw : (gridHits cut F).card ≤ (f.roots.toFinset ×ˢ (univ : Finset (Fin r))).card := by
    rw [← Fintype.card_coe, ← card_univ]
    apply card_le_card_of_injOn witness
    · intro i _
      exact mem_product.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr
        (hz i.val i.property)), mem_univ _⟩
    · intro i _ j _ hij
      have hx := congrArg Prod.fst hij
      have hy := congrArg Prod.snd hij
      apply Subtype.ext
      exact Prod.ext (p147 hcut (hp i.val i.property).1
        (hx.symm ▸ (hp j.val j.property).1)) hy
  rw [card_product, card_fin] at hw
  exact hw.trans (Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' _).trans (p62 F 0))))
lemma p476 {r : ℕ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (F : RealPoly) (hF : Irreducible F) (hD : pderiv 1 F ≠ 0)
    (hX : ∀ x ∈ gridCuts cut, (bivariate F).map (Polynomial.evalRingHom x) ≠ 0)
    (hY : ∀ x ∈ gridCuts cut,
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (gridHits cut F).card ≤ 4 * F.totalDegree * (2 * (r + 1)) + 2 * F.totalDegree ^ 2 := by
  have h := p363 (ι := gridHits cut F)
    F hF hD (gridCuts cut) (gridCuts cut)
    (fun i => gridLower cut i.val) (fun i => gridUpper cut i.val) hX hY
    (fun i => ⟨mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _),
      mem_image_of_mem _ (mem_univ _), mem_image_of_mem _ (mem_univ _)⟩)
    (p474 hcut _)
    (fun hi hj => Subtype.ext (p277 hcut hi hj))
    (fun i => by
      obtain ⟨p, hp, hz⟩ := (mem_filter.mp i.property).2
      refine ⟨p, ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩, ?_⟩
      exact (p46 F _ _).trans hz)
  rw [Fintype.card_coe] at h
  have hc : (gridCuts cut).card ≤ r + 1 := card_image_le.trans (by simp)
  exact h.trans (by gcongr; omega)
lemma p475 {r s K : ℕ} {cut : Fin (r + 1) → ℝ}
    (hs : 1 ≤ s) (hrs : r ≤ s) (hcut : StrictMono cut)
    (factors : Finset RealPoly) (hirr : ∀ F ∈ factors, Irreducible F)
    (hdeg : ∑ F ∈ factors, F.totalDegree ≤ K)
    (hgood : ∀ F ∈ factors, ∀ x ∈ gridCuts cut,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (factors.biUnion (gridHits cut)).card ≤ (16 + 2 * K) * K * s := by
  have hfactor (F : RealPoly) (hF : F ∈ factors) :
      (gridHits cut F).card ≤ (16 + 2 * K) * F.totalDegree * s := by
    let d := F.totalDegree
    have hd : d ≤ K := (single_le_sum (f := totalDegree) (fun _ _ => Nat.zero_le _) hF).trans hdeg
    by_cases hD : pderiv 1 F = 0
    · calc
        _ ≤ d * r := p477 hcut F (hirr F hF).ne_zero hD
        _ ≤ d * s := Nat.mul_le_mul_left _ hrs
        _ ≤ _ := by
          have h := Nat.mul_le_mul_right (d * s) (show 1 ≤ 16 + 2 * K by omega)
          simpa only [one_mul, Nat.mul_assoc] using h
    · have hhit := p476 hcut F (hirr F hF) hD
        (fun x hx => (hgood F hF x hx).1) (fun x hx => (hgood F hF x hx).2)
      have hcuts : 2 * (r + 1) ≤ 4 * s := by omega
      have hsq : d ^ 2 ≤ K * d := by
        rw [pow_two]
        exact Nat.mul_le_mul_right _ hd
      calc
        _ ≤ 4 * d * (2 * (r + 1)) + 2 * d ^ 2 := hhit
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) := by gcongr
        _ ≤ 4 * d * (4 * s) + 2 * (K * d) * s := by
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hs) _
        _ = _ := by ring
  calc
    _ ≤ ∑ F ∈ factors, (gridHits cut F).card := card_biUnion_le
    _ ≤ ∑ F ∈ factors, (16 + 2 * K) * F.totalDegree * s := sum_le_sum hfactor
    _ = (16 + 2 * K) * (∑ F ∈ factors, F.totalDegree) * s := by rw [mul_sum, sum_mul]
    _ ≤ _ := by gcongr
lemma p448 (I : Finset Pair) (row : Pair → Finset Pair) (K : ℕ)
    (hcover : ∀ b ∈ I, ∃ P : PlanePoly, P ≠ 0 ∧ P.totalDegree ≤ K ∧
      ∀ p ∈ row b, eval2 P (p3 p) = 0) :
    ∃ factors : Pair → Finset RealPoly, ∀ b ∈ I,
      (∀ F ∈ factors b, Irreducible F) ∧
      (∑ F ∈ factors b, F.totalDegree) ≤ K ∧
      ∀ p ∈ row b, ∃ F ∈ factors b, realEval F p = 0 := by
  have h (b : Pair) : ∃ factors : Finset RealPoly, b ∉ I ∨ (
      (∀ F ∈ factors, Irreducible F) ∧
      (∑ F ∈ factors, F.totalDegree) ≤ K ∧
      ∀ p ∈ row b, ∃ F ∈ factors, realEval F p = 0) := by
    by_cases hb : b ∈ I
    · obtain ⟨P, hP, hK, hp⟩ := hcover b hb
      obtain ⟨F, hF, hdeg, hreal⟩ := p443 P hP
      obtain ⟨factors, hirr, hsum, hzero⟩ := p428 F hF
      exact ⟨factors, Or.inr ⟨hirr, hsum.trans (hdeg.trans hK),
        fun p hp' => hzero p (hreal p (hp p hp'))⟩⟩
    · exact ⟨∅, Or.inl hb⟩
  choose factors hf using h
  exact ⟨factors, fun b hb => (hf b).resolve_left (fun hn => hn hb)⟩
def gridPoints {r : ℕ} (C : Finset ℝ) (cut : Fin (r + 1) → ℝ) (i : Cell r) :
  Finset Pair := gridBucket C cut i.1 ×ˢ gridBucket C cut i.2
lemma p136 {r : ℕ} {C : Finset ℝ} {cut : Fin (r + 1) → ℝ}
    {i : Cell r} {p : Pair} :
    p ∈ gridPoints C cut i ↔
      p ∈ C ×ˢ C ∧ p ∈ p33 (gridLower cut i) (gridUpper cut i) := by
  simp only [gridPoints, gridBucket, mem_product, mem_filter, p33,
    Set.mem_prod, gridLower, gridUpper]
  tauto
lemma p479 {r : ℕ} {C : Finset ℝ} {cut : Fin (r + 1) → ℝ}
    (hcut : StrictMono cut) (hcover : ∀ x ∈ C, ∃ i, x ∈ gridBucket C cut i)
    (p : Pair) (hp : p ∈ C ×ˢ C) : ∃! i, p ∈ gridPoints C cut i := by
  obtain ⟨i, hi⟩ := hcover p.1 (mem_product.mp hp).1
  obtain ⟨j, hj⟩ := hcover p.2 (mem_product.mp hp).2
  have hm : p ∈ gridPoints C cut (i, j) := mem_product.mpr ⟨hi, hj⟩
  exact ⟨(i, j), hm, fun k hk =>
    p277 hcut (p136.mp hk).2 (p136.mp hm).2⟩
def p50 {ι : Type*} (points : ι → Finset Pair) (row : Pair → Finset Pair)
  (i : ι) (b : Pair) : Finset Pair := (row b).filter (· ∈ points i)
def activeRows {ι : Type*} (I : Finset Pair) (points : ι → Finset Pair)
    (row : Pair → Finset Pair) (i : ι) : Finset Pair :=
  I.filter fun b => (p50 points row i b).Nonempty
lemma p334 {ι : Type*} [Fintype ι] (I : Finset Pair)
    (points : ι → Finset Pair) (row : Pair → Finset Pair) :
    ∑ i, (activeRows I points row i).card =
      ∑ b ∈ I, (univ.filter fun i => (p50 points row i b).Nonempty).card := by
  simp only [activeRows, card_eq_sum_ones, sum_filter]
  exact sum_comm
lemma p551 {ι : Type*} [Fintype ι] (I P : Finset Pair)
    (points : ι → Finset Pair) (row : Pair → Finset Pair)
    (hrow : ∀ b ∈ I, row b ⊆ P) (hpart : ∀ p ∈ P, ∃! i, p ∈ points i) :
    (∑ i, incidences (activeRows I points row i) (p50 points row i)) =
      incidences I row := by
  have hlocal (i : ι) : incidences (activeRows I points row i) (p50 points row i) =
      ∑ b ∈ I, (p50 points row i b).card := by
    unfold incidences activeRows
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split_ifs with h
    · rfl
    · exact (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)).symm
  simp only [hlocal]
  rw [sum_comm]
  unfold incidences
  refine sum_congr rfl fun b hb => ?_
  have hunion : univ.biUnion (fun i => p50 points row i b) = row b := by
    ext p
    constructor
    · rintro hp
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
      exact (mem_filter.mp hi).1
    · intro hp
      obtain ⟨i, hi, _⟩ := hpart p (hrow b hb hp)
      exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hp, hi⟩⟩
  have hdisj : ((univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i => p50 points row i b) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun p hp hq => hij ?_
    obtain ⟨_, _, hu⟩ := hpart p (hrow b hb (mem_filter.mp hp).1)
    exact (hu i (mem_filter.mp hp).2).trans (hu j (mem_filter.mp hq).2).symm
  rw [← card_biUnion hdisj, hunion]
lemma p333 {r s K : ℕ} {cut : Fin (r + 1) → ℝ}
    (hs : 1 ≤ s) (hrs : r ≤ s) (hcut : StrictMono cut)
    (I : Finset Pair) (C : Finset ℝ) (row : Pair → Finset Pair)
    (factors : Pair → Finset RealPoly)
    (hirr : ∀ b ∈ I, ∀ F ∈ factors b, Irreducible F)
    (hdeg : ∀ b ∈ I, (∑ F ∈ factors b, F.totalDegree) ≤ K)
    (hcover : ∀ b ∈ I, ∀ p ∈ row b, ∃ F ∈ factors b, realEval F p = 0)
    (hgood : ∀ b ∈ I, ∀ F ∈ factors b, ∀ x ∈ gridCuts cut,
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0) :
    (∑ i, (activeRows I (gridPoints C cut) row i).card) ≤ (16 + 2 * K) * K * s * I.card := by
  rw [p334]
  calc
    _ ≤ ∑ _b ∈ I, (16 + 2 * K) * K * s := by
      refine sum_le_sum fun b hb => le_trans (card_le_card ?_)
        (p475 hs hrs hcut _ (hirr b hb) (hdeg b hb) (hgood b hb))
      intro i hi
      obtain ⟨p, hp⟩ := (mem_filter.mp hi).2
      obtain ⟨F, hF, hzero⟩ := hcover b hb p (mem_filter.mp hp).1
      exact mem_biUnion.mpr ⟨F, hF, mem_filter.mpr ⟨mem_univ _,
        p, (p136.mp (mem_filter.mp hp).2).2, hzero⟩⟩
    _ = _ := by simp [Nat.mul_comm]
lemma p366 {ι : Type*} (I P : Finset Pair) (points : ι → Finset Pair)
    (row : Pair → Finset Pair) (i : ι) (a μ : ℕ) (hpoints : points i ⊆ P)
    (hcodeg : p85 I P row a μ) :
    (incidences (activeRows I points row i) (p50 points row i) : ℝ) ≤
      (a : ℝ) * (activeRows I points row i).card +
        Real.sqrt μ * (points i).card * Real.sqrt (activeRows I points row i).card := by
  obtain ⟨bad, hbad, hgood⟩ := hcodeg
  let Q := activeRows I points row i
  let R := p50 points row i
  have hrow (b : Pair) (_ : b ∈ Q) : R b ⊆ points i :=
    fun _ hp => (mem_filter.mp hp).2
  have hm := p507 (points i) Q R bad μ a hrow
    (fun p hp => hbad p (hpoints hp)) (by
      intro p hp q hq hne
      refine (card_le_card ?_).trans (hgood p (hpoints hp) q (hpoints hq) hne)
      intro b hb
      rw [Finset.filter_congr_decidable Q (fun c => p ∈ R c ∧ q ∈ R c) _] at hb
      obtain ⟨hbQ, hpR, hqR⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp hbQ).1, (mem_filter.mp hpR).1, (mem_filter.mp hqR).1⟩)
  have hmR : (∑ b ∈ Q, ((R b).card : ℝ) ^ 2) ≤
      (a : ℝ) * (∑ b ∈ Q, ((R b).card : ℝ)) + (μ : ℝ) * ((points i).card : ℝ) ^ 2 := by
    exact_mod_cast hm
  calc
    (incidences Q R : ℝ) ≤
        (a : ℝ) * Q.card + Real.sqrt ((μ : ℝ) * ((points i).card : ℝ) ^ 2 * Q.card) := by
      simpa only [incidences, Nat.cast_sum] using
        (p365 Q (fun b => ((R b).card : ℝ)) a
          ((μ : ℝ) * ((points i).card : ℝ) ^ 2) (by positivity) (by positivity) hmR)
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ (μ : ℝ) * ((points i).card : ℝ) ^ 2),
        Real.sqrt_mul (by positivity : 0 ≤ (μ : ℝ)), Real.sqrt_sq (by positivity)]
lemma p480 (μ L n s : ℝ) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hn : 0 ≤ n) (hs : 0 < s) :
    Real.sqrt μ * (2 * n / s) ^ 2 * Real.sqrt (s ^ 2 * (L * s * n ^ 2)) =
      4 * Real.sqrt (μ * L) * n ^ 3 / Real.sqrt s := by
  rw [Real.sqrt_mul hμ, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le,
    Real.sqrt_mul (mul_nonneg hL hs.le), Real.sqrt_mul hL, Real.sqrt_sq hn]
  have hsqrt := Real.sqrt_pos.2 hs
  have hratio : Real.sqrt s / s = 1 / Real.sqrt s := by
    apply (div_eq_div_iff hs.ne' hsqrt.ne').mpr
    rw [one_mul, ← pow_two, Real.sq_sqrt hs.le]
  calc
    _ = (4 * (Real.sqrt μ * Real.sqrt L) * n ^ 3) * (Real.sqrt s / s) := by
      field_simp
      ring
    _ = _ := by rw [hratio, div_eq_mul_inv, div_eq_mul_inv, one_mul]
lemma grid_count {ι : Type*} [Fintype ι] {n s L a μ : ℕ} (hs : 1 ≤ s)
    (I P : Finset Pair) (points : ι → Finset Pair) (row : Pair → Finset Pair)
    (hrow : ∀ b ∈ I, row b ⊆ P) (hpoints : ∀ i, points i ⊆ P)
    (hpart : ∀ p ∈ P, ∃! i, p ∈ points i)
    (hcodeg : p85 I P row a μ)
    (hsize : Fintype.card ι ≤ s ^ 2)
    (hcap : ∀ i, ((points i).card : ℝ) ≤ (2 * (n : ℝ) / s) ^ 2)
    (hactive : ∑ i, (activeRows I points row i).card ≤ L * s * n ^ 2) :
    (incidences I row : ℝ) ≤
      ((a : ℝ) * L) * s * (n : ℝ) ^ 2 + (4 * Real.sqrt ((μ : ℝ) * L)) * (n : ℝ) ^ 3 / Real.sqrt s := by
  let q (i : ι) : ℝ := (activeRows I points row i).card
  let m (i : ι) : ℝ := incidences (activeRows I points row i) (p50 points row i)
  let b := Real.sqrt μ * (2 * (n : ℝ) / s) ^ 2
  have hcell (i : ι) : m i ≤ (a : ℝ) * q i + b * Real.sqrt (q i) := by
    refine (p366 I P points row i a μ (hpoints i) hcodeg).trans ?_
    exact add_le_add (le_refl ((a : ℝ) * q i)) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcap i) (Real.sqrt_nonneg (μ : ℝ))) (Real.sqrt_nonneg (q i)))
  have hsum : (∑ i, m i) = (incidences I row : ℝ) := by
    dsimp only [m]
    exact_mod_cast (p551 I P points row hrow hpart)
  have hq : (∑ i, q i) ≤ (L : ℝ) * s * (n : ℝ) ^ 2 := by
    dsimp only [q]
    exact_mod_cast hactive
  have hc : (((univ : Finset ι).card : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 := by
    exact_mod_cast (show (univ : Finset ι).card ≤ s ^ 2 by simpa using hsize)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s from hs)
  calc
    (incidences I row : ℝ) ≤
        (a : ℝ) * (∑ i, q i) +
          b * Real.sqrt (((univ : Finset ι).card : ℝ) * ∑ i, q i) := by
      rw [← hsum]
      exact p478 univ m q a b (fun _ _ => by dsimp [q]; positivity)
        (by dsimp [b]; positivity) (fun i _ => hcell i)
    _ ≤ (a : ℝ) * ((L : ℝ) * s * (n : ℝ) ^ 2) +
        b * Real.sqrt ((s : ℝ) ^ 2 * ((L : ℝ) * s * (n : ℝ) ^ 2)) := by
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hqn : 0 ≤ ∑ i, q i := sum_nonneg fun _ _ => Nat.cast_nonneg _
      exact add_le_add (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (mul_le_mul hc hq hqn (sq_nonneg _))) hb)
    _ = _ := by
      rw [show (a : ℝ) * ((L : ℝ) * s * (n : ℝ) ^ 2) =
        ((a : ℝ) * L) * s * (n : ℝ) ^ 2 by ring]
      unfold b
      rw [p480 _ _ _ _ (by positivity) (by positivity) (by positivity) hsR]
theorem proof : H3Campaign.p109 := by
  unfold p109
  intro K a μ
  let L := (16 + 2 * K) * K
  refine ⟨(a : ℝ) * L, 4 * Real.sqrt ((μ : ℝ) * L), by positivity, by positivity, ?_⟩
  intro n s B C I row hs hsn hB hC hI hrow hcover hcodeg
  rcases C.eq_empty_or_nonempty with hCempty | hCnonempty
  · have hz : incidences I row = 0 := by
      unfold incidences
      refine sum_eq_zero fun b hb => card_eq_zero.mpr ?_
      exact subset_empty.mp (by simpa [hCempty] using hrow b hb)
    rw [hz, Nat.cast_zero]
    positivity
  obtain ⟨w, hw, hwn, hws⟩ := p341 hs hsn
  obtain ⟨factors, hfactors⟩ := p448 I row K hcover
  obtain ⟨bad, hbad⟩ := p421 (I.biUnion factors) (by
    intro F hF
    obtain ⟨b, hb, hF⟩ := mem_biUnion.mp hF
    exact (hfactors b hb).1 F hF)
  obtain ⟨r, cut, hrs, hcut, hnotbad, hbucket, hbucketCover⟩ :=
    p422 (s := s) hw C bad hCnonempty (by
      rw [Nat.mul_comm s w]
      exact hC.trans hwn)
  have hcuts (b : Pair) (hb : b ∈ I) (F : RealPoly) (hF : F ∈ factors b)
      (x : ℝ) (hx : x ∈ gridCuts cut) :
      (bivariate F).map (Polynomial.evalRingHom x) ≠ 0 ∧
      (Polynomial.Bivariate.swap (bivariate F)).map (Polynomial.evalRingHom x) ≠ 0 := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hbad F (mem_biUnion.mpr ⟨b, hb, hF⟩) (cut i) (hnotbad i)
  have hactive := p333 hs hrs hcut I C row factors
    (fun b hb => (hfactors b hb).1) (fun b hb => (hfactors b hb).2.1)
    (fun b hb => (hfactors b hb).2.2) hcuts
  have hIcard : I.card ≤ n ^ 2 :=
    (card_le_card hI).trans (by simpa only [card_product, pow_two] using Nat.mul_le_mul hB hB)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast (show 0 < s from hs)
  have hwidth : (w : ℝ) ≤ 2 * (n : ℝ) / s := by
    apply (le_div_iff₀ hsR).mpr
    exact_mod_cast hws
  refine grid_count hs I (C ×ˢ C) (gridPoints C cut) row hrow
    (fun _ _ hp => (p136.mp hp).1) (p479 hcut hbucketCover)
    hcodeg (by simpa [Cell, pow_two] using Nat.mul_le_mul hrs hrs) ?_
    (hactive.trans (Nat.mul_le_mul_left (L * s) hIcard))
  intro i
  rw [gridPoints, card_product, Nat.cast_mul]
  calc
    _ ≤ (w : ℝ) * w := mul_le_mul (Nat.cast_le.mpr (hbucket i.1))
      (Nat.cast_le.mpr (hbucket i.2)) (by positivity) (by positivity)
    _ ≤ _ := by rw [← pow_two]; gcongr
end
end H3Campaign.T08
theorem p4 : H3ElekesSzabo.H3Real :=
  H3Campaign.assembly
    ⟨H3Campaign.T01.proof, H3Campaign.T02.proof, H3Campaign.T03.proof, H3Campaign.T04.proof,
      H3Campaign.T05.proof, H3Campaign.T06.proof, H3Campaign.T07.proof, H3Campaign.T08.proof⟩
namespace A4RealSplit
def H1 : Prop :=
  ∀ (F : MvPolynomial (Fin 2) ℝ), Irreducible F →
    ¬ Irreducible (MvPolynomial.map Complex.ofRealHom F) →
    ∃ C : Finset (MvPolynomial (Fin 2) ℂ), C.card ≤ 2 * F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree) ∧
      ∀ p : EuclideanSpace ℝ (Fin 2), MvPolynomial.eval (fun i => p i) F = 0 →
        ∃ G ∈ C, ∃ H ∈ C, ¬ Associated G H ∧ G.totalDegree = H.totalDegree ∧
          MvPolynomial.eval (fun i => (p i : ℂ)) G = 0 ∧ MvPolynomial.eval (fun i => (p i : ℂ)) H = 0
def H2 : Prop :=
  ∀ (K : Type) [Field K] (G : MvPolynomial (Fin 2) K)
    (p q : Fin 2 → K) (B : Finset (Fin 2 → K)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[K, p, q] ∧ MvPolynomial.eval r G = 0) → B.card ≤ G.totalDegree
open MvPolynomial (eval) in
open scoped Classical in
abbrev p2 : Prop := H3ElekesSzabo.H3Real
open Finset
open EuclideanGeometry MvPolynomial
open scoped Classical
private lemma p7 :
    Function.Injective (fun p : ℝ² => fun i : Fin 2 => (p i : ℂ)) := by
  intro p q h
  ext i
  exact Complex.ofReal_injective (congrFun h i)
private lemma p45 {p q r : ℝ²} (hr : r ∈ line[ℝ, p, q]) :
    (fun i => (r i : ℂ)) ∈ line[ℂ, (fun i => (p i : ℂ)), (fun i => (q i : ℂ))] := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨(t : ℂ), ?_⟩
  ext i
  have hi := congrArg (fun a : ℝ² => a i) ht
  simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
    using congrArg Complex.ofReal (show t * (q i - p i) + p i = r i from by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
        PiLp.sub_apply, PiLp.smul_apply] using hi)
private lemma p117 {F : MvPolynomial (Fin 2) ℂ} (hd : F.totalDegree ≤ 1) :
    ∃ a b c : ℂ, F = C c + C a * X 0 + C b * X 1 := by
  let u : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let v : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hu : u ≠ 0 := by simp [u]
  have hv : v ≠ 0 := by simp [v]
  have huv : u ≠ v := by
    intro he
    have := DFunLike.congr_fun he 0
    simp [u, v] at this
  refine ⟨F.coeff u, F.coeff v, F.coeff 0, ?_⟩
  apply MvPolynomial.ext
  intro w
  rw [C_mul_X_eq_monomial, C_mul_X_eq_monomial]
  simp only [C_apply, coeff_add, coeff_monomial]
  change F.coeff w = (if 0 = w then F.coeff 0 else 0) +
    (if u = w then F.coeff u else 0) + (if v = w then F.coeff v else 0)
  by_cases h0 : w = 0
  · simp [h0, hu, hv]
  by_cases h1 : w = u
  · simp [h1, hu.symm, huv.symm]
  by_cases h2 : w = v
  · simp [h2, hv.symm, huv]
  simp only [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2), add_zero]
  by_contra hne
  have he := (le_totalDegree (mem_support_iff.mpr hne)).trans hd
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at he
  have hcases : (w 0 = 0 ∧ w 1 = 0) ∨ (w 0 = 1 ∧ w 1 = 0) ∨ (w 0 = 0 ∧ w 1 = 1) := by omega
  rcases hcases with h | h | h
  · apply h0
    ext i
    fin_cases i <;> simp [h]
  · apply h1
    ext i
    fin_cases i <;> simp [u, h]
  · apply h2
    ext i
    fin_cases i <;> simp [v, h]
private lemma p309 (a b c : ℝ) (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    Collinear ℝ {p : ℝ² | c + a * p 0 + b * p 1 = 0} := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  by_cases ha : a = 0
  · subst a
    by_cases hb : b = 0
    · subst b
      have hc : c ≠ 0 := by simpa using hne
      exact ⟨0, 0, fun p hp => False.elim (hc (by simpa using hp))⟩
    refine ⟨!₂[0, -c/b], !₂[1, 0], ?_⟩
    intro p hp
    have h : c + b * p 1 = 0 := by simpa using hp
    refine ⟨p 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp
      exact (eq_div_iff hb).mpr (by linarith)
  · refine ⟨!₂[-c/a, 0], !₂[-b/a, 1], ?_⟩
    intro p hp
    have h : c + a * p 0 + b * p 1 = 0 := hp
    refine ⟨p 1, ?_⟩
    ext i
    fin_cases i
    · simp
      field_simp
      linarith
    · simp
private lemma p285 {G : MvPolynomial (Fin 2) ℂ} (hG : G ≠ 0)
    (hd : G.totalDegree ≤ 1) :
    Collinear ℝ {p : ℝ² | eval (fun i => (p i : ℂ)) G = 0} := by
  obtain ⟨a, b, c, rfl⟩ := p117 hd
  have he (p : ℝ²) (hp : eval (fun i => (p i : ℂ)) (C c + C a * X 0 + C b * X 1) = 0) :
      c + a * (p 0 : ℂ) + b * (p 1 : ℂ) = 0 := by simpa using hp
  by_cases hre : a.re ≠ 0 ∨ b.re ≠ 0 ∨ c.re ≠ 0
  · apply (p309 a.re b.re c.re hre).subset
    intro p hp
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (he p hp)
  · have him : a.im ≠ 0 ∨ b.im ≠ 0 ∨ c.im ≠ 0 := by
      by_contra him
      push Not at hre him
      obtain ⟨ha, hb, hc⟩ := hre
      obtain ⟨ha', hb', hc'⟩ := him
      have hzero (z : ℂ) (h₁ : z.re = 0) (h₂ : z.im = 0) : z = 0 := by
        apply Complex.ext <;> assumption
      exact hG (by simp [hzero a ha ha', hzero b hb hb', hzero c hc hc'])
    apply (p309 a.im b.im c.im him).subset
    intro p hp
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (he p hp)
private lemma p44 (G : MvPolynomial (Fin 2) ℝ) :
    ((MvPolynomial.map Complex.ofRealHom G)).totalDegree = G.totalDegree := by
  simp only [MvPolynomial.totalDegree,
    MvPolynomial.support_map_of_injective _ (f := Complex.ofRealHom) Complex.ofReal_injective]
private lemma p69 {G : MvPolynomial (Fin 2) ℝ} {p : ℝ²}
    (h : eval (fun i => p i) G = 0) : eval ((fun i : Fin 2 => (p i : ℂ))) ((MvPolynomial.map Complex.ofRealHom G)) = 0 := by
  have hcoords : Complex.ofRealHom ∘ (fun i : Fin 2 => p i) = (fun i : Fin 2 => (p i : ℂ)) := by
    funext i
    exact Complex.ofRealHom_eq_coe (p i)
  rw [← hcoords]
  simpa only [h, map_zero] using
    (MvPolynomial.map_eval Complex.ofRealHom (fun i => p i) G).symm
private lemma p209 {G H : MvPolynomial (Fin 2) ℝ} (hH : H ≠ 0)
    (h : Associated ((MvPolynomial.map Complex.ofRealHom G)) ((MvPolynomial.map Complex.ofRealHom H))) : Associated G H := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨z, _, hz⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hz, mul_comm] at hu
  have hreal : C z.re * G = H := by
    ext m
    have hm := congrArg (fun F : MvPolynomial (Fin 2) ℂ => (F.coeff m).re) hu
    simpa [coeff_C_mul, coeff_map, Complex.mul_re] using hm
  have hn : z.re ≠ 0 := by
    intro hzero
    exact hH (by simpa [hzero] using hreal.symm)
  obtain ⟨w, hw⟩ := (isUnit_iff_ne_zero.mpr hn).map
    (C : ℝ →+* MvPolynomial (Fin 2) ℝ)
  exact ⟨w, by rw [hw, mul_comm, hreal]⟩
private lemma p32 {U V W : Finset ℝ²} {p q r : ℝ²} :
    (p, q, r) ∈ ((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])) ↔
      p ∈ U ∧ q ∈ V ∧ r ∈ W ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧ r ∈ line[ℝ, p, q] := by
  simp only [Finset.mem_filter, Finset.mem_product]
  tauto
private lemma p142 (U V W : Finset ℝ²) :
    (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ (((V ×ˢ (W ×ˢ U)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card := by
  apply Finset.card_le_card_of_injOn (fun t => (t.2.1, t.2.2, t.1))
  · rintro ⟨p, q, r⟩ ht
    obtain ⟨hp, hq, hr, hpq, hpr, hqr, hL⟩ := p32.mp ht
    have he : line[ℝ, q, r] = line[ℝ, p, q] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ..) hL hqr
    exact p32.mpr ⟨hq, hr, hp, hqr, hpq.symm, hpr.symm,
      he ▸ left_mem_affineSpan_pair ℝ p q⟩
  · rintro ⟨p, q, r⟩ _ ⟨x, y, z⟩ _ he
    simp_all
private lemma p196 {U V W : Finset ℝ²} {a b n : ℕ}
    (hU : U.card ≤ a) (hV : V.card ≤ n)
    (hW : ∀ p q : ℝ², p ≠ q → (W.filter (fun r => r ∈ line[ℝ, p, q])).card ≤ b) :
    (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ (a * b) * n := by
  have hb : (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ b * (U ×ˢ V).card := by
    apply Finset.card_le_mul_card_image_of_maps_to (f := fun t => (t.1, t.2.1))
    · rintro ⟨p, q, r⟩ ht
      obtain ⟨hp, hq, _, _, _, _, _⟩ := p32.mp ht
      exact Finset.mem_product.mpr ⟨hp, hq⟩
    · rintro ⟨p, q⟩ _
      let B := (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).filter (fun t => (t.1, t.2.1) = (p, q))
      by_cases hpq : p = q
      · have hempty : B = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          rintro ⟨x, y, z⟩ ht
          obtain ⟨hxyz, hxy⟩ := Finset.mem_filter.mp ht
          obtain ⟨_, _, _, hne, _, _, _⟩ := p32.mp hxyz
          exact hne ((congrArg Prod.fst hxy).trans (hpq.trans (congrArg Prod.snd hxy).symm))
        change B.card ≤ b
        simp [hempty]
      · refine le_trans ?_ (hW p q hpq)
        apply Finset.card_le_card_of_injOn (fun t => t.2.2)
        · rintro ⟨x, y, z⟩ ht
          obtain ⟨hxyz, hxy⟩ := Finset.mem_filter.mp ht
          obtain ⟨_, _, hz, _, _, _, hL⟩ := p32.mp hxyz
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          exact Finset.mem_filter.mpr ⟨hz, hL⟩
        · rintro ⟨x, y, z⟩ ht ⟨a, b, c⟩ hs he
          have hxy := (Finset.mem_filter.mp ht).2
          have hab := (Finset.mem_filter.mp hs).2
          have hpairs := Prod.mk.inj (hxy.trans hab.symm)
          exact Prod.ext hpairs.1 (Prod.ext hpairs.2 he)
  rw [Finset.card_product, ← mul_assoc] at hb
  rw [Nat.mul_comm b U.card] at hb
  exact hb.trans (Nat.mul_le_mul (Nat.mul_le_mul_right b hU) hV)
private lemma p226 {d n : ℕ} {ε : ℝ}
    (incidence : ∀ (G H I : MvPolynomial (Fin 2) ℂ),
      Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → 2 ≤ H.totalDegree → 2 ≤ I.totalDegree →
      G.totalDegree ≤ d → H.totalDegree ≤ d → I.totalDegree ≤ d →
      (¬ Associated G H ∨ 4 ≤ G.totalDegree) →
      ∀ (U V W : Finset (Fin 2 → ℂ)),
        U.card ≤ n → V.card ≤ n → W.card ≤ n →
        (∀ p ∈ U, eval p G = 0) → (∀ p ∈ V, eval p H = 0) →
        (∀ p ∈ W, eval p I = 0) →
        H3ElekesSzabo.RealSample U → H3ElekesSzabo.RealSample V →
        H3ElekesSzabo.RealSample W →
        (((U ×ˢ (V ×ˢ W)).filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          t.2.2 ∈ line[ℂ, t.1, t.2.1])).card : ℝ) ≤ ε * (n : ℝ) ^ 2)
    {G H I : MvPolynomial (Fin 2) ℂ}
    (gi : Irreducible G) (hi : Irreducible H)
    (ii : Irreducible I)
    (gl : 2 ≤ G.totalDegree) (gh : G.totalDegree ≤ d)
    (hl : 2 ≤ H.totalDegree) (hh : H.totalDegree ≤ d)
    (il : 2 ≤ I.totalDegree) (ih : I.totalDegree ≤ d)
    (he : ¬ Associated G H ∨ 4 ≤ G.totalDegree)
    {U V W : Finset ℝ²} (hu : U.card ≤ n) (hv : V.card ≤ n) (hw : W.card ≤ n)
    (gz : ∀ p ∈ U, eval ((fun i : Fin 2 => (p i : ℂ))) G = 0)
    (hz : ∀ p ∈ V, eval ((fun i : Fin 2 => (p i : ℂ))) H = 0)
    (iz : ∀ p ∈ W, eval ((fun i : Fin 2 => (p i : ℂ))) I = 0) :
    ((((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  have hc (T : Finset ℝ²) (hT : T.card ≤ n) : (T.image (fun p : ℝ² => fun i => (p i : ℂ))).card ≤ n :=
    Finset.card_image_le.trans hT
  have hzero {F : MvPolynomial (Fin 2) ℂ} {T : Finset ℝ²}
      (hT : ∀ p ∈ T, eval ((fun i : Fin 2 => (p i : ℂ))) F = 0) :
      ∀ z ∈ T.image (fun p : ℝ² => fun i => (p i : ℂ)), eval z F = 0 := by
    intro z hz'
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz'
    exact hT p hp
  have hb := incidence G H I gi hi ii gl hl il gh hh ih he _ _ _
    (hc U hu) (hc V hv) (hc W hw) (hzero gz) (hzero hz) (hzero iz)
    (H3ElekesSzabo.p49 U (fun (p : ℝ²) i => p i))
    (H3ElekesSzabo.p49 V (fun (p : ℝ²) i => p i))
    (H3ElekesSzabo.p49 W (fun (p : ℝ²) i => p i))
  let point := fun p : ℝ² => fun i : Fin 2 => (p i : ℂ)
  let A := ((U.image point) ×ˢ ((V.image point) ×ˢ (W.image point))).filter
    (fun t : (Fin 2 → ℂ) × (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℂ, t.1, t.2.1])
  have hcard : (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun t : ℝ² × ℝ² × ℝ² =>
      (point t.1, point t.2.1, point t.2.2))
    · rintro ⟨p, q, r⟩ ht
      obtain ⟨hp, hq, hr, hpq, hpr, hqr, hL⟩ := p32.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hr⟩⟩,
        p7.ne hpq, p7.ne hpr,
        p7.ne hqr, p45 hL⟩
    · rintro ⟨p, q, r⟩ _ ⟨x, y, z⟩ _ h
      exact Prod.ext (p7 (congrArg Prod.fst h))
        (Prod.ext (p7 (congrArg (fun t => t.2.1) h))
          (p7 (congrArg (fun t => t.2.2) h)))
  exact (by exact_mod_cast hcard : ((((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) ≤ A.card).trans hb
private lemma p146 {d n : ℕ} {ε : ℝ}
    (incidence : ∀ (G H I : MvPolynomial (Fin 2) ℂ),
      Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → 2 ≤ H.totalDegree → 2 ≤ I.totalDegree →
      G.totalDegree ≤ d → H.totalDegree ≤ d → I.totalDegree ≤ d →
      (¬ Associated G H ∨ 4 ≤ G.totalDegree) →
      ∀ (U V W : Finset (Fin 2 → ℂ)),
        U.card ≤ n → V.card ≤ n → W.card ≤ n →
        (∀ p ∈ U, eval p G = 0) → (∀ p ∈ V, eval p H = 0) →
        (∀ p ∈ W, eval p I = 0) →
        H3ElekesSzabo.RealSample U → H3ElekesSzabo.RealSample V →
        H3ElekesSzabo.RealSample W →
        (((U ×ˢ (V ×ˢ W)).filter (fun t =>
          t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
          t.2.2 ∈ line[ℂ, t.1, t.2.1])).card : ℝ) ≤ ε * (n : ℝ) ^ 2)
    {G H I : MvPolynomial (Fin 2) ℝ}
    (gi : Irreducible ((MvPolynomial.map Complex.ofRealHom G))) (hi : Irreducible ((MvPolynomial.map Complex.ofRealHom H)))
    (ii : Irreducible ((MvPolynomial.map Complex.ofRealHom I)))
    (gl : 2 ≤ G.totalDegree) (gh : G.totalDegree ≤ d)
    (hl : 2 ≤ H.totalDegree) (hh : H.totalDegree ≤ d)
    (il : 2 ≤ I.totalDegree) (ih : I.totalDegree ≤ d)
    (he : ¬ Associated ((MvPolynomial.map Complex.ofRealHom G)) ((MvPolynomial.map Complex.ofRealHom H)) ∨ 4 ≤ G.totalDegree)
    {U V W : Finset ℝ²} (hu : U.card ≤ n) (hv : V.card ≤ n) (hw : W.card ≤ n)
    (gz : ∀ p ∈ U, eval (fun i => p i) G = 0)
    (hz : ∀ p ∈ V, eval (fun i => p i) H = 0)
    (iz : ∀ p ∈ W, eval (fun i => p i) I = 0) :
    ((((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) ≤ ε * (n : ℝ) ^ 2 :=
  p226 incidence gi hi ii
    (by simpa [p44] using gl) (by simpa [p44] using gh)
    (by simpa [p44] using hl) (by simpa [p44] using hh)
    (by simpa [p44] using il) (by simpa [p44] using ih)
    (by simpa [p44] using he) hu hv hw
    (fun p hp => p69 (gz p hp)) (fun p hp => p69 (hz p hp))
    (fun p hp => p69 (iz p hp))
private lemma p376 (roots : H2)
    {G H I : MvPolynomial (Fin 2) ℝ} (gi : Irreducible ((MvPolynomial.map Complex.ofRealHom G)))
    (hd : G.totalDegree = 2) (aGH : Associated G H) (aGI : Associated G I)
    {U V W : Finset ℝ²} (gz : ∀ p ∈ U, eval (fun i => p i) G = 0)
    (hz : ∀ p ∈ V, eval (fun i => p i) H = 0)
    (iz : ∀ p ∈ W, eval (fun i => p i) I = 0) : ((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨p, q, r⟩ ht
  obtain ⟨hp, hq, hr, hpq, hpr, hqr, hL⟩ := p32.mp ht
  let B : Finset (Fin 2 → ℂ) := {(fun i : Fin 2 => (p i : ℂ)), (fun i : Fin 2 => (q i : ℂ)), (fun i : Fin 2 => (r i : ℂ))}
  have hpq' := p7.ne hpq
  have hpr' := p7.ne hpr
  have hqr' := p7.ne hqr
  have hcard : B.card = 3 := by
    dsimp [B]
    rw [card_insert_of_notMem (by simp [hpq', hpr']), card_insert_of_notMem (by simp [hqr'])]
    simp
  have hrG := roots ℂ ((MvPolynomial.map Complex.ofRealHom G)) ((fun i : Fin 2 => (p i : ℂ))) ((fun i : Fin 2 => (q i : ℂ))) B gi
    (by simp [p44, hd]) hpq' (by
      intro z hzB
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hzB
      rcases hzB with rfl | rfl | rfl
      · exact ⟨left_mem_affineSpan_pair .., p69 (gz p hp)⟩
      · exact ⟨right_mem_affineSpan_pair .., p69
        (((aGH.map (eval (fun i => q i))).eq_zero_iff).mpr (hz q hq))⟩
      · exact ⟨p45 hL, p69
        (((aGI.map (eval (fun i => r i))).eq_zero_iff).mpr (iz r hr))⟩)
  rw [hcard, p44, hd] at hrG
  omega
private lemma p311 (roots : H2) {G : MvPolynomial (Fin 2) ℝ}
    (hi : Irreducible G) (hd : 2 ≤ G.totalDegree) {T : Finset ℝ²}
    (hz : ∀ r ∈ T, eval (fun i => r i) G = 0) (p q : ℝ²) (hpq : p ≠ q) :
    (T.filter fun r => r ∈ line[ℝ, p, q]).card ≤ G.totalDegree := by
  let e := (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.toAffineEquiv
  let B := T.filter fun r => r ∈ line[ℝ, p, q]
  rw [← show (B.image e).card = B.card from Finset.card_image_of_injective _ e.injective]
  refine roots ℝ G (e p) (e q) (B.image e) hi hd (e.injective.ne hpq) ?_
  intro z hzB
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hzB
  obtain ⟨hrT, hrL⟩ := Finset.mem_filter.mp hr
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hrL
  refine ⟨mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩, hz r hrT⟩
  rw [← e.apply_lineMap]
  exact congrArg e ht
private lemma p493 (roots : H2) {F : MvPolynomial (Fin 2) ℝ}
    (hi : Irreducible F) (hd : 2 ≤ F.totalDegree) {T : Finset ℝ²}
    (hz : ∀ p ∈ T, eval (fun i => p i) F = 0)
    {G : MvPolynomial (Fin 2) ℂ} (hg : G ≠ 0) (hl : G.totalDegree ≤ 1) :
    (T.filter fun p => eval (fun i => (p i : ℂ)) G = 0).card ≤ F.totalDegree := by
  let B := T.filter fun p => eval (fun i => (p i : ℂ)) G = 0
  by_cases hB : B.card ≤ 1
  · exact hB.trans (by omega)
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp (Nat.lt_of_not_ge hB)
  have hline (r : ℝ²) (hr : r ∈ B) : r ∈ line[ℝ, p, q] :=
    (p285 hg hl).mem_affineSpan_of_mem_of_ne
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hr).2 hne
  refine (Finset.card_le_card ?_).trans (p311 roots hi hd hz p q hne)
  exact fun r hr => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1, hline r hr⟩
private lemma p192 (cover : H1) (roots : H2) {d : ℕ}
    {F : MvPolynomial (Fin 2) ℝ} (hi : Irreducible F)
    (hl : 2 ≤ F.totalDegree) (hh : F.totalDegree ≤ d)
    (T : Finset ℝ²) (hz : ∀ p ∈ T, eval (fun i => p i) F = 0) :
    ∃ (E : Finset ℝ²) (C : Finset (MvPolynomial (Fin 2) ℂ)),
      E.card ≤ (2 * d) * d ∧ C.card ≤ 2 * d ∧
      (∀ G ∈ C, Irreducible G ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ d) ∧
      ∀ p ∈ T, p ∉ E → ∀ J : MvPolynomial (Fin 2) ℂ,
        ∃ G ∈ C, eval (fun i => (p i : ℂ)) G = 0 ∧
          (¬ Irreducible ((MvPolynomial.map Complex.ofRealHom F)) → ¬ Associated G J) := by
  by_cases ha : Irreducible ((MvPolynomial.map Complex.ofRealHom F))
  · refine ⟨∅, {(MvPolynomial.map Complex.ofRealHom F)}, by simp, ?_, ?_, ?_⟩
    · simp only [Finset.card_singleton]
      omega
    · intro G hG
      obtain rfl := Finset.mem_singleton.mp hG
      exact ⟨ha, by rwa [p44], by rwa [p44]⟩
    · intro p hp _ J
      exact ⟨_, Finset.mem_singleton_self _, p69 (hz p hp), fun h => (h ha).elim⟩
  obtain ⟨C, hC, hdeg, hPair⟩ := cover F hi ha
  let L := C.filter fun G => G.totalDegree ≤ 1
  let trace (G : MvPolynomial (Fin 2) ℂ) :=
    T.filter fun p => eval (fun i => (p i : ℂ)) G = 0
  let E := L.biUnion trace
  let D := C.filter fun G => 2 ≤ G.totalDegree
  have hCd : C.card ≤ 2 * d := hC.trans (Nat.mul_le_mul_left 2 hh)
  refine ⟨E, D, ?_, (Finset.card_filter_le _ _).trans hCd, ?_, ?_⟩
  · calc
      E.card ≤ ∑ G ∈ L, (trace G).card := Finset.card_biUnion_le
      _ ≤ ∑ _G ∈ L, d := Finset.sum_le_sum fun G hG => by
        obtain ⟨hG, hlow⟩ := Finset.mem_filter.mp hG
        exact (p493 roots hi hl hz (hdeg G hG).1.ne_zero hlow).trans hh
      _ = L.card * d := by simp
      _ ≤ (2 * d) * d := Nat.mul_le_mul_right d ((Finset.card_filter_le _ _).trans hCd)
  · intro G hG
    obtain ⟨hG, hlow⟩ := Finset.mem_filter.mp hG
    exact ⟨(hdeg G hG).1, hlow, (hdeg G hG).2.2.trans hh⟩
  · intro p hp he J
    obtain ⟨G, hG, H, hH, hne, hdGH, hzG, hzH⟩ := hPair p (hz p hp)
    have hlow : 2 ≤ G.totalDegree := by
      by_contra! h
      exact he (Finset.mem_biUnion.mpr
        ⟨G, Finset.mem_filter.mpr ⟨hG, by omega⟩, Finset.mem_filter.mpr ⟨hp, hzG⟩⟩)
    by_cases hGJ : Associated G J
    · exact ⟨H, Finset.mem_filter.mpr ⟨hH, hdGH ▸ hlow⟩, hzH,
        fun _ hHJ => hne (hGJ.trans hHJ.symm)⟩
    · exact ⟨G, Finset.mem_filter.mpr ⟨hG, hlow⟩, hzG, fun _ => hGJ⟩
private lemma p548 (cover : H1) (roots : H2) (incidence : p2)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      ∀ G H I : MvPolynomial (Fin 2) ℝ, Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → G.totalDegree ≤ d →
      2 ≤ H.totalDegree → H.totalDegree ≤ d →
      2 ≤ I.totalDegree → I.totalDegree ≤ d →
      ¬ Irreducible ((MvPolynomial.map Complex.ofRealHom G)) →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
      (∀ p ∈ U, eval (fun i => p i) G = 0) →
      (∀ p ∈ V, eval (fun i => p i) H = 0) →
      (∀ p ∈ W, eval (fun i => p i) I = 0) →
      ((((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  let η : ℝ := ε / (2 * ((2 * (d : ℝ)) ^ 3 + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨N, hN⟩ := incidence d η hη
  let m : ℕ := (2 * d) * d * d
  obtain ⟨K, hK⟩ := exists_nat_gt (6 * (m : ℝ) / ε)
  refine ⟨max N K, ?_⟩
  intro n hn G H I gi hi ii gl gh hl hh il ih hsplit U V W hu hv hw gz hz iz
  obtain ⟨E, A, hE, hA, hdegA, ha⟩ := p192 cover roots gi gl gh U gz
  obtain ⟨F, B, hF, hB, hdegB, hb⟩ := p192 cover roots hi hl hh V hz
  obtain ⟨J, C, hJ, hC, hdegC, hc⟩ := p192 cover roots ii il ih W iz
  have fibers {P : MvPolynomial (Fin 2) ℝ} (hP : Irreducible P)
      (hlP : 2 ≤ P.totalDegree) (hhP : P.totalDegree ≤ d) {T : Finset ℝ²}
      (hzP : ∀ p ∈ T, eval (fun i => p i) P = 0) :
      ∀ p q : ℝ², p ≠ q → (T.filter fun r => r ∈ line[ℝ, p, q]).card ≤ d :=
    fun p q hpq => (p311 roots hP hlP hzP p q hpq).trans hhP
  have he : (((E ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ m * n :=
    p196 hE hv (fibers ii il ih iz)
  have hf : (((U ×ˢ (F ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ m * n :=
    (p142 U F W).trans (p196 hF hw (fibers gi gl gh gz))
  have hj : (((U ×ˢ (V ×ˢ J)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ m * n :=
    (p142 U V J).trans ((p142 V J U).trans
      (p196 hJ hu (fibers hi hl hh hz)))
  let patterns := (A ×ˢ (B ×ˢ C)).filter fun t => ¬ Associated t.1 t.2.1
  let S (T : Finset ℝ²) (P : MvPolynomial (Fin 2) ℂ) :=
    T.filter fun p => eval (fun i => (p i : ℂ)) P = 0
  let pieces (t : MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ × MvPolynomial (Fin 2) ℂ) :=
    (((S U t.1) ×ˢ ((S V t.2.1) ×ˢ (S W t.2.2))).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))
  let good := patterns.biUnion pieces
  have sub : ((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])) ⊆ ((((E ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])) ∪ ((U ×ˢ (F ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))) ∪ ((U ×ˢ (V ×ˢ J)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))) ∪ good := by
    rintro ⟨p, q, r⟩ ht
    obtain ⟨hp, hq, hr, hpq, hpr, hqr, hL⟩ := p32.mp ht
    by_cases hpE : p ∈ E
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (p32.mpr ⟨hpE, hq, hr, hpq, hpr, hqr, hL⟩)))
    by_cases hqF : q ∈ F
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (p32.mpr ⟨hp, hqF, hr, hpq, hpr, hqr, hL⟩)))
    by_cases hrJ : r ∈ J
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (p32.mpr ⟨hp, hq, hrJ, hpq, hpr, hqr, hL⟩))
    obtain ⟨Q, hQ, hqz, _⟩ := hb q hq hqF 0
    obtain ⟨P, hP, hpz, hPQ⟩ := ha p hp hpE Q
    obtain ⟨R, hR, hrz, _⟩ := hc r hr hrJ 0
    apply Finset.mem_union_right _
    refine Finset.mem_biUnion.mpr ⟨(P, Q, R), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hP, Finset.mem_product.mpr ⟨hQ, hR⟩⟩, hPQ hsplit⟩
    · exact p32.mpr ⟨Finset.mem_filter.mpr ⟨hp, hpz⟩, Finset.mem_filter.mpr ⟨hq, hqz⟩,
        Finset.mem_filter.mpr ⟨hr, hrz⟩, hpq, hpr, hqr, hL⟩
  have hpieces (t) (ht : t ∈ patterns) : ((pieces t).card : ℝ) ≤ η * (n : ℝ) ^ 2 := by
    obtain ⟨ht, hne⟩ := Finset.mem_filter.mp ht
    obtain ⟨hp, hq, hr⟩ := (Finset.mem_product.mp ht).imp_right Finset.mem_product.mp
    obtain ⟨hpi, hpl, hph⟩ := hdegA _ hp
    obtain ⟨hqi, hql, hqh⟩ := hdegB _ hq
    obtain ⟨hri, hrl, hrh⟩ := hdegC _ hr
    exact p226 (hN n ((le_max_left N K).trans hn)) hpi hqi hri
      hpl hph hql hqh hrl hrh (Or.inl hne)
      ((Finset.card_filter_le _ _).trans hu) ((Finset.card_filter_le _ _).trans hv)
      ((Finset.card_filter_le _ _).trans hw)
      (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
      (fun _ h => (Finset.mem_filter.mp h).2)
  have hpatt : patterns.card ≤ (2 * d)^3 := by
    refine (Finset.card_filter_le _ _).trans ?_
    simpa [Finset.card_product, pow_succ, Nat.mul_assoc] using Nat.mul_le_mul hA (Nat.mul_le_mul hB hC)
  have hg : (good.card : ℝ) ≤ (2 * (d : ℝ))^3 * (η * (n : ℝ)^2) := by
    calc
      _ ≤ ∑ t ∈ patterns, ((pieces t).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ patterns, η * (n : ℝ)^2 := Finset.sum_le_sum hpieces
      _ = (patterns.card : ℝ) * (η * (n : ℝ)^2) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hpatt) (by positivity)
  have hηd : (2 * (d : ℝ))^3 * η ≤ ε / 2 := by
    have heq : 2 * ((2 * (d : ℝ))^3 + 1) * η = ε := by
      dsimp [η]
      field_simp
    nlinarith [hη.le]
  have hg' : (good.card : ℝ) ≤ (ε / 2) * (n : ℝ)^2 := by
    rw [← mul_assoc] at hg
    exact hg.trans (mul_le_mul_of_nonneg_right hηd (sq_nonneg _))
  have hKn : (K : ℝ) ≤ n := by exact_mod_cast (le_max_right N K |>.trans hn)
  have hnR := Nat.cast_nonneg (α := ℝ) n
  have hm : 3 * (m : ℝ) * n ≤ (ε / 2) * (n : ℝ)^2 := by
    have hmul := ((div_lt_iff₀ hε).mp hK).le.trans (mul_le_mul_of_nonneg_right hKn hε.le)
    have hhalf : 3 * (m : ℝ) ≤ (ε / 2) * n := by linarith
    simpa only [pow_two, mul_assoc] using mul_le_mul_of_nonneg_right hhalf hnR
  have hcard : (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card ≤ 3 * (m * n) + good.card := by
    refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
    have hab := Finset.card_union_le (((E ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))) (((U ×ˢ (F ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])))
    have habc := Finset.card_union_le (((E ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])) ∪ ((U ×ˢ (F ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))) (((U ×ˢ (V ×ˢ J)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])))
    omega
  have hcardR : ((((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) ≤ 3 * ((m : ℝ) * n) + good.card := by
    exact_mod_cast hcard
  rw [← mul_assoc] at hcardR
  linarith
private theorem p313 (cover : H1) (roots : H2) (incidence : p2)
    (d : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N,
      ∀ G H I : MvPolynomial (Fin 2) ℝ, Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → G.totalDegree ≤ d →
      2 ≤ H.totalDegree → H.totalDegree ≤ d →
      2 ≤ I.totalDegree → I.totalDegree ≤ d →
      ¬ (Associated G H ∧ Associated G I ∧ G.totalDegree = 3) →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
      (∀ p ∈ U, eval (fun i => p i) G = 0) →
      (∀ p ∈ V, eval (fun i => p i) H = 0) →
      (∀ p ∈ W, eval (fun i => p i) I = 0) →
      ((((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := incidence d ε hε
  obtain ⟨K, hK⟩ := p548 cover roots incidence d ε hε
  refine ⟨max N K, ?_⟩
  intro n hn G H I gi hi ii gl gh hl hh il ih hex U V W hu hv hw gz hz iz
  have hnN : N ≤ n := (le_max_left N K).trans hn
  have hnK : K ≤ n := (le_max_right N K).trans hn
  have rotate {X Y Z : Finset ℝ²} :
      ((((X ×ˢ (Y ×ˢ Z)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) ≤ ((((Y ×ˢ (Z ×ˢ X)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card : ℝ) := by
    exact_mod_cast p142 X Y Z
  by_cases gabs : Irreducible ((MvPolynomial.map Complex.ofRealHom G))
  · by_cases habs : Irreducible ((MvPolynomial.map Complex.ofRealHom H))
    · by_cases iabs : Irreducible ((MvPolynomial.map Complex.ofRealHom I))
      · by_cases aGH : Associated G H
        · by_cases aGI : Associated G I
          · by_cases hlarge : 4 ≤ G.totalDegree
            · exact p146 (hN n hnN) gabs habs iabs gl gh hl hh il ih
                (Or.inr hlarge) hu hv hw gz hz iz
            · have hne : G.totalDegree ≠ 3 := fun he => hex ⟨aGH, aGI, he⟩
              have htwo : G.totalDegree = 2 := by omega
              rw [p376 roots gabs htwo aGH aGI gz hz iz, Finset.card_empty, Nat.cast_zero]
              positivity
          · exact rotate.trans (rotate.trans
              (p146 (hN n hnN) iabs gabs habs il ih gl gh hl hh
                (Or.inl fun hc => aGI (p209 gi.ne_zero hc).symm)
                hw hu hv iz gz hz))
        · exact p146 (hN n hnN) gabs habs iabs gl gh hl hh il ih
            (Or.inl fun hc => aGH (p209 hi.ne_zero hc)) hu hv hw gz hz iz
      · exact rotate.trans (rotate.trans
          (hK n hnK I G H ii gi hi il ih gl gh hl hh iabs W U V hw hu hv iz gz hz))
    · exact rotate.trans
        (hK n hnK H I G hi ii gi hl hh il ih gl gh habs V W U hv hw hu hz iz gz)
  · exact hK n hnK G H I gi hi ii gl gh hl hh il ih gabs U V W hu hv hw gz hz iz
private theorem p73 (cover : H1) (roots : H2) (incidence : p2)
    (d : ℕ) (c : ℝ) (hc : 0 < c) : ∃ N : ℕ, ∀ n ≥ N,
      ∀ G H I : MvPolynomial (Fin 2) ℝ, Irreducible G → Irreducible H → Irreducible I →
      2 ≤ G.totalDegree → G.totalDegree ≤ d →
      2 ≤ H.totalDegree → H.totalDegree ≤ d →
      2 ≤ I.totalDegree → I.totalDegree ≤ d →
      ¬ (Associated G H ∧ Associated G I ∧ G.totalDegree = 3) →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
      Disjoint U V → Disjoint U W → Disjoint V W →
      (∀ p ∈ U, eval (fun i => p i) G = 0) →
      (∀ p ∈ V, eval (fun i => p i) H = 0) →
      (∀ p ∈ W, eval (fun i => p i) I = 0) →
      ∀ A : Finset (AffineSubspace ℝ ℝ²),
        (∀ L ∈ A, ∃ p ∈ U, ∃ q ∈ V, ∃ r ∈ W, L = line[ℝ, p, q] ∧ r ∈ L) →
      (A.card : ℝ) < c * (n : ℝ) ^ 2 := by
  obtain ⟨N, hN⟩ := p313 cover roots incidence d (c / 2) (by positivity)
  refine ⟨max N 1, ?_⟩
  intro n hn G H I gi hi ii gl gh hl hh il ih hex U V W hu hv hw duv duw dvw gz hz iz A ha
  have w (L : A) : ∃ p ∈ U, ∃ q ∈ V, ∃ r ∈ W,
      L.val = line[ℝ, p, q] ∧ r ∈ line[ℝ, p, q] := by
    obtain ⟨p, hp, q, hq, r, hr, hL, hrL⟩ := ha L L.property
    exact ⟨p, hp, q, hq, r, hr, hL, hL ▸ hrL⟩
  choose p hp q hq r hr hline hrline using w
  have ne_of_disjoint {X Y : Finset ℝ²} (hd : Disjoint X Y)
      {x y : ℝ²} (hx : x ∈ X) (hy : y ∈ Y) : x ≠ y := by
    rintro rfl
    exact Finset.disjoint_left.mp hd hx hy
  have hcard : A.card ≤ (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card := by
    have hcard' : (Finset.univ : Finset A).card ≤ (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card := by
      apply Finset.card_le_card_of_injOn (fun L : A => (p L, q L, r L))
      · intro L _
        exact p32.mpr ⟨hp L, hq L, hr L, ne_of_disjoint duv (hp L) (hq L),
          ne_of_disjoint duw (hp L) (hr L), ne_of_disjoint dvw (hq L) (hr L), hrline L⟩
      · intro L _ M _ he
        have hp' : p L = p M := congrArg Prod.fst he
        have hq' : q L = q M := congrArg (fun t => t.2.1) he
        apply Subtype.ext
        rw [hline L, hline M, hp', hq']
    simpa using hcard'
  have hb := hN n ((le_max_left N 1).trans hn) G H I gi hi ii gl gh hl hh il ih hex
    U V W hu hv hw gz hz iz
  refine ((by exact_mod_cast hcard : (A.card : ℝ) ≤ (((U ×ˢ (V ×ˢ W)).filter (fun t : ℝ² × ℝ² × ℝ² =>
      t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1]))).card).trans hb).trans_lt ?_
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact mul_lt_mul_of_pos_right (by linarith) (sq_pos_of_pos hnpos)
theorem p1 : H1 → H2 → p2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1.H2 := by
  intro cover roots incidence _ _ d c hc
  obtain ⟨N, hN⟩ := p73 cover roots incidence d c hc
  refine ⟨N, ?_⟩
  intro n hn G₀ G₁ G₂ hi₀ hi₁ hi₂ hl₀ hh₀ hl₁ hh₁ hl₂ hh₂ he
    S₀ S₁ S₂ h₀ h₁ h₂ d₀₁ d₀₂ d₁₂ hz₀ hz₁ hz₂ A hA _
  exact hN n hn G₀ G₁ G₂ hi₀ hi₁ hi₂ hl₀ hh₀ hl₁ hh₁ hl₂ hh₂ he
    S₀ S₁ S₂ h₀ h₁ h₂ d₀₁ d₀₂ d₁₂ hz₀ hz₁ hz₂ A hA
end A4RealSplit
namespace A4RealSplit
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
private lemma p60 (F : MvPolynomial (Fin 2) ℂ) (hF : F ≠ 0) :
    ∃ C : Finset (MvPolynomial (Fin 2) ℂ), C.card ≤ F.totalDegree ∧
      (∀ G ∈ C, Irreducible G ∧ 1 ≤ G.totalDegree ∧ G.totalDegree ≤ F.totalDegree ∧ G ∣ F) ∧
      ∀ p : Fin 2 → ℂ, eval p F = 0 → ∃ G ∈ C, eval p G = 0 := by
  by_cases hu : IsUnit F
  · refine ⟨∅, by simp, by simp, ?_⟩
    exact fun p hp => False.elim ((hu.map (eval p)).ne_zero hp)
  obtain ⟨Q, hi, R, he⟩ := WfDvdMonoid.exists_irreducible_factor hu hF
  have hR : R ≠ 0 := by rintro rfl; simp [he] at hF
  have hQ : 1 ≤ Q.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (show Q.totalDegree = 0 by omega)
    have hn : Q.coeff 0 ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hc
      exact hi.ne_zero hc
    exact hi.not_isUnit (hc ▸ (isUnit_iff_ne_zero.mpr hn).map C)
  have hdeg : F.totalDegree = Q.totalDegree + R.totalDegree := by
    rw [he, totalDegree_mul_of_isDomain hi.ne_zero hR]
  obtain ⟨cs, hcard, hcs, hzero⟩ := p60 R hR
  refine ⟨insert Q cs, (Finset.card_insert_le _ _).trans (by omega), ?_, ?_⟩
  · intro G hG
    rcases Finset.mem_insert.mp hG with rfl | hG
    · exact ⟨hi, hQ, by omega, ⟨R, he⟩⟩
    · obtain ⟨hirr, hlow, hhigh, hdvd⟩ := hcs G hG
      exact ⟨hirr, hlow, by omega, hdvd.trans (he ▸ dvd_mul_left R Q)⟩
  · intro p hp
    rw [he, map_mul, mul_eq_zero] at hp
    rcases hp with hz | hz
    · exact ⟨Q, Finset.mem_insert_self _ _, hz⟩
    · obtain ⟨G, hG, hz⟩ := hzero p hz
      exact ⟨G, Finset.mem_insert_of_mem hG, hz⟩
termination_by F.totalDegree
decreasing_by omega
private lemma descend {P : MvPolynomial (Fin 2) ℂ}
    (h : MvPolynomial.map (starRingEnd ℂ) P = P) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, MvPolynomial.map Complex.ofRealHom Q = P := by
  refine ⟨∑ m ∈ P.support, monomial m (P.coeff m).re, ?_⟩
  rw [map_sum]
  simp_rw [MvPolynomial.map_monomial]
  conv_rhs => rw [P.as_sum]
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  apply Complex.conj_eq_iff_re.mp
  simpa only [coeff_map] using congrArg (coeff m) h
private lemma p378 (F : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map Complex.ofRealHom F) =
      MvPolynomial.map Complex.ofRealHom F := by
  ext m
  simp [coeff_map]
private lemma p379 {F : MvPolynomial (Fin 2) ℝ}
    (hF : Irreducible F) (hsplit : ¬ Irreducible (MvPolynomial.map Complex.ofRealHom F))
    {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (hdiv : G ∣ MvPolynomial.map Complex.ofRealHom F) :
    ¬ Associated G (MvPolynomial.map (starRingEnd ℂ) G) := by
  intro h
  obtain ⟨u, hu⟩ := h
  obtain ⟨a, ha, hua⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hua, mul_comm] at hu
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (fun h => hG.ne_zero (support_eq_empty.mp h))
  have hm0 := mem_support_iff.mp hm
  have hcoef : a * G.coeff m = (starRingEnd ℂ) (G.coeff m) := by
    simpa only [coeff_C_mul, coeff_map] using congrArg (coeff m) hu
  let N := C ((G.coeff m)⁻¹) * G
  have hN : MvPolynomial.map (starRingEnd ℂ) N = N := by
    dsimp [N]
    rw [map_mul, MvPolynomial.map_C, ← hu, ← mul_assoc, ← C_mul]
    have he : (starRingEnd ℂ) ((G.coeff m)⁻¹) * a = (G.coeff m)⁻¹ := by
      rw [map_inv₀, ← hcoef, mul_inv_rev]
      field_simp [ha.ne_zero]
    rw [he]
  have hassoc : Associated G N := by
    obtain ⟨v, hv⟩ := (isUnit_iff_ne_zero.mpr (inv_ne_zero hm0)).map
      (C : ℂ →+* MvPolynomial (Fin 2) ℂ)
    exact ⟨v, by rw [hv, mul_comm]⟩
  obtain ⟨P, hP⟩ := descend hN
  obtain ⟨B, hB⟩ := hassoc.dvd_iff_dvd_left.mp hdiv
  have hB' : MvPolynomial.map Complex.ofRealHom F =
      N * MvPolynomial.map (starRingEnd ℂ) B := by
    simpa only [p378, map_mul, hN] using
      congrArg (MvPolynomial.map (starRingEnd ℂ)) hB
  let A := C ((2 : ℂ)⁻¹) * (B + MvPolynomial.map (starRingEnd ℂ) B)
  have hA : MvPolynomial.map (starRingEnd ℂ) A = A := by
    have htt : MvPolynomial.map (starRingEnd ℂ) (MvPolynomial.map (starRingEnd ℂ) B) = B := by
      ext s
      simp [coeff_map]
    simp only [A, map_mul, MvPolynomial.map_C, map_inv₀, map_ofNat, map_add, htt]
    rw [add_comm (MvPolynomial.map (starRingEnd ℂ) B)]
  have hNA : N * A = MvPolynomial.map Complex.ofRealHom F := by
    dsimp [A]
    have htwo : (2 : MvPolynomial (Fin 2) ℂ) = C (2 : ℂ) :=
      (map_ofNat (C : ℂ →+* MvPolynomial (Fin 2) ℂ) 2).symm
    rw [mul_left_comm, mul_add, ← hB, ← hB', ← two_mul, htwo,
      ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), map_one, one_mul]
  obtain ⟨Q, hQ⟩ := descend hA
  have hPQ : P * Q = F := by
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    rw [map_mul, hP, hQ, hNA]
  have hQunit : IsUnit Q := (hF.isUnit_or_isUnit hPQ.symm).resolve_left (fun hunit =>
    (hassoc.irreducible hG).not_isUnit (hP ▸ hunit.map (MvPolynomial.map Complex.ofRealHom)))
  have hND : Associated N (MvPolynomial.map Complex.ofRealHom F) := by
    obtain ⟨w, hw⟩ := hQunit.map (MvPolynomial.map Complex.ofRealHom)
    exact ⟨w, by rw [hw, hQ, hNA]⟩
  exact hsplit ((hassoc.trans hND).irreducible hG)
theorem prove_H1 : H1 := by
  intro F hF hs
  let P := MvPolynomial.map Complex.ofRealHom F
  let τ := MvPolynomial.mapEquiv (Fin 2) (starRingAut : ℂ ≃+* ℂ)
  have hP : P ≠ 0 := by
    intro h
    exact hF.ne_zero (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
      (h.trans (map_zero _).symm))
  have hPd : P.totalDegree = F.totalDegree := by
    simp only [P, totalDegree, support_map_of_injective _ (f := Complex.ofRealHom)
      Complex.ofReal_injective]
  have ht (G : MvPolynomial (Fin 2) ℂ) : (τ G).totalDegree = G.totalDegree := by
    change (MvPolynomial.map (starRingEnd ℂ) G).totalDegree = G.totalDegree
    simp only [totalDegree, support_map_of_injective _ (f := starRingEnd ℂ)
      (starRingAut : ℂ ≃+* ℂ).injective]
  obtain ⟨cs, hc, hcs, hz⟩ := p60 P hP
  refine ⟨cs ∪ cs.image τ, ?_, ?_, ?_⟩
  · exact (Finset.card_union_le _ _).trans
      ((Nat.add_le_add hc (Finset.card_image_le.trans hc)).trans (by rw [hPd, two_mul]))
  · intro G hG
    rcases Finset.mem_union.mp hG with hG | hG
    · obtain ⟨hi, hl, hh, _⟩ := hcs G hG
      exact ⟨hi, hl, hh.trans_eq hPd⟩
    · obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hG
      obtain ⟨hi, hl, hh, _⟩ := hcs J hJ
      exact ⟨(MulEquiv.irreducible_iff τ.toMulEquiv).mpr hi, by rwa [ht], by rwa [ht, ← hPd]⟩
  · intro p hp
    have hp' : eval (fun i => (p i : ℂ)) P = 0 := by
      simpa [P, Function.comp_def, hp] using
        (MvPolynomial.map_eval Complex.ofRealHom (fun i => p i) F).symm
    obtain ⟨G, hG, hzG⟩ := hz _ hp'
    obtain ⟨hi, _, _, hd⟩ := hcs G hG
    refine ⟨G, Finset.mem_union_left _ hG, τ G,
      Finset.mem_union_right _ (Finset.mem_image_of_mem τ hG), ?_, (ht G).symm, hzG, ?_⟩
    · exact p379 hF hs hi hd
    · change eval (fun i => (p i : ℂ)) (MvPolynomial.map (starRingEnd ℂ) G) = 0
      simpa [Function.comp_def, hzG] using
        (MvPolynomial.map_eval (starRingEnd ℂ) (fun i => (p i : ℂ)) G).symm
end A4RealSplit
namespace A4RealSplit
open EuclideanGeometry Finset MvPolynomial
open scoped Classical
variable {K : Type} [Field K]
private lemma p130 (d : Fin 2 →₀ ℕ) : d.sum (fun _ e => e) = d 0 + d 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
private lemma p93 {f : Fin 2 → MvPolynomial (Fin 2) K}
    (hf : ∀ i, (f i).totalDegree ≤ 1) (P : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  apply Finset.sup_le
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h1 : ((algebraMap K (MvPolynomial (Fin 2) K)) (coeff d P) * d.prod fun i e => f i ^ e).totalDegree
      ≤ (d.prod fun i e => f i ^ e).totalDegree := by
    have hc : (algebraMap K (MvPolynomial (Fin 2) K) (coeff d P)).totalDegree = 0 := by
      simp [MvPolynomial.algebraMap_eq]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine h1.trans ?_
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hp0 : (f 0 ^ d 0).totalDegree ≤ d 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 0) (hf 0)).trans_eq (Nat.mul_one _))
  have hp1 : (f 1 ^ d 1).totalDegree ≤ d 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left (d 1) (hf 1)).trans_eq (Nat.mul_one _))
  have hmul := (MvPolynomial.totalDegree_mul (f 0 ^ d 0) (f 1 ^ d 1)).trans (add_le_add hp0 hp1)
  refine hmul.trans ?_
  simpa only [p130] using le_totalDegree hd
private lemma p177 {G : MvPolynomial (Fin 2) K} (hG : Irreducible G)
    (hdeg2 : 2 ≤ G.totalDegree) {α β : K} {T : Finset (Fin 2 → K)}
    (hcard : G.totalDegree < T.card)
    (hT_line : ∀ p ∈ T, p 1 = α * p 0 + β)
    (hT_zero : ∀ p ∈ T, MvPolynomial.eval (fun i => p i) G = 0) : False := by
  let f : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 1 + C α * X 0 + C β]
  let g : Fin 2 → MvPolynomial (Fin 2) K := ![X 0, X 1 - C α * X 0 - C β]
  let φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval f
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := MvPolynomial.aeval g
  have hgf : ∀ P, ψ (φ P) = P := by
    intro P
    have hcomp : ψ.comp φ = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  have hfg : ∀ P, φ (ψ P) = P := by
    intro P
    have hcomp : φ.comp ψ = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      apply MvPolynomial.algHom_ext
      intro i; fin_cases i
      · simp [φ, ψ, f, g]
      · simp [φ, ψ, f, g]; ring
    exact AlgHom.congr_fun hcomp P
  let e : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
    AlgEquiv.ofAlgHom φ ψ (AlgHom.ext hfg) (AlgHom.ext hgf)
  let H : MvPolynomial (Fin 2) K := φ G
  have hH_irr : Irreducible H := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hG
  have hf_deg : ∀ i, (f i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [f]
    · change (X 1 + C α * X 0 + C β : MvPolynomial (Fin 2) K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hg_deg : ∀ i, (g i).totalDegree ≤ 1 := by
    intro i; fin_cases i
    · simp [g]
    · change (X 1 - C α * X 0 - C β : MvPolynomial (Fin 2) K).totalDegree ≤ 1
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp))
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hH_deg : H.totalDegree = G.totalDegree := by
    apply le_antisymm (p93 hf_deg G)
    have h1 := p93 hg_deg H
    rwa [show ψ H = G from hgf G] at h1
  let h : Polynomial K := MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] H
  have hh_deg : h.natDegree ≤ H.totalDegree := by
    change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] H).natDegree ≤ H.totalDegree
    conv_lhs => rw [H.as_sum, map_sum]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    apply Finset.sup_le
    intro d hd
    dsimp only [Function.comp_apply]
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hd1 : d 1 = 0
    · rw [hd1, pow_zero, mul_one, Polynomial.algebraMap_eq]
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      have hle : d 0 + d 1 ≤ H.totalDegree := by
        simpa only [p130] using le_totalDegree hd
      omega
    · rw [zero_pow hd1, mul_zero, mul_zero, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  have hh_eval : ∀ x : K, Polynomial.eval x h = MvPolynomial.eval ![x, α * x + β] G := by
    intro x
    have h1 : Polynomial.eval x h = MvPolynomial.eval ![x, 0] H := by
      have : (Polynomial.evalRingHom x).comp (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)]).toRingHom =
          MvPolynomial.eval ![x, 0] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro i; fin_cases i <;> simp
      exact RingHom.congr_fun this H
    rw [h1]
    have h2 : (MvPolynomial.eval ![x, 0]).comp φ.toRingHom = MvPolynomial.eval ![x, α * x + β] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp [φ, f]
    exact RingHom.congr_fun h2 G
  have hT_inj : Function.Injective (fun p : T => (p : (Fin 2 → K)) 0) := by
    intro p q hpq
    dsimp only at hpq
    apply Subtype.ext
    ext i; fin_cases i
    · exact hpq
    · change (p : (Fin 2 → K)) 1 = (q : (Fin 2 → K)) 1
      rw [hT_line p.1 p.2, hT_line q.1 q.2, hpq]
  have hh_roots : ∀ p : T, Polynomial.eval ((p : (Fin 2 → K)) 0) h = 0 := by
    intro p
    rw [hh_eval]
    have heq : ![(p : (Fin 2 → K)) 0, α * (p : (Fin 2 → K)) 0 + β] = (fun i => (p : (Fin 2 → K)) i) := by
      ext i; fin_cases i
      · simp
      · change α * (p : (Fin 2 → K)) 0 + β = (p : (Fin 2 → K)) 1
        exact (hT_line p.1 p.2).symm
    rw [heq]
    exact hT_zero p.1 p.2
  have hh_zero : h = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero h hT_inj hh_roots
    rw [Fintype.card_coe]
    omega
  have hcoeff_zero : ∀ d : Fin 2 →₀ ℕ, d 1 = 0 → H.coeff d = 0 := by
    intro d hd1
    have hcoeff_h : h.coeff (d 0) = H.coeff d := by
      change (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)] H).coeff (d 0) = H.coeff d
      conv_lhs => rw [H.as_sum, map_sum, Polynomial.finsetSum_coeff]
      have hterm : ((MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)]) (monomial d (coeff d H))).coeff (d 0) =
          coeff d H := by
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp [hd1, Polynomial.algebraMap_eq]
      rw [Finset.sum_eq_single d]
      · exact hterm
      · intro e _ hed
        rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        by_cases he1 : e 1 = 0
        · rw [he1, pow_zero, mul_one, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul_X_pow]
          split_ifs with he0
          · exfalso; apply hed
            ext i; fin_cases i
            · exact (by omega : e 0 = d 0)
            · exact (by omega : e 1 = d 1)
          · rfl
        · simp [zero_pow he1]
      · intro hd_not
        rw [hterm]
        exact MvPolynomial.notMem_support_iff.mp hd_not
    rw [← hcoeff_h, hh_zero, Polynomial.coeff_zero]
  have hdvd : X (1 : Fin 2) ∣ H := by
    refine ⟨∑ d ∈ H.support, MvPolynomial.monomial (d - Finsupp.single 1 1) (H.coeff d), ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [H.as_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have hd1_pos : 1 ≤ d 1 := by
      by_contra h0
      exact MvPolynomial.mem_support_iff.mp hd (hcoeff_zero d (by omega))
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
    have hadd : Finsupp.single (1 : Fin 2) 1 + (d - Finsupp.single 1 1) = d := by
      ext i; fin_cases i
      · simp
      · simp; omega
    rw [hadd]
  have hX1_not_unit : ¬ IsUnit (X (1 : Fin 2) : MvPolynomial (Fin 2) K) := by
    intro hu
    have := (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hu).2
    simp at this
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ_unit : IsUnit Q := (hH_irr.isUnit_or_isUnit hQ).resolve_left hX1_not_unit
  have h1 : H.totalDegree = 1 := by
    rw [hQ, totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero 1) hQ_unit.ne_zero,
      (MvPolynomial.isUnit_iff_totalDegree_of_isReduced.mp hQ_unit).2, MvPolynomial.totalDegree_X, add_zero]
  omega
theorem prove_H2 :
  ∀ (G : MvPolynomial (Fin 2) K) (p q : Fin 2 → K) (B : Finset (Fin 2 → K)),
    Irreducible G → 2 ≤ G.totalDegree → p ≠ q →
    (∀ r ∈ B, r ∈ line[K, p, q] ∧ eval r G = 0) → B.card ≤ G.totalDegree := by
  intro G p q B hG hdeg hpq hB
  by_contra! hcard
  obtain ⟨σ, hdir⟩ : ∃ σ : Fin 2 ≃ Fin 2, q (σ 0) - p (σ 0) ≠ 0 := by
    by_cases h : q 0 = p 0
    · refine ⟨Equiv.swap 0 1, ?_⟩
      rw [Equiv.swap_apply_left, sub_ne_zero]
      intro he
      apply hpq
      ext i
      fin_cases i
      · exact h.symm
      · exact he.symm
    · exact ⟨Equiv.refl _, sub_ne_zero.mpr h⟩
  let flip (r : Fin 2 → K) : Fin 2 → K := fun i => r (σ i)
  have hflip : Function.Injective flip := fun r s h => by
    funext i
    simpa [flip] using congrFun h (σ.symm i)
  let G' := MvPolynomial.renameEquiv K σ.symm G
  have hG' : Irreducible G' := (MulEquiv.irreducible_iff
    (MvPolynomial.renameEquiv K σ.symm).toMulEquiv).mpr hG
  have hdeg' : G'.totalDegree = G.totalDegree := MvPolynomial.totalDegree_renameEquiv _ _
  let α := (q (σ 1) - p (σ 1)) / (q (σ 0) - p (σ 0))
  let β := p (σ 1) - α * p (σ 0)
  apply p177 hG' (hdeg' ▸ hdeg) (α := α) (β := β)
    (T := B.image flip) (by simpa [hdeg', Finset.card_image_of_injective _ hflip])
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hB x hx).1
    have hx' (i) : x i = t * (q i - p i) + p i := by
      simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using congrFun ht.symm i
    change x (σ 1) = α * x (σ 0) + β
    rw [hx' (σ 1), hx' (σ 0)]
    dsimp only [α, β]
    field_simp
    ring
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
    change MvPolynomial.eval (flip x) (MvPolynomial.rename σ.symm G) = 0
    rw [MvPolynomial.eval_rename]
    simpa [flip, Function.comp_def] using (hB x hx).2
end A4RealSplit
theorem A4RealSplit.closed_H2 : A4RealSplit.H2 := fun K _ => A4RealSplit.prove_H2 (K := K)
end OMA.P_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1_H2
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1.H2 :=
  OMA.P_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1_H2.A4RealSplit.p1
    OMA.P_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1_H2.A4RealSplit.prove_H1 OMA.P_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1_H2.A4RealSplit.closed_H2
    OMA.P_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R2_H3_R1_H2.p4
