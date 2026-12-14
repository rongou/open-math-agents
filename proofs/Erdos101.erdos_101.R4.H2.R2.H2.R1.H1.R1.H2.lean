import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R1
import Mathlib

/-! References.
* O. E. Raz, M. Sharir, F. de Zeeuw, Polynomials vanishing on Cartesian products: The Elekes-Szabo theorem revisited,
  Duke Math. J. 165 (2016), no. 18, 3517-3566, doi:10.1215/00127094-3674103, arXiv:1504.05012.
  The proper collinear triple bound used here is a self-contained proof of the qualitative real-sample form of that theorem. -/

/-!
A local addition law forces a cubic. The finite grid and affine restriction
lemmas are adapted from the workspace's Erdos 101 H3 campaign. Compactness
passes from common integer grids to an interval of additive parameters.
-/

/- The leading coefficient of the restriction to parallel affine lines. -/

namespace H3ElekesSzabo

open MvPolynomial Finset
open scoped Polynomial Polynomial.Bivariate

private def exponentDegree (m : Fin 2 →₀ ℕ) : ℕ := m 0 + m 1

private theorem exponentDegree_eq_sum (m : Fin 2 →₀ ℕ) :
    exponentDegree m = m.sum (fun _ e => e) := by
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl),
    Fin.sum_univ_two]
  rfl

noncomputable def affineCoordinate {R : Type*} [CommRing R] (a v : R) : R[X] :=
  Polynomial.C a + Polynomial.C v * Polynomial.X

private theorem affineCoordinate_degree {R : Type*} [CommRing R] (a v : R) :
    (affineCoordinate a v).natDegree ≤ 1 := by
  unfold affineCoordinate
  exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
    ((Polynomial.natDegree_C_mul_le v Polynomial.X).trans Polynomial.natDegree_X_le)).trans
      (by simp)

private theorem affineCoordinate_coeff {R : Type*} [CommRing R] (a v : R) :
    (affineCoordinate a v).coeff 1 = v := by
  simp [affineCoordinate]

noncomputable def restrictAffineLine {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) : R[X] :=
  MvPolynomial.aeval (fun i => affineCoordinate (a i) (v i)) f

theorem eval₂_restrictAffineLine {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) (t : S) :
    (restrictAffineLine f a v).eval₂ φ t =
      MvPolynomial.eval₂ φ (fun i => φ (a i) + φ (v i) * t) f := by
  let e : MvPolynomial (Fin 2) R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun i => affineCoordinate (a i) (v i))
  have he : (Polynomial.eval₂RingHom φ t).comp e.toRingHom =
      MvPolynomial.eval₂Hom φ (fun i => φ (a i) + φ (v i) * t) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [e, Polynomial.algebraMap_eq]
    · intro i
      simp [e, affineCoordinate]
  exact RingHom.congr_fun he f

private theorem monoLine_degree {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((affineCoordinate (a 0) (v 0)) ^ m 0 *
      (affineCoordinate (a 1) (v 1)) ^ m 1).natDegree ≤ exponentDegree m := by
  apply Polynomial.natDegree_mul_le_of_le
  · simpa using Polynomial.natDegree_pow_le_of_le (m 0) (affineCoordinate_degree (a 0) (v 0))
  · simpa using Polynomial.natDegree_pow_le_of_le (m 1) (affineCoordinate_degree (a 1) (v 1))

private theorem monoLine_coeff {R : Type*} [CommRing R] (a v : Fin 2 → R)
    (m : Fin 2 →₀ ℕ) :
    ((affineCoordinate (a 0) (v 0)) ^ m 0 *
      (affineCoordinate (a 1) (v 1)) ^ m 1).coeff (exponentDegree m) =
        v 0 ^ m 0 * v 1 ^ m 1 := by
  have h₀ : ((affineCoordinate (a 0) (v 0)) ^ m 0).natDegree ≤ m 0 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 0) (affineCoordinate_degree (a 0) (v 0))
  have h₁ : ((affineCoordinate (a 1) (v 1)) ^ m 1).natDegree ≤ m 1 := by
    simpa using Polynomial.natDegree_pow_le_of_le (m 1) (affineCoordinate_degree (a 1) (v 1))
  rw [exponentDegree, Polynomial.coeff_mul_add_eq_of_natDegree_le h₀ h₁]
  have h (i : Fin 2) : ((affineCoordinate (a i) (v i)) ^ m i).coeff (m i) = v i ^ m i := by
    simpa [affineCoordinate_coeff] using
      (Polynomial.coeff_pow_of_natDegree_le (m := m i) (affineCoordinate_degree (a i) (v i)))
  rw [h 0, h 1]

theorem natDegree_restrictAffineLine_le {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (restrictAffineLine f a v).natDegree ≤ f.totalDegree := by
  unfold restrictAffineLine
  conv_lhs => rw [f.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((monoLine_degree a v m).trans
    (by rw [exponentDegree_eq_sum]; exact MvPolynomial.le_totalDegree hm))

/-- The top coefficient depends on the shared direction of the lines and their common ambient curve. -/
theorem coeff_restrictAffineLine_top {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin 2) R) (a v : Fin 2 → R) :
    (restrictAffineLine f a v).coeff f.totalDegree =
      ∑ m ∈ f.support.filter (fun m => exponentDegree m = f.totalDegree),
        f.coeff m * (v 0 ^ m 0 * v 1 ^ m 1) := by
  have hsum : restrictAffineLine f a v = ∑ m ∈ f.support,
      MvPolynomial.aeval (fun i => affineCoordinate (a i) (v i)) (monomial m (f.coeff m)) := by
    unfold restrictAffineLine
    conv_lhs => rw [f.as_sum, map_sum]
  rw [hsum, Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two,
    Polynomial.algebraMap_eq, Polynomial.coeff_C_mul]
  by_cases h : exponentDegree m = f.totalDegree
  · rw [if_pos h, ← h, monoLine_coeff]
  · rw [if_neg h]
    have hle : exponentDegree m ≤ f.totalDegree := by
      rw [exponentDegree_eq_sum]
      exact MvPolynomial.le_totalDegree hm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((monoLine_degree a v m).trans_lt
      (lt_of_le_of_ne hle h)), mul_zero]

end H3ElekesSzabo

/- Interpolation and the integer shifts in the cubic rigidity argument. -/

namespace H3ElekesSzabo

open Finset MvPolynomial

private def cubicPowers : Fin 10 → ℕ × ℕ :=
  ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2),
    (3, 0), (2, 1), (1, 2), (0, 3)]

private noncomputable def cubicIndex (i : Fin 10) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (cubicPowers i).1 + Finsupp.single 1 (cubicPowers i).2

private lemma cubicIndex_injective : Function.Injective cubicIndex := by
  have hp : ∀ i j : Fin 10, cubicPowers i = cubicPowers j → i = j := by decide
  intro i j e
  apply hp
  apply Prod.ext
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 0) e
  · simpa [cubicIndex, Finsupp.single_apply] using congrArg (fun d : Fin 2 →₀ ℕ => d 1) e

private lemma cubicIndex_degree (i : Fin 10) : (cubicIndex i).sum (fun _ e => e) ≤ 3 := by
  have hp : ∀ j : Fin 10, (cubicPowers j).1 + (cubicPowers j).2 ≤ 3 := by decide
  rw [Finsupp.sum_fintype _ (fun (_ : Fin 2) (e : ℕ) => e) (fun _ => rfl), Fin.sum_univ_two]
  simpa only [
    cubicIndex, Finsupp.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Finsupp.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide), zero_add, add_zero] using hp i

/-- The nine seed labels at offset `(a,b,-a-b)`. -/
def CubicSeed (A B C : ℤ → Prop) (a b : ℤ) : Prop :=
  (∀ i : ℤ, 0 ≤ i → i ≤ 2 → A (a + i)) ∧
  (∀ i : ℤ, 0 ≤ i → i ≤ 2 → B (b + i)) ∧
  (∀ i : ℤ, -4 ≤ i → i ≤ -2 → C (-a - b + i))

theorem cubic_seed_shift {A B C : ℤ → Prop} {a b : ℤ}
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

/-- Each of the two shifts can be carried out as many times as the charts permit. -/
theorem cubic_seed_along_axes {A B C : ℤ → Prop} (N : ℕ)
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
    exact ⟨by simpa using (cubic_seed_shift hA ha hb hc).1,
      by simpa using (cubic_seed_shift hB ha' hb' hc').2⟩

/-- An integer-labeled grid in which each row and column uses three colors and sums to zero. -/
structure AdditiveNinePointGrid where
  label : Fin 3 → Fin 3 → Fin 3 × ℤ
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 => label ij.1 ij.2)
  rowColors : ∀ i, Function.Injective (fun j => (label i j).1)
  columnColors : ∀ j, Function.Injective (fun i => (label i j).1)
  rowSum : ∀ i, (∑ j, (label i j).2) = 0
  columnSum : ∀ j, (∑ i, (label i j).2) = 0

private def AdditiveNinePointGrid.translate (G : AdditiveNinePointGrid) (t : Fin 3 → ℤ)
    (ht : (∑ i, t i) = 0) : AdditiveNinePointGrid where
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

private def extensionLabels : Fin 3 → Fin 3 → Fin 3 → Fin 3 × ℤ :=
  ![
    ![![(0, 1), (2, -2), (1, 1)], ![(1, 2), (0, 2), (2, -4)], ![(2, -3), (1, 0), (0, 3)]],
    ![![(2, -2), (1, 2), (0, 0)], ![(1, 1), (0, 2), (2, -3)], ![(0, 1), (2, -4), (1, 3)]],
    ![![(0, 0), (2, -2), (1, 2)], ![(2, -3), (1, 0), (0, 3)], ![(1, 3), (0, 2), (2, -5)]]
  ]

private def extensionGrid (k : Fin 3) : AdditiveNinePointGrid where
  label := extensionLabels k
  distinct :=
    (show ∀ k (a b : Fin 3 × Fin 3), extensionLabels k a.1 a.2 = extensionLabels k b.1 b.2 → a = b
      by decide) k
  rowColors :=
    (show ∀ k i j l, (extensionLabels k i j).1 = (extensionLabels k i l).1 → j = l
      by decide) k
  columnColors :=
    (show ∀ k j i l, (extensionLabels k i j).1 = (extensionLabels k l j).1 → i = l
      by decide) k
  rowSum := (show ∀ k i, (∑ j, (extensionLabels k i j).2) = 0 by decide) k
  columnSum := (show ∀ k j, (∑ i, (extensionLabels k i j).2) = 0 by decide) k

/-- The three grids that generate the new labels at a given translation of the seeds. -/
def cubicExtensionGrid (a b : ℤ) (k : Fin 3) : AdditiveNinePointGrid :=
  (extensionGrid k).translate ![a, b, -a-b] (by simp [Fin.sum_univ_three])

theorem cubicExtensionGrid_label_mem {a b N : ℕ} (h : a + b ≤ N) (k i j : Fin 3) :
    ((cubicExtensionGrid a b k).label i j).2 ∈ Set.Icc (-(N : ℤ) - 5) ((N : ℤ) + 5) := by
  have hs : ∀ k i j : Fin 3, -5 ≤ (extensionLabels k i j).2 ∧ (extensionLabels k i j).2 ≤ 3 := by decide
  have ht (l : Fin 3) : -(N : ℤ) ≤ ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] l ∧
      ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] l ≤ (N : ℤ) := by
    fin_cases l <;> simp <;> omega
  obtain ⟨hlo, hhi⟩ := hs k i j
  obtain ⟨htlo, hthi⟩ := ht (extensionLabels k i j).1
  change -(N : ℤ) - 5 ≤ ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] (extensionLabels k i j).1 +
      (extensionLabels k i j).2 ∧
    ![(a : ℤ), (b : ℤ), -(a : ℤ) - b] (extensionLabels k i j).1 +
      (extensionLabels k i j).2 ≤ (N : ℤ) + 5
  constructor <;> omega

def ForcesNinth (P : Fin 3 × ℤ → Prop) (G : AdditiveNinePointGrid) : Prop :=
  (∀ i j, i ≠ 2 ∨ j ≠ 2 → P (G.label i j)) → P (G.label 2 2)

/-- The three finite grids give all the labels needed for either unit shift. -/
theorem cubic_extension_from_grids {A B C : ℤ → Prop} {a b : ℤ}
    (h : CubicSeed A B C a b)
    (hgrid : ∀ k, ForcesNinth (fun p => ![A, B, C] p.1 p.2) (cubicExtensionGrid a b k)) :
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

/- Algebra of degree-three restrictions used in the nine-point theorem. -/

namespace H3ElekesSzabo

open MvPolynomial Finset
open scoped Polynomial

variable {K : Type*} [Field K]

private theorem eq_constant_mul_of_common_roots {p q : K[X]} {d : ℕ}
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

def graphHeight (l : K × K) (x : K) : K := l.1 * x + l.2

private noncomputable def graphLine (l : K × K) : MvPolynomial (Fin 2) K :=
  X 1 - (C l.2 + C l.1 * X 0)

private noncomputable def graphSection (l : K × K) :
    MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![Polynomial.X, affineCoordinate l.2 l.1]

private theorem graphSection_eq_restrict (l : K × K) (f : MvPolynomial (Fin 2) K) :
    graphSection l f = restrictAffineLine f ![0, l.2] ![1, l.1] := by
  unfold graphSection restrictAffineLine
  congr 2
  funext i
  fin_cases i
  · simp [affineCoordinate]
  · rfl

private theorem eval_graphSection (l : K × K) (f : MvPolynomial (Fin 2) K) (x : K) :
    (graphSection l f).eval x = MvPolynomial.eval ![x, graphHeight l x] f := by
  rw [graphSection_eq_restrict, ← Polynomial.eval₂_id, eval₂_restrictAffineLine, MvPolynomial.eval₂_id]
  have h : (fun i : Fin 2 => (RingHom.id K) (![0, l.2] i) +
      (RingHom.id K) (![1, l.1] i) * x) = ![x, graphHeight l x] := by
    funext i
    fin_cases i
    · simp
    · simp [graphHeight, add_comm]
  rw [h]

private theorem eval_graphLine (l : K × K) (p : Fin 2 → K) :
    MvPolynomial.eval p (graphLine l) = p 1 - graphHeight l (p 0) := by
  simp [graphLine, graphHeight, add_comm]

private theorem graphLine_degree (l : K × K) : (graphLine l).totalDegree = 1 := by
  have hle : (graphLine l).totalDegree ≤ 1 := by
    unfold graphLine
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have h₀ : graphLine l ≠ 0 := by
    intro h
    have e := congrArg (MvPolynomial.eval (![0, l.2 + 1] : Fin 2 → K)) h
    simp [eval_graphLine, graphHeight] at e
  have h₁ : ¬ IsUnit (graphLine l) := by
    intro hu
    exact ((hu.map (MvPolynomial.eval ![0, l.2])).ne_zero)
      (by simp [eval_graphLine, graphHeight])
  by_contra! h
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (show (graphLine l).totalDegree = 0 by omega)
  have hc₀ : (graphLine l).coeff 0 ≠ 0 := by
    intro e
    exact h₀ (hc.trans (by rw [e, map_zero]))
  exact h₁ (hc ▸ (isUnit_iff_ne_zero.mpr hc₀).map MvPolynomial.C)

private theorem graphLine_irreducible (l : K × K) : Irreducible (graphLine l) := by
  apply MvPolynomial.irreducible_of_totalDegree_eq_one (graphLine_degree l)
  intro c h
  apply isUnit_iff_ne_zero.mpr
  intro hc
  have hzero : graphLine l = 0 := by
    ext i
    exact zero_dvd_iff.mp (hc ▸ h i)
  simpa [hzero] using graphLine_degree l

private theorem graphLine_dvd_of_section_zero (l : K × K) (f : MvPolynomial (Fin 2) K)
    (h : graphSection l f = 0) : graphLine l ∣ f := by
  let a : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
    MvPolynomial.aeval ![X 0, C l.2 + C l.1 * X 0]
  let lift : K[X] →+* MvPolynomial (Fin 2) K :=
    Polynomial.eval₂RingHom MvPolynomial.C (X 0)
  have hcomp : lift.comp (graphSection l).toRingHom = a.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [a, graphSection, lift, Polynomial.algebraMap_eq]
    · intro i
      fin_cases i <;> simp [a, lift, graphSection, affineCoordinate]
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

private theorem graphSection_degree (l : K × K) (f : MvPolynomial (Fin 2) K) :
    (graphSection l f).natDegree ≤ f.totalDegree := by
  rw [graphSection_eq_restrict]
  exact natDegree_restrictAffineLine_le _ _ _

private theorem graphSection_coeff_eq_of_slope_eq (l m : K × K)
    (hslope : l.1 = m.1) (f : MvPolynomial (Fin 2) K) (d : ℕ) (hd : f.totalDegree ≤ d) :
    (graphSection l f).coeff d = (graphSection m f).coeff d := by
  rcases hd.lt_or_eq with hlt | he
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((graphSection_degree l f).trans_lt hlt),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((graphSection_degree m f).trans_lt hlt)]
  · rw [← he, graphSection_eq_restrict, graphSection_eq_restrict,
      coeff_restrictAffineLine_top, coeff_restrictAffineLine_top, hslope]

/-- Three row lines and three column lines with nine distinct affine intersections.
The two coordinates of each line are its slope and intercept. -/
structure AffineNinePointGrid (K : Type*) [Field K] where
  row : Fin 3 → K × K
  column : Fin 3 → K × K
  abscissa : Fin 3 → Fin 3 → K
  meet : ∀ i j, graphHeight (row i) (abscissa i j) = graphHeight (column j) (abscissa i j)
  crossSlope : ∀ i j, (row i).1 ≠ (column j).1
  distinct : Function.Injective (fun ij : Fin 3 × Fin 3 =>
    (abscissa ij.1 ij.2, graphHeight (row ij.1) (abscissa ij.1 ij.2)))

def AffineNinePointGrid.point (G : AffineNinePointGrid K) (i j : Fin 3) : Fin 2 → K :=
  ![G.abscissa i j, graphHeight (G.row i) (G.abscissa i j)]

namespace AffineNinePointGrid

variable (G : AffineNinePointGrid K)

private theorem unique_abscissa (i j : Fin 3) (x : K)
    (hx : graphHeight (G.row i) x = graphHeight (G.column j) x) :
    x = G.abscissa i j := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (G.crossSlope i j))
  have hm := G.meet i j
  dsimp only [graphHeight] at hx hm
  linear_combination hx - hm

private theorem abscissa_injective (i : Fin 3) : Function.Injective (G.abscissa i) := by
  intro j k h
  have hij : (i, j) = (i, k) := G.distinct (Prod.ext h (congrArg (graphHeight (G.row i)) h))
  exact congrArg Prod.snd hij

private theorem row_nonzero_at_other_row {i i' : Fin 3} (hne : i ≠ i') (j : Fin 3) :
    MvPolynomial.eval (G.point i' j) (graphLine (G.row i)) ≠ 0 := by
  intro h
  have he : graphHeight (G.row i') (G.abscissa i' j) = graphHeight (G.row i) (G.abscissa i' j) :=
    sub_eq_zero.mp (by simpa [eval_graphLine, point] using h)
  have hx := G.unique_abscissa i j _ (he.symm.trans (G.meet i' j))
  have hp : (i', j) = (i, j) := G.distinct
    (Prod.ext hx (he.trans (congrArg (graphHeight (G.row i)) hx)))
  exact hne (congrArg Prod.fst hp).symm

private noncomputable def columnProduct : MvPolynomial (Fin 2) K := ∏ j, graphLine (G.column j)

private theorem columnProduct_degree : G.columnProduct.totalDegree ≤ 3 := by
  unfold columnProduct
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans (by simp [graphLine_degree])

private theorem columnProduct_zero (i j : Fin 3) : MvPolynomial.eval (G.point i j) G.columnProduct = 0 := by
  unfold columnProduct
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simpa [eval_graphLine, point] using sub_eq_zero.mpr (G.meet i j)

private theorem graphSection_line (l m : K × K) :
    graphSection l (graphLine m) = affineCoordinate (l.2 - m.2) (l.1 - m.1) := by
  simp [graphSection, graphLine, affineCoordinate, Polynomial.algebraMap_eq]
  ring

private theorem section_columnProduct_degree (i : Fin 3) :
    (graphSection (G.row i) G.columnProduct).natDegree = 3 := by
  have hdeg (j : Fin 3) :
      (graphSection (G.row i) (graphLine (G.column j))).natDegree = 1 := by
    rw [graphSection_line]
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · unfold affineCoordinate
      exact (Polynomial.natDegree_add_le_of_le (m := 0) (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)).trans (by simp)
    · simp [affineCoordinate, sub_ne_zero.mpr (G.crossSlope i j)]
  unfold columnProduct
  rw [map_prod, Polynomial.natDegree_prod]
  · simp [hdeg]
  · intro j _ h
    have h' := hdeg j
    simp [h] at h'

private theorem two_full_rows_same_scale (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3)
    (hzero : ∀ i j, i ≠ 2 ∨ j ≠ 2 → MvPolynomial.eval (G.point i j) f = 0) :
    ∃ c : K, ∀ i : Fin 3, i ≠ 2 →
      graphSection (G.row i) f = Polynomial.C c * graphSection (G.row i) G.columnProduct := by
  classical
  have propRow (i : Fin 3) (hi : i ≠ 2) :
      ∃ c : K, graphSection (G.row i) f =
        Polynomial.C c * graphSection (G.row i) G.columnProduct := by
    let S := Finset.univ.image (G.abscissa i)
    have hcard : S.card = 3 := by simp [S, Finset.card_image_of_injective _ (G.abscissa_injective i)]
    have hn : graphSection (G.row i) G.columnProduct ≠ 0 := by
      intro h
      have hd := G.section_columnProduct_degree i
      simp [h] at hd
    refine eq_constant_mul_of_common_roots ((graphSection_degree _ f).trans hf)
      (G.section_columnProduct_degree i) hn (by omega) S hcard.ge ?_
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    simp only [eval_graphSection]
    exact ⟨hzero i j (Or.inl hi), G.columnProduct_zero i j⟩
  obtain ⟨c₀, hc₀⟩ := propRow 0 (by decide)
  obtain ⟨c₁, hc₁⟩ := propRow 1 (by decide)
  have he : c₀ = c₁ := by
    by_cases h : (G.row 0).1 = (G.row 1).1
    · have hf3 := graphSection_coeff_eq_of_slope_eq _ _ h f 3 hf
      have hb3 := graphSection_coeff_eq_of_slope_eq _ _ h G.columnProduct 3 G.columnProduct_degree
      have hn : (graphSection (G.row 1) G.columnProduct).coeff 3 ≠ 0 := by
        have hd := G.section_columnProduct_degree 1
        have hn' : graphSection (G.row 1) G.columnProduct ≠ 0 := by
          intro h
          simp [h] at hd
        simpa only [← Polynomial.coeff_natDegree, hd] using Polynomial.leadingCoeff_ne_zero.mpr hn'
      have e₀ := congrArg (fun p : K[X] => p.coeff 3) hc₀
      have e₁ := congrArg (fun p : K[X] => p.coeff 3) hc₁
      simp only [Polynomial.coeff_C_mul] at e₀ e₁
      apply mul_right_cancel₀ hn
      calc
        _ = (graphSection (G.row 0) f).coeff 3 := by rw [e₀, hb3]
        _ = (graphSection (G.row 1) f).coeff 3 := hf3
        _ = _ := e₁
    · let x := ((G.row 1).2 - (G.row 0).2) / ((G.row 0).1 - (G.row 1).1)
      let p : Fin 2 → K := ![x, graphHeight (G.row 0) x]
      have hx : graphHeight (G.row 0) x = graphHeight (G.row 1) x := by
        have hx' := div_mul_cancel₀ ((G.row 1).2 - (G.row 0).2) (sub_ne_zero.mpr h)
        dsimp only [graphHeight]
        change x * ((G.row 0).1 - (G.row 1).1) = (G.row 1).2 - (G.row 0).2 at hx'
        linear_combination hx'
      have hn : MvPolynomial.eval p G.columnProduct ≠ 0 := by
        rw [columnProduct, map_prod]
        apply Finset.prod_ne_zero_iff.mpr
        intro j _ hj
        have hz : graphHeight (G.row 0) x = graphHeight (G.column j) x :=
          sub_eq_zero.mp (by simpa [eval_graphLine, p] using hj)
        have ha := G.unique_abscissa 0 j x hz
        have hb := G.unique_abscissa 1 j x (hx.symm.trans hz)
        have he' : ((0, j) : Fin 3 × Fin 3) = (1, j) :=
          G.distinct (Prod.ext (ha.symm.trans hb)
            ((congrArg (graphHeight (G.row 0)) ha.symm).trans
              (hx.trans (congrArg (graphHeight (G.row 1)) hb))))
        exact (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst he')
      have e₀ : MvPolynomial.eval p f = c₀ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₀
        simpa [Polynomial.eval_mul, eval_graphSection, p] using eq
      have e₁ : MvPolynomial.eval p f = c₁ * MvPolynomial.eval p G.columnProduct := by
        have eq := congrArg (Polynomial.eval x) hc₁
        simpa [Polynomial.eval_mul, eval_graphSection, p, ← hx] using eq
      exact mul_right_cancel₀ hn (e₀.symm.trans e₁)
  refine ⟨c₀, ?_⟩
  intro i hi
  fin_cases i
  · exact hc₀
  · exact he.symm ▸ hc₁
  · exact False.elim (hi rfl)

/-- A polynomial of total degree at most three through eight of these intersections
also vanishes at the ninth. -/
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
    apply graphLine_dvd_of_section_zero
    simp [D, hc i hi, Polynomial.algebraMap_eq]
  obtain ⟨R, hR⟩ := hD 0 (by decide)
  have hndvd : ¬ graphLine (G.row 1) ∣ graphLine (G.row 0) := by
    intro h
    have hz := map_dvd (MvPolynomial.eval (G.point 1 0)) h
    have hz' : MvPolynomial.eval (G.point 1 0) (graphLine (G.row 1)) = 0 := by
      simp [eval_graphLine, point]
    rw [hz', zero_dvd_iff] at hz
    exact G.row_nonzero_at_other_row (by decide : (0 : Fin 3) ≠ 1) 0 hz
  have hp : Prime (graphLine (G.row 1)) := (graphLine_irreducible _).prime
  obtain ⟨Q, hQ⟩ := (hp.dvd_mul.mp (hR ▸ hD 1 (by decide))).resolve_left hndvd
  have hform : D = graphLine (G.row 0) * (graphLine (G.row 1) * Q) := by rw [hR, hQ]
  have hq : Q.totalDegree ≤ 1 := by
    by_cases h : Q = 0
    · simp [h]
    · have hu (i : Fin 3) : graphLine (G.row i) ≠ 0 := (graphLine_irreducible _).ne_zero
      rw [hform, MvPolynomial.totalDegree_mul_of_isDomain (hu 0) (mul_ne_zero (hu 1) h),
        MvPolynomial.totalDegree_mul_of_isDomain (hu 1) h, graphLine_degree, graphLine_degree] at hd
      omega
  have hknown (j : Fin 3) (hj : j ≠ 2) : (graphSection (G.row 2) Q).eval (G.abscissa 2 j) = 0 := by
    rw [eval_graphSection]
    have he : MvPolynomial.eval (G.point 2 j) D = 0 := by
      simp [D, hzero _ _ (Or.inr hj), G.columnProduct_zero _ _]
    rw [hform, map_mul, map_mul] at he
    have hz := (mul_eq_zero.mp he).resolve_left (G.row_nonzero_at_other_row (by decide) j)
    exact (mul_eq_zero.mp hz).resolve_left (G.row_nonzero_at_other_row (by decide) j)
  have hsection : graphSection (G.row 2) Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      {G.abscissa 2 0, G.abscissa 2 1}
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hknown 0 (by decide)
      · exact hknown 1 (by decide)
    · have hne := (G.abscissa_injective 2).ne (show (0 : Fin 3) ≠ 1 by decide)
      rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton]
      exact ((graphSection_degree _ _).trans hq).trans_lt (by decide)
  have hz : MvPolynomial.eval (G.point 2 2) Q = 0 := by
    have e := congrArg (Polynomial.eval (G.abscissa 2 2)) hsection
    simpa [point, eval_graphSection] using e
  have hDz : MvPolynomial.eval (G.point 2 2) D = 0 := by simp [hform, hz]
  simpa [D, G.columnProduct_zero _ _] using hDz

end AffineNinePointGrid

end H3ElekesSzabo

/- Restricting collinearity to addition forces a cubic in finitely many steps. -/

namespace H3ElekesSzabo

open MvPolynomial Finset
open scoped BigOperators

variable {K : Type*} [Field K]

def OnGraphLine (l : K × K) (p : Fin 2 → K) : Prop :=
  graphHeight l (p 0) = p 1

/-- On the available labels, three different colors are collinear exactly when their labels add to zero. -/
def AdditiveCollinearityOn (p : (Fin 3 × ℤ) → Fin 2 → K) (L : Set (Fin 3 × ℤ)) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
    ((∃ l, OnGraphLine l (p a) ∧ OnGraphLine l (p b) ∧ OnGraphLine l (p c)) ↔
      a.2 + b.2 + c.2 = 0)

private theorem line_iff_sum_zero {p : (Fin 3 × ℤ) → Fin 2 → K} {L : Set (Fin 3 × ℤ)}
    (h : AdditiveCollinearityOn p L) (f : Fin 3 → Fin 3 × ℤ)
    (hm : ∀ i, f i ∈ L) (hi : Function.Injective fun i => (f i).1) :
    (∃ l, ∀ i, OnGraphLine l (p (f i))) ↔ (∑ i, (f i).2) = 0 := by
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

/-- The integer grids lift to geometric nine-point grids on a local additive chart. -/
theorem forcesNinth_of_additive_chart {p : (Fin 3 × ℤ) → Fin 2 → K} {L : Set (Fin 3 × ℤ)}
    (h : AdditiveCollinearityOn p L) (hsep : Set.InjOn p L)
    (G : AdditiveNinePointGrid) (hm : ∀ i j, G.label i j ∈ L)
    (f : MvPolynomial (Fin 2) K) (hf : f.totalDegree ≤ 3) :
    ForcesNinth (fun a => MvPolynomial.eval (p a) f = 0) G := by
  classical
  have hr (i : Fin 3) : ∃ l, ∀ j, OnGraphLine l (p (G.label i j)) :=
    (line_iff_sum_zero h _ (hm i) (G.rowColors i)).mpr (G.rowSum i)
  have hc (j : Fin 3) : ∃ l, ∀ i, OnGraphLine l (p (G.label i j)) :=
    (line_iff_sum_zero h _ (fun i => hm i j) (G.columnColors j)).mpr (G.columnSum j)
  choose row hrow using hr
  choose col hcol using hc
  have hcross (i j : Fin 3) : (row i).1 ≠ (col j).1 := by
    intro hs
    have he : row i = col j := by
      apply Prod.ext hs
      have hmatch := (hrow i j).trans (hcol j i).symm
      simpa only [graphHeight, hs, add_right_inj] using hmatch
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
    have hl (k : Fin 3) : OnGraphLine (row i) (p (labels k)) := by
      by_cases hk : k = j'
      · simpa [labels, hk, he, v] using hcol j i'
      · simpa [labels, hk] using hrow i k
    have hadd := (line_iff_sum_zero h labels hlm hli).mp ⟨row i, hl⟩
    have hsub : (∑ k, ((labels k).2 - (G.label i k).2)) = 0 := by
      rw [Finset.sum_sub_distrib, hadd, G.rowSum, sub_self]
    rw [Finset.sum_eq_single j'] at hsub
    · have hv : v.2 = (G.label i j').2 := sub_eq_zero.mp (by simpa [labels] using hsub)
      have hidx : (i', j) = (i, j') := G.distinct (Prod.ext hj'.symm hv)
      exact hi' (congrArg Prod.fst hidx)
    · intro k _ hk
      simp [labels, hk]
    · simp
  let grid : AffineNinePointGrid K := {
    row := row
    column := col
    abscissa := fun i j => p (G.label i j) 0
    meet := fun i j => (hrow i j).trans (hcol j i).symm
    crossSlope := hcross
    distinct := by
      intro i j hij
      apply G.distinct (hsep (hm i.1 i.2) (hm j.1 j.2) ?_)
      funext k
      fin_cases k
      · exact congrArg Prod.fst hij
      · exact (hrow i.1 i.2).symm.trans
          ((congrArg Prod.snd hij).trans (hrow j.1 j.2)) }
  have hpoint (i j : Fin 3) : grid.point i j = p (G.label i j) := by
    funext k
    fin_cases k
    · rfl
    · exact hrow i j
  intro hzero
  rw [← hpoint]
  exact grid.ninth_of_eight f hf (fun i j hij => hpoint i j |>.symm ▸ hzero i j hij)

def LabelWindow (n : ℕ) : Set (Fin 3 × ℤ) :=
  {a | a.2 ∈ Set.Icc (-(n : ℤ) - 5) ((n : ℤ) + 5)}

end H3ElekesSzabo

namespace H3ElekesSzabo

open Finset MvPolynomial

noncomputable def cubic (v : Fin 10 → ℝ) : MvPolynomial (Fin 2) ℝ :=
  ∑ j, monomial (cubicIndex j) (v j)

private theorem cubic_ne_zero {v : Fin 10 → ℝ} (hv : v ≠ 0) : cubic v ≠ 0 := by
  intro h
  apply hv
  funext i
  have e := congrArg (coeff (cubicIndex i)) h
  simpa [cubic, coeff_sum, coeff_monomial, cubicIndex_injective.eq_iff] using e

private theorem cubic_degree (v : Fin 10 → ℝ) : (cubic v).totalDegree ≤ 3 := by
  apply (totalDegree_finsetSum _ _).trans
  exact Finset.sup_le fun j _ =>
    (totalDegree_monomial_le _ _).trans (cubicIndex_degree j)

private theorem normalized_cubic_through (p : Fin 9 → (Fin 2 → ℝ)) :
    ∃ v : Fin 10 → ℝ, ‖v‖ = 1 ∧ ∀ i, eval (p i) (cubic v) = 0 := by
  classical
  let M : Matrix (Fin 9) (Fin 10) ℝ := fun i j => eval (p i) (monomial (cubicIndex j) 1)
  have hker : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let u := ‖v‖⁻¹ • v
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv₀
  refine ⟨u, ?_, ?_⟩
  · simp [u, norm_smul, hnorm]
  · intro i
    have e := congrFun (LinearMap.mem_ker.mp
      (Submodule.smul_mem (LinearMap.ker M.mulVecLin) ‖v‖⁻¹ hv)) i
    rw [Matrix.mulVecLin_apply] at e
    simpa [u, M, cubic, Matrix.mulVec, dotProduct, eval_monomial, mul_comm] using e

private theorem cubic_on_integer_grid (N : ℕ) (p : (Fin 3 × ℤ) → Fin 2 → ℝ)
    (hchart : AdditiveCollinearityOn p (LabelWindow N))
    (hsep : Set.InjOn p (LabelWindow N)) :
    ∃ v : Fin 10 → ℝ, ‖v‖ = 1 ∧
      ∀ k : ℕ, k ≤ N → MvPolynomial.eval (p (0, k)) (cubic v) = 0 := by
  classical
  let seeds : Fin 9 → Fin 3 × ℤ :=
    ![(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, -4), (2, -3), (2, -2)]
  obtain ⟨v, hv, hvseed⟩ := normalized_cubic_through (p ∘ seeds)
  let A (k : ℤ) : Prop := eval (p (0,k)) (cubic v) = 0
  let B (k : ℤ) : Prop := eval (p (1,k)) (cubic v) = 0
  let C (k : ℤ) : Prop := eval (p (2,k)) (cubic v) = 0
  have seed : CubicSeed A B C 0 0 := by
    refine ⟨?_, ?_, ?_⟩
    · intro k hlo hhi
      interval_cases k
      · exact hvseed 0
      · exact hvseed 1
      · exact hvseed 2
    · intro k hlo hhi
      interval_cases k
      · exact hvseed 3
      · exact hvseed 4
      · exact hvseed 5
    · intro k hlo hhi
      interval_cases k
      · exact hvseed 6
      · exact hvseed 7
      · exact hvseed 8
  have hP (a : Fin 3 × ℤ) :
      ![A,B,C] a.1 a.2 = (eval (p a) (cubic v) = 0) := by
    obtain ⟨i,k⟩ := a
    fin_cases i <;> rfl
  have run := cubic_seed_along_axes N seed (fun a b hab hseed => cubic_extension_from_grids hseed
    (fun k => by
      simp only [ForcesNinth, hP]
      exact forcesNinth_of_additive_chart hchart hsep (cubicExtensionGrid a b k)
        (fun i j => cubicExtensionGrid_label_mem hab.le k i j) (cubic v) (cubic_degree v)))
  exact ⟨v, hv, fun k hk => by simpa [A] using (run k hk).1.1 0 le_rfl (by decide)⟩

open Set

private theorem rational_grid_cubic (p : Fin 3 → ℝ → Fin 2 → ℝ)
    (hsep : InjOn (fun a : Fin 3 × ℝ => p a.1 a.2) {a | |a.2| ≤ 1})
    (hadd : ∀ (a b c : Fin 3 × ℝ), |a.2| ≤ 1 → |b.2| ≤ 1 → |c.2| ≤ 1 →
      a.1 ≠ b.1 → a.1 ≠ c.1 → b.1 ≠ c.1 →
      ((∃ l, OnGraphLine l (p a.1 a.2) ∧ OnGraphLine l (p b.1 b.2) ∧
        OnGraphLine l (p c.1 c.2)) ↔ a.2 + b.2 + c.2 = 0)) :
    ∃ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 ∧ Q.totalDegree ≤ 3 ∧
      ∀ q : ℚ, |(q : ℝ)| ≤ 1 → eval (p 0 ((q : ℝ) / 10)) Q = 0 := by
  classical
  let RatUnit := {q : ℚ // |(q : ℝ)| ≤ 1}
  let zeros (q : RatUnit) := {v : Fin 10 → ℝ | eval (p 0 ((q.val : ℝ) / 10)) (cubic v) = 0}
  have hclosed (q : RatUnit) : IsClosed (zeros q) := by
    apply isClosed_eq _ continuous_const
    simp only [cubic, map_sum, eval_monomial]
    fun_prop
  obtain ⟨v, hv, hall⟩ :=
    (isCompact_sphere (0 : Fin 10 → ℝ) 1).inter_iInter_nonempty zeros hclosed (by
      intro T
      let D := ∏ q ∈ T, q.val.den
      have hD : 0 < D := Finset.prod_pos fun q _ => q.val.den_pos
      have hDreal : 0 < (D : ℝ) := by exact_mod_cast hD
      have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
      let shift : Fin 3 → ℝ := ![-(D : ℝ), 0, (D : ℝ)]
      let param (u : Fin 3 × ℤ) : Fin 3 × ℝ :=
        (u.1, ((u.2 : ℝ) + shift u.1) / (10 * (D : ℝ)))
      let P (u : Fin 3 × ℤ) := p (param u).1 (param u).2
      have hparam {u : Fin 3 × ℤ} (hu : u ∈ LabelWindow (2 * D)) :
          |(param u).2| ≤ 1 := by
        obtain ⟨hlo, hhi⟩ := hu
        have hlo' : -(2 * (D : ℝ)) - 5 ≤ (u.2 : ℝ) := by exact_mod_cast hlo
        have hhi' : (u.2 : ℝ) ≤ 2 * (D : ℝ) + 5 := by exact_mod_cast hhi
        have hs (i : Fin 3) : -(D : ℝ) ≤ shift i ∧ shift i ≤ (D : ℝ) := by
          fin_cases i <;> simp [shift]
        change |((u.2 : ℝ) + shift u.1) / (10 * (D : ℝ))| ≤ 1
        rw [abs_le]
        exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [(hs u.1).1]),
          (div_le_iff₀ (by positivity)).mpr (by linarith [(hs u.1).2])⟩
      have hchart : AdditiveCollinearityOn P (LabelWindow (2 * D)) := by
        intro a ha b hb c hc hab hac hbc
        refine (hadd (param a) (param b) (param c) (hparam ha) (hparam hb) (hparam hc)
          hab hac hbc).trans ?_
        have shift_sum (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
            shift i + shift j + shift k = 0 := by
          fin_cases i <;> fin_cases j <;> fin_cases k <;>
            try first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim
          all_goals simp [shift]
        have hsh := shift_sum a.1 b.1 c.1 hab hac hbc
        simp only [param]
        rw [← add_div, ← add_div, div_eq_zero_iff]
        have hd : (10 : ℝ) * D ≠ 0 := by positivity
        rw [or_iff_left hd]
        have hsum : ((a.2 : ℝ) + shift a.1) + ((b.2 : ℝ) + shift b.1) +
            ((c.2 : ℝ) + shift c.1) = ((a.2 + b.2 + c.2 : ℤ) : ℝ) := by
          push_cast
          linarith
        rw [hsum, Int.cast_eq_zero]
      have hpinj : InjOn P (LabelWindow (2 * D)) := by
        intro a ha b hb he
        have hp := hsep (hparam ha) (hparam hb) he
        have hi : a.1 = b.1 := congrArg (fun u : Fin 3 × ℝ => u.1) hp
        have hk := congrArg (fun u : Fin 3 × ℝ => u.2) hp
        change ((a.2 : ℝ) + shift a.1) / (10 * (D : ℝ)) =
          ((b.2 : ℝ) + shift b.1) / (10 * (D : ℝ)) at hk
        rw [hi, div_left_inj' (by positivity : (10 : ℝ) * D ≠ 0), add_left_inj] at hk
        exact Prod.ext hi (by exact_mod_cast hk)
      obtain ⟨v, hv, hV⟩ := cubic_on_integer_grid (2 * D) P hchart hpinj
      refine ⟨v, by simpa [Metric.mem_sphere, dist_eq_norm] using hv, ?_⟩
      rw [mem_iInter]
      intro q
      rw [mem_iInter]
      intro hq
      obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun q : RatUnit => q.val.den) hq
      change D = q.val.den * m at hm
      have hden : (q.val.den : ℝ) ≠ 0 := by exact_mod_cast q.val.den_ne_zero
      let k : ℤ := q.val.num * (m : ℤ)
      have hkr : (k : ℝ) = (q.val : ℝ) * D := by
        rw [Rat.cast_def, hm]
        push_cast
        dsimp [k]
        push_cast
        field_simp
      obtain ⟨hql, hqh⟩ := abs_le.mp q.property
      have hkl : -(D : ℤ) ≤ k := by
        exact_mod_cast (show -(D : ℝ) ≤ (k : ℝ) by rw [hkr]; nlinarith)
      have hkh : k ≤ (D : ℤ) := by
        exact_mod_cast (show (k : ℝ) ≤ D by rw [hkr]; nlinarith)
      let j := (k + (D : ℤ)).toNat
      have hj : (j : ℤ) = k + D := Int.toNat_of_nonneg (by omega)
      have hje : j ≤ 2 * D := by omega
      have hp : (param (0, (j : ℤ))).2 = (q.val : ℝ) / 10 := by
        change (((j : ℤ) : ℝ) + shift 0) / (10 * (D : ℝ)) = _
        rw [hj]
        push_cast
        simp only [shift, Matrix.cons_val_zero]
        rw [add_neg_cancel_right, hkr]
        field_simp
      change eval (p 0 ((q.val : ℝ) / 10)) (cubic v) = 0
      have hJ := hV j hje
      change eval (p 0 (param (0, (j : ℤ))).2) (cubic v) = 0 at hJ
      rwa [hp] at hJ)
  have hv1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_eq_norm] using hv
  refine ⟨cubic v, cubic_ne_zero (fun h => by simp [h] at hv1), cubic_degree v, ?_⟩
  intro q hq
  exact mem_iInter.mp hall (⟨q,hq⟩ : RatUnit)

end H3ElekesSzabo

namespace H3ElekesSzabo

open EuclideanGeometry MvPolynomial Set Filter
open scoped Topology

private theorem graph_collinear {u v w : ℝ²} (huv : u 1 ≠ v 1) :
    (∃ l : ℝ × ℝ, OnGraphLine l ![u 1, u 0] ∧ OnGraphLine l ![v 1, v 0] ∧
      OnGraphLine l ![w 1, w 0]) ↔ Collinear ℝ ({u,v,w} : Set ℝ²) := by
  have hd : v 1 - u 1 ≠ 0 := sub_ne_zero.mpr huv.symm
  have lineCoord (t : ℝ) (i : Fin 2) :
      AffineMap.lineMap u v t i = t * (v i - u i) + u i := by
    simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.smul_apply,
      PiLp.sub_apply, PiLp.add_apply]
  constructor
  · rintro ⟨l, h₁, h₂, h₃⟩
    change l.1 * u 1 + l.2 = u 0 at h₁
    change l.1 * v 1 + l.2 = v 0 at h₂
    change l.1 * w 1 + l.2 = w 0 at h₃
    have hm : w ∈ line[ℝ,u,v] := by
      let t := (w 1 - u 1) / (v 1 - u 1)
      have h₄ : t * (v 1 - u 1) = w 1 - u 1 := div_mul_cancel₀ _ hd
      refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨t, ?_⟩
      ext i
      rw [lineCoord]
      fin_cases i
      · change t * (v 0 - u 0) + u 0 = w 0
        have h₅ := congrArg (fun x : ℝ => t * x) (show v 0 - u 0 = l.1 * (v 1 - u 1) by
          linear_combination h₁ - h₂)
        linear_combination h₅ + l.1 * h₄ + h₃ - h₁
      · change t * (v 1 - u 1) + u 1 = w 1
        linarith
    have hset : ({w,u,v} : Set ℝ²) = {u,v,w} := by ext x; simp [or_comm, or_left_comm]
    simpa only [hset] using collinear_insert_of_mem_affineSpan_pair hm
  · intro hc
    have hpq : u ≠ v := fun h => huv (congrArg (fun x : ℝ² => x 1) h)
    have hm : w ∈ line[ℝ,u,v] :=
      hc.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hpq
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
    let m := (v 0 - u 0) / (v 1 - u 1)
    have hdiv : m * (v 1 - u 1) = v 0 - u 0 := div_mul_cancel₀ _ hd
    refine ⟨(m, u 0 - m * u 1), ?_, ?_, ?_⟩
    · change m * u 1 + (u 0 - m * u 1) = u 0
      ring
    · change m * v 1 + (u 0 - m * u 1) = v 0
      linear_combination hdiv
    · change m * w 1 + (u 0 - m * u 1) = w 0
      rw [← ht, lineCoord, lineCoord]
      linear_combination t * hdiv

private theorem image_contains_interval {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hc : ContinuousOn g (Icc (-b) b)) (hi : InjOn g (Icc (-b) b)) (h0 : g 0 = 0) :
    ∃ a : ℝ, 0 < a ∧ Icc (-a) a ⊆ g '' Icc (-b) b := by
  have hends : -b ≤ b := by linarith
  have hmid : (0 : ℝ) ∈ Icc (-b) b := by constructor <;> linarith
  rcases hc.strictMonoOn_of_injOn_Icc' hends hi with h | h
  · have hL := h (left_mem_Icc.mpr hends) hmid (by linarith : -b < 0)
    have hR := h hmid (right_mem_Icc.mpr hends) hb
    rw [h0] at hL hR
    let a := min (-g (-b)) (g b)
    refine ⟨a, lt_min (by linarith) hR, ?_⟩
    apply Subset.trans _ (intermediate_value_Icc hends hc)
    exact Icc_subset_Icc (by have := min_le_left (-g (-b)) (g b); dsimp [a]; linarith)
      (min_le_right _ _)
  · have hL := h (left_mem_Icc.mpr hends) hmid (by linarith : -b < 0)
    have hR := h hmid (right_mem_Icc.mpr hends) hb
    rw [h0] at hL hR
    let a := min (-g b) (g (-b))
    refine ⟨a, lt_min (by linarith) hL, ?_⟩
    apply Subset.trans _ (intermediate_value_Icc' hends hc)
    exact Icc_subset_Icc (by have := min_le_left (-g b) (g (-b)); dsimp [a]; linarith)
      (min_le_right _ _)

private theorem continuous_colored_band {r : ℝ} (hr : 0 < r)
    {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Ioo (-r) r))
    (h01 : f 0 0 < f 1 0) (h12 : f 1 0 < f 2 0) :
    ∃ b : ℝ, 0 < b ∧ b < r ∧
      ∀ i j : Fin 3, ∀ x ∈ Icc (-b) b, ∀ y ∈ Icc (-b) b, i ≠ j → f i x ≠ f j y := by
  let ε := min (f 1 0 - f 0 0) (f 2 0 - f 1 0) / 4
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr h01) (sub_pos.mpr h12)) (by norm_num)
  have h0 : (0 : ℝ) ∈ Ioo (-r) r := by constructor <;> linarith
  have hnear : ∀ᶠ x in nhds (0 : ℝ), ∀ i : Fin 3, |f i x - f i 0| < ε := by
    have hh (i : Fin 3) : ∀ᶠ x in nhds (0 : ℝ), |f i x - f i 0| < ε := by
      have ht := ((hf i).continuousAt (isOpen_Ioo.mem_nhds h0)).eventually
        (Metric.ball_mem_nhds (f i 0) hε)
      simpa [Metric.mem_ball, Real.dist_eq] using ht
    simpa using (Set.finite_univ.eventually_all (l := nhds (0 : ℝ))).mpr
      (fun i (_ : i ∈ (Set.univ : Set (Fin 3))) => hh i)
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let b := min (d / 2) (r / 2)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbd : b ≤ d / 2 := min_le_left _ _
  have hbr : b ≤ r / 2 := min_le_right _ _
  refine ⟨b, hb, by linarith, ?_⟩
  intro i j x hx y hy hij
  have hxb : x ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hyb : y ∈ Metric.ball (0 : ℝ) d := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxnear := hball hxb i
  have hynear := hball hyb j
  have hε₁ : 4 * ε ≤ f 1 0 - f 0 0 := by
    dsimp [ε]; linarith [min_le_left (f 1 0 - f 0 0) (f 2 0 - f 1 0)]
  have hε₂ : 4 * ε ≤ f 2 0 - f 1 0 := by
    dsimp [ε]; linarith [min_le_right (f 1 0 - f 0 0) (f 2 0 - f 1 0)]
  have hcenter : 4 * ε ≤ |f i 0 - f j 0| := by
    fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
    · change _ ≤ |f 0 0 - f 1 0|
      exact (by linarith only [hε₁] : 4 * ε ≤ -(f 0 0 - f 1 0)).trans (neg_le_abs _)
    · change _ ≤ |f 0 0 - f 2 0|
      exact (by linarith only [hε₁, hε₂, hε] : 4 * ε ≤ -(f 0 0 - f 2 0)).trans (neg_le_abs _)
    · change _ ≤ |f 1 0 - f 0 0|
      exact hε₁.trans (le_abs_self _)
    · change _ ≤ |f 1 0 - f 2 0|
      exact (by linarith only [hε₂] : 4 * ε ≤ -(f 1 0 - f 2 0)).trans (neg_le_abs _)
    · change _ ≤ |f 2 0 - f 0 0|
      exact (by linarith only [hε₁, hε₂, hε] : 4 * ε ≤ f 2 0 - f 0 0).trans (le_abs_self _)
    · change _ ≤ |f 2 0 - f 1 0|
      exact hε₂.trans (le_abs_self _)
  intro he
  have hlt : |f i 0 - f j 0| < 2 * ε := by
    rw [show f i 0 - f j 0 = (f i 0 - f i x) + (f j y - f j 0) by linarith]
    have hrev : |f i 0 - f i x| < ε := by
      rw [abs_sub_comm]
      exact hxnear
    exact (abs_add_le _ _).trans_lt (by linarith)
  linarith

private theorem eval_continuousAt_graph (F : MvPolynomial (Fin 2) ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousAt f x) :
    ContinuousAt (fun u : ℝ => eval (![f u, u] : Fin 2 → ℝ) F) x := by
  have he (u : ℝ) : eval (![f u,u] : Fin 2 → ℝ) F =
      ∑ m ∈ F.support, F.coeff m * (f u) ^ m 0 * u ^ m 1 := by
    conv_lhs => rw [F.as_sum, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [mul_assoc]
  simp only [he]
  fun_prop

private theorem pullback_cubic (e : ℝ² ≃ᵃ[ℝ] ℝ²)
    (F : MvPolynomial (Fin 2) ℝ) (hF : F ≠ 0) (hd : F.totalDegree ≤ 3) :
    ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ 3 ∧
      ∀ x : ℝ², eval (fun i => x i) G = eval (![(e x) 1, (e x) 0] : Fin 2 → ℝ) F := by
  let b₀ : ℝ² := EuclideanSpace.single 0 1
  let b₁ : ℝ² := EuclideanSpace.single 1 1
  let σ := Equiv.swap (0 : Fin 2) 1
  let A (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
    C ((e 0) (σ i)) + C ((e.linear b₀) (σ i)) * X 0 + C ((e.linear b₁) (σ i)) * X 1
  let G := MvPolynomial.aeval A F
  have hA (i : Fin 2) : (A i).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · exact (totalDegree_add _ _).trans (max_le (by simp)
        ((totalDegree_mul _ _).trans (by simp)))
    · exact (totalDegree_mul _ _).trans (by simp)
  have hdeg : G.totalDegree ≤ F.totalDegree := by
    change (MvPolynomial.aeval A F).totalDegree ≤ F.totalDegree
    conv_lhs => rw [F.as_sum, map_sum]
    apply totalDegree_finsetSum_le
    intro m hm
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    have hprod (i : Fin 2) : (A i ^ m i).totalDegree ≤ m i :=
      (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hA i))
    apply (totalDegree_mul _ _).trans
    simp only [MvPolynomial.algebraMap_eq, totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ((add_le_add (hprod 0) (hprod 1)).trans ?_)
    change exponentDegree m ≤ F.totalDegree
    rw [exponentDegree_eq_sum]
    exact le_totalDegree hm
  have hcoords (x : ℝ²) (i : Fin 2) : eval (fun j => x j) (A i) = (e x) (σ i) := by
    have hx : x = x 0 • b₀ + x 1 • b₁ := by
      ext j
      fin_cases j <;> simp [b₀, b₁, PiLp.add_apply, PiLp.smul_apply]
    have hp : e x = e.linear x + e 0 := by
      simpa [vadd_eq_add] using e.map_vadd (0 : ℝ²) x
    have he : e.linear x = x 0 • e.linear b₀ + x 1 • e.linear b₁ := by
      conv_lhs => rw [hx]
      simp
    rw [hp, he]
    simp [A, PiLp.add_apply, PiLp.smul_apply]
    ring
  have heval (x : ℝ²) : eval (fun i => x i) G =
      eval (![(e x) 1, (e x) 0] : Fin 2 → ℝ) F := by
    have he : (MvPolynomial.eval (fun i => x i)).comp (MvPolynomial.aeval A).toRingHom =
        MvPolynomial.eval (![(e x) 1, (e x) 0] : Fin 2 → ℝ) := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i
        have hc := hcoords x i
        fin_cases i <;> simpa [σ] using hc
    exact RingHom.congr_fun he F
  refine ⟨G, ?_, hdeg.trans hd, heval⟩
  intro hG
  apply hF
  apply MvPolynomial.funext
  intro z
  let x := e.symm (WithLp.toLp 2 (![z 1, z 0] : Fin 2 → ℝ))
  have hz : (![(e x) 1,(e x) 0] : Fin 2 → ℝ) = z := by
    funext i
    fin_cases i <;> simp [x]
  simpa only [hG, map_zero, hz] using (heval x).symm

end H3ElekesSzabo

open EuclideanGeometry MvPolynomial H3ElekesSzabo
open Set Filter
open scoped Topology

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R1_H1_R1.H2 := by
  classical
  intro e r f g hr I P hc hord _ huniform h0
  have hzero : (0 : ℝ) ∈ Ioo (-r) r := by constructor <;> linarith
  obtain ⟨b, hb, hbr, hband⟩ := continuous_colored_band hr (fun i => (hc i).1)
    (hord 0 hzero).1 (hord 0 hzero).2
  have hsub : Icc (-b) b ⊆ Ioo (-r) r := Icc_subset_Ioo (by linarith) hbr
  choose a ha himage using fun i : Fin 3 =>
    image_contains_interval hb ((hc i).2.1.mono hsub) ((hc i).2.2.mono hsub) (h0 i)
  let s₀ := min (a 0) (min (a 1) (a 2))
  have hs₀ : 0 < s₀ := lt_min (ha 0) (lt_min (ha 1) (ha 2))
  have hs₀a (i : Fin 3) : s₀ ≤ a i := by
    fin_cases i
    · exact min_le_left .. 
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have existsPre (i : Fin 3) (v : ℝ) (hv : |v| ≤ 1) :
      ∃ x ∈ Icc (-b) b, g i x = s₀ * v := by
    apply himage i
    obtain ⟨hlo,hhi⟩ := abs_le.mp hv
    have hle := hs₀a i
    constructor <;> nlinarith
  choose pre hpre hvalue using existsPre
  let xval (i : Fin 3) (v : ℝ) : ℝ := if h : |v| ≤ 1 then pre i v h else 0
  have hmem (i : Fin 3) {v : ℝ} (hv : |v| ≤ 1) :
      xval i v ∈ Icc (-b) b := by simpa [xval, hv] using hpre i v hv
  have hgx (i : Fin 3) {v : ℝ} (hv : |v| ≤ 1) :
      g i (xval i v) = s₀ * v := by simpa [xval, hv] using hvalue i v hv
  let φ (i : Fin 3) (v : ℝ) : Fin 2 → ℝ := ![f i (xval i v), xval i v]
  have hφ : InjOn (fun a : Fin 3 × ℝ => φ a.1 a.2) {a | |a.2| ≤ 1} := by
    intro u hu v hv he
    have h1 : u.1 = v.1 := by
      by_contra hne
      exact hband _ _ _ (hmem _ hu) _ (hmem _ hv) hne (congrFun he 0)
    refine Prod.ext h1 ?_
    have h2 : xval u.1 u.2 = xval v.1 v.2 := congrFun he 1
    have h3 := congrArg (g u.1) h2
    rw [hgx _ hu, h1, hgx _ hv] at h3
    exact mul_left_cancel₀ hs₀.ne' h3
  have reorder (i j k : Fin 3) (x y z : ℝ) (hx : x ∈ Ioo (-r) r)
      (hy : y ∈ Ioo (-r) r) (hz : z ∈ Ioo (-r) r) (hij : i ≠ j) (hik : i ≠ k)
      (hjk : j ≠ k) :
      Collinear ℝ ({P i x,P j y,P k z} : Set ℝ²) ↔
        g i x + g j y + g k z = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      try first | exact (hij rfl).elim | exact (hik rfl).elim | exact (hjk rfl).elim
    · exact huniform x hx y hy z hz
    · change Collinear ℝ ({P 0 x, P 2 y, P 1 z} : Set ℝ²) ↔ g 0 x + g 2 y + g 1 z = 0
      have hp : ({P 0 x, P 2 y, P 1 z} : Set ℝ²) = {P 0 x, P 1 z, P 2 y} := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hp, show g 0 x + g 2 y + g 1 z = g 0 x + g 1 z + g 2 y by ring]
      exact huniform x hx z hz y hy
    · change Collinear ℝ ({P 1 x, P 0 y, P 2 z} : Set ℝ²) ↔ g 1 x + g 0 y + g 2 z = 0
      have hp : ({P 1 x, P 0 y, P 2 z} : Set ℝ²) = {P 0 y, P 1 x, P 2 z} := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hp, show g 1 x + g 0 y + g 2 z = g 0 y + g 1 x + g 2 z by ring]
      exact huniform y hy x hx z hz
    · change Collinear ℝ ({P 1 x, P 2 y, P 0 z} : Set ℝ²) ↔ g 1 x + g 2 y + g 0 z = 0
      have hp : ({P 1 x, P 2 y, P 0 z} : Set ℝ²) = {P 0 z, P 1 x, P 2 y} := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hp, show g 1 x + g 2 y + g 0 z = g 0 z + g 1 x + g 2 y by ring]
      exact huniform z hz x hx y hy
    · change Collinear ℝ ({P 2 x, P 0 y, P 1 z} : Set ℝ²) ↔ g 2 x + g 0 y + g 1 z = 0
      have hp : ({P 2 x, P 0 y, P 1 z} : Set ℝ²) = {P 0 y, P 1 z, P 2 x} := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hp, show g 2 x + g 0 y + g 1 z = g 0 y + g 1 z + g 2 x by ring]
      exact huniform y hy z hz x hx
    · change Collinear ℝ ({P 2 x, P 1 y, P 0 z} : Set ℝ²) ↔ g 2 x + g 1 y + g 0 z = 0
      have hp : ({P 2 x, P 1 y, P 0 z} : Set ℝ²) = {P 0 z, P 1 y, P 2 x} := by
        ext t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [hp, show g 2 x + g 1 y + g 0 z = g 0 z + g 1 y + g 2 x by ring]
      exact huniform z hz y hy x hx
  obtain ⟨F, hF, hFd, hrats⟩ := rational_grid_cubic φ hφ (by
    intro u v w hu hv hw huv huw hvw
    let x := xval u.1 u.2
    let y := xval v.1 v.2
    let z := xval w.1 w.2
    have hx := hmem u.1 hu
    have hy := hmem v.1 hv
    have hz := hmem w.1 hw
    have hband' : (P u.1 x) 1 ≠ (P v.1 y) 1 :=
      hband _ _ _ hx _ hy huv
    refine (graph_collinear (w := P w.1 z) hband').trans
      ((reorder _ _ _ _ _ _ (hsub hx) (hsub hy) (hsub hz) huv huw hvw).trans ?_)
    rw [hgx _ hu, hgx _ hv, hgx _ hw, ← mul_add, ← mul_add]
    simp [hs₀.ne'])
  have rational_zero {v : ℝ} (hv : v ∈ Icc (-b) b) {q : ℚ} (hq : |(q : ℝ)| ≤ 1)
      (heq : g 0 v = s₀ * ((q : ℝ) / 10)) :
      eval (![f 0 v,v] : Fin 2 → ℝ) F = 0 := by
    have hq' : |((q : ℝ) / 10)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10)]
      linarith
    have ev : v = xval 0 ((q : ℝ) / 10) :=
      (hc 0).2.2 (hsub hv) (hsub (hmem _ hq')) (heq.trans (hgx _ hq').symm)
    rw [ev]
    exact hrats q hq
  have near : ∀ᶠ x in nhds (0 : ℝ), |g 0 x| < s₀ / 10 := by
    have ht := ((hc 0).2.1.continuousAt (isOpen_Ioo.mem_nhds hzero)).eventually
      (Metric.ball_mem_nhds (g 0 0) (by positivity : 0 < s₀ / 10))
    simpa [Metric.mem_ball, Real.dist_eq, h0 0] using ht
  obtain ⟨d, hd, hnear⟩ := Metric.mem_nhds_iff.mp near
  let s := min (b / 2) (d / 2)
  have hs : 0 < s := lt_min (by positivity) (by positivity)
  have hsb : s ≤ b / 2 := min_le_left .. 
  have hsd : s ≤ d / 2 := min_le_right ..
  have hsbr : s ≤ b := by linarith
  have hsmall {v : ℝ} (hv : v ∈ Ioo (-s) s) : |g 0 v| < s₀ / 10 := by
    apply hnear
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hzero_arc (x : ℝ) (hx : x ∈ Ioo (-s) s) :
      eval (![f 0 x,x] : Fin 2 → ℝ) F = 0 := by
    by_contra hne
    let E (u : ℝ) := eval (![f 0 u,u] : Fin 2 → ℝ) F
    have hsB : Ioo (-s) s ⊆ Icc (-b) b := by
      intro u hu
      exact ⟨by linarith [hu.1], le_trans hu.2.le hsbr⟩
    have hcE : ContinuousAt E x :=
      eval_continuousAt_graph F ((hc 0).1.continuousAt (isOpen_Ioo.mem_nhds (hsub (hsB hx))))
    have hN : ∀ᶠ u in nhds x, E u ≠ 0 :=
      hcE.eventually (isClosed_singleton.isOpen_compl.mem_nhds (show E x ≠ 0 from hne))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hN
    let y := x + min (ε / 2) ((s - x) / 2)
    have hypos : 0 < min (ε / 2) ((s - x) / 2) :=
      lt_min (by positivity) (by linarith [hx.2])
    have hxy : x < y := by dsimp [y]; linarith
    have hyS : y < s := by dsimp [y]; linarith [min_le_right (ε / 2) ((s - x) / 2), hx.2]
    have hy : y ∈ Ioo (-s) s := ⟨hx.1.trans hxy, hyS⟩
    have hgxy : g 0 x ≠ g 0 y := fun h => hxy.ne
      ((hc 0).2.2 (hsub (hsB hx)) (hsub (hsB hy)) h)
    let lo := min (g 0 x) (g 0 y)
    let hi := max (g 0 x) (g 0 y)
    have hlt : lo < hi := min_lt_max.mpr hgxy
    obtain ⟨q, hqL, hqU⟩ := exists_rat_btwn
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt (by norm_num : (0:ℝ) < 10)) hs₀)
    have hlo : lo < s₀ * ((q : ℝ) / 10) := by
      have e := (div_lt_iff₀ hs₀).mp hqL
      linarith
    have hhi : s₀ * ((q : ℝ) / 10) < hi := by
      have e := (lt_div_iff₀ hs₀).mp hqU
      linarith
    have hq : |(q : ℝ)| ≤ 1 := by
      obtain ⟨hxL, hxU⟩ := abs_lt.mp (hsmall hx)
      obtain ⟨hyL, hyU⟩ := abs_lt.mp (hsmall hy)
      have hL : -(s₀ / 10) < lo := lt_min hxL hyL
      have hU : hi < s₀ / 10 := max_lt hxU hyU
      rw [abs_le]
      constructor
      · by_contra! hh
        have h := mul_lt_mul_of_pos_left hh hs₀
        linarith
      · by_contra! hh
        have h := mul_lt_mul_of_pos_left hh hs₀
        linarith
    have hiSub : Icc x y ⊆ Ioo (-s) s :=
      Icc_subset_Ioo hx.1 hy.2
    have hcg : ContinuousOn (g 0) (Icc x y) := (hc 0).2.1.mono (hiSub.trans (hsB.trans hsub))
    have hbetween : s₀ * ((q : ℝ) / 10) ∈ g 0 '' Icc x y := by
      rcases le_total (g 0 x) (g 0 y) with h | h
      · apply intermediate_value_Icc hxy.le hcg
        exact ⟨by simpa [lo, min_eq_left h] using hlo.le, by simpa [hi, max_eq_right h] using hhi.le⟩
      · apply intermediate_value_Icc' hxy.le hcg
        exact ⟨by simpa [lo, min_eq_right h] using hlo.le, by simpa [hi, max_eq_left h] using hhi.le⟩
    obtain ⟨w, hw, heq⟩ := hbetween
    have hwBall : w ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hw.1)]
      have hU := min_le_left (ε / 2) ((s-x) / 2)
      have hY : y ≤ x + ε / 2 := by dsimp [y]; linarith
      linarith [hw.2]
    exact hball hwBall (rational_zero (hsB (hiSub hw)) hq heq)
  obtain ⟨G, hG, hGd, heval⟩ := pullback_cubic e F hF hFd
  refine ⟨G, s, hG, hGd, hs, hsbr.trans hbr.le, ?_⟩
  intro x hx
  rw [heval, e.apply_symm_apply]
  exact hzero_arc x hx
