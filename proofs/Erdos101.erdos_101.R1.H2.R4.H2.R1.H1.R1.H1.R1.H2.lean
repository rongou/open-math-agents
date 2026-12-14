import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos101.erdos_101.R1.H2.R4.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R4.H2.R1.H1.R1.H1.R1
-- Credit: @YevhenDiachenko0 (retargeted copy; the proof itself is the merged main proof cited below)
-- H2 has the same text as hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R4.H2.R1.H1.R1.H1.R2, proved on main.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos101.erdos_101.R1.H2.R4.H2.R1.H1.R1.H1.R2.H2.lean

/- Affine Bézout proof by @ubuwaits, adapted from the sibling secant locus proof. -/
noncomputable section

namespace Erdos101CurveIntersections

open EuclideanGeometry MvPolynomial
open scoped Classical

private abbrev Poly := MvPolynomial (Fin 2) ℝ
private abbrev V (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    (m.sum fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private def exponentEquiv (t : ℕ) :
    {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} ≃
      (Σ k : Fin (t+1), Fin (k.val+1)) where
  toFun m :=
    ⟨⟨m.val 0 + m.val 1, by have := m.property; rw [exponent_sum] at this; omega⟩,
     ⟨m.val 0, by dsimp; omega⟩⟩
  invFun p :=
    ⟨Finsupp.equivFunOnFinite.symm ![p.2.val,p.1.val-p.2.val], by
      rw [exponent_sum]
      change p.2.val + (p.1.val - p.2.val) ≤ t
      have := p.2.isLt
      have := p.1.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i
    · rfl
    · change m.val 0 + m.val 1 - m.val 0 = m.val 1
      omega
  right_inv p := by
    rcases p with ⟨⟨k,hk⟩,⟨j,hj⟩⟩
    change j < k+1 at hj
    have he : j + (k-j) = k := by omega
    apply Sigma.ext
    · exact Fin.ext he
    · exact (Fin.heq_ext_iff (congrArg (· + 1) he)).2 rfl

lemma twice_dimension (t : ℕ) :
    2 * Module.finrank ℝ (V t) = (t+1)*(t+2) := by
  classical
  change 2 * Module.finrank ℝ (restrictSupport ℝ {m : Fin 2 →₀ ℕ | (m.sum fun _ e => e) ≤ t}) = _
  rw [Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
  change 2 * Nat.card {m : Fin 2 →₀ ℕ // (m.sum fun _ e => e) ≤ t} = _
  rw [Nat.card_congr (exponentEquiv t), Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    nlinarith only [ih]

private lemma pair_indicator {p q : ℝ²} (hne : p ≠ q) :
    ∃ F : Poly, eval (fun i => p i) F = 1 ∧ eval (fun i => q i) F = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, p i ≠ q i := by
    by_contra! h
    exact hne (by ext i; exact h i)
  exact ⟨C ((p i-q i)⁻¹) * (X i - C (q i)), by simp [sub_ne_zero.mpr hi], by simp⟩

private lemma indicator (S : Finset ℝ²) (p : S) :
    ∃ F : Poly, ∀ q : S, eval (fun i => q.val i) F = if p = q then 1 else 0 := by
  classical
  have factors (q : {q : S // q ≠ p}) :=
    pair_indicator (p := p.val) (q := q.val.val) (fun h => q.property (Subtype.ext h.symm))
  let L := fun q => (factors q).choose
  refine ⟨∏ q, L q, ?_⟩
  intro q
  rw [map_prod]
  by_cases he : p = q
  · subst q
    simp [show ∀ q, eval (fun i => p.val i) (L q) = 1 from fun q => (factors q).choose_spec.1]
  · rw [if_neg he]
    let j : {r : S // r ≠ p} := ⟨q, Ne.symm he⟩
    have hz : eval (fun i => q.val i) (L j) = 0 := (factors j).choose_spec.2
    exact Finset.prod_eq_zero (f := fun r => eval (fun i => q.val i) (L r)) (Finset.mem_univ j) hz

private def evaluation (S : Finset ℝ²) (n : ℕ) : V n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi (fun p => (aeval (fun i => p.val i) : Poly →ₐ[ℝ] ℝ).toLinearMap.comp (V n).subtype)

private lemma interpolation (S : Finset ℝ²) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → Function.Surjective (evaluation S n) := by
  classical
  choose Q hQ using indicator S
  refine ⟨Finset.univ.sup (fun p => (Q p).totalDegree),?_⟩
  intro n hn f
  let P (p : S) : V n := ⟨Q p, (mem_restrictTotalDegree _ _ _).mpr
    ((Finset.le_sup (f := fun p => (Q p).totalDegree) (Finset.mem_univ p)).trans hn)⟩
  have hP (p q : S) : evaluation S n (P p) q = if p = q then 1 else 0 := hQ p q
  refine ⟨∑ p : S, f p • P p, ?_⟩
  ext q
  simp [map_sum,Finset.sum_apply,hP]

def multiples (F : Poly) (s n : ℕ) (h : F.totalDegree + s ≤ n) : V s →ₗ[ℝ] V n :=
  (((Algebra.lmul ℝ Poly) F).comp (V s).subtype).codRestrict (V n) (fun Q =>
    (mem_restrictTotalDegree _ _ _).mpr ((totalDegree_mul F Q.val).trans
      ((Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).mp Q.property) _).trans h)))

private lemma multiples_injective (F : Poly) (hF : F ≠ 0) (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    Function.Injective (multiples F s n h) := by
  intro A B he
  exact Subtype.ext (mul_left_cancel₀ hF (congrArg Subtype.val he))

private lemma multiples_vanish (S : Finset ℝ²) (F : Poly)
    (hzero : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (s n : ℕ) (h : F.totalDegree + s ≤ n) :
    LinearMap.range (multiples F s n h) ≤ LinearMap.ker (evaluation S n) := by
  rintro _ ⟨Q,rfl⟩
  apply LinearMap.mem_ker.mpr
  funext p
  change eval (fun i => p.val i) (F * Q.val) = 0
  simp [hzero p p.property]

/-- The affine Bézout bound on distinct real points. The first polynomial
is irreducible and does not divide the second. No general-position or
smoothness assumptions on the points are required. -/
theorem card_common_zeros_le (S : Finset ℝ²) (F G : MvPolynomial (Fin 2) ℝ)
    (hF : Irreducible F) (hdiv : ¬ F ∣ G)
    (hzF : ∀ p ∈ S, eval (fun i => p i) F = 0)
    (hzG : ∀ p ∈ S, eval (fun i => p i) G = 0) :
    S.card ≤ F.totalDegree * G.totalDegree := by
  classical
  obtain ⟨k,hk⟩ := interpolation S
  let d := F.totalDegree
  let e := G.totalDegree
  let t := d+e+k
  have hG : G ≠ 0 := by rintro rfl; exact hdiv (dvd_zero _)
  have hp : (F*G).totalDegree + k ≤ t := by
    rw [totalDegree_mul_of_isDomain hF.ne_zero hG]
  let f := multiples F (e+k) t (by dsimp [t,d]; omega)
  let g := multiples G (d+k) t (by dsimp [t,e]; omega)
  let j := multiples (F*G) k t hp
  have hinter : LinearMap.range f ⊓ LinearMap.range g ≤ LinearMap.range j := by
    rintro P ⟨⟨A,hA⟩,⟨B,hB⟩⟩
    have hAB : F * A.val = G * B.val := congrArg Subtype.val (hA.trans hB.symm)
    have hFB : F ∣ G * B.val := ⟨A.val,hAB.symm⟩
    obtain ⟨R,hR⟩ := ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hF).dvd_mul.mp hFB).resolve_left hdiv
    have hdegR : R.totalDegree ≤ k := by
      by_cases hR0 : R = 0
      · simp [hR0]
      have hdegB := (mem_restrictTotalDegree _ _ _).mp B.property
      rw [hR,totalDegree_mul_of_isDomain hF.ne_zero hR0] at hdegB
      exact Nat.le_of_add_le_add_left hdegB
    refine ⟨⟨R,(mem_restrictTotalDegree _ _ _).mpr hdegR⟩,Subtype.ext ?_⟩
    change (F*G)*R = P.val
    calc
      _ = G * B.val := by rw [hR]; ring
      _ = _ := congrArg Subtype.val hB
  have hker : LinearMap.range f ⊔ LinearMap.range g ≤ LinearMap.ker (evaluation S t) :=
    sup_le (multiples_vanish S F hzF ..) (multiples_vanish S G hzG ..)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range f) (LinearMap.range g)
  have hf : Function.Injective f := multiples_injective F hF.ne_zero ..
  have hg : Function.Injective g := multiples_injective G hG ..
  rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_of_inj hg] at hsum
  have heval := (evaluation S t).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (hk t (by dsimp [t]; omega)), finrank_top,
    Module.finrank_pi, Fintype.card_coe] at heval
  have hint := (Submodule.finrank_mono hinter).trans (LinearMap.finrank_range_le j)
  have hsub := Submodule.finrank_mono hker
  have hdim : S.card + Module.finrank ℝ (V (e+k)) + Module.finrank ℝ (V (d+k)) ≤
      Module.finrank ℝ (V t) + Module.finrank ℝ (V k) := by omega
  change S.card ≤ d*e
  dsimp [t] at hdim
  nlinarith only [hdim,twice_dimension (e+k),twice_dimension (d+k),twice_dimension (d+e+k),
    twice_dimension k]
end Erdos101CurveIntersections
end

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R1_H1_R1_H1_R1.H2 := by
  intro G P hG _ hdiv S hzG hzP
  exact Erdos101CurveIntersections.card_common_zeros_le S G P hG hdiv hzG hzP
