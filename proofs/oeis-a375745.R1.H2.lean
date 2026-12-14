import OMAReductions.R_oeis_a375745_R1
import Mathlib

/-!
Normalize the cyclotomic derivative matrix by the positive factor
n / rad(n). The resulting matrix divides rad(n) times the identity.
Thus each normalized Smith entry is squarefree. The cyclotomic
discriminant determines its prime valuations by counting entries.
The proof constructs a divisibility-ordered diagonal from integral
PID diagonalization using determinant-one Bézout operations.

The support classification and the estimate on the explicit factors
come from the Codex campaign's Apache-2.0 reduction PR #160910,
https://github.com/lefttosolve2/open-math-agents/pull/160910.
The root proof embeds those lemmas and independently supplies
the diagonalization.
-/

open Polynomial Finset UniqueFactorizationMonoid

namespace ScoutA375745

theorem cyclotomic_expand_radical (n : ℕ) (hn : 0 < n) :
    cyclotomic n ℤ = expand ℤ (n / radical n) (cyclotomic (radical n) ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · rw [Nat.radical_eq_prod_primeFactors, Nat.prod_primeFactors_of_squarefree hs]
      rw [Nat.div_self hn, expand_one]
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = r*m := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by rw [he] at hn; exact Nat.pos_of_mul_pos_left hn
      have hm_lt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have heq : m.primeFactors = n.primeFactors := by
        ext q
        constructor
        · intro H
          obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp H
          exact Nat.mem_primeFactors.mpr ⟨hq, he ▸ dvd_mul_of_dvd_right hd _, hn.ne'⟩
        · intro H
          obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp H
          have hmd : q ∣ r*m := he ▸ hd
          refine Nat.mem_primeFactors.mpr ⟨hq,(hq.dvd_mul.mp hmd).elim ?_ id,hm.ne'⟩
          intro h
          simpa [(Nat.prime_dvd_prime_iff_eq hq hr).mp h] using hrm
      have hrad : radical n = radical m := by
        rw [Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors, heq]
      have hediv : n / radical n = r * (m / radical m) := by
        rw [hrad, he, Nat.mul_div_assoc r (radical_dvd_self : radical m ∣ m)]
      calc
        cyclotomic n ℤ = expand ℤ r (cyclotomic m ℤ) := by rw [he, cyclotomic_expand_eq_cyclotomic hr hrm]; rw [Nat.mul_comm r m]
        _ = _ := by rw [ih _ hm_lt hm, expand_expand, hediv, hrad]

noncomputable def multMatrix {R : Type*} [CommRing R] (f g : R[X]) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  fun i j => ((X ^ j.val * g).modByMonic f).coeff i.val

theorem multMatrix_eq {R : Type*} [CommRing R] (f g : R[X]) (hf : f.Monic) :
    multMatrix f g =
      LinearMap.toMatrix (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.powerBasis' hf).basis
        (Algebra.lmul R (AdjoinRoot f) (AdjoinRoot.mk f g)) := by
  classical
  ext i j
  change ((X ^ j.val * g) %ₘ f).coeff i.val = _
  rw [Algebra.toMatrix_lmul' (AdjoinRoot.powerBasis' hf).basis (AdjoinRoot.mk f g) i j,
    (AdjoinRoot.powerBasis' hf).basis_eq_pow j]
  change _ =
    (AdjoinRoot.powerBasisAux' hf).repr
      (AdjoinRoot.mk f g * AdjoinRoot.root f ^ (j : ℕ)) i
  rw [AdjoinRoot.powerBasisAux'_repr_apply_to_fun, ← AdjoinRoot.mk_X,
    ← map_pow, ← map_mul, AdjoinRoot.modByMonicHom_mk, mul_comm g]

theorem multMatrix_congr {R : Type*} [CommRing R] (f g h : R[X]) (hf : f.Monic)
    (he : AdjoinRoot.mk f g = AdjoinRoot.mk f h) :
    multMatrix f g = multMatrix f h := by
  rw [multMatrix_eq f g hf, multMatrix_eq f h hf, he]

theorem multMatrix_mul {R : Type*} [CommRing R] (f g h : R[X]) (hf : f.Monic) :
    multMatrix f (g*h) = multMatrix f g * multMatrix f h := by
  classical
  rw [multMatrix_eq _ _ hf, multMatrix_eq _ _ hf, multMatrix_eq _ _ hf, map_mul,
    map_mul, LinearMap.toMatrix_mul]
  rfl
  
theorem multMatrix_C {R : Type*} [CommRing R] (f : R[X]) (hf : f.Monic) (a : R) :
    multMatrix f (C a) = a • (1 : Matrix (Fin f.natDegree) (Fin f.natDegree) R) := by
  classical
  rw [multMatrix_eq _ _ hf, AdjoinRoot.mk_C]
  change LinearMap.toMatrix _ _ (Algebra.lmul R _ (algebraMap R _ a)) = _
  have he : Algebra.lmul R (AdjoinRoot f) (algebraMap R _ a) = a • 1 := by
    ext x
    change algebraMap R (AdjoinRoot f) a * x = a • x
    rw [Algebra.smul_def]
  rw [he, map_smul, LinearMap.toMatrix_one]
  rfl

theorem root_pow_eq_one {n : ℕ} (hn : 0 < n) :
    AdjoinRoot.root (cyclotomic n ℤ) ^ n = 1 := by
  have H := (dvd_prod_of_mem (fun i => cyclotomic i ℤ) (Nat.mem_divisors_self n hn.ne'))
  rw [prod_cyclotomic_eq_X_pow_sub_one hn] at H
  rw [← sub_eq_zero, ← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk _), ← map_sub]
  exact AdjoinRoot.mk_eq_zero.mpr H

end ScoutA375745

namespace ScoutA375745

theorem normalized_derivative (n : ℕ) (hn : 0 < n) :
    ∃ D E : Matrix (Fin (cyclotomic n ℤ).natDegree) (Fin (cyclotomic n ℤ).natDegree) ℤ,
      multMatrix (cyclotomic n ℤ) (cyclotomic n ℤ).derivative = (n / radical n : ℕ) • D ∧
      D * E = ((radical n : ℕ) : ℤ) • 1 := by
  let r := radical n
  let k := n / r
  let F := cyclotomic n ℤ
  let P := cyclotomic r ℤ
  have hr : 0 < r := Nat.radical_pos n
  have hkn : k * r = n := Nat.div_mul_cancel (radical_dvd_self : radical n ∣ n)
  have hk : 0 < k := Nat.pos_of_mul_pos_right (hkn ▸ hn)
  have hfr : F = expand ℤ k P := cyclotomic_expand_radical n hn
  obtain ⟨Q,hQ⟩ : P ∣ (X : ℤ[X])^r-1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hr]
    exact dvd_prod_of_mem (fun i => cyclotomic i ℤ) (Nat.mem_divisors_self r hr.ne')
  let g := X^(k-1) * expand ℤ k P.derivative
  let h := X * expand ℤ k Q
  have hmono : F.Monic := cyclotomic.monic n ℤ
  have hder : F.derivative = C (k : ℤ) * g := by
    rw [hfr, derivative_expand]
    simp [g, mul_assoc, mul_comm, mul_left_comm]
  have heD : multMatrix F F.derivative = k • multMatrix F g := by
    rw [hder, multMatrix_mul _ _ _ hmono, multMatrix_C F hmono]
    simp
  refine ⟨multMatrix F g, multMatrix F h, heD, ?_⟩
  have hDiff := congrArg Polynomial.derivative hQ
  simp only [derivative_sub, derivative_pow, derivative_X, mul_one, derivative_one, sub_zero,
    derivative_mul] at hDiff
  have hd0 : AdjoinRoot.mk F (expand ℤ k (P.derivative*Q)) =
      AdjoinRoot.mk F (expand ℤ k (C (r : ℤ) * X^(r-1))) := by
    have hh := congrArg (fun P : ℤ[X] => AdjoinRoot.mk F (expand ℤ k P)) hDiff
    have hm : AdjoinRoot.mk F (expand ℤ k P) = 0 := by
      rw [← hfr, AdjoinRoot.mk_self]
    simpa only [map_add, map_mul, hm, zero_mul, add_zero] using hh.symm
  have hg : AdjoinRoot.mk F (g*h) = AdjoinRoot.mk F (C (r : ℤ)) := by
    have hPoly : g*h = X^k * expand ℤ k (P.derivative * Q) := by
      dsimp [g,h]
      rw [map_mul, show (X : ℤ[X])^k = X^(k-1)*X by rw [← pow_succ, Nat.sub_add_cancel hk]]
      ring
    rw [hPoly, map_mul, hd0]
    have ee : expand ℤ k (C (r : ℤ) * X^(r-1)) =
        C (r : ℤ) * X^(k*(r-1)) := by
      rw [map_mul, expand_C, map_pow, expand_X, ← pow_mul, Nat.mul_comm k]
    rw [ee, ← map_mul]
    have he : k + k*(r-1) = n := by
      calc
        k + k*(r-1) = k*((r-1)+1) := by ring
        _ = n := by rw [Nat.sub_add_cancel hr, hkn]
    have ht : (X : ℤ[X])^k * (C (r : ℤ) * X^(k*(r-1))) = C (r : ℤ) * X^n := by
      rw [mul_left_comm, ← pow_add, he]
    rw [ht, map_mul, map_pow, AdjoinRoot.mk_X, root_pow_eq_one hn, mul_one]

  rw [← multMatrix_mul _ _ _ hmono, multMatrix_congr _ _ _ hmono hg, multMatrix_C _ hmono]

end ScoutA375745

namespace ScoutA375745
open Algebra IsCyclotomicExtension NumberField
open scoped NumberField nonZeroDivisors

theorem cyclotomic_det_natAbs (n : ℕ) (hn : 0 < n) :
    (multMatrix (cyclotomic n ℤ) (cyclotomic n ℤ).derivative).det.natAbs =
      n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)) := by
  classical
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (n : ℚ) := ⟨by exact_mod_cast hn.ne'⟩
  let K := CyclotomicField n ℚ
  let : IsCyclotomicExtension {n} ℚ K := CyclotomicField.isCyclotomicExtension n ℚ
  let : NumberField K := IsCyclotomicExtension.numberField {n} ℚ K
  let z := zeta n ℚ K
  have hz : IsPrimitiveRoot z n := zeta_spec n ℚ K
  let pB := hz.integralPowerBasis
  let qB := hz.powerBasis ℚ
  let F := cyclotomic n ℤ
  have hpoly : minpoly ℤ pB.gen = F := by
    rw [show pB.gen = hz.toInteger from hz.integralPowerBasis_gen]
    rw [← RingOfIntegers.minpoly_coe]
    exact (cyclotomic_eq_minpoly hz hn).symm
  have hA := minpoly.aeval ℤ pB.gen
  rw [hpoly] at hA
  let e := AdjoinRoot.equiv' F pB (by rw [hpoly, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) hA
  have hdet : (multMatrix F F.derivative).det =
      Algebra.norm ℤ (Polynomial.aeval pB.gen F.derivative) := by
    let b := (AdjoinRoot.powerBasis' (g := F) (cyclotomic.monic n ℤ)).basis
    rw [multMatrix_eq F _ (cyclotomic.monic n ℤ)]
    change (Algebra.leftMulMatrix b (AdjoinRoot.mk F F.derivative)).det = _
    rw [← Algebra.norm_eq_matrix_det]
    rw [← Algebra.norm_eq_of_algEquiv e (AdjoinRoot.mk F F.derivative)]
    congr 1
  have hB : ((NumberField.discr K : ℤ) : ℚ) = Algebra.discr ℚ qB.basis := by
    change (algebraMap ℤ ℚ) (NumberField.discr K) = _
    rw [← NumberField.discr_eq_discr K pB.basis, ← Algebra.discr_localizationLocalization ℤ ℤ⁰ K]
    have heq : pB.dim = qB.dim := by
      rw [← pB.finrank, ← qB.finrank]
      exact RingOfIntegers.rank K
    rw [← Algebra.discr_reindex _ _ (finCongr heq)]
    congr 1
    ext i
    simp only [Function.comp_apply, Module.Basis.localizationLocalization_apply,
      PowerBasis.coe_basis]
    rw [hz.integralPowerBasis_gen]
    rfl
  have hnorm : ((Algebra.norm ℤ (Polynomial.aeval pB.gen F.derivative) : ℤ) : ℚ) =
      Algebra.norm ℚ (Polynomial.aeval qB.gen (minpoly ℚ qB.gen).derivative) := by
    change (algebraMap ℤ ℚ) (Algebra.norm ℤ (Polynomial.aeval pB.gen F.derivative)) = _
    rw [← Algebra.norm_localization (Sₘ := K) ℤ ℤ⁰]
    congr 1
    rw [← Polynomial.aeval_algebraMap_apply (B := K), ← Polynomial.aeval_map_algebraMap ℚ]
    simp only [← Polynomial.derivative_map, F, Polynomial.map_cyclotomic]
    rw [hz.integralPowerBasis_gen, show qB.gen = z from hz.powerBasis_gen ℚ,
      ← cyclotomic_eq_minpoly_rat hz hn]
    rfl
  have hd := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := K) qB
  rw [← hB, ← hnorm, ← hdet] at hd
  have hdZ : NumberField.discr K =
      (-1 : ℤ) ^ (Module.finrank ℚ K * (Module.finrank ℚ K - 1) / 2) * (multMatrix F F.derivative).det := by
    exact_mod_cast hd
  have ha := congrArg Int.natAbs hdZ
  rw [IsCyclotomicExtension.Rat.discr n K] at ha
  have H : ((n : ℤ) ^ n.totient / ∏ p ∈ n.primeFactors, (p : ℤ) ^ (n.totient / (p-1))) =
      ((n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p-1)) : ℕ) : ℤ) := by
    push_cast
    rfl
  push_cast at ha
  rw [H] at ha
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast] at ha
  exact ha.symm

end ScoutA375745

namespace ScoutA375745
open Matrix Module

theorem diagonal_of_det_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    ∃ (a : Fin d → ℤ) (U V : Matrix (Fin d) (Fin d) ℤ),
      IsUnit U.det ∧ IsUnit V.det ∧ U * A * V = Matrix.diagonal a := by
  let T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ) := Matrix.toLin' A
  have hT : Function.Injective T := A.mulVec_injective_of_det_ne_zero hA
  let b := Pi.basisFun ℤ (Fin d)
  have hr : Module.finrank ℤ (LinearMap.range T) = Module.finrank ℤ (Fin d → ℤ) :=
    LinearMap.finrank_range_of_inj hT
  obtain ⟨c,a,cR,hc⟩ := (LinearMap.range T).exists_smith_normal_form_of_rank_eq b hr
  let b' := cR.map (LinearEquiv.ofInjective T hT).symm
  have hdiag : LinearMap.toMatrix b' c T = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply b' c T i j]
    have hmap : T (b' j) = (cR j : Fin d → ℤ) :=
      congrArg Subtype.val ((LinearEquiv.ofInjective T hT).apply_symm_apply (cR j))
    rw [hmap, hc j]
    rw [map_smul, Basis.repr_self]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  refine ⟨a,c.toMatrix b,b.toMatrix b',?_,?_,?_⟩
  · exact Matrix.isUnit_det_of_right_inverse (c.toMatrix_mul_toMatrix_flip b)
  · exact Matrix.isUnit_det_of_right_inverse (b.toMatrix_mul_toMatrix_flip b')
  · have h := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (b := b') (b' := b) (c := c) (c' := b) T
    rw [hdiag] at h
    simpa [T,b, Matrix.toLin_eq_toLin'] using h

end ScoutA375745

namespace ScoutA375745
open Matrix Finset

/-- The Bézout operation on two positive diagonal entries replaces them by
their gcd and lcm and uses matrices of determinant one. -/
theorem pair_gcd_lcm {x y : ℕ} (hx : 0 < x) (_hy : 0 < y) :
    ∃ U V : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧ V.det = 1 ∧
      U * diagonal ![(x:ℤ), (y:ℤ)] * V =
        diagonal ![(x.gcd y : ℤ), (x.lcm y : ℤ)] := by
  let g := x.gcd y
  let l := x.lcm y
  let X := x/g
  let Y := y/g
  let a := Nat.gcdA x y
  let b := Nat.gcdB x y
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hX : X*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hY : Y*g = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have hXl : X*y = l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm g X, hX]
  have hYl : Y*x = l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm g Y, hY, mul_comm y x]
  have hab : (x:ℤ)*a + (y:ℤ)*b = (g:ℤ) := (Nat.gcd_eq_gcd_ab x y).symm
  have hX' : (X:ℤ)*(g:ℤ) = x := by exact_mod_cast hX
  have hY' : (Y:ℤ)*(g:ℤ) = y := by exact_mod_cast hY
  have hXl' : (X:ℤ)*(y:ℤ) = l := by exact_mod_cast hXl
  have hYl' : (Y:ℤ)*(x:ℤ) = l := by exact_mod_cast hYl
  have hnorm : a*(X:ℤ) + b*(Y:ℤ) = 1 := by
    have hne : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
    apply mul_right_cancel₀ hne
    nlinarith [congrArg (a * ·) hX', congrArg (b * ·) hY']
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![a, b; -(Y:ℤ), (X:ℤ)]
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![1, -b*(Y:ℤ); 1, a*(X:ℤ)]
  refine ⟨U,V, ?_, ?_, ?_⟩
  · rw [Matrix.det_fin_two]
    dsimp [U]
    nlinarith
  · rw [Matrix.det_fin_two]
    dsimp [V]
    nlinarith
  · ext i j
    fin_cases i <;> fin_cases j <;>
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.mul_diagonal] <;>
      simp [U,V]
    · nlinarith only [hab]
    · nlinarith only [congrArg (a*b*·) hXl', congrArg (a*b*·) hYl']
    · nlinarith only [hXl',hYl']
    · change (Y:ℤ)*(x:ℤ)*(b*(Y:ℤ))+(X:ℤ)*(y:ℤ)*(a*(X:ℤ)) = (l:ℤ)
      rw [hXl',hYl']
      nlinarith only [congrArg ((l:ℤ)*·) hnorm]

end ScoutA375745

namespace ScoutA375745
open Matrix Finset

def replacePair {ι : Type*} [DecidableEq ι] (a : ι → ℕ) (i j : ι) (x y : ℕ) : ι → ℕ :=
  Function.update (Function.update a i x) j y

theorem diag_repl_pair {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ)
    (i j : ι) (hij : i ≠ j) (hx : 0 < a i) (hy : 0 < a j) :
    ∃ U V : Matrix ι ι ℤ, U.det = 1 ∧ V.det = 1 ∧
      U * diagonal (fun k => (a k : ℤ)) * V =
        diagonal (fun k => (replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j)) k : ℤ)) := by
  classical
  let r : Set ι := {x | x = i ∨ x = j}
  let u : (rᶜ : Set ι) → ℤ := fun k => a k.val
  let f : Fin 2 → r := ![⟨i,Or.inl rfl⟩, ⟨j,Or.inr rfl⟩]
  have hf : Function.Bijective f := by
    constructor
    · intro p q he
      fin_cases p <;> fin_cases q
      · rfl
      · exact (hij (congrArg Subtype.val he)).elim
      · exact (hij (congrArg Subtype.val he).symm).elim
      · rfl
    · rintro ⟨k,hk⟩
      rcases hk with rfl | rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  let e : (Fin 2 ⊕ (rᶜ : Set ι)) ≃ ι :=
    (Equiv.sumCongr (Equiv.ofBijective f hf) (Equiv.refl _)).trans (Equiv.Set.sumCompl r)
  have e₀ : e (.inl 0) = i := rfl
  have e₁ : e (.inl 1) = j := rfl
  have ee (k : (rᶜ : Set ι)) : e (.inr k) = k.val := rfl
  obtain ⟨U,V,hU,hV,hUV⟩ := pair_gcd_lcm hx hy
  let L := fromBlocks U 0 0 (1 : Matrix (rᶜ : Set ι) (rᶜ : Set ι) ℤ)
  let R := fromBlocks V 0 0 (1 : Matrix (rᶜ : Set ι) (rᶜ : Set ι) ℤ)
  let W := reindexRingEquiv ℤ e
  refine ⟨W L,W R,?_,?_,?_⟩
  · change (reindex e e L).det = _
    simp [L,hU]
  · change (reindex e e R).det = _
    simp [R,hV]
  have reindexDiag (v : ι → ℤ) :
      W (diagonal (v ∘ e)) = diagonal v := by
    change reindex e e (diagonal _) = _
    simp [reindex, submatrix_diagonal_equiv, Function.comp_def]
  have splitDiag (v : ι → ℤ) :
      W (fromBlocks (diagonal ![v i,v j]) 0 0 (diagonal (fun k : (rᶜ : Set ι) => v k.val))) =
        diagonal v := by
    rw [fromBlocks_diagonal, ← reindexDiag v]
    congr 2
    funext k
    cases k with
    | inl p =>
      fin_cases p
      · exact (congrArg v e₀).symm
      · exact (congrArg v e₁).symm
    | inr k => exact (congrArg v (ee k)).symm
  let d₀ : Matrix (Fin 2) (Fin 2) ℤ := diagonal ![(a i : ℤ), (a j : ℤ)]
  let d₁ : Matrix (rᶜ : Set ι) (rᶜ : Set ι) ℤ := diagonal u
  let t : ι → ℤ := fun k => (replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j)) k : ℤ)
  have hi : t i = ((a i).gcd (a j) : ℤ) := by simp [t,replacePair,Function.update_of_ne hij]
  have hj : t j = ((a i).lcm (a j) : ℤ) := by simp [t,replacePair]
  have hk (k : (rᶜ : Set ι)) : t k.val = u k := by
    have hn : ¬ (k.val = i ∨ k.val = j) := k.property
    simp [t,u,replacePair,Function.update_of_ne (fun h => hn (Or.inl h)),
      Function.update_of_ne (fun h => hn (Or.inr h))]
  rw [← splitDiag (fun k => (a k : ℤ)), ← map_mul, ← map_mul]
  change W (L * fromBlocks d₀ 0 0 d₁ * R) = _
  have hblocks : L * fromBlocks d₀ 0 0 d₁ * R =
      fromBlocks (U*d₀*V) 0 0 d₁ := by
    simp [L,R,fromBlocks_multiply]
  rw [hblocks]
  change W (fromBlocks (U * diagonal ![(a i : ℤ),(a j : ℤ)] * V) 0 0 d₁) = _
  rw [hUV, ← hi, ← hj]
  exact (congrArg (fun D => W (fromBlocks (diagonal ![t i,t j]) 0 0 D))
    (congrArg diagonal (funext hk)).symm).trans (splitDiag t)
end ScoutA375745

namespace ScoutA375745
open Matrix Finset

def CanDiag {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (a : Fin d → ℕ) : Prop :=
  (∀ i, 0 < a i) ∧ ∃ U V : Matrix (Fin d) (Fin d) ℤ,
    IsUnit U.det ∧ IsUnit V.det ∧ U*A*V = diagonal (fun i => (a i : ℤ))

theorem canDiag_prod {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {a : Fin d → ℕ}
    (h : CanDiag A a) : ∏ i, a i = A.det.natAbs := by
  obtain ⟨_,U,V,hU,hV,h⟩ := h
  have he := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M.det.natAbs) h
  simpa [Matrix.det_mul, Matrix.det_diagonal, Int.natAbs_mul, Int.natAbs_of_isUnit hU,
    Int.natAbs_of_isUnit hV, ← Nat.cast_prod] using he.symm

def score {d : ℕ} (a : Fin d → ℕ) : ℕ := ∑ i, i.val * a i

theorem score_le {d : ℕ} {A : Matrix (Fin d) (Fin d) ℤ} {a : Fin d → ℕ}
    (h : CanDiag A a) : score a ≤ d * (d * A.det.natAbs) := by
  have he : d * (d * A.det.natAbs) = ∑ i : Fin d, d * A.det.natAbs := by simp
  rw [score, he]
  apply sum_le_sum
  intro i hi
  have hle : a i ≤ ∏ j, a j := by
    calc
      a i = ∏ j : Fin d, (if j=i then a j else 1) := by simp
      _ ≤ _ := Finset.prod_le_prod' (by
        intro j hj
        split_ifs
        · exact le_rfl
        · exact h.1 j)
  have hb := mul_le_mul' (show i.val ≤ d from i.isLt.le) (hle.trans_eq (canDiag_prod h))
  simpa using hb

theorem pair_score_gt {d : ℕ} (a : Fin d → ℕ) (i j : Fin d) (hij : i < j)
    (hx : 0 < a i) (hy : 0 < a j) (hnd : ¬ a i ∣ a j) :
    score a < score (replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j))) := by
  let x := a i
  let y := a j
  let g := x.gcd y
  let l := x.lcm y
  have hi : i ≠ j := ne_of_lt hij
  have hji : j ≠ i := Ne.symm hi
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hgy : g ≤ y := Nat.le_of_dvd hy (Nat.gcd_dvd_right x y)
  have hgx : g < x := by
    refine lt_of_le_of_ne (Nat.le_of_dvd hx (Nat.gcd_dvd_left x y)) ?_
    intro he
    change ¬ x ∣ y at hnd
    exact hnd (he ▸ Nat.gcd_dvd_right x y)
  let k := x/g
  have hk : k*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have hkl : k*y = l := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [Nat.gcd_mul_lcm, ← mul_assoc, mul_comm g k, hk]
  have hdiff : x+y ≤ g+l := by
    have hk' : 0 < k := Nat.div_pos hgx.le hg
    have h := Nat.mul_le_mul_left (k-1) hgy
    have hk1 : k-1+1=k := Nat.sub_add_cancel hk'
    have h₀ : (k-1)*g+g = x := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hk1, hk]
    have h₁ : (k-1)*y+y = l := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, hk1, hkl]
    omega
  have hijv : i.val < j.val := hij
  have hh : i.val*x+j.val*y < i.val*g+j.val*l := by
    let q := j.val-i.val
    have hq : 0 < q := by dsimp [q]; omega
    have hqj : i.val+q = j.val := by dsimp [q]; omega
    have h := Nat.mul_le_mul_left i.val hdiff
    have h' := mul_lt_mul_of_pos_left (show y < l by omega) hq
    have hs := Nat.add_lt_add_of_le_of_lt h h'
    rw [Nat.mul_add, Nat.mul_add] at hs
    calc
      _ = (i.val*x + i.val*y) + q*y := by rw [← hqj, Nat.add_mul]; ac_rfl
      _ < (i.val*g + i.val*l) + q*l := hs
      _ = _ := by rw [← hqj, Nat.add_mul]; ac_rfl
  let s : Finset (Fin d) := (univ.erase i).erase j
  have him : i ∈ (univ : Finset (Fin d)) := mem_univ _
  have hjm : j ∈ (univ : Finset (Fin d)).erase i := mem_erase.mpr ⟨hji, mem_univ _⟩
  have hs (f : Fin d → ℕ) : ∑ k, f k = (∑ k ∈ s, f k) + f j + f i := by
    rw [sum_erase_add _ _ hjm, sum_erase_add _ _ him]
  unfold score
  rw [hs, hs]
  have hat (k : Fin d) (hk : k ∈ s) : replacePair a i j g l k = a k := by
    have hn := mem_erase.mp hk
    have hn' := mem_erase.mp hn.2
    simp [replacePair, Function.update_of_ne hn.1, Function.update_of_ne hn'.1]
  rw [sum_congr rfl (fun k hk => congrArg (k.val * ·) (hat k hk))]
  have ha₀ : replacePair a i j g l i = g := by simp [replacePair, Function.update_of_ne hi]
  have ha₁ : replacePair a i j g l j = l := by simp [replacePair]
  change _ + _ + _ < _ + j.val * replacePair a i j g l j + i.val * replacePair a i j g l i
  rw [ha₀,ha₁]
  change _ + j.val * y + i.val * x < _ + j.val * l + i.val * g
  omega

theorem canDiag_ordered {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ)
    (hA : ∃ a, CanDiag A a) : ∃ a, CanDiag A a ∧ ∀ i j, i ≤ j → a i ∣ a j := by
  classical
  let B := d * (d * A.det.natAbs)
  let P (k : ℕ) := ∃ a, CanDiag A a ∧ score a + k = B
  have hP : ∃ k, P k := by
    obtain ⟨a,ha⟩ := hA
    have hb : score a ≤ B := score_le ha
    exact ⟨B-score a,a,ha,by omega⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hP
  refine ⟨a,ha,?_⟩
  intro i j hij
  by_contra hd
  have hh : i < j := lt_of_le_of_ne hij (fun h => hd (h ▸ dvd_rfl))
  let b := replacePair a i j ((a i).gcd (a j)) ((a i).lcm (a j))
  have hb : CanDiag A b := by
    obtain ⟨U,V,hU,hV,h⟩ := diag_repl_pair a i j hh.ne (ha.1 i) (ha.1 j)
    obtain ⟨L,R,hL,hR,hLR⟩ := ha.2
    refine ⟨?_,U*L,R*V,?_,?_,?_⟩
    · intro k
      by_cases hkj : k = j
      · subst k
        simpa [b,replacePair] using Nat.lcm_pos (ha.1 i) (ha.1 j)
      by_cases hki : k = i
      · subst k
        simpa [b,replacePair,Function.update_of_ne hkj] using Nat.gcd_pos_of_pos_left (a j) (ha.1 i)
      · simpa [b,replacePair,Function.update_of_ne hkj,Function.update_of_ne hki] using ha.1 k
    · simpa [Matrix.det_mul,hU] using hL
    · simpa [Matrix.det_mul,hV] using hR
    · rw [← h, ← hLR]
      simp only [Matrix.mul_assoc]
  have hgt : score a < score b := pair_score_gt a i j hh (ha.1 i) (ha.1 j) hd
  have hle : score b ≤ B := score_le hb
  have he' : P (B-score b) := ⟨b,hb,by omega⟩
  have hm := Nat.find_min' hP he'
  omega

end ScoutA375745

namespace ScoutA375745
open Matrix

theorem canDiag_of_det_ne_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℤ) (hA : A.det ≠ 0) :
    ∃ a : Fin d → ℕ, CanDiag A a := by
  obtain ⟨a,U,V,hU,hV,h⟩ := diagonal_of_det_ne_zero A hA
  have hprod : ∏ i, a i ≠ 0 := by
    have hh := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hh
    exact hh ▸ mul_ne_zero (mul_ne_zero hU.ne_zero hA) hV.ne_zero
  have hne (i : Fin d) : a i ≠ 0 := fun h => hprod (Finset.prod_eq_zero (Finset.mem_univ i) h)
  let S := diagonal (fun i => (a i).sign)
  have hs : IsUnit S.det := by
    rw [Matrix.det_diagonal]
    apply IsUnit.prod_univ_iff.mpr
    intro i
    rcases lt_or_gt_of_ne (hne i) with hn | hp
    · rw [Int.sign_eq_neg_one_of_neg hn]
      simp
    · rw [Int.sign_eq_one_of_pos hp]
      exact isUnit_one
  refine ⟨fun i => (a i).natAbs, fun i => Int.natAbs_pos.mpr (hne i), S*U,V,?_,hV,?_⟩
  · rw [Matrix.det_mul]
    exact hs.mul hU
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc U, h]
    simp_rw [S, Matrix.diagonal_mul_diagonal, Int.sign_mul_self_eq_natAbs]

theorem canDiag_dvd_scalar {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ} {r : ℕ}
    (he : A*B = (r:ℤ) • 1) {a : Fin d → ℕ} (h : CanDiag A a) (i : Fin d) :
    a i ∣ r := by
  obtain ⟨_,U,V,hU,hV,hUV⟩ := h
  let E := V⁻¹ * B * U⁻¹
  have hE : diagonal (fun i => (a i : ℤ)) * E = (r:ℤ) • 1 := by
    calc
      _ = (U*A*V)*(V⁻¹*B*U⁻¹) := by rw [hUV]
      _ = U*(A*B)*U⁻¹ := by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hV]
      _ = _ := by
        rw [he, Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_nonsing_inv _ hU]
  have hh := congrArg (fun M : Matrix (Fin d) (Fin d) ℤ => M i i) hE
  rw [Matrix.diagonal_mul] at hh
  have hd : ((a i : ℕ) : ℤ) ∣ (r : ℤ) :=
    ⟨E i i, by simpa [Matrix.smul_apply, Matrix.one_apply] using hh.symm⟩
  exact_mod_cast hd

theorem det_ne_zero_of_scalar {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℤ} {r : ℕ}
    (hr : 0 < r) (he : A*B = (r:ℤ) • 1) : A.det ≠ 0 := by
  have hh := congrArg Matrix.det he
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hh
  intro hz
  have hne : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  exact (pow_ne_zero _ hne) (by rw [← hh, hz, zero_mul])

end ScoutA375745

namespace ScoutA375745

theorem monotone_zero_one_threshold {d c : ℕ} (f : Fin d → ℕ)
    (hm : Monotone f) (hf : ∀ i, f i ≤ 1) (hc : c ≤ d)
    (hs : ∑ i, f i = d-c) :
    ∀ i, f i = if i.val < c then 0 else 1 := by
  let Z := (univ : Finset (Fin d)).filter fun i => f i = 0
  have hz : Z.card = c := by
    have hcount : #{i : Fin d | f i = 0} + #{i : Fin d | ¬f i = 0} = d := by
      simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin d))) (fun i => f i = 0)
    have hsum : ∑ i, f i = #{i : Fin d | ¬f i = 0} := by
      have hfi (i : Fin d) : f i = if ¬f i = 0 then 1 else 0 := by
        have := hf i
        split_ifs <;> omega
      calc
        _ = ∑ i : Fin d, (if ¬ f i = 0 then 1 else 0) := sum_congr rfl (fun i _ => hfi i)
        _ = _ := by simp [sum_ite]
    rw [hs] at hsum
    dsimp [Z]
    omega
  intro i
  by_cases h0 : f i = 0
  · have hsub : (univ.filter (fun j : Fin d => j.val < i.val+1)) ⊆ Z := by
      intro j hj
      have hle : j ≤ i := by
        have := (mem_filter.mp hj).2
        omega
      have h := hm hle
      simp [Z, show f j = 0 by omega]
    have hle := card_le_card hsub
    rw [hz, Fin.card_filter_val_lt, min_eq_right (by omega : i.val+1 ≤ d)] at hle
    rw [h0, if_pos (by omega)]
  · have hsub : Z ⊆ univ.filter (fun j : Fin d => j.val < i.val) := by
      intro j hj
      have hzj := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra! hn
      have hle : i ≤ j := hn
      have h := hm hle
      omega
    have hle := card_le_card hsub
    rw [hz, Fin.card_filter_val_lt, min_eq_right i.isLt.le] at hle
    rw [if_neg (by omega)]
    have := hf i
    omega

theorem factorization_poly_divisor {n p : ℕ}
    (hp : p ∈ n.primeFactors) :
    (∏ q ∈ n.primeFactors, q ^ (n.totient/(q-1))).factorization p =
      n.totient/(p-1) := by
  rw [Nat.factorization_prod_apply (fun q hq =>
    pow_ne_zero _ (Nat.mem_primeFactors.mp hq).1.ne_zero)]
  rw [sum_eq_single_of_mem p hp]
  · exact Nat.factorization_pow_self (Nat.mem_primeFactors.mp hp).1
  · intro q hq hne
    rw [(Nat.mem_primeFactors.mp hq).1.factorization_pow]
    simp [hne]

theorem radical_factorization_formula {n p : ℕ} (hp : p ∈ n.primeFactors) :
    (radical n).factorization p = 1 := by
  apply Nat.factorization_eq_one_of_squarefree squarefree_radical
    (Nat.mem_primeFactors.mp hp).1
  have hh : p ∈ (radical n).primeFactors := by rwa [Nat.primeFactors_radical]
  exact (Nat.mem_primeFactors.mp hh).2.1

theorem reduced_determinant_factorization (n : ℕ) (hn : 0 < n) {d : ℕ}
    (hd : d = n.totient) (D : Matrix (Fin d) (Fin d) ℤ)
    (hdet : (n / radical n) ^ d * D.det.natAbs =
      n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p - 1)))
    (hD : D.det ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) :
    D.det.natAbs.factorization p = n.totient - n.totient/(p-1) := by
  have hr := (Nat.mem_primeFactors.mp hp).1
  have hp1 : 0 < p-1 := by have := hr.two_le; omega
  have hk : 0 < n / radical n :=
    Nat.div_pos (Nat.radical_le_self_iff.mpr hn.ne') (Nat.radical_pos _)
  have hfac := congrArg (fun w : ℕ => w.factorization p) hdet
  simp only [Nat.factorization_mul (pow_ne_zero _ hk.ne') (Int.natAbs_ne_zero.mpr hD),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    Nat.factorization_div (Nat.prod_primeFactors_pow_totient_ediv_dvd hn),
    Finsupp.tsub_apply, factorization_poly_divisor hp,
    Nat.factorization_div (radical_dvd_self : radical n ∣ n), radical_factorization_formula hp] at hfac
  change d * (n.factorization p - 1) + D.det.natAbs.factorization p =
    n.totient * n.factorization p - n.totient / (p-1) at hfac
  have hf := congrArg (fun x : ℕ => x * (n.factorization p - 1)) hd
  rw [hf] at hfac
  have hpp := hr.factorization_pos_of_dvd hn.ne' (Nat.mem_primeFactors.mp hp).2.1
  have hcut : n.totient/(p-1) ≤ n.totient := Nat.div_le_self _ _
  have hh : n.totient * (n.factorization p - 1) + n.totient =
      n.totient * n.factorization p := by
    have ht : n.factorization p - 1 + 1 = n.factorization p := Nat.sub_add_cancel hpp
    conv_rhs => rw [← ht, Nat.mul_add, mul_one]
  omega

end ScoutA375745

namespace ScoutA375745
open Matrix

theorem quotient_radical_prod (n : ℕ) (hn : 0 < n) :
    n / radical n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
  let k := n / radical n
  have hk : 0 < k := Nat.div_pos (Nat.radical_le_self_iff.mpr hn.ne') (Nat.radical_pos _)
  have hkd : k ∣ n := Nat.div_dvd_of_dvd (radical_dvd_self : radical n ∣ n)
  have hsub := Nat.primeFactors_mono hkd hn.ne'
  calc
    k = ∏ p ∈ k.primeFactors, p ^ (k.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hk.ne'
    _ = ∏ p ∈ n.primeFactors, p ^ (k.factorization p) := prod_subset hsub (fun p hp hp' => by
      have H : ¬ p ∣ k := fun h => hp' (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,hk.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd H, pow_zero])
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      change p ^ ((n / radical n).factorization p) = _
      rw [Nat.factorization_div (radical_dvd_self : radical n ∣ n),
        Finsupp.tsub_apply, radical_factorization_formula hp]

theorem proposed_diagonal (n : ℕ) (hn : 0 < n) :
    let f := cyclotomic n ℤ
    ∃ U V : Matrix (Fin f.natDegree) (Fin f.natDegree) ℤ,
      IsUnit U.det ∧ IsUnit V.det ∧
      U * multMatrix f f.derivative * V = diagonal (fun i : Fin f.natDegree =>
        ((∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
          (if i.val < n.totient / (p - 1) then 1 else p) : ℕ) : ℤ)) := by
  classical
  let F := cyclotomic n ℤ
  let d := F.natDegree
  have hd : d = n.totient := natDegree_cyclotomic _ _
  let k := n / radical n
  obtain ⟨D,E,hder,hDE⟩ := normalized_derivative n hn
  have hD : D.det ≠ 0 := det_ne_zero_of_scalar (Nat.radical_pos _) hDE
  obtain ⟨a,ha,hao⟩ := canDiag_ordered D (canDiag_of_det_ne_zero D hD)
  have had (i : Fin d) : a i ∣ radical n := canDiag_dvd_scalar hDE ha i
  have hs (i : Fin d) : Squarefree (a i) := Squarefree.squarefree_of_dvd (had i) squarefree_radical
  have hdet := cyclotomic_det_natAbs n hn
  have hdet' : k^d * D.det.natAbs =
      n ^ n.totient / ∏ p ∈ n.primeFactors, p ^ (n.totient / (p-1)) := by
    rw [hder, Matrix.det_smul_of_tower, Fintype.card_fin, nsmul_eq_mul, Int.natAbs_mul,
      Int.natAbs_natCast] at hdet
    exact hdet
  have hval (p : ℕ) (hp : p ∈ n.primeFactors) (i : Fin d) :
      (a i).factorization p = if i.val < n.totient/(p-1) then 0 else 1 := by
    have hm : Monotone (fun i => (a i).factorization p) := by
      intro i j hij
      exact (Nat.factorization_le_iff_dvd (ha.1 i).ne' (ha.1 j).ne').mpr (hao i j hij) p
    have hp' : ∑ i, (a i).factorization p = d - n.totient/(p-1) := by
      have hh := reduced_determinant_factorization n hn hd D hdet' hD p hp
      rw [← canDiag_prod ha, Nat.factorization_prod_apply (fun i _ => (ha.1 i).ne')] at hh
      rw [hd]
      exact hh
    exact monotone_zero_one_threshold _ hm (fun i => (hs i).natFactorization_le_one p)
      (by change _ ≤ d; rw [hd]; exact Nat.div_le_self _ _) hp' i
  have haProd (i : Fin d) :
      a i = ∏ p ∈ n.primeFactors, (if i.val < n.totient/(p-1) then 1 else p) := by
    have sub : (a i).primeFactors ⊆ n.primeFactors := by
      exact Nat.primeFactors_mono ((had i).trans radical_dvd_self) hn.ne'
    calc
      a i = ∏ p ∈ (a i).primeFactors, p ^ (a i).factorization p :=
        Nat.prod_primeFactors_pow_factorization (ha.1 i).ne'
      _ = ∏ p ∈ n.primeFactors, p ^ (a i).factorization p := prod_subset sub (fun p hp hp' => by
        have H : ¬ p ∣ a i := fun h => hp' (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1,h,(ha.1 i).ne'⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd H, pow_zero])
      _ = _ := by
        apply prod_congr rfl
        intro p hp
        rw [hval p hp i]
        split <;> simp
  have hentry (i : Fin d) :
      k * a i = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
        (if i.val < n.totient/(p-1) then 1 else p) := by
    rw [show k = _ from quotient_radical_prod n hn, haProd, ← prod_mul_distrib]
  obtain ⟨_,U,V,hU,hV,hA⟩ := ha
  refine ⟨U,V,hU,hV,?_⟩
  rw [hder, Matrix.mul_smul, Matrix.smul_mul, hA]
  ext i j
  by_cases h : i = j
  · subst j
    simpa only [Matrix.smul_apply, Matrix.diagonal_apply_eq, nsmul_eq_mul, Nat.cast_mul, k] using
      congrArg (fun m : ℕ => (m : ℤ)) (hentry i)
  · simp [Matrix.smul_apply, h]

end ScoutA375745
open Polynomial Finset

namespace ScoutA375745

open OMA.S_oeis_a375745

private noncomputable def residueRepresentative {K : Type*} [Field K] (p : ℕ) (b : K) (F : K[X]) : K[X] :=
  ∑ j ∈ F.support, monomial (j % p) (F.coeff j * b ^ (j / p))

private theorem residue_eq {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) (b : K) (F : K[X]) :
    F %ₘ (X^p-C b) = residueRepresentative p b F := by
  classical
  let Q : K[X] := X^p-C b
  have hmon : Q.Monic := monic_X_pow_sub_C b hp.ne'
  have hdiv : Q ∣ F - residueRepresentative p b F := by
    unfold residueRepresentative
    nth_rw 1 [← sum_monomial_eq F]
    rw [Polynomial.sum_def, ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro j hj
    rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, C_pow]
    have hpow : (X : K[X]) ^ j = (X ^ p) ^ (j/p) * X ^ (j%p) := by
      rw [← pow_mul, ← pow_add, Nat.add_comm, Nat.mod_add_div]
    rw [hpow]
    have H := sub_dvd_pow_sub_pow ((X : K[X])^p) (C b) (j/p)
    convert dvd_mul_of_dvd_right (dvd_mul_of_dvd_left H ((X : K[X])^(j%p))) (C (F.coeff j)) using 1
    ring
  have hdeg : (residueRepresentative p b F).degree < Q.degree := by
    rw [show Q.degree = p from degree_X_pow_sub_C hp b]
    apply (degree_lt_iff_coeff_zero _ _).2
    intro k hk
    unfold residueRepresentative
    simp only [finsetSum_coeff]
    apply sum_eq_zero
    intro j hj
    rw [coeff_monomial, if_neg (by have := Nat.mod_lt j hp; omega)]
  calc
    F %ₘ Q = residueRepresentative p b F %ₘ Q := modByMonic_eq_of_dvd_sub hmon hdiv
    _ = residueRepresentative p b F := (modByMonic_eq_self_iff hmon).2 hdeg

private theorem rootRemainder {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (G : K[X]) :
    ((X-C a)^(p-1)*G) %ₘ (X^p-C (a^p)) = C (G.eval a) * (X-C a)^(p-1) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (X-C a : K[X])^p = X^p-C (a^p) := by
    have := sub_pow_char (R := K[X]) (X : K[X]) (C a) (p := p)
    simpa [map_pow] using this
  have H : (X-C a) ∣ G-C (G.eval a) := by
    rw [dvd_iff_isRoot]
    simp [IsRoot]
  have hh : X^p-C (a^p) ∣ (X-C a)^(p-1)*G - C (G.eval a)*(X-C a)^(p-1) := by
    have hq' := hq.symm.trans (show (X-C a : K[X])^p = (X-C a)^(p-1)*(X-C a) from by rw [← pow_succ, Nat.sub_add_cancel hp])
    rw [hq']
    convert mul_dvd_mul_left ((X-C a)^(p-1)) H using 1
    ring
  refine (modByMonic_eq_of_dvd_sub (monic_X_pow_sub_C _ hp.ne') hh).trans ?_
  apply (modByMonic_eq_self_iff (monic_X_pow_sub_C _ hp.ne')).mpr
  by_cases hg : G.eval a = 0
  · rw [hg, C_0, zero_mul, degree_zero, degree_X_pow_sub_C hp]
    exact WithBot.bot_lt_coe _
  rw [degree_C_mul hg, degree_X_pow_sub_C hp, degree_pow, degree_X_sub_C, nsmul_eq_mul, mul_one]
  exact_mod_cast (show p-1 < p by omega)

private theorem geom_coeff {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) {i : ℕ} (hi : i < p) :
    (((X-C a)^(p-1) : K[X]).coeff i) = a^(p-1-i) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : (X-C a : K[X])^p = X^p-C (a^p) := by
    simpa [map_pow] using sub_pow_char (R := K[X]) (X : K[X]) (C a) (p := p)
  have hxp : (X-C a : K[X]) ≠ 0 := X_sub_C_ne_zero a
  have E : (X-C a : K[X])^(p-1) = ∑ i ∈ range p, X^i * (C a)^(p-1-i) := by
    apply mul_right_cancel₀ hxp
    rw [← pow_succ, Nat.sub_add_cancel hp]
    have H := geom_sum₂_mul (X : K[X]) (C a) p
    rw [← C_pow] at H
    exact hq.trans H.symm
  rw [E, finsetSum_coeff, sum_eq_single i]
  · simp only [← C_pow, coeff_mul_C, coeff_X_pow_self, one_mul]
  · intro j hj hji
    rw [← C_pow, coeff_mul_C, coeff_X_pow, if_neg hji.symm, zero_mul]
  · intro hn
    exact (hn (mem_range.mpr hi)).elim

/-- If a polynomial has a root of multiplicity exactly p−1 away from zero in
characteristic p, its support meets every exponent class modulo p. When it has
exactly p terms, its linear and constant coefficients determine the root. -/
theorem support_of_multiplicity {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]
    (a : K) (ha : a ≠ 0) (G : K[X]) (hG : G.eval a ≠ 0)
    (F : K[X]) (hF : F = (X-C a)^(p-1)*G) :
    p ≤ F.support.card ∧
      (F.support.card = p → F.coeff 0 ≠ 0 → F.coeff 1 ≠ 0 →
        F.coeff 1 * a = F.coeff 0) := by
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp : 0 < p := by omega
  have rem : residueRepresentative p (a^p) F = C (G.eval a) * (X-C a)^(p-1) := by
    rw [← residue_eq p hp, hF, rootRemainder]
  have hcoeff (i : ℕ) (hi : i < p) :
      (residueRepresentative p (a^p) F).coeff i =
      G.eval a * a^(p-1-i) := by
    rw [rem, coeff_C_mul, geom_coeff p a hi]
  let hmod := fun i : ℕ => i%p
  have himage : F.support.image hmod = range p := by
    ext i
    constructor
    · rintro hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (Nat.mod_lt _ hp)
    · intro hi
      by_contra hn
      have hv : (residueRepresentative p (a^p) F).coeff i = 0 := by
        unfold residueRepresentative
        rw [finsetSum_coeff]
        apply sum_eq_zero
        intro j hj
        rw [coeff_monomial, if_neg]
        exact fun he => hn (mem_image.mpr ⟨j,hj,he⟩)
      rw [hcoeff i (mem_range.mp hi)] at hv
      exact mul_ne_zero hG (pow_ne_zero _ ha) hv
  refine ⟨?_,?_⟩
  · simpa [himage] using (card_image_le (s := F.support) (f := hmod))
  · intro hsize h0 h1
    have ht : (F.support.image hmod).card = F.support.card := by rw [himage, card_range, hsize]
    have hi : Set.InjOn hmod F.support := card_image_iff.mp ht
    have value (i : ℕ) (hip : i<p) (hv : F.coeff i ≠ 0) :
        (residueRepresentative p (a^p) F).coeff i = F.coeff i := by
      have hs : i ∈ F.support := mem_support_iff.mpr hv
      unfold residueRepresentative
      rw [finsetSum_coeff, sum_eq_single i]
      · rw [coeff_monomial, Nat.mod_eq_of_lt hip, if_pos rfl, Nat.div_eq_of_lt hip, pow_zero, mul_one]
      · intro j hj hj'
        rw [coeff_monomial, if_neg]
        intro he
        apply hj'
        exact hi hj hs (by simpa [hmod, Nat.mod_eq_of_lt hip] using he)
      · exact fun hn => False.elim (hn hs)
    rw [← value 0 hp h0, ← value 1 (by omega) h1, hcoeff 0 hp, hcoeff 1 (by omega)]
    rw [mul_assoc, ← pow_succ, show p-1-1+1=p-1 by omega, Nat.sub_zero]


private theorem coeff_one_prod_of_constant_one {K I : Type*} [CommRing K]
    (S : Finset I) (f : I → K[X]) (hf : ∀ i ∈ S, (f i).coeff 0 = 1) :
    (∏ i ∈ S, f i).coeff 1 = ∑ i ∈ S, (f i).coeff 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeff_one]
  | insert i S hn ih =>
    rw [prod_insert hn, sum_insert hn, mul_coeff_one,
      coeff_zero_prod, hf i (mem_insert_self ..), ih]
    · rw [prod_congr rfl (fun j hj => hf j (mem_insert_of_mem hj)), prod_const_one]
      ring
    · exact fun j hj => hf j (mem_insert_of_mem hj)

open ArithmeticFunction in
private theorem cyclotomic_coeff_one_int (n : ℕ) (hn : 1 < n) :
    (cyclotomic n ℤ).coeff 1 = -ArithmeticFunction.moebius n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hsum : ∑ i ∈ n.divisors.erase 1, (cyclotomic i ℤ).coeff 1 = 1 := by
      rw [← coeff_one_prod_of_constant_one, prod_cyclotomic_eq_geom_sum (by omega : 0<n) ℤ,
        finsetSum_coeff, sum_eq_single 1]
      · exact coeff_X_pow_self 1
      · intro i hi hne
        simp [coeff_X_pow, Ne.symm hne]
      · exact fun h => (h (mem_range.mpr hn)).elim
      · intro i hi
        have hp := Nat.pos_of_mem_divisors (mem_erase.mp hi).2
        exact cyclotomic_coeff_zero ℤ (by have := (mem_erase.mp hi).1; omega)
    have hsum' : ∑ i ∈ n.divisors.erase 1, -ArithmeticFunction.moebius i = 1 := by
      have h := congrArg (fun F : ArithmeticFunction ℤ => F n) moebius_mul_coe_zeta
      rw [coe_mul_zeta_apply, one_apply_ne (by omega : n ≠ 1)] at h
      rw [← sum_erase_add _ _ (Nat.one_mem_divisors.mpr (by omega : n ≠ 0)),
        moebius_apply_one] at h
      rw [sum_neg_distrib]
      linarith
    let S := n.divisors.erase 1
    have hm : n ∈ S := mem_erase.mpr ⟨by omega, Nat.mem_divisors_self n (by omega)⟩
    change ∑ i ∈ S, (cyclotomic i ℤ).coeff 1 = 1 at hsum
    change ∑ i ∈ S, -ArithmeticFunction.moebius i = 1 at hsum'
    rw [← sum_erase_add _ _ hm] at hsum hsum'
    have H : ∑ i ∈ S.erase n, (cyclotomic i ℤ).coeff 1 =
        ∑ i ∈ S.erase n, -ArithmeticFunction.moebius i := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_erase.mp hi
      have hi1 := mem_erase.mp hi'.2
      have hn' := Nat.le_of_dvd (by omega : 0 < n) (Nat.dvd_of_mem_divisors hi1.2)
      have hp := Nat.pos_of_mem_divisors hi1.2
      exact ih i (by omega) (by omega)
    rw [H] at hsum
    linarith


/-- For a squarefree index with cofactor m greater than two, the cyclotomic
polynomial has strictly more terms than any prime factor p with index m*p. -/
theorem squarefree_cyclotomic_support_gt {m p : ℕ} (hm : 2 < m) (hp : p.Prime)
    (hcop : ¬ p ∣ m) (hsf : Squarefree (m*p)) :
    p < (cyclotomic (m*p) ℤ).support.card := by
  let : Fact p.Prime := ⟨hp⟩
  let K := AlgebraicClosure (ZMod p)
  let : NeZero (m : K) := ⟨(CharP.cast_eq_zero_iff K p m).not.mpr hcop⟩
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_root (cyclotomic m K)
    (degree_cyclotomic_pos m K (by omega)).ne'
  have hap := (isRoot_cyclotomic_iff (R:=K)).mp ha
  have hane : a ≠ 0 := hap.ne_zero (by omega)
  have ha1 : a ≠ 1 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm) (hap.dvd_of_pow_eq_one 2 (by rw [h]; simp))
  have haN : a ≠ -1 := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hm) (hap.dvd_of_pow_eq_one 2 (by rw [h]; norm_num))
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr ha)
  have hg : Q.eval a ≠ 0 := by
    have H := (separable_cyclotomic m K).eval₂_derivative_ne_zero (RingHom.id K)
      (by simpa using ha : (cyclotomic m K).eval₂ (RingHom.id K) a = 0)
    rw [eval₂_id, hQ, derivative_mul] at H
    simpa using H
  let F := cyclotomic (m*p) K
  have hF : F = (X-C a)^(p-1)*Q^(p-1) := by
    dsimp [F]
    rw [cyclotomic_mul_prime_eq_pow_of_not_dvd K hcop, hQ, mul_pow]
  have H := support_of_multiplicity p a hane (Q^(p-1))
    (by rw [eval_pow]; exact pow_ne_zero _ hg) F hF
  have h0 : F.coeff 0 = 1 := cyclotomic_coeff_zero K (by have := hp.two_le; nlinarith)
  have h1 : F.coeff 1 = 1 ∨ F.coeff 1 = -1 := by
    have h1Z := cyclotomic_coeff_one_int (m*p) (by have := hp.two_le; nlinarith)
    have hsq := ArithmeticFunction.moebius_sq_eq_one_of_squarefree hsf
    have hd := sq_eq_one_iff.mp hsq
    change (cyclotomic (m*p) K).coeff 1 = 1 ∨ (cyclotomic (m*p) K).coeff 1 = -1
    rw [← map_cyclotomic_int (m*p) K, coeff_map, h1Z]
    rcases hd with hh | hh
    · right
      simp [hh]
    · left
      simp [hh]
  have hlt : p < F.support.card := by
    refine lt_of_le_of_ne H.1 ?_
    intro he
    have h := H.2 he.symm (h0 ▸ one_ne_zero)
      (by rcases h1 with e|e <;> rw [e] <;> simp)
    rw [h0] at h
    rcases h1 with e|e
    · rw [e, one_mul] at h
      exact ha1 h
    · rw [e, neg_one_mul, neg_eq_iff_eq_neg] at h
      exact haN h
  have hsubset := support_map_subset (Int.castRingHom K) (cyclotomic (m*p) ℤ)
  rw [map_cyclotomic_int] at hsubset
  exact hlt.trans_le (card_le_card hsubset)


private theorem expand_support_card (r : ℕ) (hr : 0 < r) (F : ℤ[X]) :
    (expand ℤ r F).support.card = F.support.card := by
  have he : (expand ℤ r F).support = F.support.image (fun i => i*r) := by
    ext i
    rw [mem_support_iff, coeff_expand hr]
    by_cases hi : r ∣ i
    · obtain ⟨j,rfl⟩ := hi
      rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hr]
      constructor
      · intro h
        exact mem_image.mpr ⟨j,mem_support_iff.mpr h,Nat.mul_comm _ _⟩
      · rintro h
        obtain ⟨k,hk,hek⟩ := mem_image.mp h
        have e : k = j := Nat.eq_of_mul_eq_mul_right hr (by simpa [Nat.mul_comm] using hek)
        simpa [e,mem_support_iff] using hk
    · rw [if_neg hi]
      constructor
      · simp
      · intro h
        obtain ⟨j,_,rfl⟩ := mem_image.mp h
        exact (hi (dvd_mul_left _ _)).elim
  rw [he, card_image_of_injective]
  exact fun _ _ h => Nat.eq_of_mul_eq_mul_right hr h

private theorem keep_dvd {p r m : ℕ} (hp : p.Prime) (h : p ∣ m*r) (hr : r.Prime)
    (hrm : r ∣ m) : p ∣ m := by
  rcases hp.dvd_mul.mp h with H | H
  · exact H
  · have e := (Nat.prime_dvd_prime_iff_eq hp hr).mp H
    simpa [e] using hrm

theorem cyclotomic_support_gt_of_odd_divisor {n p q : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hq : q.Prime) (h2q : 2 < q) (hpq : p ≠ q)
    (hpn : p ∣ n) (hqn : q ∣ n) :
    p < (cyclotomic n ℤ).support.card := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · obtain ⟨m,hm⟩ := hpn
      have he : n = m*p := by simpa [Nat.mul_comm] using hm
      rw [he] at hn hs hqn ⊢
      have hnd : ¬p ∣ m := by
        intro h
        exact (Nat.squarefree_iff_prime_squarefree.mp hs p hp) (mul_dvd_mul h (dvd_refl p))
      have hqm := (hq.dvd_mul.mp hqn).resolve_right (by
        intro h
        exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm)
      have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)) hqm
      exact squarefree_cyclotomic_support_gt (by omega) hp hnd hs
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = m*r := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by by_contra! h; simp [show m=0 by omega] at he; omega
      have hlt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have hv : p < (cyclotomic m ℤ).support.card :=
        ih m hlt hm (keep_dvd hp (he ▸ hpn) hr hrm) (keep_dvd hq (he ▸ hqn) hr hrm)
      rw [he, ← cyclotomic_expand_eq_cyclotomic hr hrm, expand_support_card _ hr.pos]
      exact hv

private theorem cyclotomic_support_le_of_two {n p : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hpn : p ∣ n)
    (honly : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = p) :
    (cyclotomic n ℤ).support.card ≤ p := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : Squarefree n
    · let t := n.primeFactors
      have hpMem : p ∈ t := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.ne'⟩
      have hsub : t ⊆ {2,p} := by
        intro q hq
        obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hq
        simpa [or_comm] using honly q hprime hdvd
      have ht : t = {p} ∨ (p ≠ 2 ∧ t = {2,p}) := by
        by_cases h2 : 2 ∈ t
        · by_cases e : p = 2
          · left
            simpa [e] using (Finset.Subset.antisymm hsub (by simpa [e] using hpMem))
          · right
            exact ⟨e, Finset.Subset.antisymm hsub (by
              intro k hk
              simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl <;> assumption)⟩
        · left
          apply Finset.Subset.antisymm _ (by simpa using hpMem)
          intro k hk
          have h := hsub hk
          simp only [mem_insert,mem_singleton] at h ⊢
          exact h.resolve_left (by rintro rfl; exact h2 hk)
      have hdegree : (cyclotomic n ℤ).natDegree + 1 = p := by
        rw [natDegree_cyclotomic]
        have hnprod : ∏ q ∈ t, q = n := Nat.prod_primeFactors_of_squarefree hs
        rcases ht with ht | ⟨hne,ht⟩
        · rw [ht,prod_singleton] at hnprod
          rw [← hnprod,Nat.totient_prime hp]
          omega
        · rw [ht,prod_insert (by simpa using Ne.symm hne),prod_singleton] at hnprod
          have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hne)
          rw [← hnprod,Nat.totient_mul hc,Nat.totient_prime hp]
          norm_num
          omega
      simpa [hdegree] using card_le_card (supp_subset_range_natDegree_succ (p:=cyclotomic n ℤ))
    · have h := Nat.squarefree_iff_prime_squarefree.not.mp hs
      push Not at h
      obtain ⟨r,hr,hr2⟩ := h
      obtain ⟨u,hu⟩ := hr2
      let m := r*u
      have he : n = m*r := by dsimp [m]; rw [hu]; ring
      have hm : 0 < m := by by_contra! hz; simp [show m=0 by omega] at he; omega
      have hlt : m < n := by rw [he]; nlinarith [hr.two_le]
      have hrm : r ∣ m := dvd_mul_right _ _
      have hv := ih m hlt hm (keep_dvd hp (he ▸ hpn) hr hrm)
        (fun q hq hd => honly q hq (he ▸ dvd_mul_of_dvd_left hd r))
      rw [he, ← cyclotomic_expand_eq_cyclotomic hr hrm, expand_support_card _ hr.pos]
      exact hv

theorem largestPrime_lt_cyclotomic_support {n : ℕ} (hn : 2 ≤ n) :
    n.primeFactors.sup id < (cyclotomic n ℤ).support.card ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q := by
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hnon : n.primeFactors.Nonempty :=
    ⟨n.minFac,Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1,Nat.minFac_dvd n,hn0⟩⟩
  obtain ⟨p,hpm,hpmax⟩ := exists_mem_eq_sup n.primeFactors hnon id
  change _ = p at hpmax
  rw [hpmax]
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hpm
  constructor
  · intro hs
    by_contra! h
    have honly : ∀ q, q.Prime → q ∣ n → q = 2 ∨ q = p := by
      intro q hq hqn
      by_contra! hd
      have hqm := Nat.mem_primeFactors.mpr ⟨hq,hqn,hn0⟩
      have hqp : q ≤ p := by rw [← hpmax]; exact Finset.le_sup (f:=id) hqm
      exact hd.2 ((h q p hqm hpm (by have := hq.two_le; omega) (by have := hq.two_le; omega)))
    exact (not_lt_of_ge (cyclotomic_support_le_of_two (by omega) hp hpn honly)) hs
  · rintro ⟨r,q,hrm,hqm,hr2,hq2,hrq⟩
    by_cases e : p = q
    · have ⟨hr,hrn,_⟩ := Nat.mem_primeFactors.mp hrm
      exact cyclotomic_support_gt_of_odd_divisor (by omega) hp hr hr2 (e ▸ hrq.symm) hpn hrn
    · have ⟨hq,hqn,_⟩ := Nat.mem_primeFactors.mp hqm
      exact cyclotomic_support_gt_of_odd_divisor (by omega) hp hq hq2 e hpn hqn

private theorem cov_strict {d : ℕ} {f g : Fin d → ℝ}
    (hf : Monotone f) (hg : Monotone g)
    (i j : Fin d) (hfi : f i < f j) (hgi : g i < g j) :
    (∑ k, f k) * (∑ k, g k) < d * (∑ k, f k * g k) := by
  have hnon (u v : Fin d) : 0 ≤ (f u - f v) * (g u - g v) := by
    rcases le_total u v with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf h)) (sub_nonpos.mpr (hg h))
    · exact mul_nonneg (sub_nonneg.mpr (hf h)) (sub_nonneg.mpr (hg h))
  have ht : 0 < ∑ u, ∑ v, (f u - f v) * (g u - g v) := by
    apply sum_pos' (fun u _ => sum_nonneg (fun v _ => hnon u v))
    exact ⟨j, mem_univ _, sum_pos' (fun v _ => hnon j v)
      ⟨i, mem_univ _, mul_pos (sub_pos.mpr hfi) (sub_pos.mpr hgi)⟩⟩
  have he : (∑ u, ∑ v, (f u - f v) * (g u - g v)) =
      2 * (d * (∑ i, f i * g i) - (∑ i, f i) * (∑ i, g i)) := by
    simp only [sub_mul, mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul]
    simp only [← mul_assoc]

    ring
  rw [he] at ht
  linarith



private theorem monotone_product {d : ℕ} {t : Finset ℕ} {f : ℕ → Fin d → ℝ}
    (hm : ∀ p ∈ t, Monotone (f p)) (hp : ∀ p ∈ t, ∀ i, 0 < f p i) :
    Monotone (fun i => ∏ p ∈ t, f p i) := by
  intro i j hij
  exact prod_le_prod (fun p hp' => (hp p hp' i).le) (fun p hp' => hm p hp' hij)

private theorem product_strict {d : ℕ} {t : Finset ℕ} {f : ℕ → Fin d → ℝ}
    (hm : ∀ p ∈ t, Monotone (f p)) (hp : ∀ p ∈ t, ∀ i, 0 < f p i)
    {p : ℕ} (hpt : p ∈ t) {i j : Fin d} (hij : i ≤ j) (h : f p i < f p j) :
    (∏ q ∈ t, f q i) < ∏ q ∈ t, f q j := by
  classical
  rw [← insert_erase hpt, prod_insert (notMem_erase p t), prod_insert (notMem_erase p t)]
  have hpos : 0 < ∏ q ∈ t.erase p, f q j :=
    prod_pos (fun q hq => hp q (mem_of_mem_erase hq) j)
  have hle : (∏ q ∈ t.erase p, f q i) ≤ ∏ q ∈ t.erase p, f q j :=
    monotone_product (fun q hq => hm q (mem_of_mem_erase hq))
      (fun q hq => hp q (mem_of_mem_erase hq)) hij
  exact (mul_le_mul_of_nonneg_left hle (hp p hpt i).le).trans_lt
    (mul_lt_mul_of_pos_right h hpos)

private theorem sum_product_lower {d : ℕ} (hd : 0 < d) (t : Finset ℕ)
    (f : ℕ → Fin d → ℝ) (hm : ∀ p ∈ t, Monotone (f p))
    (hp : ∀ p ∈ t, ∀ i, 0 < f p i) (ha : ∀ p ∈ t, ∑ i, f p i = d) :
    (d : ℝ) ≤ ∑ i, ∏ p ∈ t, f p i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have hsub : t ⊆ insert a t := subset_insert _ _
    have hmt := fun p hp' => hm p (hsub hp')
    have hpt := fun p hp' => hp p (hsub hp')
    have aMem : a ∈ insert a t := mem_insert_self _ _
    have hv := (hm a aMem).monovary (monotone_product hmt hpt)
    have hcheb := hv.sum_mul_sum_le_card_mul_sum
    simp only [Fintype.card_fin, ha a aMem] at hcheb
    simpa only [prod_insert hat] using
      (ih hmt hpt (fun p hp' => ha p (hsub hp'))).trans
        (le_of_mul_le_mul_left hcheb (by exact_mod_cast hd))

private theorem sum_product_gt_of_pair {d : ℕ} (hd : 0 < d)
    {t : Finset ℕ} (f : ℕ → Fin d → ℝ) (hm : ∀ p ∈ t, Monotone (f p))
    (hp : ∀ p ∈ t, ∀ i, 0 < f p i) (ha : ∀ p ∈ t, ∑ i, f p i = d)
    {p q : ℕ} (hpt : p ∈ t) (hqt : q ∈ t) (hpq : p ≠ q)
    {i j : Fin d} (hij : i ≤ j) (hpi : f p i < f p j) (hqi : f q i < f q j) :
    (d : ℝ) < ∑ k, ∏ r ∈ t, f r k := by
  classical
  let u := t.erase p
  have hu : u ⊆ t := erase_subset _ _
  have hmt := fun r hr => hm r (hu hr)
  have hpt' := fun r hr => hp r (hu hr)
  have hq' : q ∈ u := mem_erase.mpr ⟨hpq.symm,hqt⟩
  have h := cov_strict (hm p hpt) (monotone_product hmt hpt') i j hpi
    (product_strict hmt hpt' hq' hij hqi)
  rw [ha p hpt] at h
  have he (k : Fin d) : (∏ r ∈ t, f r k) = f p k * ∏ r ∈ u, f r k := by
    conv_lhs => rw [← insert_erase hpt]
    exact prod_insert (notMem_erase p t)
  simp_rw [he]
  exact (sum_product_lower hd u f hmt hpt' (fun r hr => ha r (hu hr))).trans_lt
    (lt_of_mul_lt_mul_left h (by positivity))



private noncomputable def component (n p : ℕ) (i : Fin n.totient) : ℝ :=
  (if i.val < n.totient / (p - 1) then 1 else (p : ℝ)) / (p - 1 : ℕ)

private lemma component_pos {n p} (hp : p.Prime) (i : Fin n.totient) :
    0 < component n p i := by
  have hq : 0 < p - 1 := by have := hp.two_le; omega
  unfold component
  apply div_pos _ (by exact_mod_cast hq)
  split
  · norm_num
  · exact_mod_cast hp.pos

private lemma component_mono {n p} (hp : p.Prime) : Monotone (component n p) := by
  have hq : 0 < p - 1 := by have := hp.two_le; omega
  intro i j hij
  have he : i.val ≤ j.val := hij
  unfold component
  apply div_le_div_of_nonneg_right _ (by exact_mod_cast hq.le)
  split <;> split
  · rfl
  · exact_mod_cast hp.one_lt.le
  · omega
  · rfl

private lemma component_sum {n p} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    ∑ i, component n p i = n.totient := by
  have hq : 0 < p-1 := by have := hp.two_le; omega
  have hd : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hdiv : p-1 ∣ n.totient := by
    simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn
  let d := n.totient
  let k := d / (p-1)
  have hk : k * (p-1) = d := Nat.div_mul_cancel hdiv
  have hkd : k ≤ d := Nat.div_le_self _ _
  have count : #{i : Fin d | i.val < k} = k := by
    rw [Fin.card_filter_val_lt, min_eq_right hkd]
  have count' : #{i : Fin d | ¬i.val < k} = d-k := by
    have h := card_filter_add_card_filter_not (s := univ) (fun i : Fin d => i.val < k)
    rw [count, card_univ, Fintype.card_fin] at h
    omega
  change (∑ i : Fin d, (if i.val < k then (1:ℝ) else p) / ((p-1:ℕ):ℝ)) = d
  rw [← sum_div, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, count, count']
  have hqR : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hq
  have hsub : ((p-1:ℕ):ℝ) = (p:ℝ)-1 := by exact_mod_cast Nat.cast_sub (R:=ℝ) (show 1 ≤ p by omega)
  have hex : (k:ℝ) * ((p-1:ℕ):ℝ) = d := by exact_mod_cast hk
  apply (div_eq_iff hqR.ne').2
  rw [Nat.cast_sub hkd]
  rw [hsub] at hex ⊢
  nlinarith



private lemma component_two {n : ℕ} (i : Fin n.totient) :
    component n 2 i = 1 := by
  simp [component, i.isLt]

private lemma component_endpoints {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (hpn : p ∣ n) (hp2 : 2 < p) (i j : Fin n.totient)
    (hi : i.val = 0) (hj : j.val = n.totient - 1) :
    component n p i < component n p j := by
  have hd := Nat.totient_pos.mpr hn
  have hq : 1 < p-1 := by omega
  have hdiv : p-1 ∣ n.totient := by
    simpa [Nat.totient_prime hp] using Nat.totient_dvd_of_dvd hpn
  have hpos : 0 < n.totient/(p-1) := Nat.div_pos (Nat.le_of_dvd hd hdiv) (by omega)
  have hlt := Nat.div_lt_self hd hq
  have hni : i.val < n.totient/(p-1) := by omega
  have hnj : ¬ j.val < n.totient/(p-1) := by omega
  rw [component,component,if_pos hni,if_neg hnj]
  exact div_lt_div_of_pos_right (by exact_mod_cast hp.one_lt)
    (by exact_mod_cast (show 0 < p-1 by omega))

private lemma component_sum_product {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) ≤ ∑ i, ∏ p ∈ n.primeFactors, component n p i := by
  exact sum_product_lower (Nat.totient_pos.mpr hn) _ _
    (fun p h => component_mono (Nat.mem_primeFactors.mp h).1)
    (fun p h => component_pos (Nat.mem_primeFactors.mp h).1)
    (fun p h => component_sum hn (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)

private lemma component_sum_product_strict {n : ℕ} (hn : 0 < n) :
    (n.totient : ℝ) < ∑ i, ∏ p ∈ n.primeFactors, component n p i ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q := by
  classical
  have hd := Nat.totient_pos.mpr hn
  constructor
  · intro h
    by_contra! hno
    have hconst (p : ℕ) (hp : p ∈ n.primeFactors) (h2 : ¬ 2 < p)
        (i : Fin n.totient) : component n p i = 1 := by
      have hprim := (Nat.mem_primeFactors.mp hp).1.two_le
      rw [show p=2 by omega, component_two]
    by_cases hex : ∃ p ∈ n.primeFactors, 2 < p
    · obtain ⟨p,hp,h2⟩ := hex
      have he (i : Fin n.totient) :
          (∏ q ∈ n.primeFactors, component n q i) = component n p i :=
        prod_eq_single_of_mem p hp (fun q hq hne =>
          hconst q hq (fun hq2 => hne (hno q p hq hp hq2 h2)) i)
      simp_rw [he, component_sum hn (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hp).2.1] at h
      exact (lt_irrefl _ h)
    · have he (i : Fin n.totient) :
          (∏ q ∈ n.primeFactors, component n q i) = 1 :=
        prod_eq_one (fun q hq => hconst q hq (fun hq2 => hex ⟨q,hq,hq2⟩) i)
      simp [he] at h
  · rintro ⟨p,q,hp,hq,hp2,hq2,hne⟩
    let i : Fin n.totient := ⟨0,hd⟩
    let j : Fin n.totient := ⟨n.totient-1,by omega⟩
    obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨hqp,hqd,_⟩ := Nat.mem_primeFactors.mp hq
    exact sum_product_gt_of_pair hd _
      (fun r h => component_mono (Nat.mem_primeFactors.mp h).1)
      (fun r h => component_pos (Nat.mem_primeFactors.mp h).1)
      (fun r h => component_sum hn (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)
      hp hq hne (show i ≤ j from Nat.zero_le _)
      (component_endpoints hn hpp hpd hp2 i j rfl rfl)
      (component_endpoints hn hqp hqd hq2 i j rfl rfl)

/-- The explicit proposed Smith factors, indexed in increasing order.
For each prime divisor p, the smaller p-power occurs in the first φ(n)/(p-1) entries. -/
private def candidate (n : ℕ) (i : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) *
    (if i < n.totient / (p - 1) then 1 else p)

private lemma candidate_eq {n : ℕ} (hn : 0 < n) (i : Fin n.totient) :
    (candidate n i : ℝ) = n.totient * ∏ p ∈ n.primeFactors, component n p i := by
  have ht : (n.totient : ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^(n.factorization p-1)*((p-1:ℕ):ℝ) := by
    exact_mod_cast Nat.totient_eq_prod_factorization hn.ne'
  rw [candidate, Nat.cast_prod, ht, ← prod_mul_distrib]
  apply prod_congr rfl
  intro p hp'
  have hp := (Nat.mem_primeFactors.mp hp').1
  have hq : 0 < p-1 := by have := hp.two_le; omega
  have hqR : (0:ℝ) < ((p-1:ℕ):ℝ) := by exact_mod_cast hq
  simp only [Nat.cast_mul, Nat.cast_pow, component]
  split <;> push_cast <;> field_simp

theorem candidate_sum {n : ℕ} (hn : 0 < n) :
    n.totient^2 ≤ ∑ i : Fin n.totient, candidate n i ∧
    (n.totient^2 < ∑ i : Fin n.totient, candidate n i ↔
      ∃ p q, p ∈ n.primeFactors ∧ q ∈ n.primeFactors ∧ 2 < p ∧ 2 < q ∧ p ≠ q) := by
  have hd := Nat.totient_pos.mpr hn
  have hdR : (0:ℝ) < n.totient := by exact_mod_cast hd
  have he : ((∑ i : Fin n.totient, candidate n i : ℕ) : ℝ) =
      n.totient * ∑ i, ∏ p ∈ n.primeFactors, component n p i := by
    simp only [Nat.cast_sum, candidate_eq hn, mul_sum]
  constructor
  · have h := mul_le_mul_of_nonneg_left (component_sum_product hn) hdR.le
    rw [← he, ← pow_two] at h
    exact_mod_cast h
  · rw [← component_sum_product_strict hn]
    constructor
    · intro h
      have hr : (n.totient : ℝ)^2 <
          ((∑ i : Fin n.totient, candidate n i : ℕ) : ℝ) := by exact_mod_cast h
      rw [he,pow_two] at hr
      exact lt_of_mul_lt_mul_left hr hdR.le
    · intro h
      have hr := mul_lt_mul_of_pos_left h hdR
      rw [← he,← pow_two] at hr
      exact_mod_cast hr



private theorem candidate_pos (n i : ℕ) : 0 < candidate n i := by
  apply prod_pos
  intro p hp
  have h := (Nat.mem_primeFactors.mp hp).1.pos
  split <;> positivity

private theorem candidate_dvd (n : ℕ) {i j : ℕ} (hij : i ≤ j) :
    candidate n i ∣ candidate n j := by
  unfold candidate
  apply prod_dvd_prod_of_dvd
  intro p hp
  apply mul_dvd_mul_left
  split <;> split
  · exact dvd_rfl
  · exact one_dvd _
  · omega
  · exact dvd_rfl



theorem solve_root (n : ℕ) (hn : 1 ≤ n) :
    let f := cyclotomic n ℤ
    ∃ s : Fin f.natDegree → ℕ, isSmithVector (derivativeMatrix f) s ∧
      n.totient^2 ≤ ∑ i, s i ∧
      (2 ≤ n → (n.totient^2 < ∑ i, s i ↔ n.primeFactors.sup id < f.support.card)) := by
  have hpos : 0 < n := by omega
  obtain ⟨U,V,hU,hV,hUV⟩ := proposed_diagonal n hpos
  have h : isSmithVector (derivativeMatrix (cyclotomic n ℤ)) (fun i => candidate n i.val) :=
    ⟨fun i => candidate_pos n i.val, fun _ _ hij => candidate_dvd n hij, U,V,hU,hV,hUV⟩
  have hs := candidate_sum hpos
  have he : (cyclotomic n ℤ).natDegree = n.totient := natDegree_cyclotomic _ _
  refine ⟨fun i => candidate n i.val, h, ?_, fun hn₂ => ?_⟩
  · simpa only [Fin.sum_univ_eq_sum_range, he] using hs.1
  · rw [largestPrime_lt_cyclotomic_support hn₂]
    simpa only [Fin.sum_univ_eq_sum_range, he] using hs.2

end ScoutA375745

theorem OMA.solution : OMA.R_oeis_a375745_R1.H2 := by
  intro n hn hsq
  obtain ⟨U, V, hU, hV, hUV⟩ := ScoutA375745.proposed_diagonal n (by omega)
  exact ⟨U, V, hU, hV, hUV⟩
