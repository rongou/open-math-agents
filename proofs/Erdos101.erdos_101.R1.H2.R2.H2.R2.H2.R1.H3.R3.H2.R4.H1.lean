import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R1.H3.R3.H2.R4.H1`

Constructs the bounded-degree exceptional locus `P(m, b) ∈ ℝ[m][b]` for a finite set `C` of
irreducible bivariate polynomials `G(X, Y) ∈ ℝ[X, Y]` of total degree `1 ≤ k ≤ d` as the product
over `G ∈ C` of the leading coefficient `L_G(m)` and the `(2k-1) × (2k-1)` Sylvester discriminant
`Res_Y(G(mY+b, Y), ∂_Y G(mY+b, Y))`.
-/

namespace OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1

noncomputable section

open Polynomial MvPolynomial Matrix
open scoped BigOperators Polynomial

section Sylvester

variable {R : Type*} [CommRing R]

/-- The `(2*k - 1) × (2*k - 1)` Sylvester matrix of `f` (deg ≤ k) and `g` (deg ≤ k - 1),
for `k ≥ 1`. Rows `0 .. k-2` hold shifted coefficients of `f`; rows `k-1 .. 2k-2` hold
shifted coefficients of `g`. -/
def sylMat (k : ℕ) (f g : R[X]) : Matrix (Fin (2 * k - 1)) (Fin (2 * k - 1)) R :=
  fun i j =>
    if i.val < k - 1 then
      if i.val ≤ j.val then f.coeff (j.val - i.val) else 0
    else
      let r := i.val - (k - 1)
      if r ≤ j.val then g.coeff (j.val - r) else 0

def sylDet (k : ℕ) (f g : R[X]) : R := (sylMat k f g).det

lemma map_sylMat {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (f g : R[X]) :
    (sylMat k f g).map φ = sylMat k (f.map φ) (g.map φ) := by
  ext i j
  simp only [Matrix.map_apply, sylMat]
  split_ifs <;> simp [Polynomial.coeff_map]

lemma map_sylDet {S : Type*} [CommRing S] (φ : R →+* S) (k : ℕ) (f g : R[X]) :
    φ (sylDet k f g) = sylDet k (f.map φ) (g.map φ) := by
  unfold sylDet
  rw [RingHom.map_det]
  exact congrArg Matrix.det (map_sylMat φ k f g)

def polyA (k : ℕ) (w : Fin (2 * k - 1) → R) : R[X] :=
  ∑ i : Fin (k - 1), Polynomial.C (w ⟨i.val, by omega⟩) * Polynomial.X ^ i.val

def polyB (k : ℕ) (w : Fin (2 * k - 1) → R) : R[X] :=
  ∑ r : Fin k, Polynomial.C (w ⟨(k - 1) + r.val, by omega⟩) * Polynomial.X ^ r.val

lemma coeff_polyA (k : ℕ) (w : Fin (2 * k - 1) → R) (i : ℕ) :
    (polyA k w).coeff i = if h : i < k - 1 then w ⟨i, by omega⟩ else 0 := by
  unfold polyA
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩]
    · simp
    · grind
    · simp
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]; omega

lemma coeff_polyB (k : ℕ) (w : Fin (2 * k - 1) → R) (r : ℕ) :
    (polyB k w).coeff r = if h : r < k then w ⟨(k - 1) + r, by omega⟩ else 0 := by
  unfold polyB
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · grind
    · simp
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]; omega

lemma vecMul_sylMat_eq_coeff (k : ℕ) (hk : 1 ≤ k) (f g : R[X])
    (w : Fin (2 * k - 1) → R) (j : Fin (2 * k - 1)) :
    (w ᵥ* sylMat k f g) j = (polyA k w * f + polyB k w * g).coeff j.val := by
  rw [Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
  simp only [Matrix.vecMul, dotProduct]
  have hsplit : ∑ i : Fin (2 * k - 1), w i * sylMat k f g i j =
      (∑ i : Fin (k - 1), w ⟨i.val, by omega⟩ * (if i.val ≤ j.val then f.coeff (j.val - i.val) else 0)) +
      (∑ r : Fin k, w ⟨(k - 1) + r.val, by omega⟩ * (if r.val ≤ j.val then g.coeff (j.val - r.val) else 0)) := by
    have hcard : 2 * k - 1 = (k - 1) + k := by omega
    let e : Fin (k - 1) ⊕ Fin k ≃ Fin (2 * k - 1) :=
      finSumFinEquiv.trans (finCongr hcard.symm)
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    · apply Finset.sum_congr rfl; intro i _
      have he : (e (Sum.inl i)).val = i.val := by simp [e]
      have hfin : e (Sum.inl i) = ⟨i.val, by omega⟩ := Fin.ext he
      rw [hfin]
      simp only [sylMat, if_pos i.isLt]
    · apply Finset.sum_congr rfl; intro r _
      have he : (e (Sum.inr r)).val = (k - 1) + r.val := by simp [e]
      have hfin : e (Sum.inr r) = ⟨(k - 1) + r.val, by omega⟩ := Fin.ext he
      rw [hfin]
      simp only [sylMat, show ¬ (k - 1) + r.val < k - 1 by omega, ↓reduceIte,
        show (k - 1) + r.val - (k - 1) = r.val by omega]
  rw [hsplit]
  congr 1
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (polyA k w).coeff x * f.coeff y)]
    have h1 : ∑ x ∈ Finset.range (j.val + 1), (polyA k w).coeff x * f.coeff (j.val - x) =
        ∑ x ∈ Finset.range (j.val + 1), if x < k - 1 then w ⟨min x (2 * k - 2), by omega⟩ * f.coeff (j.val - x) else 0 := by
      apply Finset.sum_congr rfl; intro x _
      rw [coeff_polyA]
      by_cases hx : x < k - 1
      · grind
      · grind
    rw [h1]
    symm
    calc ∑ x ∈ Finset.range (j.val + 1), (if x < k - 1 then w ⟨min x (2 * k - 2), by omega⟩ * f.coeff (j.val - x) else 0)
        = ∑ i : Fin (k - 1), if i.val ≤ j.val then w ⟨i.val, by omega⟩ * f.coeff (j.val - i.val) else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · grind
          · simp
          · grind
          · grind
      _ = ∑ i : Fin (k - 1), w ⟨i.val, by omega⟩ * (if i.val ≤ j.val then f.coeff (j.val - i.val) else 0) := by simp
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => (polyB k w).coeff x * g.coeff y)]
    have h1 : ∑ x ∈ Finset.range (j.val + 1), (polyB k w).coeff x * g.coeff (j.val - x) =
        ∑ x ∈ Finset.range (j.val + 1), if x < k then w ⟨min ((k - 1) + x) (2 * k - 2), by omega⟩ * g.coeff (j.val - x) else 0 := by
      apply Finset.sum_congr rfl; intro x _
      rw [coeff_polyB]
      by_cases hx : x < k
      · grind
      · grind
    rw [h1]
    symm
    calc ∑ x ∈ Finset.range (j.val + 1), (if x < k then w ⟨min ((k - 1) + x) (2 * k - 2), by omega⟩ * g.coeff (j.val - x) else 0)
        = ∑ r : Fin k, if r.val ≤ j.val then w ⟨(k - 1) + r.val, by omega⟩ * g.coeff (j.val - r.val) else 0 := by
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · grind
          · simp
          · grind
          · grind
      _ = ∑ r : Fin k, w ⟨(k - 1) + r.val, by omega⟩ * (if r.val ≤ j.val then g.coeff (j.val - r.val) else 0) := by simp

lemma polyA_coeff_eq_zero {k : ℕ} (w : Fin (2 * k - 1) → R) {i : ℕ} (hi : k - 1 ≤ i) :
    (polyA k w).coeff i = 0 := by
  rw [coeff_polyA, dif_neg (by omega)]

lemma polyB_coeff_eq_zero {k : ℕ} (w : Fin (2 * k - 1) → R) {r : ℕ} (hr : k ≤ r) :
    (polyB k w).coeff r = 0 := by
  rw [coeff_polyB, dif_neg (by omega)]

lemma polyA_polyB_zero_imp {k : ℕ} (hk : 1 ≤ k) {w : Fin (2 * k - 1) → R}
    (ha : polyA k w = 0) (hb : polyB k w = 0) : w = 0 := by
  funext i
  by_cases hi : i.val < k - 1
  · have h := congrArg (fun p : R[X] => p.coeff i.val) ha
    rw [coeff_polyA, dif_pos hi, Polynomial.coeff_zero] at h
    exact h
  · have hr : i.val - (k - 1) < k := by omega
    have h := congrArg (fun p : R[X] => p.coeff (i.val - (k - 1))) hb
    rw [coeff_polyB, dif_pos hr, Polynomial.coeff_zero] at h
    have hidx : (⟨(k - 1) + (i.val - (k - 1)), by omega⟩ : Fin (2 * k - 1)) = i := Fin.ext (by dsimp; omega)
    rwa [hidx] at h

lemma sylDet_ne_zero_of_isCoprime {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {f g : K[X]} (hf : f.natDegree = k) (hg : g.natDegree ≤ k - 1)
    (hcop : IsCoprime f g) : sylDet k f g ≠ 0 := by
  intro hdet
  have hdetT : (sylMat k f g)ᵀ.det = 0 := by aesop
  obtain ⟨w, hw0, hmw⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := (sylMat k f g)ᵀ)).mpr hdetT
  have hvm : w ᵥ* sylMat k f g = 0 := by grind [Matrix.mulVec_transpose]
  have hlin : polyA k w * f + polyB k w * g = 0 := by
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < 2 * k - 1
    · have h := congrFun hvm ⟨j, hj⟩
      rw [vecMul_sylMat_eq_coeff k hk f g w ⟨j, hj⟩] at h
      exact h
    · rw [Polynomial.coeff_add]
      have h1 : (polyA k w * f).coeff j = 0 := by
        by_cases hA : polyA k w = 0
        · simp [hA]
        · have hAdeg : (polyA k w).natDegree < k - 1 := by
            by_contra hge; push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hA (polyA_coeff_eq_zero w hge)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega))
      have h2 : (polyB k w * g).coeff j = 0 := by
        by_cases hB : polyB k w = 0
        · simp [hB]
        · have hBdeg : (polyB k w).natDegree < k := by
            by_contra hge; push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hB (polyB_coeff_eq_zero w hge)
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt Polynomial.natDegree_mul_le (by omega))
      rw [h1, h2, add_zero]
  have hfdvd : f ∣ polyB k w * g := ⟨-polyA k w, by linear_combination hlin⟩
  have hfdvdb : f ∣ polyB k w := hcop.dvd_of_dvd_mul_right hfdvd
  have hb0 : polyB k w = 0 := by
    by_contra hne
    have hle : f.natDegree ≤ (polyB k w).natDegree := Polynomial.natDegree_le_of_dvd hfdvdb hne
    have hlt : (polyB k w).natDegree < k := by
      by_contra hge; push Not at hge
      have hc := polyB_coeff_eq_zero w hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hne hc
    omega
  have ha0 : polyA k w = 0 := by
    rw [hb0, zero_mul, add_zero] at hlin
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0, Polynomial.natDegree_zero] at hf; omega
    exact (mul_eq_zero.mp hlin).resolve_right hf0
  exact hw0 (polyA_polyB_zero_imp hk ha0 hb0)

lemma isCoprime_of_sylDet_ne_zero {K : Type*} [Field K] {k : ℕ} (hk : 1 ≤ k)
    {f g : K[X]} (hf : f.natDegree = k) (hg : g.natDegree ≤ k - 1)
    (hdet : sylDet k f g ≠ 0) : IsCoprime f g := by
  classical
  have hf0 : f ≠ 0 := by grind
  set d := EuclideanDomain.gcd f g
  have hdf : d ∣ f := EuclideanDomain.gcd_dvd_left f g
  have hdg : d ∣ g := EuclideanDomain.gcd_dvd_right f g
  have hd0 : d ≠ 0 := fun h0 => hf0 (zero_dvd_iff.mp (h0 ▸ hdf))
  have hd_deg : d.natDegree = 0 := by
    by_contra hpos
    obtain ⟨u, hu⟩ := hdf
    obtain ⟨v, hv⟩ := hdg
    have hu0 : u ≠ 0 := fun h0 => hf0 (by rw [hu, h0, mul_zero])
    have hu_deg : u.natDegree < k := by
      have := Polynomial.natDegree_mul hd0 hu0
      grind
    have hv_deg : v.natDegree < k - 1 ∨ v = 0 := by
      by_cases hv0 : v = 0
      · exact Or.inr hv0
      · left
        have := Polynomial.natDegree_mul hd0 hv0
        rw [← hv] at this; omega
    let w : Fin (2 * k - 1) → K := fun i =>
      if i.val < k - 1 then v.coeff i.val else -(u.coeff (i.val - (k - 1)))
    have hwA : polyA k w = v := by
      ext i
      rw [coeff_polyA]
      split_ifs with h
      · simp [w, h]
      · rcases hv_deg with hlt | rfl
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · simp
    have hwB : polyB k w = -u := by
      ext r
      rw [coeff_polyB]
      split_ifs with h
      · simp [w, Polynomial.coeff_neg]
      · rw [Polynomial.coeff_neg, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]
    have hw0 : w ≠ 0 := by
      intro h0
      have : -u = 0 := by rw [← hwB, h0]; ext r; rw [coeff_polyB]; split_ifs <;> simp
      grind
    have hvm : w ᵥ* sylMat k f g = 0 := by
      funext j
      rw [vecMul_sylMat_eq_coeff k hk f g w j, hwA, hwB]
      have hzero : v * f + (-u) * g = 0 := by rw [hu, hv]; ring
      rw [hzero, Polynomial.coeff_zero]; rfl
    have hmw : (sylMat k f g)ᵀ *ᵥ w = 0 := by rw [Matrix.mulVec_transpose]; exact hvm
    have hdetT : (sylMat k f g)ᵀ.det = 0 :=
      (Matrix.exists_mulVec_eq_zero_iff (M := (sylMat k f g)ᵀ)).mp ⟨w, hw0, hmw⟩
    rw [Matrix.det_transpose] at hdetT
    exact hdet hdetT
  have hd_unit : IsUnit d := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun h0 => hd0 (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd_deg, h0, map_zero])))
  obtain ⟨u, hu⟩ := hd_unit
  have hbez : (u : K[X]) = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
    hu.trans (EuclideanDomain.gcd_eq_gcd_ab f g)
  refine ⟨EuclideanDomain.gcdA f g * (↑u⁻¹ : K[X]), EuclideanDomain.gcdB f g * (↑u⁻¹ : K[X]), ?_⟩
  calc EuclideanDomain.gcdA f g * (↑u⁻¹ : K[X]) * f + EuclideanDomain.gcdB f g * (↑u⁻¹ : K[X]) * g
      = (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) * (↑u⁻¹ : K[X]) := by ring
    _ = (u : K[X]) * (↑u⁻¹ : K[X]) := by rw [← hbez]
    _ = 1 := Units.mul_inv u

end Sylvester

/- ### Universal substitution and bivariate degree bounds -/

abbrev A := Polynomial (Polynomial ℝ)

def evA (m b : ℝ) : A →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom m) b

def M_var : A := Polynomial.C Polynomial.X
def B_var : A := Polynomial.X

def univPoly : MvPolynomial (Fin 2) ℝ →+* Polynomial A :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp (Polynomial.C.comp Polynomial.C))
    ![Polynomial.C M_var * Polynomial.X + Polynomial.C B_var, Polynomial.X]

lemma map_univPoly (G : MvPolynomial (Fin 2) ℝ) (m b : ℝ) :
    (univPoly G).map (evA m b) =
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] G := by
  have h : (Polynomial.mapRingHom (evA m b)).comp univPoly =
      MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] := by
    apply MvPolynomial.ringHom_ext
    · simp [univPoly, evA]
    · simp [univPoly, evA, M_var, B_var]
  exact RingHom.congr_fun h G

/-- Bidegree bound `P.natDegree ≤ D ∧ ∀ j, (P.coeff j).natDegree ≤ D` in `A = ℝ[m][b]`. -/
def BiDegLe (P : A) (D : ℕ) : Prop :=
  P.natDegree ≤ D ∧ ∀ j, (P.coeff j).natDegree ≤ D

lemma biDegLe_zero (D : ℕ) : BiDegLe 0 D := by constructor <;> simp

lemma biDegLe_C_C (c : ℝ) (D : ℕ) : BiDegLe (Polynomial.C (Polynomial.C c)) D := by
  refine ⟨by simp, fun j => by cases j <;> simp⟩

lemma biDegLe_M_var : BiDegLe M_var 1 := by
  refine ⟨by simp [M_var], fun j => by cases j <;> simp [M_var]⟩

lemma biDegLe_B_var : BiDegLe B_var 1 := by
  refine ⟨by simp [B_var], fun j => by
    by_cases h1 : j = 1
    · subst h1; simp [B_var]
    · rw [show B_var = Polynomial.X from rfl, Polynomial.coeff_X_of_ne_one h1]; simp⟩

lemma biDegLe_mono {P : A} {D₁ D₂ : ℕ} (h : BiDegLe P D₁) (hle : D₁ ≤ D₂) : BiDegLe P D₂ :=
  ⟨h.1.trans hle, fun j => (h.2 j).trans hle⟩

lemma biDegLe_add {P Q : A} {D : ℕ} (hP : BiDegLe P D) (hQ : BiDegLe Q D) : BiDegLe (P + Q) D := by
  refine ⟨Polynomial.natDegree_add_le_of_degree_le hP.1 hQ.1, fun j => ?_⟩
  rw [Polynomial.coeff_add]
  exact Polynomial.natDegree_add_le_of_degree_le (hP.2 j) (hQ.2 j)

lemma biDegLe_neg {P : A} {D : ℕ} (hP : BiDegLe P D) : BiDegLe (-P) D := by
  refine ⟨by simpa using hP.1, fun j => by simpa using hP.2 j⟩

lemma biDegLe_mul {P Q : A} {D₁ D₂ : ℕ} (hP : BiDegLe P D₁) (hQ : BiDegLe Q D₂) :
    BiDegLe (P * Q) (D₁ + D₂) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hP.1 hQ.1), fun j => ?_⟩
  rw [Polynomial.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x _ => ?_
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hP.2 x.1) (hQ.2 x.2))

lemma biDegLe_sum {ι : Type*} (s : Finset ι) (f : ι → A) (D : ℕ)
    (hf : ∀ i ∈ s, BiDegLe (f i) D) : BiDegLe (∑ i ∈ s, f i) D := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using biDegLe_zero D
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact biDegLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma biDegLe_prod {ι : Type*} (s : Finset ι) (f : ι → A) (D : ℕ)
    (hf : ∀ i ∈ s, BiDegLe (f i) D) : BiDegLe (∏ i ∈ s, f i) (s.card * D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using biDegLe_C_C 1 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact biDegLe_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma biDegLe_zsmul {P : A} {D : ℕ} (z : ℤ) (hP : BiDegLe P D) : BiDegLe (z • P) D := by
  have h1 : z • P = Polynomial.C (Polynomial.C (z : ℝ)) * P := by simp
  rw [h1]
  simpa using biDegLe_mul (biDegLe_C_C (z : ℝ) 0) hP

lemma biDegLe_det {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (D : ℕ)
    (hM : ∀ i j, BiDegLe (M i j) D) : BiDegLe M.det (n * D) := by
  rw [Matrix.det_apply]
  apply biDegLe_sum
  intro σ _
  apply biDegLe_zsmul
  have h := biDegLe_prod Finset.univ (fun i : Fin n => M (σ i) i) D (fun i _ => hM (σ i) i)
  simpa using h

lemma univPoly_monomial_bound (s : Fin 2 →₀ ℕ) (c : ℝ) :
    let q := univPoly (MvPolynomial.monomial s c)
    q.natDegree ≤ s 0 + s 1 ∧ ∀ t, BiDegLe (q.coeff t) (s 0) := by
  intro q
  have hq : q = Polynomial.C (Polynomial.C (Polynomial.C c)) *
      (Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ (s 0) * Polynomial.X ^ (s 1) := by
    simp only [q, univPoly, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_assoc]
    rfl
  -- Prove by induction on n = s 0 that (C M_var * X + C B_var)^n has natDegree <= n and coeffs BiDegLe n
  have hpow : ∀ n : ℕ, ((Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ n).natDegree ≤ n ∧
      ∀ t, BiDegLe (((Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ n).coeff t) n := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, fun t => by
        rw [pow_zero, Polynomial.coeff_one]
        split_ifs
        · exact biDegLe_C_C 1 0
        · exact biDegLe_zero 0⟩
    | succ n ih =>
      rw [pow_succ]
      have hlin_deg : (Polynomial.C M_var * Polynomial.X + Polynomial.C B_var).natDegree ≤ 1 := by
        have h1 : (Polynomial.C M_var * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le M_var Polynomial.X).trans Polynomial.natDegree_X_le
        grind
      refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add ih.1 hlin_deg), fun t => ?_⟩
      cases t with
      | zero =>
        rw [mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X_zero,
          Polynomial.coeff_mul_C, zero_add]
        exact biDegLe_mul (ih.2 0) biDegLe_B_var
      | succ t =>
        rw [mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          Polynomial.coeff_mul_C]
        exact biDegLe_add (biDegLe_mul (ih.2 t) biDegLe_M_var) (biDegLe_mul (ih.2 (t + 1)) biDegLe_B_var)
  obtain ⟨hd, hc⟩ := hpow (s 0)
  rw [hq]
  refine ⟨?_, fun t => ?_⟩
  · have h1 : (Polynomial.C (Polynomial.C (Polynomial.C c)) *
        (Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ (s 0)).natDegree ≤ s 0 :=
      Polynomial.natDegree_C_mul_le _ _ |>.trans hd
    exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add h1 (Polynomial.natDegree_X_pow_le (s 1)))
  · rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_C_mul]
    split_ifs with h
    · simpa using biDegLe_mul (biDegLe_C_C c 0) (hc (t - s 1))
    · exact biDegLe_zero (s 0)

lemma univPoly_deg_and_biDeg (G : MvPolynomial (Fin 2) ℝ) :
    (univPoly G).natDegree ≤ G.totalDegree ∧
    ∀ t, BiDegLe ((univPoly G).coeff t) G.totalDegree := by
  have hsum : G = ∑ s ∈ G.support, MvPolynomial.monomial s (G.coeff s) := G.as_sum
  have hterm : ∀ s ∈ G.support, s 0 + s 1 ≤ G.totalDegree := by
    intro s hs
    have hle : s.sum (fun _ e => e) ≤ G.totalDegree :=
      Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hs
    have hss : s.sum (fun _ e => e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    omega
  constructor
  · nth_rw 1 [hsum]
    rw [map_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (univPoly_monomial_bound s (G.coeff s)).1.trans (hterm s hs)
  · intro t
    nth_rw 1 [hsum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    apply biDegLe_sum
    intro s hs
    exact biDegLe_mono ((univPoly_monomial_bound s (G.coeff s)).2 t) (by have := hterm s hs; omega)

/- ### Top homogeneous part `topHomog G` and non-vanishing of `L_G` -/

def topHomog (G : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  ∑ s ∈ G.support.filter (fun s => s 0 + s 1 = G.totalDegree),
    Polynomial.C (G.coeff s) * Polynomial.X ^ (s 0)

lemma topHomog_ne_zero {G : MvPolynomial (Fin 2) ℝ} (hdeg : 1 ≤ G.totalDegree) :
    topHomog G ≠ 0 := by
  have hG0 : G ≠ 0 := by aesop
  have hne : G.support.Nonempty := MvPolynomial.support_nonempty.mpr hG0
  obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup G.support hne (fun s => s.sum (fun _ e => e))
  have hs₀_deg : s₀ 0 + s₀ 1 = G.totalDegree := by
    have hss : s₀.sum (fun _ e => e) = s₀ 0 + s₀ 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    rw [MvPolynomial.totalDegree, hmax, hss]
  intro h0
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff (s₀ 0)) h0
  rw [Polynomial.coeff_zero, topHomog, Polynomial.finset_sum_coeff] at hc
  simp only [Polynomial.coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single s₀] at hc
  · grind
  · intro s hs hne'
    rw [if_neg]
    intro heq
    apply hne'
    have hs_deg := (Finset.mem_filter.mp hs).2
    ext i; fin_cases i
    · exact heq.symm
    · dsimp; omega
  · grind

lemma univPoly_topCoeff_eq (G : MvPolynomial (Fin 2) ℝ) :
    (univPoly G).coeff G.totalDegree = Polynomial.C (topHomog G) := by
  have hmon : ∀ (s : Fin 2 →₀ ℕ) (c : ℝ),
      (univPoly (MvPolynomial.monomial s c)).coeff (s 0 + s 1) =
        Polynomial.C (Polynomial.C c * Polynomial.X ^ (s 0)) := by
    intro s c
    have hq : univPoly (MvPolynomial.monomial s c) =
        Polynomial.C (Polynomial.C (Polynomial.C c)) *
        (Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ (s 0) * Polynomial.X ^ (s 1) := by
      simp only [univPoly, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_assoc]
      rfl
    have htop : ∀ n : ℕ, ((Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ n).coeff n = M_var ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, mul_add, Polynomial.coeff_add, ← mul_assoc, Polynomial.coeff_mul_X,
          Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, ih]
        have hlt : ((Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ n).natDegree < n + 1 := by
          have h1 : (Polynomial.C M_var * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_C_mul_le M_var Polynomial.X).trans Polynomial.natDegree_X_le
          have h2 : (Polynomial.C B_var : Polynomial A).natDegree ≤ 1 := by simp
          have hlin : (Polynomial.C M_var * Polynomial.X + Polynomial.C B_var).natDegree ≤ 1 :=
            Polynomial.natDegree_add_le_of_degree_le h1 h2
          have hpow : ((Polynomial.C M_var * Polynomial.X + Polynomial.C B_var) ^ n).natDegree ≤ n :=
            Polynomial.natDegree_pow_le.trans (by nlinarith)
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, add_zero, pow_succ]
    rw [hq, Polynomial.coeff_mul_X_pow, Polynomial.coeff_C_mul, htop (s 0)]
    simp [M_var, map_mul, map_pow]
  have hsum : G = ∑ s ∈ G.support, MvPolynomial.monomial s (G.coeff s) := G.as_sum
  nth_rw 1 [hsum]
  rw [map_sum, Polynomial.finsetSum_coeff, topHomog, map_sum, ← Finset.sum_filter_add_sum_filter_not G.support (fun s => s 0 + s 1 = G.totalDegree)]
  have hzero : ∑ s ∈ G.support.filter (fun s => ¬ (s 0 + s 1 = G.totalDegree)),
      (univPoly (MvPolynomial.monomial s (G.coeff s))).coeff G.totalDegree = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have ⟨hsS, hne⟩ := Finset.mem_filter.mp hs
    have hle : s 0 + s 1 ≤ G.totalDegree := by
      have h1 : s.sum (fun _ e => e) ≤ G.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hsS
      have h2 : s.sum (fun _ e => e) = s 0 + s 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hlt : (univPoly (MvPolynomial.monomial s (G.coeff s))).natDegree < G.totalDegree :=
      (univPoly_monomial_bound s (G.coeff s)).1.trans_lt (lt_of_le_of_ne hle hne)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hlt
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro s hs
  have heq := (Finset.mem_filter.mp hs).2
  rw [← heq]
  exact hmon s (G.coeff s)

/- ### Non-vanishing of the Sylvester discriminant for irreducible `G` -/

def toBiv0 : MvPolynomial (Fin 1) ℝ ≃+* Polynomial ℝ :=
  (MvPolynomial.finSuccEquiv ℝ 0).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)))

lemma toBiv0_C (c : ℝ) : toBiv0 (MvPolynomial.C c) = Polynomial.C c := by
  have h0 : MvPolynomial.finSuccEquiv ℝ 0 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  change (MvPolynomial.finSuccEquiv ℝ 0 (MvPolynomial.C c)).map
      (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).toRingHom = Polynomial.C c
  rw [h0, Polynomial.map_C]
  apply congrArg Polynomial.C
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.isEmptyRingEquiv_apply]
  exact (MvPolynomial.coeff_C (m := 0) (a := c)).trans (if_pos rfl)

lemma toBiv0_X : toBiv0 (MvPolynomial.X 0) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℝ 0 (MvPolynomial.X 0)).map
      (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).toRingHom = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

def toBiv : MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) :=
  (MvPolynomial.finSuccEquiv ℝ 1).toRingEquiv.trans (Polynomial.mapEquiv toBiv0)

lemma toBiv_C (c : ℝ) : toBiv (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) := by
  have h1 : MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
    simp [MvPolynomial.finSuccEquiv_apply]
  change (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.C c)).map toBiv0.toRingHom =
    Polynomial.C (Polynomial.C c)
  rw [h1, Polynomial.map_C]
  exact congrArg Polynomial.C (toBiv0_C c)

lemma toBiv_X0 : toBiv (MvPolynomial.X 0) = Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X 0)).map toBiv0.toRingHom = Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

lemma toBiv_X1 : toBiv (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change (MvPolynomial.finSuccEquiv ℝ 1 (MvPolynomial.X (Fin.succ 0))).map toBiv0.toRingHom =
    Polynomial.C Polynomial.X
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  exact congrArg Polynomial.C toBiv0_X

def shearFwd (m₀ : ℝ) : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.C m₀ * MvPolynomial.X 1 + MvPolynomial.X 0, MvPolynomial.X 1]

def shearBwd (m₀ : ℝ) : MvPolynomial (Fin 2) ℝ →+* MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    ![MvPolynomial.X 0 - MvPolynomial.C m₀ * MvPolynomial.X 1, MvPolynomial.X 1]

def shearEquiv (m₀ : ℝ) : MvPolynomial (Fin 2) ℝ ≃+* Polynomial (Polynomial ℝ) :=
  let sh : MvPolynomial (Fin 2) ℝ ≃+* MvPolynomial (Fin 2) ℝ :=
    { toFun := shearFwd m₀
      invFun := shearBwd m₀
      left_inv := fun p => by
        have h : (shearBwd m₀).comp (shearFwd m₀) = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · simp [shearFwd, shearBwd]
          · simp [shearFwd, shearBwd]
        exact RingHom.congr_fun h p
      right_inv := fun p => by
        have h : (shearFwd m₀).comp (shearBwd m₀) = RingHom.id _ := by
          apply MvPolynomial.ringHom_ext
          · simp [shearFwd, shearBwd]
          · simp [shearFwd, shearBwd]
        exact RingHom.congr_fun h p
      map_mul' := (shearFwd m₀).map_mul
      map_add' := (shearFwd m₀).map_add }
  let sw : MvPolynomial (Fin 2) ℝ ≃+* MvPolynomial (Fin 2) ℝ :=
    (MvPolynomial.renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).toRingEquiv
  (sh.trans sw).trans toBiv

lemma shearEquiv_apply (m₀ : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    shearEquiv m₀ p = toBiv (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (shearFwd m₀ p)) := rfl

lemma shearEquiv_eq_map (m₀ : ℝ) (G : MvPolynomial (Fin 2) ℝ) :
    shearEquiv m₀ G = (univPoly G).map (Polynomial.mapRingHom (Polynomial.evalRingHom m₀)) := by
  have h : (shearEquiv m₀).toRingHom =
      (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom m₀))).comp univPoly := by
    apply MvPolynomial.ringHom_ext
    · simp [shearEquiv_apply, shearFwd, univPoly, toBiv_C]
    · intro i
      fin_cases i
      · change toBiv (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (shearFwd m₀ (MvPolynomial.X 0))) =
          (univPoly (MvPolynomial.X 0)).map (Polynomial.mapRingHom (Polynomial.evalRingHom m₀))
        simp [shearFwd, univPoly, toBiv_C, toBiv_X0, toBiv_X1, M_var, B_var]
      · change toBiv (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (shearFwd m₀ (MvPolynomial.X 1))) =
          (univPoly (MvPolynomial.X 1)).map (Polynomial.mapRingHom (Polynomial.evalRingHom m₀))
        simp [shearFwd, univPoly, toBiv_X0]
  exact RingHom.congr_fun h G

lemma single_factor {G : MvPolynomial (Fin 2) ℝ}
    (hG : Irreducible G) (hk1 : 1 ≤ G.totalDegree) :
    let k := G.totalDegree
    let F := univPoly G
    let P_G : A := F.coeff k * sylDet k F (Polynomial.derivative F)
    P_G ≠ 0 ∧ BiDegLe P_G (2 * k * k) ∧
    ∀ m b : ℝ, evA m b P_G ≠ 0 →
      let f := MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.C m * Polynomial.X + Polynomial.C b, Polynomial.X] G
      f.natDegree = k ∧ Squarefree f := by
  intro k F P_G
  have hF_deg : F.natDegree ≤ k := (univPoly_deg_and_biDeg G).1
  have hF_bi : ∀ t, BiDegLe (F.coeff t) k := (univPoly_deg_and_biDeg G).2
  have hdF_bi : ∀ t, BiDegLe ((Polynomial.derivative F).coeff t) k := by
    intro t
    rw [Polynomial.coeff_derivative]
    have hcast : (F.coeff (t + 1)) * ((t : A) + 1) = (((t + 1 : ℕ) : ℤ) • F.coeff (t + 1)) := by
      rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_add, Nat.cast_one, mul_comm]
    rw [hcast]
    exact biDegLe_zsmul _ (hF_bi (t + 1))
  have hSyl_bi : BiDegLe (sylDet k F (Polynomial.derivative F)) ((2 * k - 1) * k) := by
    apply biDegLe_det
    intro i j
    simp only [sylMat]
    split_ifs
    · exact hF_bi _
    · exact biDegLe_zero k
    · exact hdF_bi _
    · exact biDegLe_zero k
  have hPG_bi : BiDegLe P_G (2 * k * k) := by
    have h := biDegLe_mul (hF_bi k) hSyl_bi
    refine biDegLe_mono h ?_
    have : k + (2 * k - 1) * k = 2 * k * k := by
      have : 1 ≤ 2 * k := by omega
      zify [this]; ring
    omega
  have htop_ne : topHomog G ≠ 0 := topHomog_ne_zero hk1
  have hL_ne : F.coeff k ≠ 0 := by
    rw [univPoly_topCoeff_eq G]
    exact Polynomial.C_ne_zero.mpr htop_ne
  -- Pick m₀ ∈ ℝ with (topHomog G).eval m₀ ≠ 0
  have hm₀_ex : ∃ m₀ : ℝ, (topHomog G).eval m₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set ℝ) ⊆ ((topHomog G).roots.toFinset : Set ℝ) := fun x _ =>
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots htop_ne).mpr (hall x))
    exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)
  obtain ⟨m₀, hm₀⟩ := hm₀_ex
  -- Show sylDet k F (derivative F) ≠ 0 by evaluating at m₀ and mapping to FractionRing (Polynomial ℝ)
  have hD_ne : sylDet k F (Polynomial.derivative F) ≠ 0 := by
    let ψ : A →+* Polynomial ℝ := Polynomial.mapRingHom (Polynomial.evalRingHom m₀)
    let H : Polynomial (Polynomial ℝ) := F.map ψ
    have hH_eq : H = shearEquiv m₀ G := (shearEquiv_eq_map m₀ G).symm
    have hH_irred : Irreducible H := hH_eq ▸ (MulEquiv.irreducible_iff (shearEquiv m₀).toMulEquiv).mpr hG
    have hH_coeff_k : H.coeff k = Polynomial.C ((topHomog G).eval m₀) := by
      change (F.map ψ).coeff k = _
      rw [Polynomial.coeff_map, univPoly_topCoeff_eq G]
      simp [ψ]
    have hH_deg : H.natDegree = k := by
      have hle : H.natDegree ≤ k := Polynomial.natDegree_map_le.trans hF_deg
      have hge : k ≤ H.natDegree := Polynomial.le_natDegree_of_ne_zero (by
        rw [hH_coeff_k]; exact Polynomial.C_ne_zero.mpr hm₀)
      omega
    have hH_prim : H.IsPrimitive := by
      intro r hr
      have hlc : r ∣ H.leadingCoeff := by
        obtain ⟨q, hq⟩ := hr
        refine ⟨q.leadingCoeff, ?_⟩
        rw [hq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      rw [Polynomial.leadingCoeff, hH_deg, hH_coeff_k] at hlc
      exact isUnit_of_dvd_unit hlc (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hm₀))
    let K := FractionRing (Polynomial ℝ)
    let ι : Polynomial ℝ →+* K := algebraMap (Polynomial ℝ) K
    have hι_inj : Function.Injective ι := IsFractionRing.injective (Polynomial ℝ) K
    let HK : K[X] := H.map ι
    have hHK_irred : Irreducible HK :=
      (Polynomial.IsPrimitive.irreducible_iff_irreducible_map_fraction_map hH_prim).mp hH_irred
    have hHK_deg : HK.natDegree = k := by
      rw [Polynomial.natDegree_map_eq_of_injective hι_inj, hH_deg]
    have hdHK_deg : (Polynomial.derivative HK).natDegree ≤ k - 1 := by simp_all
    have hdHK_ne : Polynomial.derivative HK ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : K[X] => p.coeff (k - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
        show k - 1 + 1 = k by omega] at hc
      have hck : HK.coeff k ≠ 0 := by aesop
      have hk_ne : ((k - 1 : ℕ) : K) + 1 ≠ 0 := by aesop
      exact (mul_ne_zero hck hk_ne) hc
    have hcop_HK : IsCoprime HK (Polynomial.derivative HK) := by simp_all [hHK_irred.coprime_iff_not_dvd]
    have hdet_K : sylDet k HK (Polynomial.derivative HK) ≠ 0 :=
      sylDet_ne_zero_of_isCoprime hk1 hHK_deg hdHK_deg hcop_HK
    intro h0
    apply hdet_K
    have h1 : ι (ψ (sylDet k F (Polynomial.derivative F))) = sylDet k HK (Polynomial.derivative HK) := by
      rw [map_sylDet, map_sylDet, Polynomial.derivative_map, Polynomial.derivative_map]
    grind
  refine ⟨mul_ne_zero hL_ne hD_ne, hPG_bi, fun m b hne => ?_⟩
  intro f
  have hf_eq : f = F.map (evA m b) := (map_univPoly G m b).symm
  rw [map_mul] at hne
  have hL_ev : evA m b (F.coeff k) ≠ 0 := left_ne_zero_of_mul hne
  have hf_deg : f.natDegree = k := by
    have hle : f.natDegree ≤ k := hf_eq ▸ Polynomial.natDegree_map_le.trans hF_deg
    have hge : k ≤ f.natDegree := Polynomial.le_natDegree_of_ne_zero (by
      rw [hf_eq, Polynomial.coeff_map]; exact hL_ev)
    omega
  have hdf_deg : (Polynomial.derivative f).natDegree ≤ k - 1 := by
    have := Polynomial.natDegree_derivative_le f; omega
  have hdet_f : sylDet k f (Polynomial.derivative f) ≠ 0 := by simp_all [map_sylDet]
  have hcop : IsCoprime f (Polynomial.derivative f) :=
    isCoprime_of_sylDet_ne_zero hk1 hf_deg hdf_deg hdet_f
  exact ⟨hf_deg, Polynomial.Separable.squarefree hcop⟩

end

end OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4.H1 := by
  intro d
  refine ⟨2 * d * d * d, fun C hC hG => ?_⟩
  classical
  let fac (G : MvPolynomial (Fin 2) ℝ) : Polynomial (Polynomial ℝ) :=
    let F := OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.univPoly G
    F.coeff G.totalDegree *
      OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.sylDet G.totalDegree F (Polynomial.derivative F)
  have hcard_mul : C.card * (2 * d * d) ≤ 2 * d * d * d :=
    calc C.card * (2 * d * d) ≤ d * (2 * d * d) := Nat.mul_le_mul_right _ hC
      _ = 2 * d * d * d := by ring
  refine ⟨∏ G ∈ C, fac G, ?_, ?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun G hGC =>
      (OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.single_factor (hG G hGC).1 (hG G hGC).2.1).1
  · have hbi := OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.biDegLe_prod C fac (2 * d * d)
      (fun G hGC => OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.biDegLe_mono
        (OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.single_factor (hG G hGC).1 (hG G hGC).2.1).2.1
        (by have hle := (hG G hGC).2.2; nlinarith))
    exact hbi.1.trans hcard_mul
  · intro j
    have hbi := OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.biDegLe_prod C fac (2 * d * d)
      (fun G hGC => OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.biDegLe_mono
        (OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.single_factor (hG G hGC).1 (hG G hGC).2.1).2.1
        (by have hle := (hG G hGC).2.2; nlinarith))
    exact (hbi.2 j).trans hcard_mul
  · intro m b hne G hGC
    have hne' : OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.evA m b (∏ G' ∈ C, fac G') ≠ 0 := hne
    rw [map_prod] at hne'
    have hGne : OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.evA m b (fac G) ≠ 0 :=
      Finset.prod_ne_zero_iff.mp hne' G hGC
    exact (OMA.P_Erdos101_R1_H2_R2_H2_R2_H2_R1_H3_R3_H2_R4_H1.single_factor (hG G hGC).1 (hG G hGC).2.1).2.2 m b hGne
