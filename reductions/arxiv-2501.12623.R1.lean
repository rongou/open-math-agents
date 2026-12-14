/-
Credit: @bigdegenenergy

Reduction of the zeta-function total-degree bound for affine varieties over finite fields
(arXiv:2501.12623, Theorem 1.1.2 and Remark (b)) into:
- `H1`: the classical 1-dimensional / univariate special case (`Polynomial F` over a finite field,
  with the sharp degree bound `deg P + deg Q ≤ d`), and
- `H2`: the higher-dimensional multivariate case (`n ≥ 2`).

In `main`, we first establish universe-polymorphic isomorphism invariance of `extensionPointCount`
and `pointCountSeries` so any finite field `F : Type u` transfers to `GaloisField p k : Type`, and
then bridge `n = 1` multivariate systems (`MvPolynomial (Fin 1)`) to univariate polynomial systems
(`Polynomial`) together with the combinatorial inequality `d ≤ 3^r * C(r, r-1) * (2d + 1)`.
-/
import OMAStatements.S_arxiv_2501_12623

namespace OMA.R_arxiv_2501_12623_R1

/-- Rationality and sharp total-degree bound (`deg P + deg Q ≤ d`) for the zeta function of an
affine subvariety of `𝔸¹` over a finite field cut out by `r` univariate polynomial equations of
degree at most `d`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (r d : ℕ), 0 < r → 0 < d →
    ∀ equations : Fin r → Polynomial F,
      (∀ j, (equations j).natDegree ≤ d) →
      ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
        P.natDegree + Q.natDegree ≤ d ∧
        (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
          (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
            (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) *
              PowerSeries.mk fun m : ℕ =>
                (Nat.card {x : AlgebraicClosure F //
                  x ^ (Fintype.card F ^ (m + 1)) = x ∧
                  ∀ j : Fin r,
                    Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x (equations j) = 0} : ℚ)

/-- Rationality and perverse-sheaf total-degree bound for the zeta function of an affine variety in
`𝔸ⁿ` (`n ≥ 2`) over a finite field defined by `r` polynomial equations of total degree at most
`d`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r d : ℕ), 2 ≤ n → 0 < r → 0 < d →
    ∀ equations : Fin r → MvPolynomial (Fin n) F,
      (∀ j, (equations j).totalDegree ≤ d) →
      ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
        P.natDegree + Q.natDegree ≤ 3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n ∧
        (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
          (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
            (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) *
              OMA.S_arxiv_2501_12623.pointCountSeries equations

lemma extensionPointCount_map_ringEquiv.{u, v}
    {F₁ : Type u} [Field F₁] [Fintype F₁]
    {F₂ : Type v} [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) F₁) (m : ℕ) :
    OMA.S_arxiv_2501_12623.extensionPointCount
      (fun j => MvPolynomial.map e.toRingHom (equations j)) m =
    OMA.S_arxiv_2501_12623.extensionPointCount equations m := by
  unfold OMA.S_arxiv_2501_12623.extensionPointCount
  have hcard : Fintype.card F₂ = Fintype.card F₁ := Fintype.card_congr e.symm.toEquiv
  let φ : AlgebraicClosure F₁ ≃+* AlgebraicClosure F₂ :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure F₁) (AlgebraicClosure F₂) e
  have hcomp :
      (φ : AlgebraicClosure F₁ →+* AlgebraicClosure F₂).comp
        (algebraMap F₁ (AlgebraicClosure F₁)) =
      (algebraMap F₂ (AlgebraicClosure F₂)).comp e.toRingHom :=
    IsAlgClosure.equivOfEquiv_comp_algebraMap (AlgebraicClosure F₁) (AlgebraicClosure F₂) e
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => φ.toEquiv) fun x => ?_)
  have hx : (Equiv.piCongrRight fun _ : Fin n => φ.toEquiv) x = fun i => φ (x i) := rfl
  rw [hx, hcard]
  refine and_congr (forall_congr' fun i => ?_) (forall_congr' fun j => ?_)
  · rw [← map_pow φ]
    exact ⟨fun h => by rw [h], fun h => φ.injective h⟩
  · have heval :
        MvPolynomial.eval₂ (algebraMap F₂ (AlgebraicClosure F₂)) (fun i => φ (x i))
          (MvPolynomial.map e.toRingHom (equations j)) =
        φ (MvPolynomial.eval₂ (algebraMap F₁ (AlgebraicClosure F₁)) x (equations j)) := by
      rw [MvPolynomial.eval₂_map, ← hcomp]
      exact (MvPolynomial.hom_eval₂ (equations j) (algebraMap F₁ (AlgebraicClosure F₁))
        (φ : AlgebraicClosure F₁ →+* AlgebraicClosure F₂) x).symm
    rw [heval]
    exact ⟨fun h => by rw [h, map_zero], fun h => (map_eq_zero_iff φ φ.injective).mp h⟩

lemma pointCountSeries_map_ringEquiv.{u, v}
    {F₁ : Type u} [Field F₁] [Fintype F₁]
    {F₂ : Type v} [Field F₂] [Fintype F₂]
    (e : F₁ ≃+* F₂) {n r : ℕ}
    (equations : Fin r → MvPolynomial (Fin n) F₁) :
    OMA.S_arxiv_2501_12623.pointCountSeries
      (fun j => MvPolynomial.map e.toRingHom (equations j)) =
    OMA.S_arxiv_2501_12623.pointCountSeries equations := by
  unfold OMA.S_arxiv_2501_12623.pointCountSeries
  ext m
  simp only [PowerSeries.coeff_mk, Nat.cast_inj]
  exact extensionPointCount_map_ringEquiv e equations (m + 1)

lemma natDegree_eval₂_fin_one_le {R : Type} [CommSemiring R]
    (p : MvPolynomial (Fin 1) R) :
    (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) p).natDegree ≤
      p.totalDegree := by
  rw [MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le p.support _ fun s hs => ?_
  rw [Fin.prod_univ_one]
  refine (Polynomial.natDegree_C_mul_X_pow_le (p.coeff s) (s 0)).trans ?_
  have htot := MvPolynomial.le_totalDegree hs
  rwa [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_one] at htot

lemma eval₂_fin_one {R S : Type} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : Fin 1 → S) (p : MvPolynomial (Fin 1) R) :
    Polynomial.eval₂ φ (x 0)
      (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) p) =
      MvPolynomial.eval₂ φ x p := by
  rw [MvPolynomial.eval₂_eq', MvPolynomial.eval₂_eq', Polynomial.eval₂_finsetSum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_one, Fin.prod_univ_one, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_X_pow]

lemma pointCountSeries_fin_one {F : Type} [Field F] [Fintype F] {r : ℕ}
    (equations : Fin r → MvPolynomial (Fin 1) F) :
    (PowerSeries.mk fun m : ℕ =>
      (Nat.card {x : AlgebraicClosure F //
        x ^ (Fintype.card F ^ (m + 1)) = x ∧
        ∀ j : Fin r,
          Polynomial.eval₂ (algebraMap F (AlgebraicClosure F)) x
            (MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (equations j)) =
            0} : ℚ)) =
      OMA.S_arxiv_2501_12623.pointCountSeries equations := by
  unfold OMA.S_arxiv_2501_12623.pointCountSeries OMA.S_arxiv_2501_12623.extensionPointCount
  ext m
  simp only [PowerSeries.coeff_mk, Nat.cast_inj]
  symm
  refine Nat.card_congr
    (Equiv.subtypeEquiv (Equiv.funUnique (Fin 1) (AlgebraicClosure F)) fun x => ?_)
  have hdefault : Equiv.funUnique (Fin 1) (AlgebraicClosure F) x = x 0 := rfl
  rw [hdefault, Fin.forall_fin_one]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [eval₂_fin_one]

lemma deg_le_bound_one {r d : ℕ} :
    d ≤ 3 ^ r * (1 + r - 1).choose (r - 1) * (2 * d + 1) ^ 1 := by
  have hpos : 0 < 3 ^ r * (1 + r - 1).choose (r - 1) :=
    Nat.mul_pos (by positivity) (Nat.choose_pos (by omega))
  calc
    d ≤ 2 * d + 1 := by omega
    _ = 1 * (2 * d + 1) ^ 1 := by simp
    _ ≤ 3 ^ r * (1 + r - 1).choose (r - 1) * (2 * d + 1) ^ 1 :=
      Nat.mul_le_mul_right _ hpos

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2501_12623.main := by
  intro h1 h2 F _ _ n r d hn hr hd equations hdeg
  obtain ⟨p, hchar, ⟨k, hp, hcard⟩⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  let e : F ≃+* GaloisField p k :=
    (GaloisField.algEquivGaloisFieldOfFintype p k hcard).toRingEquiv
  let equations₀ : Fin r → MvPolynomial (Fin n) (GaloisField p k) :=
    fun j => MvPolynomial.map e.toRingHom (equations j)
  have hdeg₀ : ∀ j, (equations₀ j).totalDegree ≤ d := fun j => by
    refine (?_ : (equations₀ j).totalDegree ≤ (equations j).totalDegree).trans (hdeg j)
    rw [MvPolynomial.totalDegree_eq, MvPolynomial.totalDegree_eq]
    exact Finset.sup_mono (MvPolynomial.support_map_subset e.toRingHom (equations j))
  have hseries :
      OMA.S_arxiv_2501_12623.pointCountSeries equations₀ =
        OMA.S_arxiv_2501_12623.pointCountSeries equations :=
    pointCountSeries_map_ringEquiv e equations
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1n | hn2
  · subst h1n
    let uniEqs : Fin r → Polynomial (GaloisField p k) :=
      fun j => MvPolynomial.eval₂ Polynomial.C (fun _ : Fin 1 => Polynomial.X) (equations₀ j)
    have huni_deg : ∀ j, (uniEqs j).natDegree ≤ d := fun j =>
      (natDegree_eval₂_fin_one_le (equations₀ j)).trans (hdeg₀ j)
    obtain ⟨P, Q, hP0, hQ0, hcop, hPQdeg, hPQeq⟩ :=
      h1 (GaloisField p k) r d hr hd uniEqs huni_deg
    refine ⟨P, Q, hP0, hQ0, hcop, hPQdeg.trans deg_le_bound_one, ?_⟩
    rwa [pointCountSeries_fin_one equations₀, hseries] at hPQeq
  · obtain ⟨P, Q, hP0, hQ0, hcop, hPQdeg, hPQeq⟩ :=
      h2 (GaloisField p k) n r d hn2 hr hd equations₀ hdeg₀
    refine ⟨P, Q, hP0, hQ0, hcop, hPQdeg, ?_⟩
    rwa [hseries] at hPQeq

end OMA.R_arxiv_2501_12623_R1
