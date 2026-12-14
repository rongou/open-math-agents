import OMAStatements.S_mo_373480
import Mathlib.Tactic.Ring

open MvPolynomial OMA.S_mo_373480

local instance : TopologicalSpace K := ⊥
local instance : DiscreteTopology K := ⟨rfl⟩
noncomputable local instance {n : ℕ} : TopologicalSpace (Aut n) := powerSeriesTopology n

private theorem q0 {n : ℕ} (f : B n) (m : Fin n →₀ ℕ) :
    Continuous (fun φ : Aut n => coeff m (φ f)) := by
  classical
  induction f using MvPolynomial.induction_on generalizing m with
  | C a =>
    simpa only [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes] using
      (continuous_const : Continuous fun _ : Aut n => coeff m (C a : B n))
  | add p q hp hq =>
    simp only [map_add, coeff_add]
    exact (continuous_of_discreteTopology (f := fun z : K × K => z.1 + z.2)).comp
      ((hp m).prodMk (hq m))
  | mul_X p i hp =>
    have hX (d : Fin n →₀ ℕ) : Continuous (fun φ : Aut n => coeff d (φ (X i))) := by
      let coordinates (φ : Aut n) (j : Fin n) (e : Fin n →₀ ℕ) := coeff e (φ (X j))
      have hcoordinates : Continuous coordinates := continuous_induced_dom
      exact (continuous_apply d).comp ((continuous_apply i).comp hcoordinates)
    simp only [map_mul, coeff_mul]
    apply continuous_finsetSum
    intro d _
    exact (continuous_of_discreteTopology (f := fun z : K × K => z.1 * z.2)).comp
      ((hp d.1).prodMk (hX d.2))

private def q1 {n : ℕ} (r : ℕ) (p q : B n) : Prop :=
  ∀ m : Fin n →₀ ℕ, (∀ i, m i ≤ r) → coeff m p = coeff m q

private lemma q2 {n r : ℕ} {a b c d : B n}
    (hab : q1 r a b) (hcd : q1 r c d) : q1 r (a * c) (b * d) := by
  classical
  intro m hm
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hsum := Finset.mem_antidiagonal.mp hk
  have hsum' (j : Fin n) : k.1 j + k.2 j = m j := by
    simpa only [Finsupp.add_apply] using congrArg (fun e : Fin n →₀ ℕ => e j) hsum
  rw [hab _ fun j => by have := hsum' j; have := hm j; omega,
      hcd _ fun j => by have := hsum' j; have := hm j; omega]

private lemma q3 {n r : ℕ} (φ : Aut n) (hφ : ∀ i, q1 r (φ (X i)) (X i))
    (p : B n) : q1 r (φ p) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    intro m _
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
  | add p q hp hq =>
    intro m hm
    rw [map_add, coeff_add, coeff_add, hp m hm, hq m hm]
  | mul_X p i hp =>
    rw [map_mul]
    exact q2 hp (hφ i)

private lemma q4 {n : ℕ} (D : Derivation K (B n) (B n)) (p : B n) :
    D p = ∑ i, D (X i) * pderiv i p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [derivation_C]
  | add p q hp hq => simp [D.map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [D.leibniz, smul_eq_mul, smul_eq_mul, hp]
    simp only [pderiv_mul, mul_add, Finset.sum_add_distrib]
    have hfirst : (∑ i, D (X i) * (pderiv i p * X j)) = X j * ∑ i, D (X i) * pderiv i p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hsecond : (∑ i, D (X i) * (p * pderiv i (X j))) = p * D (X j) := by
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro i _ hi
        rw [pderiv_X_of_ne hi.symm, mul_zero, mul_zero]
      · simp
    rw [hfirst, hsecond, add_comm]

private lemma q5 {n r : ℕ} (D : Derivation K (B n) (B n)) {p q : B n}
    (h : q1 (r + 1) p q) : q1 r (D p) (D q) := by
  classical
  rw [q4 D p, q4 D q]
  intro m hm
  simp only [coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply q2 (fun _ _ => rfl) _ m hm
  intro v hv
  rw [coeff_pderiv, coeff_pderiv, h]
  intro j
  have hs : Finsupp.single i (1 : ℕ) j ≤ 1 := by by_cases hij : i = j <;> simp [hij]
  simp only [Finsupp.add_apply]
  have := hv j
  omega

private noncomputable def q6 {n : ℕ} (φ : Aut n) (D : Derivation K (B n) (B n)) :
    Derivation K (B n) (B n) :=
  Derivation.mk' (φ.toLinearMap.comp (D.toLinearMap.comp φ.symm.toLinearMap)) (by
    intro p q
    simp [D.leibniz, smul_eq_mul])

private lemma q7 {n : ℕ} (D : Derivation K (B n) (B n))
    (p : B n) (m : Fin n →₀ ℕ) : Continuous (fun φ : Aut n => coeff m (φ (D (φ.symm p)))) := by
  classical
  rw [continuous_iff_continuousAt]
  intro φ
  let r := m.support.sup m
  have hm : ∀ i, m i ≤ r := by
    intro i
    by_cases hi : i ∈ m.support
    · exact Finset.le_sup (f := m) hi
    · simp [Finsupp.notMem_support_iff.mp hi, r]
  let I : Set (Fin n →₀ ℕ) := {d | ∀ i, d i ≤ r + 1}
  have hI : I.Finite := by
    let f (d : I) (i : Fin n) : Fin (r + 2) := ⟨d.val i, Nat.lt_succ_of_le (d.property i)⟩
    let _ : Finite I := Finite.of_injective f (by
      intro d e he
      apply Subtype.ext
      ext i
      exact congrArg Fin.val (congrFun he i))
    exact Set.toFinite I
  have hjets : ∀ᶠ θ in nhds φ, ∀ i, q1 (r + 1) (θ (φ.symm (X i))) (X i) := by
    apply Filter.eventually_all.2
    intro i
    apply (hI.eventually_all).2
    intro d _
    have hc := (q0 (φ.symm (X i)) d).continuousAt (x := φ)
    rw [ContinuousAt, nhds_discrete K, Filter.tendsto_pure] at hc
    simpa using hc
  apply (continuousAt_const (y := coeff m (φ (D (φ.symm p))))).congr_of_eventuallyEq
  filter_upwards [hjets] with θ hθ
  -- The relative automorphism and its inverse both agree with the identity on the finite jet.
  let ψ := φ.symm.trans θ
  let D₀ := q6 φ D
  have hD₀ (q : B n) : D₀ q = φ (D (φ.symm q)) := rfl
  have hinv := q3 ψ hθ (ψ.symm p)
  rw [AlgEquiv.apply_symm_apply] at hinv
  have hchange : q1 r (D₀ (ψ.symm p)) (D₀ p) :=
    q5 D₀ (fun d hd => (hinv d hd).symm)
  have hpost := q3 ψ (r := r) (fun i d hd => hθ i d (fun j => by have := hd j; omega))
    (D₀ (ψ.symm p))
  have heq := (hpost m hm).trans (hchange m hm)
  simpa [ψ, hD₀] using heq

theorem OMA.solution : type_of% @OMA.S_mo_373480.main := by
  classical
  intro n
  let coeffRing := algebraMap (Polynomial ℂ) K
  have hInA (p : B n) : InA p ↔ ∀ m, coeff m p ∈ Set.range coeffRing := by
    rw [InA, mem_range_map_iff_coeffs_subset]
    constructor
    · intro h m
      by_cases hm : coeff m p = 0
      · exact ⟨0, by simp [coeffRing, hm]⟩
      · exact h (mem_coeffs_iff.mpr ⟨m, mem_support_iff.mpr hm, rfl⟩)
    · intro h c hc
      obtain ⟨m, _, rfl⟩ := mem_coeffs_iff.mp hc
      exact h m
  have closed (F : Aut n → B n) (hF : ∀ m, Continuous (fun φ => coeff m (F φ))) :
      IsClosed {φ | InA (F φ)} := by
    have hset : {φ : Aut n | InA (F φ)} =
        ⋂ m : Fin n →₀ ℕ, (fun φ : Aut n => coeff m (F φ)) ⁻¹' Set.range coeffRing := by
      ext φ
      simpa only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage] using hInA (F φ)
    rw [hset]
    exact isClosed_iInter fun m => (isClosed_discrete _).preimage (hF m)
  constructor
  · intro f
    exact closed (fun φ => φ f) (q0 f)
  · intro D
    change IsClosed {φ : Aut n | ∀ p : B n, InA p → InA (φ (D (φ.symm p)))}
    have hset : {φ : Aut n | ∀ p : B n, InA p → InA (φ (D (φ.symm p)))} =
        ⋂ p : {p : B n // InA p}, {φ : Aut n | InA (φ (D (φ.symm p.val)))} := by
      ext φ
      simp
    rw [hset]
    exact isClosed_iInter fun p => closed _ (q7 D p.val)
