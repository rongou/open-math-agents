import OMAStatements.S_mo_416488

namespace OMA.S_mo_416488.Helpers

open Polynomial LaurentPolynomial DirectSum

private lemma smul_eq {R : Type*} [CommRing R] (p : R[X]) (x : R[T;T⁻¹]) :
    letI : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
    p • x = Polynomial.toLaurent p * x := rfl

private lemma T_mul_neg {R : Type*} [CommRing R] (n : ℤ) :
    (T n : R[T;T⁻¹]) * T (-n) = 1 := by
  rw [← T_add, add_neg_cancel, T_zero]

private lemma chart_not_finite (R : Type*) [CommRing R] [Nontrivial R] :
    letI : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
    ¬ Module.Finite R[X] R[T;T⁻¹] := by
  classical
  let : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
  intro hfin
  obtain ⟨s, hs⟩ := hfin.fg_top
  choose n p hp using (fun x : R[T;T⁻¹] => exists_T_pow x)
  let N := ∑ x ∈ s, n x
  have hspan (x : R[T;T⁻¹]) (hx : x ∈ Submodule.span R[X] (s : Set R[T;T⁻¹])) :
      ∃ q : R[X], Polynomial.toLaurent q = x * T (N : ℤ) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      have hn : n x ≤ N := Finset.single_le_sum (fun y _ => Nat.zero_le (n y)) hx
      have hN : (N : ℤ) = (n x : ℤ) + ((N - n x : ℕ) : ℤ) := by omega
      refine ⟨p x * X ^ (N - n x), ?_⟩
      rw [map_mul, hp, Polynomial.toLaurent_X_pow, mul_assoc, ← T_add, ← hN]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨q, hq⟩ := hx
      obtain ⟨r, hr⟩ := hy
      exact ⟨q + r, by rw [map_add, hq, hr, add_mul]⟩
    | smul a x _ hx =>
      obtain ⟨q, hq⟩ := hx
      exact ⟨a * q, by rw [map_mul, hq, smul_eq, mul_assoc]⟩
  obtain ⟨q, hq⟩ := hspan (T (-1 - (N : ℤ))) (by simp [hs])
  rw [← T_add, sub_add_cancel] at hq
  have hqX : q * X = 1 := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hq, Polynomial.toLaurent_X, map_one]
    exact T_mul_neg (-1)
  have hc := congrArg (fun f : R[X] => f.coeff 0) hqX
  exact zero_ne_one (by simpa only [Polynomial.coeff_mul_X_zero, Polynomial.coeff_one_zero] using hc)

private lemma chart_unique (R : Type*) [CommRing R] :
    letI : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
    ∀ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹],
      ∃! c : R[T;T⁻¹], ∀ x : R[T;T⁻¹], φ x = x * c := by
  let : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
  intro φ
  refine ⟨φ 1, ?_, ?_⟩
  · intro x
    obtain ⟨n, p, hp⟩ := exists_T_pow x
    have h : φ x * T (n : ℤ) = (x * φ 1) * T (n : ℤ) := calc
      φ x * T (n : ℤ) = φ ((X ^ n : R[X]) • x) := by
        rw [map_smul, smul_eq, Polynomial.toLaurent_X_pow, mul_comm]
      _ = φ (p • 1) := by
        rw [smul_eq, smul_eq, Polynomial.toLaurent_X_pow, mul_one, hp, mul_comm]
      _ = (x * φ 1) * T (n : ℤ) := by
        rw [map_smul, smul_eq, hp, mul_right_comm]
    have hc := congrArg (fun y : R[T;T⁻¹] => y * T (-(n : ℤ))) h
    simpa only [mul_assoc, T_mul_neg, mul_one] using hc
  · intro c hc
    simpa using (hc 1).symm

private lemma chart_exists (R : Type*) [CommRing R] :
    letI : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
    ∀ c : R[T;T⁻¹], ∃ φ : R[T;T⁻¹] →ₗ[R[X]] R[T;T⁻¹],
      ∀ x : R[T;T⁻¹], φ x = x * c := by
  let : Algebra R[X] R[T;T⁻¹] := polyLaurentAlgebra R
  intro c
  exact ⟨{
    toFun := fun x => x * c
    map_add' := fun x y => add_mul x y c
    map_smul' := fun p x => by
      simp only [RingHom.id_apply, smul_eq, mul_assoc]
  }, fun _ => rfl⟩

end OMA.S_mo_416488.Helpers

open Polynomial LaurentPolynomial DirectSum OMA.S_mo_416488 OMA.S_mo_416488.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_416488.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _
    exact ⟨chart_not_finite R, chart_unique R, chart_exists R⟩
  · intro k _ H _ _ hfin hzero hneg q
    let M := fun n : ℕ => H (-(n : ℤ)) q
    let f := DirectSum.component k ℕ M 0
    let g := DirectSum.lof k ℕ M 0
    have hfg (y : M 0) : f (g y) = y := DirectSum.component.lof_self k 0 y
    have hgf (x : ⨁ n : ℕ, M n) : g (f x) = x := by
      apply DirectSum.ext_component k
      intro n
      cases n with
      | zero => exact hfg (f x)
      | succ n => exact (hneg (n + 1) (by omega) q).elim _ _
    let e : (⨁ n : ℕ, M n) ≃ₗ[k] M 0 :=
      LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)
    letI : FiniteDimensional k (M 0) := hfin q
    refine ⟨⟨e⟩, LinearEquiv.finiteDimensional e.symm, fun hq => ?_⟩
    letI : Subsingleton (M 0) := hzero q hq
    exact e.toEquiv.subsingleton
  · intro k _ a b P _ _ hfin hsupp m
    let : ∀ i, FiniteDimensional k (P i) := hfin
    have hsub (h : ∀ i ∈ Finset.Icc a b, i + m ∉ Finset.Icc a b) :
        Subsingleton (BoundedComplexHom k a b P m) := by
      constructor
      intro f g
      funext i
      let : Subsingleton (P (i.1 + m)) := hsupp _ (h _ i.2)
      exact Subsingleton.elim _ _
    refine ⟨inferInstance, fun hm => hsub ?_, fun hm => hsub ?_⟩ <;>
      intro i hi <;> rw [Finset.mem_Icc] at hi ⊢ <;> omega
  · intro k _
    refine ⟨fun _ _ => PUnit, inferInstance, inferInstance, ?_, ?_,
      chart_unique k[X], chart_not_finite k[X]⟩
    · intro q
      infer_instance
    · intro q _
      infer_instance
