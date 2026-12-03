import OMAStatements.S_opg_the_permanent_conjecture

open scoped BigOperators
open Set

namespace OMA.R_opg_the_permanent_conjecture_R2

universe u v

variable {F W I : Type*} [Field F] [AddCommGroup W] [Module F W] [Fintype I]

private lemma independent3_coeff
    (a b c : W) (u : I → W)
    (orig : LinearIndependent F (Sum.elim ![((1 : F), a), (1,b), (1,c)]
      (fun i => ((0 : F),u i))))
    (x y z : F) (t : I → F)
    (h₀ : x+y+z = 0)
    (h₁ : x • a + y • b + z • c + ∑ i, t i • u i = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0 := by
  classical
  let w : Fin 3 ⊕ I → F := Sum.elim ![x,y,z] t
  have hh : (∑ i, w i • (Sum.elim ![((1 : F), a), (1,b), (1,c)]
      (fun i => ((0 : F),u i)) i)) = 0 := by
    rw [Fintype.sum_sum_type, Prod.ext_iff]
    constructor
    · simp [w, Fin.sum_univ_three, h₀, Prod.fst_sum]
    · simpa [w, Fin.sum_univ_three, add_assoc, Prod.snd_sum] using h₁
  have no := Fintype.linearIndependent_iff.mp orig w hh
  exact ⟨no (.inl 0), no (.inl 1), no (.inl 2), funext fun i => no (.inr i)⟩

private theorem independent_tail
    (a b c : W) (u : I → W)
    (orig : LinearIndependent F (Sum.elim ![((1 : F), a), (1,b), (1,c)]
      (fun i => ((0 : F),u i)))) :
    LinearIndependent F u := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro t ht i
  have h := (independent3_coeff a b c u orig 0 0 0 t (by simp) (by simpa using ht)).2.2.2
  exact congrFun h i

theorem independent_pair_after_sum
    (a b c : W) (u : I → W)
    (orig : LinearIndependent F (Sum.elim ![((1 : F), a), (1,b), (1,c)]
      (fun i => ((0 : F),u i))))
    (h3 : (3 : F) ≠ 0) (hs : a+b+c ∈ Submodule.span F (range u)) :
    LinearIndependent F (Sum.elim ![a,b] u) := by
  classical
  rw [← Finsupp.range_linearCombination, LinearMap.mem_range] at hs
  obtain ⟨d, hd⟩ := hs
  have hd' : (∑ i, d i • u i) = a+b+c := by
    rw [← Fintype.linearCombination_apply, ← Finsupp.linearCombination_eq_fintype_linearCombination_apply]
    simpa using hd
  clear hd
  apply Fintype.linearIndependent_iff.mpr
  intro t ht
  let x := t (.inl 0)
  let y := t (.inl 1)
  let a₀ := (x+y)/3
  let rest (i : I) := t (.inr i)
  have ht' : x • a + y • b + ∑ i, rest i • u i = 0 := by
    simpa only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, x, y, rest] using ht
  let rest' (i : I) := rest i + a₀ * d i
  have hm : a₀ * 3 = x+y := div_mul_cancel₀ _ h3
  have h₀ : (x - a₀) + (y - a₀) + (-a₀) = 0 := by linear_combination -hm
  have hsum : (∑ i, rest' i • u i) = (∑ i, rest i • u i) + a₀ • (a+b+c) := by
    simp only [rest', add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum, ← hd']
  have h₁ : (x - a₀) • a + (y - a₀) • b + (-a₀) • c + ∑ i, rest' i • u i = 0 := by
    rw [hsum]
    rw [← ht']
    module
  obtain ⟨xx, yy, zz, rz⟩ := independent3_coeff a b c u orig _ _ _ rest' h₀ h₁
  have ll : a₀ = 0 := neg_eq_zero.mp zz
  have z₀ : x = 0 := by simpa [ll] using xx
  have z₁ : y = 0 := by simpa [ll] using yy
  have zr (i : I) : rest i = 0 := by simpa [rest', ll] using congrFun rz i
  rintro (j | i)
  · fin_cases j
    · exact z₀
    · exact z₁
  · exact zr i

theorem independent_pair_instead
    (a b : W) (u : I → W) (s t : F) (hst : s ≠ t)
    (ind : LinearIndependent F (Sum.elim ![a,b] u)) :
    LinearIndependent F (Sum.elim ![a - s • b, a - t • b] u) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro l hl
  let x := l (.inl 0)
  let y := l (.inl 1)
  let rest (i : I) := l (.inr i)
  have hh : x • (a-s•b) + y • (a-t•b) + ∑ i, rest i • u i = 0 := by
    simpa only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val_zero, Matrix.cons_val_one, x, y, rest] using hl
  let w : Fin 2 ⊕ I → F := Sum.elim ![x+y,-x*s-y*t] rest
  have hw : (∑ i, w i • (Sum.elim ![a,b] u) i) = 0 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [w, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hh]
    module
  have no := Fintype.linearIndependent_iff.mp ind w hw
  have hxy : x + y = 0 := no (.inl 0)
  have hc : -x*s-y*t = 0 := no (.inl 1)
  have hy : y = -x := by linear_combination hxy
  rw [hy] at hc
  have hp : x * (t - s) = 0 := by linear_combination hc
  have hx : x = 0 := (mul_eq_zero.mp hp).resolve_right (sub_ne_zero.mpr hst.symm)
  rintro (j | i)
  · fin_cases j
    · exact hx
    · simpa [hx] using hy
  · exact no (.inr i)

theorem selectSparse3
    (a b c : W) (u : I → W)
    (orig : LinearIndependent F (Sum.elim ![((1 : F), a), (1,b), (1,c)]
      (fun i => ((0 : F),u i)))) (h3 : (3 : F) ≠ 0) {s t : F} (hst : s ≠ t) :
      LinearIndependent F (fun j : Option I => j.casesOn' (a+b+c) u) ∨
      LinearIndependent F (Sum.elim ![a - s • b, a - t • b] u) := by
  by_cases hs : a+b+c ∈ Submodule.span F (range u)
  · exact Or.inr (independent_pair_instead a b u s t hst
      (independent_pair_after_sum a b c u orig h3 hs))
  · exact Or.inl ((independent_tail a b c u orig).option hs)

theorem factor_identity {R : Type*} [CommRing R] (a b c g s t : R)
    (h₁ : g * (a+b+c) = 0) (h₂ : g * (a*b+a*c+b*c) = 0)
    (hst : s+t = -1) (hp : s*t = 1) :
    g * (a-s*b) * (a-t*b) = 0 := by
  linear_combination (a+b)*h₁ - h₂ - g*a*b*hst + g*b^2*hp


open Polynomial in
theorem coefficients_of_three {R : Type*} [CommRing R] (a b c g : R) :
    let p := (X + C a) * (X + C b) * (X + C c) * C g
    p.coeff 2 = g * (a+b+c) ∧ p.coeff 1 = g * (a*b+a*c+b*c) := by
  have expansion : (X + C a) * (X + C b) * (X + C c) * C g =
      C g * X^3 + C (g*(a+b+c)) * X^2 + C (g*(a*b+a*c+b*c)) * X + C (g*a*b*c) := by
    simp only [map_mul, map_add]
    ring
  dsimp only
  rw [expansion]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num


private lemma primitiveRootPair (F : Type*) [Field F] [IsAlgClosed F] (h3 : (3 : F) ≠ 0) :
    ∃ s t : F, s ≠ t ∧ s+t = -1 ∧ s*t = 1 := by
  let q : Polynomial F := Polynomial.X^2 + Polynomial.X + 1
  have qdeg : q.natDegree ≠ 0 := by
    dsimp [q]
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
    · rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · simp
      · simp
  have qq : q ≠ 0 := by intro hz; exact qdeg (by simp [hz])
  have qd : q.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree qq]
    exact_mod_cast qdeg
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root q qd
  have hq : s^2 + s + 1 = 0 := by simpa [Polynomial.IsRoot, q] using hs
  let t := -1-s
  refine ⟨s,t,?_,by dsimp [t]; ring,?_⟩
  · intro hst
    have hlinear : 2*s = -1 := by dsimp [t] at hst; linear_combination hst
    apply h3
    linear_combination 4*hq - (2*s+1)*hlinear
  · dsimp [t]
    linear_combination -hq

private theorem independent_sum_in_char_three {F W I : Type*} [Field F] [AddCommGroup W]
    [Module F W] [Fintype I] (a b c : W) (u : I → W)
    (orig : LinearIndependent F (Sum.elim ![((1 : F), a), (1,b), (1,c)]
      (fun i => ((0 : F),u i)))) (h3 : (3 : F) = 0) :
    LinearIndependent F (fun j : Option I => j.casesOn' (a+b+c) u) := by
  apply (independent_tail a b c u orig).option
  intro h
  rw [← Finsupp.range_linearCombination, LinearMap.mem_range] at h
  obtain ⟨d, hd⟩ := h
  have hh : (∑ i, d i • u i) = a+b+c := by
    rw [← Fintype.linearCombination_apply, ← Finsupp.linearCombination_eq_fintype_linearCombination_apply]
    simpa using hd
  have contradiction_raw : (1 : F) = 0 := by
    apply (independent3_coeff a b c u orig 1 1 1 (fun i => -d i) ?_ ?_).1
    · convert h3 using 1; norm_num
    · simp only [one_smul, neg_smul, Finset.sum_neg_distrib, hh, add_neg_cancel]
  exact one_ne_zero contradiction_raw

theorem shorter_vanishing_product {F W I R : Type*} [Field F] [IsAlgClosed F] [AddCommGroup W]
    [Module F W] [Fintype I] [CommRing R] [Algebra F R] (L : W →ₗ[F] R)
    (a b c : W) (u : I → W)
    (orig : LinearIndependent F (Sum.elim ![((1 : F), a), (1,b), (1,c)]
      (fun i => ((0 : F),u i))))
    (h : let p := (Polynomial.X + Polynomial.C (L a)) *
      (Polynomial.X + Polynomial.C (L b)) * (Polynomial.X + Polynomial.C (L c)) *
      Polynomial.C (∏ i, L (u i)); p.coeff 1 = 0 ∧ p.coeff 2 = 0) :
    (∃ v : Option I → W, LinearIndependent F v ∧ ∏ i, L (v i) = 0) ∨
      (∃ v : Fin 2 ⊕ I → W, LinearIndependent F v ∧ ∏ i, L (v i) = 0) := by
  classical
  let g := ∏ i, L (u i)
  have hs := coefficients_of_three (L a) (L b) (L c) g
  have h₁ : g * (L a + L b + L c) = 0 := hs.1.symm.trans h.2
  have h₂ : g * (L a * L b + L a * L c + L b * L c) = 0 := hs.2.symm.trans h.1
  by_cases h3 : (3 : F) = 0
  · refine Or.inl ⟨_, independent_sum_in_char_three a b c u orig h3, ?_⟩
    rw [Fintype.prod_option]
    change L (a+b+c) * g = 0
    rw [mul_comm, map_add, map_add]
    exact h₁
  obtain ⟨s,t,hd,hst,hp⟩ := primitiveRootPair F h3
  rcases selectSparse3 a b c u orig h3 hd with hi | hi
  · refine Or.inl ⟨_,hi,?_⟩
    rw [Fintype.prod_option]
    change L (a+b+c) * g = 0
    rw [mul_comm, map_add, map_add]
    exact h₁
  · refine Or.inr ⟨_,hi,?_⟩
    rw [Fintype.prod_sum_type, Fin.prod_univ_two]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_sub, map_smul, Algebra.smul_def]
    have hab := factor_identity (L a) (L b) (L c) g (algebraMap F R s) (algebraMap F R t)
      h₁ h₂ (by simpa using congrArg (algebraMap F R) hst)
      (by simpa using congrArg (algebraMap F R) hp)
    rw [← hab]
    ring



open MvPolynomial

private noncomputable def cubeIdeal (F J : Type*) [Field F] : Ideal (MvPolynomial J F) :=
  Ideal.span (Set.range fun j : J => (MvPolynomial.X j : MvPolynomial J F)^3)

private abbrev Cubic (F J : Type*) [Field F] := MvPolynomial J F ⧸ cubeIdeal F J

private noncomputable def cubicVar {F J : Type*} [Field F] (j : J) : Cubic F J :=
  Ideal.Quotient.mk (cubeIdeal F J) (MvPolynomial.X j)

theorem cubicVar_pow {F J : Type*} [Field F] (j : J) : (cubicVar j : Cubic F J)^3 = 0 := by
  rw [cubicVar, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨j, rfl⟩

private noncomputable def cubicForm {F J : Type*} [Field F] [Fintype J] :
    (J → F) →ₗ[F] Cubic F J where
  toFun v := ∑ j, v j • cubicVar j
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_smul, Finset.smul_sum]

private noncomputable def splitVar {F J : Type*} [Field F] :
    MvPolynomial (Option J) F →ₐ[F] Polynomial (Cubic F J) :=
  MvPolynomial.aeval (fun j : Option J => j.casesOn' Polynomial.X (fun i => Polynomial.C (cubicVar i)))

theorem split_mem {F J : Type*} [Field F] {p : MvPolynomial (Option J) F}
    (h : p ∈ cubeIdeal F (Option J)) :
    splitVar p ∈ Ideal.span {(Polynomial.X : Polynomial (Cubic F J))^3} := by
  let q : Polynomial (Cubic F J) := Polynomial.X ^ 3
  let φ : MvPolynomial (Option J) F →+* Polynomial (Cubic F J) := (splitVar (F := F) (J := J)).toRingHom
  change p ∈ Ideal.comap φ (Ideal.span {q})
  apply (show cubeIdeal F (Option J) ≤ Ideal.comap φ (Ideal.span {q}) from ?_) h
  apply Ideal.span_le.mpr
  rintro _ ⟨j,rfl⟩
  change splitVar ((MvPolynomial.X j : MvPolynomial (Option J) F)^3) ∈ Ideal.span {q}
  rw [map_pow, splitVar, MvPolynomial.aeval_X]
  cases j
  · exact Ideal.mem_span_singleton_self _
  · simp only [Option.casesOn'_some, ← map_pow, cubicVar_pow, map_zero]
    exact Ideal.zero_mem _

set_option maxHeartbeats 700000 in
theorem split_coeff_zero {F J : Type*} [Field F] {p : MvPolynomial (Option J) F}
    (h : p ∈ cubeIdeal F (Option J)) {k : ℕ} (hk : k < 3) :
    (splitVar p).coeff k = 0 := by
  have hdvd : (Polynomial.X : Polynomial (Cubic F J)) ^ 3 ∣ splitVar p :=
    (Ideal.mem_span_singleton (α := Polynomial (Cubic F J))).mp (split_mem h)
  obtain ⟨q,hq⟩ := hdvd
  rw [hq, Polynomial.coeff_X_pow_mul']
  simp [show ¬ 3 ≤ k by omega]

private noncomputable def rawForm {F J : Type*} [Field F] [Fintype J]
    (a : J → F) : MvPolynomial J F := ∑ j, a j • MvPolynomial.X j

theorem split_raw {F J : Type*} [Field F] [Fintype J] (r : Option J → F) :
    splitVar (rawForm r) =
      Polynomial.C (algebraMap F (Cubic F J) (r none)) * Polynomial.X +
      Polynomial.C (cubicForm (r ∘ some)) := by
  classical
  rw [rawForm, map_sum, Fintype.sum_option]
  simp only [splitVar, map_smul, MvPolynomial.aeval_X, Option.casesOn'_none, Option.casesOn'_some]
  simp only [cubicForm, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply]
  rw [map_sum]
  congr 1
  · simp [Algebra.smul_def, Polynomial.algebraMap_apply]
  · apply Finset.sum_congr rfl
    intro i hi
    exact Polynomial.smul_C _ _


private noncomputable def splitLinear {F J : Type*} [Field F] :
    (Option J → F) →ₗ[F] F × (J → F) where
  toFun a := (a none, a ∘ some)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem splitLinear_injective {F J : Type*} [Field F] :
    Function.Injective (splitLinear : (Option J → F) →ₗ[F] F × (J → F)) := by
  intro a b h
  ext i
  cases i
  · exact congrArg Prod.fst h
  · exact congrFun (congrArg Prod.snd h) _

private theorem raw_quotient {F J : Type*} [Field F] [Fintype J] (r : J → F) :
    Ideal.Quotient.mk (cubeIdeal F J) (rawForm r) = cubicForm r := by
  simp only [rawForm, cubicForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (Ideal.Quotient.mkₐ F (cubeIdeal F J)) (r i • MvPolynomial.X i) =
    r i • (Ideal.Quotient.mkₐ F (cubeIdeal F J)) (MvPolynomial.X i)
  exact map_smul (Ideal.Quotient.mkₐ F (cubeIdeal F J)) _ _

private theorem raw_products_iff {F J E : Type*} [Field F] [Fintype J] [Fintype E] (v : E → J → F) :
    (∏ i, rawForm (v i)) ∈ cubeIdeal F J ↔ (∏ i, cubicForm (v i)) = 0 := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_prod]
  simp only [raw_quotient]

private theorem highest_one_two {R : Type*} [CommRing R] (a b g : R) :
    (((Polynomial.X + Polynomial.C a) * Polynomial.C g).coeff 1 = g) ∧
    (((Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) * Polynomial.C g).coeff 2 = g) := by
  have h₁ : (Polynomial.X + Polynomial.C a) * Polynomial.C g =
      Polynomial.C g * Polynomial.X + Polynomial.C (a*g) := by
    rw [map_mul]
    ring
  have h₂ : (Polynomial.X + Polynomial.C a) * (Polynomial.X + Polynomial.C b) * Polynomial.C g =
      Polynomial.C g * Polynomial.X ^ 2 + Polynomial.C ((a+b)*g) * Polynomial.X +
      Polynomial.C (a*b*g) := by
    simp only [map_add, map_mul]
    ring
  rw [h₁,h₂]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_X_pow,
    Polynomial.coeff_C]
  norm_num

set_option maxHeartbeats 1200000 in
theorem normalized_elimination {F J : Type*} {I : Type u} [Field F] [IsAlgClosed F]
    [Fintype J] [Fintype I] {m : ℕ} (hm : 0 < m) (hm' : m ≤ 3)
    (v : Fin m ⊕ I → Option J → F) (hv : LinearIndependent F v)
    (ones : ∀ i, v (.inl i) none = 1) (zeros : ∀ i, v (.inr i) none = 0)
    (vanish : (∏ i, rawForm (v i)) ∈ cubeIdeal F (Option J)) :
    ∃ (E : Type u) (_ : Fintype E) (r : E → J → F),
      Fintype.card E < Fintype.card (Fin m ⊕ I) ∧
      LinearIndependent F r ∧ (∏ i, rawForm (r i)) ∈ cubeIdeal F J := by
  classical
  let a (i : Fin m) := v (.inl i) ∘ some
  let u (i : I) := v (.inr i) ∘ some
  let g := ∏ i, cubicForm (u i)
  have hi : LinearIndependent F (Sum.elim (fun i => ((1 : F),a i)) (fun i => ((0 : F),u i))) := by
    have h := hv.map' splitLinear (LinearMap.ker_eq_bot.mpr splitLinear_injective)
    have eq : Sum.elim (fun i => ((1 : F),a i)) (fun i => ((0 : F),u i)) =
        splitLinear ∘ v := by
      funext i
      cases i with
      | inl i => exact Prod.ext (ones i).symm rfl
      | inr i => exact Prod.ext (zeros i).symm rfl
    exact eq.symm ▸ h
  have hu : LinearIndependent F u := by
    apply LinearIndependent.of_comp (LinearMap.inr F F (J → F))
    exact hi.comp Sum.inr Sum.inr_injective
  have hp : splitVar (∏ i, rawForm (v i)) =
      (∏ i : Fin m, (Polynomial.X + Polynomial.C (cubicForm (a i)))) * Polynomial.C g := by
    rw [map_prod,Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      rw [split_raw,ones]
      simp [a]
    · dsimp only [g]
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i hi
      rw [split_raw,zeros]
      simp [u]
  have hl {k : ℕ} (hk : k < 3) :
      (((∏ i : Fin m, (Polynomial.X + Polynomial.C (cubicForm (a i)))) * Polynomial.C g)).coeff k = 0 := by
    rw [← hp]
    exact split_coeff_zero vanish hk
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
  · have hz := hl (k := 1) (by decide)
    rw [Fin.prod_univ_one, (highest_one_two (cubicForm (a 0)) 0 g).1] at hz
    exact ⟨I, ‹Fintype I›, u, by simp, hu, (raw_products_iff u).2 hz⟩
  · have hz := hl (k := 2) (by decide)
    rw [Fin.prod_univ_two, (highest_one_two (cubicForm (a 0)) (cubicForm (a 1)) g).2] at hz
    exact ⟨I, ‹Fintype I›, u, by simp, hu, (raw_products_iff u).2 hz⟩
  · have hi' : LinearIndependent F (Sum.elim ![((1 : F), a 0), (1,a 1), (1,a 2)]
      (fun i => ((0 : F),u i))) := by
      convert hi using 1
      funext j
      cases j with
      | inl j => fin_cases j <;> rfl
      | inr j => rfl
    have hc₁ := hl (k := 1) (by decide)
    have hc₂ := hl (k := 2) (by decide)
    rw [Fin.prod_univ_three] at hc₁ hc₂
    rcases shorter_vanishing_product cubicForm (a 0) (a 1) (a 2) u hi'
      ⟨by simpa only [mul_assoc] using hc₁, by simpa only [mul_assoc] using hc₂⟩ with
      ⟨r,hr,hz⟩ | ⟨r,hr,hz⟩
    · exact ⟨Option I, inferInstance, r, by simp; omega, hr, (raw_products_iff r).2 hz⟩
    · exact ⟨Fin 2 ⊕ I, inferInstance, r, by simp, hr, (raw_products_iff r).2 hz⟩


private theorem rawForm_smul {F J : Type*} [Field F] [Fintype J] (c : F) (v : J → F) :
    rawForm (c • v) = c • rawForm v := by
  simp [rawForm, mul_smul, Finset.smul_sum]

private theorem rename_rawForm {F J K : Type*} [Field F] [Fintype J] [Fintype K]
    (e : K ≃ J) (v : J → F) :
    MvPolynomial.rename e.symm (rawForm v) = rawForm (v ∘ e) := by
  simp only [rawForm, map_sum, map_smul, MvPolynomial.rename_X, Function.comp_apply]
  apply Fintype.sum_equiv e.symm
  intro j
  rw [e.apply_symm_apply]

private theorem rename_cubes {F J K : Type*} [Field F] (e : K ≃ J) {p : MvPolynomial J F}
    (hp : p ∈ cubeIdeal F J) : MvPolynomial.rename e.symm p ∈ cubeIdeal F K := by
  let φ := MvPolynomial.rename (R := F) e.symm
  change p ∈ Ideal.comap φ.toRingHom (cubeIdeal F K)
  apply (show cubeIdeal F J ≤ Ideal.comap φ.toRingHom (cubeIdeal F K) from ?_) hp
  refine Ideal.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  change MvPolynomial.rename e.symm ((MvPolynomial.X j : MvPolynomial J F)^3) ∈ cubeIdeal F K
  rw [map_pow, MvPolynomial.rename_X]
  exact Ideal.subset_span ⟨e.symm j,rfl⟩

set_option maxHeartbeats 1200000 in
theorem eliminate_sparse_column {F : Type v} {E J : Type u} [Field F] [IsAlgClosed F]
    [Fintype E] [Fintype J] (v : E → J → F) (hv : LinearIndependent F v)
    (hm : (∏ i, rawForm (v i)) ∈ cubeIdeal F J)
    (j : J) (hs : 0 < Nat.card {i // v i j ≠ 0}) (hl : Nat.card {i // v i j ≠ 0} ≤ 3) :
    ∃ (E' J' : Type u) (_ : Fintype E') (_ : Fintype J') (r : E' → J' → F),
      Fintype.card E' < Fintype.card E ∧ LinearIndependent F r ∧
      (∏ i, rawForm (r i)) ∈ cubeIdeal F J' := by
  classical
  let S : Set E := {i | v i j ≠ 0}
  let m := Fintype.card S
  let I := (Sᶜ : Set E)
  let K := {l : J // l ≠ j}
  let e := Equiv.optionSubtypeNe j
  let f : Fin m ⊕ I ≃ E :=
    (Equiv.sumCongr (Fintype.equivFin S).symm (Equiv.refl I)).trans (Equiv.Set.sumCompl S)
  have hc : Fintype.card (Fin m ⊕ I) = Fintype.card E := Fintype.card_congr f
  have hs' : 0 < m := by
    rw [Nat.card_eq_fintype_card] at hs
    exact hs
  have hl' : m ≤ 3 := by
    rw [Nat.card_eq_fintype_card] at hl
    exact hl
  let w (i : Fin m ⊕ I) : Option K → F := v (f i) ∘ e
  have hw : LinearIndependent F w := by
    let T := LinearEquiv.funCongrLeft F F e
    let T' : (J → F) →ₗ[F] (Option K → F) := T.toLinearMap
    have hker : T'.ker = ⊥ := LinearMap.ker_eq_bot.mpr (show Function.Injective T' from T.injective)
    have pre : LinearIndependent F (v ∘ f) := hv.comp f f.injective
    have post : LinearIndependent F (T' ∘ (v ∘ f)) := pre.map' T' hker
    exact post
  have p0 : (∏ i, rawForm (w i)) ∈ cubeIdeal F (Option K) := by
    have h := rename_cubes e hm
    rwa [map_prod, ← f.prod_comp, Finset.prod_congr rfl
      (fun i _ => rename_rawForm e (v (f i)))] at h
  have nonzero (i : Fin m) : w (.inl i) none ≠ 0 := ((Fintype.equivFin S).symm i).property
  have zero (i : I) : w (.inr i) none = 0 := not_not.mp i.property
  let c (i : Fin m ⊕ I) : Fˣ := if hi : w i none ≠ 0 then (Units.mk0 _ hi)⁻¹ else 1
  let r (i : Fin m ⊕ I) : Option K → F := c i • w i
  have hr : LinearIndependent F r := hw.units_smul c
  have h1 (i : Fin m) : r (.inl i) none = 1 := by
    dsimp [r,c]
    rw [dif_pos (nonzero i)]
    change (w (.inl i) none)⁻¹ * w (.inl i) none = 1
    exact inv_mul_cancel₀ (nonzero i)
  have h0 (i : I) : r (.inr i) none = 0 := by
    show (c (.inr i) : F) * w (.inr i) none = 0
    exact mul_eq_zero.mpr (Or.inr (zero i))
  have vanish : (∏ i, rawForm (r i)) ∈ cubeIdeal F (Option K) := by
    change (∏ i, rawForm ((c i : F) • w i)) ∈ cubeIdeal F (Option K)
    simp only [rawForm_smul]
    simp only [Algebra.smul_def, Finset.prod_mul_distrib]
    exact Ideal.mul_mem_left _ _ p0
  obtain ⟨E', fE', z, hn, hz, hp⟩ := normalized_elimination hs' hl' r hr h1 h0 vanish
  exact ⟨E',K,fE',inferInstance,z,hn.trans_eq hc,hz,hp⟩



theorem eliminate_all_small_support
    (dense : ∀ (F : Type v) [Field F] [IsAlgClosed F] (E J : Type u) [Fintype E] [Fintype J]
      (A : E → J → F), LinearIndependent F A →
      (∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n) →
      (∏ i, rawForm (A i)) ∉ cubeIdeal F J)
    (F : Type v) [Field F] [IsAlgClosed F] (E J : Type u) [Fintype E] [Fintype J]
    (A : E → J → F) (lin : LinearIndependent F A) :
    (∏ i, rawForm (A i)) ∉ cubeIdeal F J := by
  classical
  suffices aux : ∀ n : ℕ, ∀ (E J : Type u) [Fintype E] [Fintype J] (A : E → J → F),
      Fintype.card E = n → LinearIndependent F A → (∏ i, rawForm (A i)) ∉ cubeIdeal F J by
    exact aux _ E J A rfl lin
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro E J _ _ A hE linear van
    by_cases hs : ∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n
    · exact dense F E J A linear hs van
    · dsimp only at hs
      push Not at hs
      obtain ⟨j, zero, small⟩ := hs
      obtain ⟨E', J', fE', fJ', A', less, ind, hp⟩ :=
        eliminate_sparse_column A linear van j (by omega) (by omega)
      exact ih _ (less.trans_eq hE) E' J' A' rfl ind hp



-- Countable descent adapted from @dotneet, PR #112714.
/-- A counterexample, in any universe, descends to the countable subfield
of its entries. Both the determinant and all candidate permanents commute
with the inclusion of this subfield. -/
private theorem countable_descent {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (hA : IsUnit A.det)
    (h : ∀ (K : Type) [Field K] [Countable K] (B : Matrix (Fin n) (Fin n) K),
      IsUnit B.det → ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
        (Matrix.of fun i j => Matrix.fromCols B B i (c j)).permanent ≠ 0) :
    ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0 := by
  classical
  let s := Set.range (fun ij : Fin n × Fin n => A ij.1 ij.2)
  let L := Subfield.closure s
  have hs : s.Countable := Set.countable_range _
  have : Countable L := Cardinal.mk_le_aleph0_iff.mp <|
    (Subfield.cardinalMk_closure_le_max s).trans <| max_le (Cardinal.le_aleph0_iff_set_countable.mpr hs) le_rfl
  let K := Shrink.{0} L
  let e : K ≃+* L := Shrink.ringEquiv.{0} L
  have : Countable K := e.injective.countable
  let φ : K →+* F := L.subtype.comp e.toRingHom
  let B : Matrix (Fin n) (Fin n) K := fun i j => e.symm ⟨A i j, Subfield.subset_closure ⟨(i,j),rfl⟩⟩
  have hentry (i j) : φ (B i j) = A i j := by simp [φ,B]
  have heq : φ.mapMatrix B = A := by ext i j; exact hentry i j
  have hB : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hh
    apply hA.ne_zero
    rw [← heq, ← φ.map_det, hh, map_zero]
  obtain ⟨c,hc,hp⟩ := h K B hB
  refine ⟨c,hc,?_⟩
  have hcol (i j) : φ (Matrix.fromCols B B i (c j)) = Matrix.fromCols A A i (c j) := by
    cases c j <;> apply hentry
  have hperm : φ ((Matrix.of fun i j => Matrix.fromCols B B i (c j)).permanent) =
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent := by
    simp only [Matrix.permanent, map_sum, map_prod, Matrix.of_apply, hcol]
  rw [← hperm]
  simpa only [map_zero] using φ.injective.ne hp





/-- Convert nonvanishing in the cubic truncation into a full permanently
nonvanishing selection from the two column copies. This is the square-free
coefficient/permanent correspondence after polarizing each variable twice. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F),
    IsUnit A.det → (∏ i, rawForm (A i)) ∉ cubeIdeal F (Fin n) →
    ∃ c : Fin n → Fin n ⊕ Fin n, Function.Injective c ∧
      (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent ≠ 0

/-- The remaining polynomial problem has no nonzero column of support at most three. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (E J : Type) [Fintype E] [Fintype J]
    (A : E → J → F), LinearIndependent F A →
    (∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n) →
    (∏ i, rawForm (A i)) ∉ cubeIdeal F J

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_opg_the_permanent_conjecture.main := by
  intro h₁ h₂ F _ n A hA
  apply countable_descent A hA
  intro F _ _ A hA
  let K := AlgebraicClosure F
  let φ : F →+* K := algebraMap F K
  let B : Matrix (Fin n) (Fin n) K := A.map φ
  have hu : IsUnit B.det := by
    have hh : φ A.det = B.det := φ.map_det A
    rw [← hh]
    exact hA.map φ
  have lin : LinearIndependent K fun i : Fin n => B i :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := B) hu.ne_zero
  have product := eliminate_all_small_support h₂ K (Fin n) (Fin n) (fun i => B i) lin
  obtain ⟨c,hc,hp⟩ := h₁ K n B hu product
  refine ⟨c,hc,?_⟩
  intro hz
  apply hp
  have eq : (Matrix.of fun i j => Matrix.fromCols B B i (c j)).permanent =
      φ (Matrix.of fun i j => Matrix.fromCols A A i (c j)).permanent := by
    simp only [Matrix.permanent, map_sum, map_prod, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.prod_congr rfl
    intro j _
    rcases c j with c' | c' <;> simp [B]
  rw [eq,hz,map_zero]

end OMA.R_opg_the_permanent_conjecture_R2
