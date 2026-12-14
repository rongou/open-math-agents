import OMAStatements.S_mo_247354

namespace PlanePoints

open MvPolynomial OMA.S_mo_247354

noncomputable def cutoff {s : ℕ} (v : Fin s → Fin 3 → ℂ) (k : ℕ) : Ideal PlaneForm :=
  Ideal.span {f : PlaneForm | f ∈ pointIdeal v ∧ f.IsHomogeneous f.totalDegree ∧
    f.totalDegree ≤ k}

theorem vanishes {s : ℕ} {v : Fin s → Fin 3 → ℂ} {f : PlaneForm}
    (hf : f ∈ pointIdeal v) (i : Fin s) : eval (v i) f = 0 := by
  have h : pointIdeal v ≤ RingHom.ker (eval (v i)) :=
    Ideal.span_le.mpr (fun _ h => h.2 i)
  exact RingHom.mem_ker.mp (h hf)

theorem mem_of_vanishes {s n : ℕ} {v : Fin s → Fin 3 → ℂ} {f : PlaneForm}
    (hf : f.IsHomogeneous n) (h : ∀ i, eval (v i) f = 0) : f ∈ pointIdeal v := by
  by_cases hz : f = 0
  · simp [hz]
  · exact Ideal.subset_span ⟨(hf.totalDegree hz).symm ▸ hf, h⟩

theorem mem_cutoff {s n k : ℕ} {v : Fin s → Fin 3 → ℂ} {f : PlaneForm}
    (hf : f.IsHomogeneous n) (hn : n ≤ k) (h : ∀ i, eval (v i) f = 0) :
    f ∈ cutoff v k := by
  by_cases hz : f = 0
  · simp [hz]
  · exact Ideal.subset_span ⟨mem_of_vanishes hf h, (hf.totalDegree hz).symm ▸ hf,
      hf.totalDegree_le.trans hn⟩

theorem cutoff_le {s k : ℕ} (v : Fin s → Fin 3 → ℂ) : cutoff v k ≤ pointIdeal v :=
  Ideal.span_le.mpr fun _ h => h.1

/-- In degree k+r the i-th normal-form basis vector is its degree-k separator
times the r-th power of a linear form taking value one at the i-th point. -/
noncomputable def normal {s : ℕ} (v : Fin s → Fin 3 → ℂ) (sep lin : Fin s → PlaneForm)
    (r : ℕ) (f : PlaneForm) : PlaneForm :=
  ∑ i, C (eval (v i) f) * (lin i ^ r * sep i)

theorem normal_add {s : ℕ} (v : Fin s → Fin 3 → ℂ) (sep lin : Fin s → PlaneForm)
    (r : ℕ) (f g : PlaneForm) :
    normal v sep lin r (f+g) = normal v sep lin r f + normal v sep lin r g := by
  simp [normal, add_mul, Finset.sum_add_distrib]

theorem normal_zero_degree {s k : ℕ} {v : Fin s → Fin 3 → ℂ}
    {sep lin : Fin s → PlaneForm} (hsep : ∀ i, (sep i).IsHomogeneous k)
    (hval : ∀ i j, eval (v j) (sep i) = if j = i then 1 else 0)
    {f : PlaneForm} (hf : f.IsHomogeneous k) :
    f - normal v sep lin 0 f ∈ cutoff v (k+1) := by
  apply mem_cutoff (n := k) (hf.sub ?_) (by omega)
  · intro j
    simp [normal, hval, Finset.sum_ite_eq]
  · simp only [normal, pow_zero, one_mul]
    exact IsHomogeneous.sum _ _ _ fun i _ => (hsep i).C_mul _

theorem normal_step {s k : ℕ} {v : Fin s → Fin 3 → ℂ} {sep lin : Fin s → PlaneForm}
    (hsep : ∀ i, (sep i).IsHomogeneous k)
    (hval : ∀ i j, eval (v j) (sep i) = if j = i then 1 else 0)
    (hlin : ∀ i, (lin i).IsHomogeneous 1) (hone : ∀ i, eval (v i) (lin i) = 1)
    (r : ℕ) {L : PlaneForm} (hL : L.IsHomogeneous 1) (f : PlaneForm) :
    L * normal v sep lin r f - normal v sep lin (r+1) (L*f) ∈ cutoff v (k+1) := by
  classical
  unfold normal
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  have hrel : (L - C (eval (v i) L) * lin i) * sep i ∈ cutoff v (k+1) := by
    apply mem_cutoff ((hL.sub ((hlin i).C_mul _)).mul (hsep i)) (by omega)
    intro j
    by_cases hj : j = i
    · subst j
      simp [hone]
    · simp [hval, hj]
  convert (cutoff v (k+1)).mul_mem_left (C (eval (v i) f) * lin i ^ r) hrel using 1
  simp only [map_mul, pow_succ]
  ring

theorem normal_reduces {s k : ℕ} {v : Fin s → Fin 3 → ℂ} {sep lin : Fin s → PlaneForm}
    (hsep : ∀ i, (sep i).IsHomogeneous k)
    (hval : ∀ i j, eval (v j) (sep i) = if j = i then 1 else 0)
    (hlin : ∀ i, (lin i).IsHomogeneous 1) (hone : ∀ i, eval (v i) (lin i) = 1)
    (r : ℕ) {f : PlaneForm} (hf : f.IsHomogeneous (k+r)) :
    f - normal v sep lin r f ∈ cutoff v (k+1) := by
  induction r generalizing f with
  | zero => exact normal_zero_degree hsep hval hf
  | succ r ih =>
    have hM : f ∈ homogeneousSubmodule (Fin 3) ℂ 1 * homogeneousSubmodule (Fin 3) ℂ (k+r) := by
      rw [← homogeneousSubmodule_one_pow (σ := Fin 3) ℂ (k+r), ← pow_succ', homogeneousSubmodule_one_pow]
      exact hf
    refine Submodule.mul_induction_on (C := fun z => z - normal v sep lin (r+1) z ∈ cutoff v (k+1)) hM ?_ ?_
    · intro L hL g hg
      have a := (cutoff v (k+1)).mul_mem_left L (ih hg)
      have b := normal_step hsep hval hlin hone r hL g
      convert (cutoff v (k+1)).add_mem a b using 1; ring
    · intro a b ha hb
      rw [normal_add]
      convert (cutoff v (k+1)).add_mem ha hb using 1; ring

/-- Homogeneous interpolation in degree k bounds generator degrees by k+1. -/
theorem generated_of_separators {s k : ℕ} {v : Fin s → Fin 3 → ℂ}
    {sep lin : Fin s → PlaneForm} (hsep : ∀ i, (sep i).IsHomogeneous k)
    (hval : ∀ i j, eval (v j) (sep i) = if j = i then 1 else 0)
    (hlin : ∀ i, (lin i).IsHomogeneous 1) (hone : ∀ i, eval (v i) (lin i) = 1) :
    cutoff v (k+1) = pointIdeal v := by
  apply le_antisymm (cutoff_le v)
  apply Ideal.span_le.mpr
  intro f hf
  obtain ⟨hdeg, hzero⟩ := hf
  by_cases h : f.totalDegree < k
  · exact mem_cutoff hdeg (by omega) hzero
  · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    have hh := normal_reduces hsep hval hlin hone r (hr ▸ hdeg)
    simpa [normal, hzero] using hh

abbrev Forms (n : ℕ) := homogeneousSubmodule (Fin 3) ℂ n

theorem forms_finrank_general (q n : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin q) ℂ n) = (q+n-1).choose n := by
  classical
  let S := (Finset.univ : Finset (Fin q)).finsuppAntidiag n
  have heq : {d : Fin q →₀ ℕ | d.degree = n} = (S : Set (Fin q →₀ ℕ)) := by
    ext d
    simp [S, Finsupp.degree_eq_sum]
  rw [homogeneousSubmodule_eq_finsupp_supported, heq,
      (AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) (S := ℂ) (↑S : Set (Fin q →₀ ℕ))).finrank_eq]
  rw [Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card]
  change Nat.card ↥S = _
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

theorem forms_finrank (n : ℕ) : Module.finrank ℂ (Forms n) = (n+2).choose 2 := by
  rw [forms_finrank_general, show 3+n-1=n+2 by omega, ← Nat.choose_symm (n := n+2) (k := n) (by omega)]
  simp

noncomputable def evaluator {n : ℕ} (v : Fin 3 → ℂ) : Module.Dual ℂ (Forms n) :=
  (aeval v).toLinearMap.comp (homogeneousSubmodule (Fin 3) ℂ n).subtype

theorem unit_linear {a : Fin 3 → ℂ} (ha : a ≠ 0) :
    ∃ l : PlaneForm, l.IsHomogeneous 1 ∧ eval a l = 1 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  exact ⟨C (a j)⁻¹ * X j, isHomogeneous_C_mul_X _ _, by simp [hj]⟩

/-- Normalize a linear form to separate two distinct projective points. -/
theorem separate_linear {a b : Fin 3 → ℂ} (hb : b ≠ 0) (hne : ∀ c : ℂ, c • b ≠ a) :
    ∃ l : PlaneForm, l.IsHomogeneous 1 ∧ eval a l = 1 ∧ eval b l = 0 := by
  classical
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ 0 := by
    by_contra! h
    exact hb (funext h)
  obtain ⟨t, ht⟩ : ∃ t, b j * a t - b t * a j ≠ 0 := by
    by_contra! h
    apply hne (a j / b j)
    funext t
    change a j / b j * b t = a t
    field_simp
    linear_combination -(h t)
  let l : PlaneForm := C (b j) * X t - C (b t) * X j
  have hl : l.IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have hla : eval a l ≠ 0 := by simpa [l] using ht
  exact ⟨C (eval a l)⁻¹ * l, hl.C_mul _, by simp [hla], by simp [l, mul_comm]⟩

/-- A dual basis of point evaluations containing a prescribed nonzero evaluation. -/
theorem evaluation_basis {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {s : ℕ} (E : Fin s → Module.Dual ℂ V)
    (h : ∀ x : V, x ≠ 0 → ∃ j, E j x ≠ 0) (i : Fin s) (hi : E i ≠ 0) :
    ∃ (T : Finset (Fin s)), i ∈ T ∧ T.card = Module.finrank ℂ V ∧
      ∃ w : V, ∀ j ∈ T, E j w = if j = i then 1 else 0 := by
  classical
  have hspan : Submodule.span ℂ (Set.range E) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    obtain ⟨j,hj⟩ := h z hz
    exact ⟨E j, ⟨j,rfl⟩, hj⟩
  obtain ⟨b, _, hib, hbs, hind⟩ :=
    exists_linearIndepOn_extension ((linearIndepOn_singleton_iff ℂ).mpr hi)
      (Set.subset_univ ({i} : Set (Fin s)))
  let B := Module.Basis.mk hind (by
    rw [← hspan]
    apply Submodule.span_le.mpr
    rw [Set.image_univ] at hbs
    have e : Set.range (fun j : b => E j) = E '' b := by
      ext y
      constructor
      · rintro ⟨j,rfl⟩; exact ⟨j,j.property,rfl⟩
      · rintro ⟨j,hj,rfl⟩; exact ⟨⟨j,hj⟩,rfl⟩
    rw [e]
    exact hbs)
  have hmem : i ∈ b := hib (Set.mem_singleton i)
  let idx : b := ⟨i,hmem⟩
  let w := (Module.evalEquiv ℂ V).symm (B.dualBasis idx)
  refine ⟨b.toFinset, by simpa using hmem, ?_, w, ?_⟩
  · simpa [Subspace.dual_finrank_eq] using (Module.finrank_eq_card_basis B).symm
  · intro j hj
    let jj : b := ⟨j, by simpa using hj⟩
    have he : B jj = E j := Module.Basis.mk_apply _ _ _
    change E j ((Module.evalEquiv ℂ V).symm _) = _
    rw [← he, Module.apply_evalEquiv_symm_apply, Module.Basis.dualBasis_apply_self]
    simp [idx, jj, eq_comm]

/-- Extend a separator on an independent interpolation set by multiplying
by one linear factor per remaining point. -/
theorem extend_separator {s n : ℕ} {v : Fin s → Fin 3 → ℂ}
    (hv : ∀ j, v j ≠ 0)
    (hdist : ∀ i j, i ≠ j → ∀ c : ℂ, c • v i ≠ v j)
    (i : Fin s) (T : Finset (Fin s)) (hi : i ∈ T)
    (w : PlaneForm) (hw : w.IsHomogeneous n)
    (hwT : ∀ j ∈ T, eval (v j) w = if j = i then 1 else 0) :
    ∃ f : PlaneForm, f.IsHomogeneous (n + (s - T.card)) ∧
      ∀ j, eval (v j) f = if j = i then 1 else 0 := by
  classical
  have fac (j : Fin s) (hj : j ∈ Tᶜ) := separate_linear (a := v i) (hv j)
    (hdist j i (by rintro rfl; simp [hi] at hj))
  choose L hL hLi hLj using fac
  let g (j : Fin s) := if h : j ∈ Tᶜ then L j h else 1
  refine ⟨w * ∏ j ∈ Tᶜ, g j, ?_, ?_⟩
  · have prodh := IsHomogeneous.prod Tᶜ g (fun _ => 1)
          (fun j hj => by simpa only [g, dif_pos hj] using hL j hj)
    simpa [Finset.card_compl] using hw.mul prodh
  · intro j
    rw [map_mul, map_prod]
    by_cases hj : j ∈ T
    · rw [hwT j hj]
      by_cases hji : j = i
      · subst j
        simp only [if_true, one_mul]
        exact Finset.prod_eq_one fun t ht => by simpa only [g, dif_pos ht] using hLi t ht
      · simp [hji]
    · have hj' : j ∈ Tᶜ := Finset.mem_compl.mpr hj
      rw [Finset.prod_eq_zero hj' (by simpa only [g, dif_pos hj'] using hLj j hj'), mul_zero]
      simp [show j ≠ i from fun h => hj (h ▸ hi)]

theorem separators_of_initial {s n : ℕ} {v : Fin s → Fin 3 → ℂ}
    (hv : ∀ j, v j ≠ 0)
    (hdist : ∀ i j, i ≠ j → ∀ c : ℂ, c • v i ≠ v j)
    (hinit : ∀ f : PlaneForm, f.IsHomogeneous n → (∀ j, eval (v j) f = 0) → f = 0)
    (i : Fin s) :
    ∃ f : PlaneForm, f.IsHomogeneous (n + (s - (n+2).choose 2)) ∧
      ∀ j, eval (v j) f = if j = i then 1 else 0 := by
  classical
  let : FiniteDimensional ℂ (Forms n) := Module.finite_of_finrank_pos (by
    rw [forms_finrank]; exact Nat.choose_pos (by omega))
  let E : Fin s → Module.Dual ℂ (Forms n) := fun j => evaluator (v j)
  have hE : ∀ z : Forms n, z ≠ 0 → ∃ j, E j z ≠ 0 := by
    intro z hz
    by_contra! h
    exact hz (Subtype.ext (hinit z z.property h))
  obtain ⟨l,hl,h1⟩ := unit_linear (hv i)
  have hnz : E i ≠ 0 := by
    intro he
    let w : Forms n := ⟨l^n, by simpa using hl.pow n⟩
    have hzero := DFunLike.congr_fun he w
    change eval (v i) (l^n) = 0 at hzero
    simp [h1] at hzero
  obtain ⟨T,hi,hcard,w,hw⟩ := evaluation_basis E hE i hnz
  rw [forms_finrank] at hcard
  rw [← hcard]
  exact extend_separator hv hdist i T hi w w.property hw

/-- The upper half of the sharp bound, for every configuration in the statement. -/
theorem upper_bound {s d e : ℕ} (hd : 0 < d) (hs : (d+1).choose 2 ≤ s)
    (h : realizes s d e) : e ≤ s - d.choose 2 := by
  classical
  obtain ⟨v,hv,hdist,hmin,hcut⟩ := h
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hin (f : PlaneForm) (hf : f.IsHomogeneous n) (hz : ∀ j, eval (v j) f = 0) :
      f = 0 := by
    by_contra hne
    have := hmin.2 (show n ∈ _ from ⟨f, mem_of_vanishes hf hz, hne, hf⟩)
    omega
  choose sep hsep heval using separators_of_initial hv hdist hin
  choose lin hlin hone using fun i => unit_linear (hv i)
  have hh := hcut.2 (generated_of_separators hsep heval hlin hone)
  change e ≤ n + (s - (n+2).choose 2) + 1 at hh
  have hb : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
    rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
  change (n+2).choose 2 ≤ s at hs
  change e ≤ s - (n+1).choose 2
  omega

theorem eval_scale {q n : ℕ} {f : MvPolynomial (Fin q) ℂ} (hf : f.IsHomogeneous n)
    (a : Fin q → ℂ) (c : ℂ) : eval (c • a) f = c^n * eval a f := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
  have he : Finsupp.weight (fun _ : Fin q => 1) m = n := hf (mem_support_iff.mp hm)
  rw [he]
  ring

/-- A form is determined by its values in the chart with first coordinate one. -/
theorem chart_injective {q n : ℕ} {f : MvPolynomial (Fin (q+1)) ℂ}
    (hf : f.IsHomogeneous n) (hz : ∀ u : Fin q → ℂ, eval (Fin.cons 1 u) f = 0) : f = 0 := by
  classical
  have hmul : X 0 * f = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_mul, eval_X, map_zero]
    by_cases ha : a 0 = 0
    · simp [ha]
    · have hh := hz (Fin.tail ((a 0)⁻¹ • a))
      have hev : Fin.cons 1 (Fin.tail ((a 0)⁻¹ • a)) = (a 0)⁻¹ • a := by
        ext j
        refine Fin.cases ?_ (fun _ => rfl) j
        simp [ha]
      rw [hev, eval_scale hf] at hh
      exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ (inv_ne_zero ha)))
  exact (mul_eq_zero.mp hmul).resolve_left (X_ne_zero _)

/-- Pick a square, nonsingular interpolation system on an affine chart. -/
theorem chart_samples (q n b : ℕ) (hb : Module.finrank ℂ (homogeneousSubmodule (Fin (q+1)) ℂ n) = b)
    (hpos : 0 < b) :
    ∃ u : Fin b → Fin q → ℂ, Function.Injective u ∧
      ∀ f : MvPolynomial (Fin (q+1)) ℂ, f.IsHomogeneous n →
        (∀ i, eval (Fin.cons 1 (u i)) f = 0) → f = 0 := by
  classical
  let V := homogeneousSubmodule (Fin (q+1)) ℂ n
  let : Module.Finite ℂ V := Module.finite_of_finrank_pos (hb ▸ hpos)
  let E : (Fin q → ℂ) → Module.Dual ℂ V :=
    fun t => (aeval (Fin.cons 1 t)).toLinearMap.comp V.subtype
  have hs : Submodule.span ℂ (Set.range E) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z hz
    by_contra! h
    apply hz
    exact Subtype.ext (chart_injective z.property (fun u => h (E u) ⟨u,rfl⟩))
  obtain ⟨ι,a,ha,hsp,hind⟩ := exists_linearIndependent' ℂ E
  let B := Module.Basis.mk hind (by rw [hsp,hs])
  let : Fintype ι := @Fintype.ofFinite _ (Module.Finite.finite_basis B)
  let eqv : Fin b ≃ ι := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis B, Subspace.dual_finrank_eq]; exact hb.symm)
  refine ⟨a ∘ eqv, ha.comp eqv.injective, ?_⟩
  intro f hf hz
  let z : V := ⟨f,hf⟩
  have all (l : Module.Dual ℂ V) : l z = 0 := by
    have ht : l ∈ Submodule.span ℂ (Set.range (E ∘ a)) := by rw [hsp,hs]; trivial
    refine Submodule.span_induction (p := fun l _ => l z = 0) ?_ ?_ ?_ ?_ ht
    · rintro _ ⟨j,rfl⟩
      change eval (Fin.cons 1 (a j)) f = 0
      simpa [Function.comp_def, eqv.apply_symm_apply] using hz (eqv.symm j)
    · rfl
    · intro x y _ _ hx hy; simp [hx,hy]
    · intro c x _ hx; simp [hx]
  exact chart_injective hf (fun t => all (E t))

/-- Injective evaluation on a chart in degree k also detects lower degrees. -/
theorem detects_lower {q b k : ℕ} (u : Fin b → Fin q → ℂ)
    (detect : ∀ f : MvPolynomial (Fin (q+1)) ℂ, f.IsHomogeneous k →
      (∀ i, eval (Fin.cons 1 (u i)) f = 0) → f = 0)
    {n : ℕ} (hn : n ≤ k) {f : MvPolynomial (Fin (q+1)) ℂ} (hf : f.IsHomogeneous n)
    (hz : ∀ i, eval (Fin.cons 1 (u i)) f = 0) : f = 0 := by
  have H := hf.mul (isHomogeneous_X_pow (R := ℂ) (0 : Fin (q+1)) (k-n))
  rw [Nat.add_sub_of_le hn] at H
  exact (mul_eq_zero.mp (detect _ H (fun j => by simp [hz]))).resolve_right (pow_ne_zero _ (X_ne_zero _))

/-- A degree <m form vanishing at a unisolvent m-point set on the line
X₀=0 is divisible by the linear equation of the line. -/
theorem line_divides {m n : ℕ} {u : Fin m → Fin 1 → ℂ}
    (detect : ∀ f : MvPolynomial (Fin 2) ℂ, f.IsHomogeneous (m-1) →
      (∀ i, eval (Fin.cons 1 (u i)) f = 0) → f = 0)
    {f : PlaneForm} (hf : f.IsHomogeneous n) (hn : n < m)
    (hz : ∀ i, eval (Fin.cons 0 (Fin.cons 1 (u i))) f = 0) : X 0 ∣ f := by
  let E := finSuccEquiv ℂ 2
  have hc : ((E f).coeff 0).IsHomogeneous n := hf.finSuccEquiv_coeff_isHomogeneous 0 n (by omega)
  have hz' : (E f).coeff 0 = 0 := by
    apply detects_lower u detect (by omega) hc
    intro i
    have h := hz i
    rw [eval_eq_eval_mv_eval', Polynomial.eval_zero_map, ← Polynomial.coeff_zero_eq_eval_zero] at h
    exact h
  obtain ⟨p, hp⟩ := Polynomial.X_dvd_iff.mpr hz'
  exact ⟨E.symm p, E.injective (by simpa [E,finSuccEquiv_X_zero] using hp)⟩

theorem homogeneous_factor {g : PlaneForm} {n : ℕ}
    (h : (X 0 * g).IsHomogeneous n) (hg : g ≠ 0) :
    0 < n ∧ g.IsHomogeneous (n-1) := by
  have deg (a : Fin 3 →₀ ℕ) (ha : coeff a g ≠ 0) : 1 + Finsupp.weight (1 : Fin 3 → ℕ) a = n := by
    have hh := h (d := Finsupp.single 0 1 + a) (by simpa using ha)
    simpa [Finsupp.weight_single] using hh
  obtain ⟨a,ha⟩ := exists_coeff_ne_zero hg
  refine ⟨by have := deg a ha; omega, ?_⟩
  intro b hb
  have := deg b hb
  omega

/-- A form through t prescribed points exists whenever the degree-n space
has dimension greater than t. -/
theorem form_through {t n : ℕ} (v : Fin t → Fin 3 → ℂ) (ht : t < (n+2).choose 2) :
    ∃ f : PlaneForm, f ≠ 0 ∧ f.IsHomogeneous n ∧ ∀ i, eval (v i) f = 0 := by
  classical
  let ev : Forms n →ₗ[ℂ] (Fin t → ℂ) := LinearMap.pi (fun i => evaluator (v i))
  by_contra! h
  have hinj : Function.Injective ev := by
    apply (injective_iff_map_eq_zero ev).mpr
    intro z hz
    by_contra hn
    obtain ⟨i,hi⟩ := h z (fun he => hn (Subtype.ext he)) z.property
    exact hi (congrFun hz i)
  have dim := LinearMap.finrank_le_finrank_of_injective hinj
  rw [forms_finrank, Module.finrank_fin_fun] at dim
  omega

noncomputable def onLine (u : Fin 1 → ℂ) : Fin 3 → ℂ := Fin.cons 0 (Fin.cons 1 u)
noncomputable def offLine (u : Fin 2 → ℂ) : Fin 3 → ℂ := Fin.cons 1 u

theorem cons_ne_zero {q : ℕ} (a : Fin q → ℂ) : (Fin.cons 1 a : Fin (q+1) → ℂ) ≠ 0 := by
  intro he
  simpa using congrFun he 0

theorem on_ne_zero (u : Fin 1 → ℂ) : onLine u ≠ 0 := by
  intro h
  simpa [onLine] using congrFun h (Fin.succ (0 : Fin 2))

theorem cons_smul_inj {q : ℕ} {a b : Fin q → ℂ} {c : ℂ}
    (h : c • (Fin.cons 1 a : Fin (q+1) → ℂ) = Fin.cons 1 b) : a = b := by
  have hc : c = 1 := by simpa using congrFun h 0
  subst c
  ext j
  simpa using congrFun h j.succ

theorem on_smul_inj {a b : Fin 1 → ℂ} {c : ℂ} (h : c • onLine a = onLine b) : a = b := by
  apply cons_smul_inj (c := c)
  funext j
  exact congrFun h j.succ

theorem on_smul_ne_off (a : Fin 1 → ℂ) (b : Fin 2 → ℂ) (c : ℂ) :
    c • onLine a ≠ offLine b := by
  intro h
  simpa [onLine,offLine] using congrFun h 0

theorem off_smul_ne_on (a : Fin 2 → ℂ) (b : Fin 1 → ℂ) (c : ℂ) :
    c • offLine a ≠ onLine b := by
  intro h
  have hc : c = 0 := by simpa [onLine,offLine] using congrFun h 0
  subst c
  exact on_ne_zero b (by simpa using h.symm)

theorem line_samples (m : ℕ) (hp : 0 < m) :
    ∃ u : Fin m → Fin 1 → ℂ, Function.Injective u ∧
      ∀ f : MvPolynomial (Fin 2) ℂ, f.IsHomogeneous (m-1) →
        (∀ i, eval (Fin.cons 1 (u i)) f = 0) → f = 0 := by
  apply chart_samples 1 (m-1) m _ hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [forms_finrank_general]
  simp [Nat.add_comm, Nat.choose_succ_self_right]

theorem off_samples (n : ℕ) :
    ∃ w : Fin ((n+1).choose 2) → Fin 2 → ℂ, Function.Injective w ∧
      (0 < n → ∀ g : PlaneForm, g.IsHomogeneous (n-1) →
        (∀ j, eval (offLine (w j)) g = 0) → g = 0) := by
  cases n with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by omega⟩
  | succ k =>
    obtain ⟨w,hw,h⟩ := chart_samples 2 k _ (forms_finrank k) (Nat.choose_pos (by omega))
    exact ⟨w,hw,fun _ => h⟩

noncomputable def points {m t : ℕ} (u : Fin m → Fin 1 → ℂ) (w : Fin t → Fin 2 → ℂ)
    (i : Fin (m+t)) : Fin 3 → ℂ :=
  Sum.elim (fun j => onLine (u j)) (fun j => offLine (w j)) (finSumFinEquiv.symm i)

theorem points_left {m t : ℕ} (u : Fin m → Fin 1 → ℂ) (w : Fin t → Fin 2 → ℂ) (i : Fin m) :
    points u w (finSumFinEquiv (Sum.inl i)) = onLine (u i) := by simp [points]

theorem points_right {m t : ℕ} (u : Fin m → Fin 1 → ℂ) (w : Fin t → Fin 2 → ℂ) (i : Fin t) :
    points u w (finSumFinEquiv (Sum.inr i)) = offLine (w i) := by simp [points]

theorem points_nonzero {m t : ℕ} (u : Fin m → Fin 1 → ℂ) (w : Fin t → Fin 2 → ℂ)
    (i : Fin (m+t)) : points u w i ≠ 0 := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i => simpa only [points_left] using on_ne_zero (u i)
  | inr i => simpa only [points_right,offLine] using cons_ne_zero (w i)

theorem points_distinct {m t : ℕ} {u : Fin m → Fin 1 → ℂ} {w : Fin t → Fin 2 → ℂ}
    (hu : Function.Injective u) (hw : Function.Injective w) (i j : Fin (m+t))
    (hne : i ≠ j) (c : ℂ) : c • points u w i ≠ points u w j := by
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
  cases i <;> cases j <;> simp only [points_left,points_right]
  · intro h
    exact hne (congrArg _ (congrArg Sum.inl (hu (on_smul_inj h))))
  · exact on_smul_ne_off _ _ _
  · exact off_smul_ne_on _ _ _
  · intro h
    exact hne (congrArg _ (congrArg Sum.inr (hw (cons_smul_inj h))))

theorem proper_cutoff {m t k : ℕ} {u : Fin m → Fin 1 → ℂ} {w : Fin t → Fin 2 → ℂ}
    (detect : ∀ f : MvPolynomial (Fin 2) ℂ, f.IsHomogeneous (m-1) →
      (∀ i, eval (Fin.cons 1 (u i)) f = 0) → f = 0) (hk : k < m) :
    cutoff (points u w) k ≠ pointIdeal (points u w) := by
  classical
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset (Finset.univ.image u)
  let a := onLine z
  have hker : cutoff (points u w) k ≤ RingHom.ker (eval a) := by
    apply Ideal.span_le.mpr
    rintro f ⟨hmem, hf, hdeg⟩
    obtain ⟨g,rfl⟩ := line_divides detect hf (hdeg.trans_lt hk) (fun i => by
      simpa only [points_left,onLine] using vanishes hmem (finSumFinEquiv (.inl i)))
    simp [RingHom.mem_ker, a,onLine]
  have hdist (i : Fin (m+t)) (c : ℂ) : c • points u w i ≠ a := by
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl j =>
      rw [points_left]
      intro he
      exact hz (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,on_smul_inj he⟩)
    | inr j => rw [points_right]; exact off_smul_ne_on _ _ _
  choose l hl h1 h0 using fun i => separate_linear (points_nonzero u w i) (hdist i)
  have hprod := IsHomogeneous.prod Finset.univ l (fun _ => 1) (fun i _ => hl i)
  have hmem := mem_of_vanishes (v := points u w) hprod (fun i => by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (h0 i))
  intro he
  rw [← he] at hmem
  have hz' := RingHom.mem_ker.mp (hker hmem)
  simp [h1] at hz'

/-- Put m points on a line and a degree-(n−1) interpolation set off it. -/
theorem sharp_build (n m : ℕ) (hm : n < m) : realizes (m + (n+1).choose 2) (n+1) m := by
  classical
  have hcard : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
    rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
  obtain ⟨u,hu,du⟩ := line_samples m (by omega)
  obtain ⟨w,hw,dw⟩ := off_samples n
  let v := points u w
  have hv := points_nonzero u w
  have hdist := points_distinct hu hw
  have detect (f : PlaneForm) (hf : f.IsHomogeneous n) (hz : ∀ i, eval (v i) f = 0) : f = 0 := by
    obtain ⟨g,rfl⟩ := line_divides du hf hm (fun i => by
      simpa only [v,points_left,onLine] using hz (finSumFinEquiv (.inl i)))
    by_cases hg : g = 0
    · simp [hg]
    obtain ⟨hn,hgdeg⟩ := homogeneous_factor hf hg
    have hgz := dw hn g hgdeg (fun j => by
      simpa only [v,points_right,map_mul,eval_X,offLine,Fin.cons_zero,one_mul] using hz (finSumFinEquiv (.inr j)))
    rw [hgz,mul_zero]
  refine ⟨v,hv,hdist,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · obtain ⟨g,hg,hdeg,hz⟩ := form_through (fun j => offLine (w j)) (by omega : (n+1).choose 2 < (n+2).choose 2)
    have hh : (X 0 * g).IsHomogeneous (n+1) := by
      simpa only [Nat.add_comm] using (isHomogeneous_X ℂ (0 : Fin 3)).mul hdeg
    refine ⟨_, mem_of_vanishes hh ?_, mul_ne_zero (X_ne_zero _) hg, hh⟩
    intro i
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl j => simp only [v,points_left,map_mul,eval_X,onLine,Fin.cons_zero,zero_mul]
    | inr j => simp only [v,points_right,map_mul,hz,mul_zero]
  · rintro k ⟨f,hmem,hne,hk⟩
    by_contra! h
    have hn : k ≤ n := by omega
    have hh := hk.mul (isHomogeneous_X_pow (R := ℂ) (0 : Fin 3) (n-k))
    rw [Nat.add_sub_of_le hn] at hh
    have he := detect _ hh (fun i => by simp [vanishes hmem i])
    exact mul_ne_zero hne (pow_ne_zero _ (X_ne_zero _)) he
  · choose sep hsep heval using separators_of_initial hv hdist detect
    choose lin hlin hone using fun i => unit_linear (hv i)
    have hgen := generated_of_separators hsep heval hlin hone
    have he : n + (m + (n+1).choose 2 - (n+2).choose 2) + 1 = m := by omega
    rw [he] at hgen
    exact hgen
  · intro k hk
    exact le_of_not_gt (fun h => proper_cutoff du h hk)

end PlanePoints

theorem OMA.solution : type_of% @OMA.S_mo_247354.main := by
  intro s d hd hs
  refine ⟨?_, fun e he => PlanePoints.upper_bound hd hs he⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hcard : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
    rw [Nat.choose_succ_succ]; simp [Nat.add_comm]
  change (n+2).choose 2 ≤ s at hs
  have h := PlanePoints.sharp_build n (s-(n+1).choose 2) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at h
