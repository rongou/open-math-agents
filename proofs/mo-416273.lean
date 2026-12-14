import OMAStatements.S_mo_416273

/-
Crux: for all P Q : MvPolynomial (Fin 2) ℝ with P ≠ 0, Q ≠ 0 and
IsRelPrime P Q, and for every S : Finset (ℝ × ℝ), if for every z ∈ S
both MvPolynomial.eval ![z.1, z.2] P = 0 and
MvPolynomial.eval ![z.1, z.2] Q = 0, then
S.card ≤ P.totalDegree * Q.totalDegree.
-/

namespace OMA
open MvPolynomial
open scoped BigOperators

private abbrev BiPoly := MvPolynomial (Fin 2) ℝ

private abbrev atPoint (z : ℝ × ℝ) : BiPoly →+* ℝ :=
  MvPolynomial.eval ![z.1, z.2]

private def CommonZeros (P Q : BiPoly) : Set (ℝ × ℝ) :=
  {z | atPoint z P = 0 ∧ atPoint z Q = 0}

private def HasArc (T : Set (ℝ × ℝ)) : Prop :=
  ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → ℝ × ℝ,
    ContinuousOn γ (Set.Ioo a b) ∧ Set.InjOn γ (Set.Ioo a b) ∧
    Set.MapsTo γ (Set.Ioo a b) T

private noncomputable abbrev Bounded (n : ℕ) := restrictTotalDegree (Fin 2) ℝ n

private lemma exponent_sum (m : Fin 2 →₀ ℕ) :
    m.sum (fun _ e => e) = m 0 + m 1 := by
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]

private lemma bounded_finrank (n : ℕ) :
    2 * Module.finrank ℝ (Bounded n) = (n + 1) * (n + 2) := by
  classical
  have sigma_ext {a b : Σ i : Fin (n + 1), Fin (i.val + 1)}
      (hi : a.1.val = b.1.val) (hj : a.2.val = b.2.val) : a = b := by
    rcases a with ⟨i, j⟩
    rcases b with ⟨i', j'⟩
    have h : i = i' := Fin.ext hi
    subst i'
    have h : j = j' := Fin.ext hj
    subst j'
    rfl
  let e : {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ n} ≃
      Σ i : Fin (n + 1), Fin (i.val + 1) :=
    { toFun := fun m =>
        ⟨⟨m.val 0 + m.val 1, by
            have h : m.val.sum (fun _ e => e) ≤ n := m.property
            rw [exponent_sum] at h
            omega⟩, ⟨m.val 0, by change m.val 0 < m.val 0 + m.val 1 + 1; omega⟩⟩
      invFun := fun a =>
        ⟨Finsupp.equivFunOnFinite.symm ![a.2.val, a.1.val - a.2.val], by
          change (Finsupp.equivFunOnFinite.symm ![a.2.val, a.1.val - a.2.val] :
            Fin 2 →₀ ℕ).sum (fun _ e => e) ≤ n
          rw [exponent_sum]
          change a.2.val + (a.1.val - a.2.val) ≤ n
          have h := a.1.isLt
          have h' := a.2.isLt
          omega⟩
      left_inv := by
        intro m
        apply Subtype.ext
        ext i
        change ![m.val 0, m.val 0 + m.val 1 - m.val 0] i = m.val i
        fin_cases i <;> simp
      right_inv := by
        rintro ⟨i, j⟩
        have hj := j.isLt
        apply sigma_ext
        · change j.val + (i.val - j.val) = i.val
          omega
        · rfl }
  letI : Fintype {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ n} := Fintype.ofEquiv _ e.symm
  change 2 * Module.finrank ℝ
      (restrictSupport ℝ {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ n}) = _
  rw [Module.finrank_eq_card_basis (basisRestrictSupport ℝ _), Fintype.card_congr e,
    Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_fin_eq_sum_range]
  rw [Finset.sum_congr rfl (g := fun i => i + 1) (fun i hi => by
    rw [dif_pos (Finset.mem_range.mp hi)])]
  have hsum (k : ℕ) : 2 * (∑ i ∈ Finset.range k, (i + 1)) = k * (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring
  exact hsum (n + 1)

private noncomputable def separation (z w : ℝ × ℝ) : BiPoly :=
  if z.1 = w.1 then (X 1 - C w.2) * C (z.2 - w.2)⁻¹
  else (X 0 - C w.1) * C (z.1 - w.1)⁻¹

private lemma separation_degree (z w : ℝ × ℝ) : (separation z w).totalDegree ≤ 1 := by
  unfold separation
  split <;> apply (totalDegree_mul _ _).trans <;>
    simp only [totalDegree_C, add_zero] <;>
    exact (totalDegree_sub _ _).trans (by simp)

private lemma separation_self (z w : ℝ × ℝ) : atPoint w (separation z w) = 0 := by
  unfold separation
  split <;> simp [atPoint]

private lemma separation_other (z w : ℝ × ℝ) (h : z ≠ w) :
    atPoint z (separation z w) = 1 := by
  unfold separation
  split_ifs with hzw
  · have h₂ : z.2 - w.2 ≠ 0 := by
      intro he
      exact h (Prod.ext hzw (sub_eq_zero.mp he))
    simpa [atPoint] using mul_inv_cancel₀ h₂
  · simpa [atPoint] using mul_inv_cancel₀ (sub_ne_zero.mpr hzw)

private noncomputable def interpolationTerm (S : Finset (ℝ × ℝ)) (z : ℝ × ℝ) : BiPoly := by
  classical
  exact ∏ w ∈ S.erase z, separation z w

private lemma interpolationTerm_degree (S : Finset (ℝ × ℝ)) (z : ℝ × ℝ) :
    (interpolationTerm S z).totalDegree ≤ S.card := by
  classical
  calc
    _ ≤ ∑ w ∈ S.erase z, (separation z w).totalDegree := totalDegree_finset_prod _ _
    _ ≤ ∑ _w ∈ S.erase z, 1 := Finset.sum_le_sum (fun w _ => separation_degree z w)
    _ ≤ S.card := by simpa using Finset.card_le_card (Finset.erase_subset z S)

private lemma interpolationTerm_eval (S : Finset (ℝ × ℝ)) (z w : S) :
    atPoint w.val (interpolationTerm S z.val) = if w = z then 1 else 0 := by
  classical
  unfold interpolationTerm
  rw [map_prod]
  split_ifs with h
  · subst w
    exact Finset.prod_eq_one (fun x hx => separation_other _ _ (Ne.symm (Finset.ne_of_mem_erase hx)))
  · have hmem : w.val ∈ S.erase z.val :=
      Finset.mem_erase.mpr ⟨fun he => h (Subtype.ext he), w.property⟩
    exact Finset.prod_eq_zero hmem (separation_self _ _)

private noncomputable def evaluation (S : Finset (ℝ × ℝ)) (n : ℕ) :
    Bounded n →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun z : S => (aeval ![z.val.1, z.val.2]).toLinearMap.comp (Bounded n).subtype

private lemma evaluation_surjective (S : Finset (ℝ × ℝ)) (n : ℕ) (hn : S.card ≤ n) :
    Function.Surjective (evaluation S n) := by
  classical
  intro f
  let g : S → BiPoly := fun z => C (f z) * interpolationTerm S z.val
  refine ⟨⟨∑ z : S, g z, (mem_restrictTotalDegree _ _ _).2 ?_⟩, ?_⟩
  · apply (totalDegree_finset_sum _ _).trans
    apply Finset.sup_le
    intro z hz
    have h := totalDegree_mul (C (f z)) (interpolationTerm S z.val)
    rw [totalDegree_C, zero_add] at h
    exact h.trans ((interpolationTerm_degree S z.val).trans hn)
  · funext w
    change atPoint w.val (∑ z : S, g z) = f w
    rw [map_sum, Finset.sum_eq_single w]
    · dsimp [g]
      rw [map_mul, interpolationTerm_eval, if_pos rfl, mul_one]
      simp [atPoint]
    · intro z hz hne
      dsimp [g]
      rw [map_mul, interpolationTerm_eval, if_neg (Ne.symm hne), mul_zero]
    · simp

private noncomputable def boundedMul (P : BiPoly) (m n : ℕ)
    (h : P.totalDegree + m ≤ n) : Bounded m →ₗ[ℝ] Bounded n :=
  ((LinearMap.mulLeft ℝ P).comp (Bounded m).subtype).codRestrict (Bounded n)
    (fun v => (mem_restrictTotalDegree _ _ _).2 <|
      (totalDegree_mul P v.val).trans <|
        (Nat.add_le_add_left ((mem_restrictTotalDegree _ _ _).1 v.property) _).trans h)

private lemma boundedMul_injective (P : BiPoly) (hP : P ≠ 0) (m n : ℕ)
    (h : P.totalDegree + m ≤ n) : Function.Injective (boundedMul P m n h) := by
  intro u v huv
  apply Subtype.ext
  have hh := congrArg Subtype.val huv
  change P * u.val = P * v.val at hh
  exact mul_left_cancel₀ hP hh

private lemma coprime_bound (P Q : BiPoly) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hrel : IsRelPrime P Q) (S : Finset (ℝ × ℝ))
    (hS : ∀ z ∈ S, z ∈ CommonZeros P Q) :
    S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  let d := P.totalDegree
  let e := Q.totalDegree
  let t := S.card
  let n := t + d + e
  let f := evaluation S n
  let mP := boundedMul P (t + e) n (by dsimp [n, d, e]; omega)
  let mQ := boundedMul Q (t + d) n (by dsimp [n, d, e]; omega)
  let mPQ := boundedMul (P * Q) t n (by
    rw [totalDegree_mul_of_isDomain hP hQ]
    dsimp [n, d, e]
    omega)
  have hsup : mP.range ⊔ mQ.range ≤ f.ker := by
    apply sup_le
    · rintro _ ⟨u, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext z
      change atPoint z.val (P * u.val) = 0
      rw [map_mul, (hS z.val z.property).1, zero_mul]
    · rintro _ ⟨v, rfl⟩
      apply LinearMap.mem_ker.mpr
      funext z
      change atPoint z.val (Q * v.val) = 0
      rw [map_mul, (hS z.val z.property).2, zero_mul]
  have hinf : mP.range ⊓ mQ.range ≤ mPQ.range := by
    rintro x ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have he := congrArg Subtype.val (hu.trans hv.symm)
    change P * u.val = Q * v.val at he
    have hdvd : Q ∣ u.val := hrel.symm.dvd_of_dvd_mul_left ⟨v.val, he⟩
    obtain ⟨w, hw⟩ := hdvd
    have hdeg : w.totalDegree ≤ t := by
      by_cases h : w = 0
      · simp [h]
      have hu' := (mem_restrictTotalDegree _ _ _).1 u.property
      rw [hw, totalDegree_mul_of_isDomain hQ h] at hu'
      change e + w.totalDegree ≤ t + e at hu'
      omega
    refine ⟨⟨w, (mem_restrictTotalDegree _ _ _).2 hdeg⟩, Subtype.ext ?_⟩
    change (P * Q) * w = x.val
    rw [mul_assoc, ← hw]
    exact congrArg Subtype.val hu
  have hA := (LinearEquiv.ofInjective mP (boundedMul_injective P hP _ _ _)).finrank_eq
  have hB := (LinearEquiv.ofInjective mQ (boundedMul_injective Q hQ _ _ _)).finrank_eq
  have hI := (LinearEquiv.ofInjective mPQ (boundedMul_injective _ (mul_ne_zero hP hQ) _ _ _)).finrank_eq
  have hK := Submodule.finrank_sup_add_finrank_inf_eq mP.range mQ.range
  have hsup' := Submodule.finrank_mono hsup
  have hinf' := Submodule.finrank_mono hinf
  have hrange : f.range = ⊤ := LinearMap.range_eq_top.mpr
    (evaluation_surjective S n (by dsimp [n, t]; omega))
  have hdim := f.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_pi, Fintype.card_coe] at hdim
  have h0 := bounded_finrank t
  have h1 := bounded_finrank (t + e)
  have h2 := bounded_finrank (t + d)
  have h3 := bounded_finrank n
  have hcard : S.card ≤ d * e := by
    dsimp [mP, mQ, mPQ] at hA hB hI
    change Module.finrank ℝ (Bounded (t + e)) = Module.finrank ℝ mP.range at hA
    change Module.finrank ℝ (Bounded (t + d)) = Module.finrank ℝ mQ.range at hB
    change Module.finrank ℝ (Bounded t) = Module.finrank ℝ mPQ.range at hI
    change S.card + Module.finrank ℝ f.ker = Module.finrank ℝ (Bounded n) at hdim
    have hlin : 2 * S.card + 2 * Module.finrank ℝ (Bounded (t + e)) +
        2 * Module.finrank ℝ (Bounded (t + d)) ≤
        2 * Module.finrank ℝ (Bounded n) + 2 * Module.finrank ℝ (Bounded t) := by omega
    rw [h1, h2, h3, h0] at hlin
    dsimp [n] at hlin
    nlinarith only [hlin]
  exact hcard

private lemma partial_degree (P : BiPoly) (i : Fin 2) (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hs' : (pderiv i P).support.Nonempty := support_nonempty.mpr h
  have hlt : ∀ s ∈ (pderiv i P).support, s.sum (fun _ e => e) < P.totalDegree := by
    intro s hs
    have hn := mem_support_iff.mp hs
    rw [coeff_pderiv] at hn
    have hmem : s + Finsupp.single i 1 ∈ P.support :=
      mem_support_iff.mpr (left_ne_zero_of_mul hn)
    have hdeg := le_totalDegree hmem
    rw [exponent_sum] at hdeg ⊢
    fin_cases i <;> simp [Finsupp.add_apply, Finsupp.single_apply] at hdeg <;> omega
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup (pderiv i P).support hs'
    (fun s => s.sum (fun _ e => e))
  change (pderiv i P).support.sup _ < _
  rw [hmax]
  exact hlt s hs

private lemma exists_partial (P : BiPoly) (hP : 0 < P.totalDegree) :
    ∃ i : Fin 2, pderiv i P ≠ 0 := by
  classical
  by_contra! hz
  suffices h : P.totalDegree ≤ 0 by omega
  change P.support.sup _ ≤ 0
  apply Finset.sup_le
  intro s hs
  rw [exponent_sum]
  by_contra! hp
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, 0 < s i := by
    by_cases h : 0 < s 0
    · exact ⟨0, h⟩
    · exact ⟨1, by omega⟩
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (by omega)
  have he := congrArg (coeff (s - Finsupp.single i 1)) (hz i)
  rw [coeff_pderiv, tsub_add_cancel_of_le hle, coeff_zero] at he
  exact (mem_support_iff.mp hs) ((mul_eq_zero.mp he).resolve_right (by positivity))

private lemma evaluation_contDiff (P : BiPoly) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ => atPoint z P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simpa [atPoint] using (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ × ℝ => c))
  | add P Q hP hQ =>
    simpa only [map_add] using hP.add hQ
  | mul_X P j hP =>
    fin_cases j
    · simpa [atPoint] using hP.mul (contDiff_fst : ContDiff ℝ 1 (Prod.fst : ℝ × ℝ → ℝ))
    · simpa [atPoint] using hP.mul (contDiff_snd : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ))

private lemma slice_derivative (P : BiPoly) (i : Fin 2) (v : Fin 2 → ℝ) :
    HasDerivAt (fun t : ℝ => eval (Function.update v i t) P)
      (eval v (pderiv i P)) (v i) := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using (hasDerivAt_const (v i) c)
  | add P Q hP hQ => simpa only [map_add] using! hP.add hQ
  | mul_X P j hP =>
    by_cases h : j = i
    · subst j
      have hId : HasDerivAt (fun t : ℝ => t) 1 (v i) := hasDerivAt_id _
      simpa [pderiv_mul, mul_comm, add_comm] using! hP.mul hId
    · have hConst : HasDerivAt (fun _ : ℝ => v j) 0 (v i) := hasDerivAt_const _ _
      simpa [pderiv_mul, pderiv_X_of_ne h, Function.update_of_ne h, mul_comm] using! hP.mul hConst

private def orient (i : Fin 2) (w : ℝ × ℝ) : ℝ × ℝ :=
  if i = 0 then w.swap else w

private lemma orient_involutive (i : Fin 2) (w : ℝ × ℝ) : orient i (orient i w) = w := by
  by_cases h : i = 0 <;> simp [orient, h]

private lemma orient_contDiff (i : Fin 2) : ContDiff ℝ 1 (orient i) := by
  by_cases h : i = 0
  · have he : orient i = fun w => (w.2, w.1) := by
      funext w
      simp [orient, h, Prod.swap]
    rw [he]
    exact contDiff_snd.prodMk contDiff_fst
  · have he : orient i = id := by
      funext w
      simp [orient, h]
    rw [he]
    exact contDiff_id

private lemma smooth_arc (R : BiPoly) (z : ℝ × ℝ) (i : Fin 2)
    (hz : atPoint z R = 0) (hd : atPoint z (pderiv i R) ≠ 0) :
    HasArc {w | atPoint w R = 0} := by
  let u := orient i z
  let f : ℝ × ℝ → ℝ := fun w => atPoint (orient i w) R
  let k := atPoint z (pderiv i R)
  have hc : ContDiffAt ℝ 1 f u := ((evaluation_contDiff R).comp (orient_contDiff i)).contDiffAt
  have hu : f u = 0 := by simpa [f, u, orient_involutive] using hz
  have hs : HasDerivAt (fun t : ℝ => f (u.1, t)) k u.2 := by
    have h := slice_derivative R i ![z.1, z.2]
    fin_cases i
    · have hupdate (t : ℝ) :
          Function.update (![z.1, z.2] : Fin 2 → ℝ) 0 t = ![t, z.2] := by
        ext j
        fin_cases j <;> simp [Function.update]
      simpa [f, u, k, orient, atPoint, hupdate] using h
    · have hupdate (t : ℝ) :
          Function.update (![z.1, z.2] : Fin 2 → ℝ) 1 t = ![z.1, t] := by
        ext j
        fin_cases j <;> simp [Function.update]
      simpa [f, u, k, orient, atPoint, hupdate] using h
  have ha : HasFDerivAt (fun t : ℝ => (u.1, t)) (ContinuousLinearMap.inr ℝ ℝ ℝ) u.2 := by
    have hConst : HasFDerivAt (fun _ : ℝ => u.1) (0 : ℝ →L[ℝ] ℝ) u.2 := by fun_prop
    have hId : HasFDerivAt (fun t : ℝ => t) (ContinuousLinearMap.id ℝ ℝ) u.2 :=
      hasFDerivAt_id _
    have he : (0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ) =
        ContinuousLinearMap.inr ℝ ℝ ℝ := by
      ext t <;> simp [ContinuousLinearMap.inr_apply]
    simpa only [he] using! hConst.prodMk hId
  have hComp : HasFDerivAt (fun t : ℝ => f (u.1, t))
      (fderiv ℝ f u ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ) u.2 := by
    have hf : HasFDerivAt f (fderiv ℝ f u) (u.1, u.2) :=
      (hc.differentiableAt (by norm_num)).hasFDerivAt
    exact hf.comp u.2 ha
  have hinvertible : (fderiv ℝ f u ∘SL ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    rw [← hComp.fderiv, hs.hasFDerivAt.fderiv]
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.toSpanSingleton ℝ k
    have hInj : Function.Injective L := by
      intro a b hab
      change a * k = b * k at hab
      exact mul_right_cancel₀ hd hab
    have hSurj : Function.Surjective L := by
      intro b
      exact ⟨b / k, div_mul_cancel₀ b hd⟩
    exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hInj)
      (LinearMap.range_eq_top.mpr hSurj), rfl⟩
  have hn : (1 : WithTop ℕ∞) ≠ 0 := by norm_num
  let g := hc.implicitFunction hn hinvertible
  have hlocal := (hc.contDiffAt_implicitFunction hn hinvertible).eventually (by norm_num)
  have heq := hc.eventually_apply_implicitFunction hn hinvertible
  have hh : ∀ᶠ t in nhds u.1, ContDiffAt ℝ 1 g t ∧ f (t, g t) = 0 := by
    filter_upwards [hlocal, heq] with t ht hval
    exact ⟨ht, hval.trans hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hh
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨u.1 - ε, u.1 + ε, by linarith, fun t => orient i (t, g t), ?_, ?_, ?_⟩
  · exact (orient_contDiff i).continuous.comp_continuousOn
      (continuousOn_id.prodMk fun t ht => (hball t ht).1.continuousAt.continuousWithinAt)
  · intro t ht s hs' he
    have h := congrArg (fun w => (orient i w).1) he
    simpa only [orient_involutive] using h
  · exact fun t ht => (hball t ht).2

private lemma bound_without_arc (P Q : BiPoly) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hArc : ¬ HasArc (CommonZeros P Q)) (S : Finset (ℝ × ℝ))
    (hS : ∀ z ∈ S, z ∈ CommonZeros P Q) :
    S.card ≤ P.totalDegree * Q.totalDegree := by
  classical
  generalize hd : P.totalDegree = d
  induction d using Nat.strong_induction_on generalizing P Q S with
  | h d ih =>
    by_cases h : IsRelPrime P Q
    · simpa [hd] using coprime_bound P Q hP hQ h S hS
    have hcommon : ∃ R : BiPoly, Prime R ∧ R ∣ P ∧ R ∣ Q := by
      by_contra! hc
      apply h ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors hP).2 ?_)
      intro D hdP hdQ hpr
      exact hc D hpr hdP hdQ
    obtain ⟨R, hR, ⟨A, rfl⟩, ⟨B, rfl⟩⟩ := hcommon
    have hA : A ≠ 0 := right_ne_zero_of_mul hP
    have hB : B ≠ 0 := right_ne_zero_of_mul hQ
    have hRdeg : 0 < R.totalDegree := by
      by_contra! hr
      have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hr)
      have hn : coeff 0 R ≠ 0 := by
        intro hzero
        exact hR.ne_zero (by simpa [hzero] using he)
      exact hR.not_unit (he ▸ (isUnit_iff_ne_zero.mpr hn).map C)
    obtain ⟨i, hi⟩ := exists_partial R hRdeg
    have hid := partial_degree R i hi
    have hRel : IsRelPrime R (pderiv i R) := by
      apply hR.irreducible.isRelPrime_iff_not_dvd.mpr
      rintro ⟨D, he⟩
      have hn := right_ne_zero_of_mul (he ▸ hi : R * D ≠ 0)
      rw [he, totalDegree_mul_of_isDomain hR.ne_zero hn] at hid
      omega
    let S₀ := S.filter fun z => atPoint z R = 0
    let S₁ := S.filter fun z => ¬ atPoint z R = 0
    have hcard : S₀.card + S₁.card = S.card := Finset.card_filter_add_card_filter_not _
    have hzero : ∀ z ∈ S₀, z ∈ CommonZeros R (pderiv i R) := by
      intro z hz
      have hzR := (Finset.mem_filter.mp hz).2
      refine ⟨hzR, ?_⟩
      by_contra hdz
      obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ := smooth_arc R z i hzR hdz
      apply hArc
      refine ⟨a, b, hab, γ, hcont, hinj, ?_⟩
      intro t ht
      have hγ : atPoint (γ t) R = 0 := hmap ht
      change atPoint (γ t) (R * A) = 0 ∧ atPoint (γ t) (R * B) = 0
      simp [map_mul, hγ]
    have hrest : ∀ z ∈ S₁, z ∈ CommonZeros A B := by
      intro z hz
      obtain ⟨hzS, hzR⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha, hb⟩ := hS z hzS
      rw [map_mul] at ha hb
      exact ⟨(mul_eq_zero.mp ha).resolve_left hzR, (mul_eq_zero.mp hb).resolve_left hzR⟩
    have hArc' : ¬ HasArc (CommonZeros A B) := by
      intro h
      obtain ⟨a, b, hab, γ, hcont, hinj, hmap⟩ := h
      apply hArc
      refine ⟨a, b, hab, γ, hcont, hinj, ?_⟩
      intro t ht
      obtain ⟨ha, hb⟩ := hmap ht
      change atPoint (γ t) (R * A) = 0 ∧ atPoint (γ t) (R * B) = 0
      simp [map_mul, ha, hb]
    have hda := totalDegree_mul_of_isDomain hR.ne_zero hA
    have hdb := totalDegree_mul_of_isDomain hR.ne_zero hB
    have hlt : A.totalDegree < d := by omega
    have h0 := coprime_bound R (pderiv i R) hR.ne_zero hi hRel S₀ hzero
    have h1 := ih A.totalDegree hlt A B hA hB hArc' S₁ hrest rfl
    calc
      S.card = S₀.card + S₁.card := hcard.symm
      _ ≤ R.totalDegree * (pderiv i R).totalDegree + A.totalDegree * B.totalDegree :=
        Nat.add_le_add h0 h1
      _ ≤ R.totalDegree * R.totalDegree + A.totalDegree * B.totalDegree :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ hid.le) _
      _ ≤ (R.totalDegree + A.totalDegree) * (R.totalDegree + B.totalDegree) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      _ = d * (R * B).totalDegree := by rw [← hda, ← hdb, hd]

private lemma equation_degree (F : BiPoly) (hF : F.totalDegree = 6) :
    (S_mo_416273.equation F).totalDegree = 8 := by
  have hx (i : Fin 2) : ((X i : BiPoly) ^ 4).totalDegree = 4 := by
    exact totalDegree_X_pow i 4
  have hprod : ((X 0 : BiPoly)^4 * X 1 ^ 4).totalDegree = 8 := by
    rw [totalDegree_mul_of_isDomain (pow_ne_zero _ (X_ne_zero _))
      (pow_ne_zero _ (X_ne_zero _)), hx, hx]
  unfold S_mo_416273.equation
  rw [totalDegree_add_eq_left_of_totalDegree_lt (by rw [hF, hprod]; decide), hprod]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_416273.main := by
  intro F₁ F₂ h₁ h₂ S hS hcard
  change HasArc (CommonZeros (S_mo_416273.equation F₁) (S_mo_416273.equation F₂))
  by_contra h
  have hd₁ := equation_degree F₁ h₁
  have hd₂ := equation_degree F₂ h₂
  have hn₁ : S_mo_416273.equation F₁ ≠ 0 := by
    intro hz
    simp [hz] at hd₁
  have hn₂ : S_mo_416273.equation F₂ ≠ 0 := by
    intro hz
    simp [hz] at hd₂
  have hb := bound_without_arc _ _ hn₁ hn₂ h S hS
  rw [hd₁, hd₂] at hb
  omega
