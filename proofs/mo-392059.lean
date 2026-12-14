import OMAStatements.S_mo_392059
import Mathlib

open OMA.S_mo_392059
open scoped ENNReal

namespace H392059

noncomputable def rho {A : Type} [Ring A] [Algebra ℂ A] (L : Submodule ℂ A) (hL : IsLeftIdeal L)
    (a : A) : Module.End ℂ (A ⧸ L) :=
  L.mapQ L (LinearMap.mulLeft ℂ a) (fun b hb => hL a b hb)

lemma rho_mul {A : Type} [Ring A] [Algebra ℂ A] (L : Submodule ℂ A) (hL : IsLeftIdeal L)
    (a b : A) : rho L hL (a * b) = rho L hL a * rho L hL b := by
  ext x
  change Submodule.Quotient.mk (a * b * x) = Submodule.Quotient.mk (a * (b * x))
  rw [mul_assoc]

lemma rho_one {A : Type} [Ring A] [Algebra ℂ A] (L : Submodule ℂ A) (hL : IsLeftIdeal L) :
    rho L hL 1 = 1 := by
  ext x
  simp [rho]

lemma rho_smul {A : Type} [Ring A] [Algebra ℂ A] (L : Submodule ℂ A) (hL : IsLeftIdeal L)
    (c : ℂ) (a : A) : rho L hL (c • a) = c • rho L hL a := by
  ext x
  change Submodule.Quotient.mk (p := L) ((c • a) * x) = c • Submodule.Quotient.mk (p := L) (a * x)
  rw [smul_mul_assoc]; rfl

lemma no_fin {A : Type} [Ring A] [Algebra ℂ A] (u v : Aˣ) (l : ℂ)
    (h : (u : A) * v = l • ((v : A) * u)) (hl : ∀ n : ℕ, 0 < n → l ^ n ≠ 1)
    (L : Submodule ℂ A) (hL : IsLeftIdeal L) (hne : L ≠ ⊤) :
    ¬ FiniteDimensional ℂ (A ⧸ L) := by
  intro hfin
  have hnt : Nontrivial (A ⧸ L) := (Submodule.Quotient.nontrivial_iff).2 hne
  have hpos : 0 < Module.finrank ℂ (A ⧸ L) := Module.finrank_pos
  have hdet : ∀ w : Aˣ, LinearMap.det (rho L hL w) ≠ 0 := by
    intro w hw
    have := congrArg LinearMap.det (rho_mul L hL (w : A) (↑w⁻¹ : A))
    rw [Units.mul_inv, rho_one, map_mul, hw] at this
    simp at this
  have e := congrArg LinearMap.det (congrArg (rho L hL) h)
  rw [rho_smul, rho_mul, rho_mul, LinearMap.det_smul, map_mul, map_mul] at e
  have hu := hdet u
  have hv := hdet v
  apply hl _ hpos
  have : (LinearMap.det (rho L hL u) * LinearMap.det (rho L hL v)) * 1 =
      (LinearMap.det (rho L hL u) * LinearMap.det (rho L hL v)) * l ^ Module.finrank ℂ (A ⧸ L) := by
    linear_combination e
  exact (mul_left_cancel₀ (mul_ne_zero hu hv) this).symm


lemma refl_of_equiv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (e : E ≃L[ℂ] F)
    (hF : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ F)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ E) := by
  intro f
  let pre : StrongDual ℂ F →L[ℂ] StrongDual ℂ E :=
    (ContinuousLinearMap.compL ℂ E F ℂ).flip (e : E →L[ℂ] F)
  obtain ⟨y, hy⟩ := hF (f.comp pre)
  refine ⟨e.symm y, ?_⟩
  ext ψ
  have := congrArg (fun g => g (ψ.comp (e.symm : F →L[ℂ] E))) hy
  simp only [NormedSpace.dual_def] at this ⊢
  have h2 : (ψ.comp (e.symm : F →L[ℂ] E)) y = ψ (e.symm y) := rfl
  rw [← h2, this]
  change f (pre (ψ.comp (e.symm : F →L[ℂ] E))) = f ψ
  congr 1
  ext x
  simp [pre]

lemma refl_hilbert {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ H) := by
  intro f
  let g : StrongDual ℂ H :=
    { toFun := fun x => (starRingEnd ℂ) (f (InnerProductSpace.toDual ℂ H x))
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp [LinearIsometryEquiv.map_smulₛₗ]
      cont := by
        apply Complex.continuous_conj.comp
        exact f.continuous.comp (InnerProductSpace.toDual ℂ H).continuous }
  refine ⟨(InnerProductSpace.toDual ℂ H).symm g, ?_⟩
  ext φ
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℂ H).surjective φ
  rw [NormedSpace.dual_def, InnerProductSpace.toDual_apply_apply, ← inner_conj_symm,
    InnerProductSpace.toDual_symm_apply]
  simp [g]


structure HAlg (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℂ X] where
  mul : X →L[ℂ] X →L[ℂ] X
  e : X
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul e x = x
  mul_one : ∀ x, mul x e = x
  u : X
  v : X
  u' : X
  v' : X
  hu : mul u u' = e
  hu' : mul u' u = e
  hv : mul v v' = e
  hv' : mul v' v = e
  l : ℂ
  hl : ∀ n : ℕ, 0 < n → l ^ n ≠ 1
  rel : mul u v = l • mul v u

section
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]

lemma HAlg.mul_mul (S : HAlg X) (x y : X) : (S.mul x).comp (S.mul y) = S.mul (S.mul x y) := by
  ext z; simp [S.assoc]

noncomputable def HAlg.alg (S : HAlg X) : Subalgebra ℂ (X →L[ℂ] X) where
  carrier := Set.range S.mul
  mul_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨S.mul x y, (S.mul_mul x y).symm⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, by simp⟩
  algebraMap_mem' := by
    intro c
    refine ⟨c • S.e, ?_⟩
    ext z
    simp [S.one_mul, Algebra.algebraMap_eq_smul_one]

lemma HAlg.mem (S : HAlg X) (x : X) : S.mul x ∈ S.alg := ⟨x, rfl⟩

lemma HAlg.closed (S : HAlg X) [CompleteSpace X] : IsClosed (S.alg : Set (X →L[ℂ] X)) := by
  have hb : ∀ x, ‖x‖ ≤ ‖S.e‖₊ * ‖S.mul x‖ := by
    intro x
    calc ‖x‖ = ‖S.mul x S.e‖ := by rw [S.mul_one]
      _ ≤ ‖S.mul x‖ * ‖S.e‖ := (S.mul x).le_opNorm S.e
      _ = ‖S.e‖₊ * ‖S.mul x‖ := by rw [mul_comm]; rfl
  exact (S.mul.antilipschitz_of_bound hb).isClosed_range S.mul.uniformContinuous

noncomputable def HAlg.equiv (S : HAlg X) : X ≃L[ℂ] S.alg :=
  ContinuousLinearEquiv.equivOfInverse
    (S.mul.codRestrict S.alg.toSubmodule (fun x => S.mem x))
    ((ContinuousLinearMap.apply ℂ X S.e).comp (S.alg.toSubmodule.subtypeL))
    (by intro x; change S.mul x S.e = x; exact S.mul_one x)
    (by
      rintro ⟨_, ⟨x, rfl⟩⟩
      ext1
      change S.mul (S.mul x S.e) = S.mul x
      rw [S.mul_one])

noncomputable def HAlg.unit (S : HAlg X) (a b : X) (h1 : S.mul a b = S.e) (h2 : S.mul b a = S.e) : (S.alg)ˣ where
  val := ⟨S.mul a, S.mem a⟩
  inv := ⟨S.mul b, S.mem b⟩
  val_inv := by
    ext1
    change (S.mul a).comp (S.mul b) = 1
    rw [S.mul_mul, h1]; ext z; simp [S.one_mul]
  inv_val := by
    ext1
    change (S.mul b).comp (S.mul a) = 1
    rw [S.mul_mul, h2]; ext z; simp [S.one_mul]

theorem HAlg.main [CompleteSpace X] [Nontrivial X] (S : HAlg X) :
    ∃ (Y : Type) (_ : NormedAddCommGroup Y) (_ : NormedSpace ℂ Y),
      Nontrivial Y ∧ CompleteSpace Y ∧
        Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ Y) ∧
        ∃ A : Subalgebra ℂ (Operators Y),
          IsClosed (A : Set (Operators Y)) ∧
          Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ A) ∧
          ∀ L : Submodule ℂ A, IsClosedMaximalLeftIdeal L → ¬ FiniteDimensional ℂ (A ⧸ L) := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, refl_hilbert, S.alg,
    S.closed, refl_of_equiv S.equiv.symm refl_hilbert, ?_⟩
  rintro L ⟨-, hL, hne, -⟩
  refine no_fin (S.unit S.u S.u' S.hu S.hu') (S.unit S.v S.v' S.hv S.hv') S.l ?_ S.hl L hL hne
  ext1
  change (S.mul S.u).comp (S.mul S.v) = S.l • (S.mul S.v).comp (S.mul S.u)
  rw [S.mul_mul, S.mul_mul, S.rel, map_smul]
end



lemma cs {ι : Type} (a b : ι → ℝ≥0∞) :
    (∑' i, a i * b i) ^ 2 ≤ (∑' i, a i ^ 2) * (∑' i, b i ^ 2) := by
  let _ : MeasurableSpace ι := ⊤
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq MeasureTheory.Measure.count
    Real.HolderConjugate.two_two (f := a) (g := b)
    (measurable_from_top (f := a)).aemeasurable (measurable_from_top (f := b)).aemeasurable
  rw [MeasureTheory.lintegral_count' measurable_from_top, MeasureTheory.lintegral_count' measurable_from_top,
    MeasureTheory.lintegral_count' measurable_from_top] at h
  have h2 := pow_le_pow_left₀ (zero_le) h 2
  refine h2.trans (le_of_eq ?_)
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast (n := 2), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

lemma young {G : Type} [AddCommGroup G] (α β : G → ℝ≥0∞) :
    ∑' k, (∑' m, α m * β (k - m)) ^ 2 ≤ (∑' m, α m) ^ 2 * ∑' k, β k ^ 2 := by
  have step : ∀ k, (∑' m, α m * β (k - m)) ^ 2 ≤ (∑' m, α m) * ∑' m, α m * β (k - m) ^ 2 := by
    intro k
    have := cs (fun m => (α m) ^ (1/2 : ℝ)) (fun m => (α m) ^ (1/2 : ℝ) * β (k - m))
    have e1 : ∀ m, (α m) ^ (1/2 : ℝ) * ((α m) ^ (1/2 : ℝ) * β (k - m)) = α m * β (k - m) := by
      intro m
      rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have e2 : ∀ m, ((α m) ^ (1/2 : ℝ)) ^ 2 = α m := by
      intro m
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have e3 : ∀ m, ((α m) ^ (1/2 : ℝ) * β (k - m)) ^ 2 = α m * β (k - m) ^ 2 := by
      intro m; rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    exact this
  calc ∑' k, (∑' m, α m * β (k - m)) ^ 2
      ≤ ∑' k, (∑' m, α m) * ∑' m, α m * β (k - m) ^ 2 := ENNReal.tsum_le_tsum step
    _ = (∑' m, α m) * ∑' m, α m * ∑' k, β (k - m) ^ 2 := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
      congr 1
      congr 1; ext m; rw [ENNReal.tsum_mul_left]
    _ = (∑' m, α m) * ∑' m, α m * ∑' k, β k ^ 2 := by
      congr 1; congr 1; ext m; congr 1
      exact (Equiv.subRight m).tsum_eq (fun k => β k ^ 2)
    _ = (∑' m, α m) ^ 2 * ∑' k, β k ^ 2 := by
      rw [ENNReal.tsum_mul_right]; ring


abbrev G := ℤ × ℤ

noncomputable def s (k : G) : ℝ := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|

noncomputable def w (k : G) : ℝ := s k ^ 2

lemma s_ge (k : G) : 1 ≤ s k := by
  unfold s; have := abs_nonneg (k.1 : ℝ); have := abs_nonneg (k.2 : ℝ); linarith

lemma s_add (m n : G) : s (m + n) ≤ s m + s n := by
  unfold s
  have h1 : |((m + n).1 : ℝ)| ≤ |(m.1 : ℝ)| + |(n.1 : ℝ)| := by
    simp only [Prod.fst_add, Int.cast_add]; exact abs_add_le _ _
  have h2 : |((m + n).2 : ℝ)| ≤ |(m.2 : ℝ)| + |(n.2 : ℝ)| := by
    simp only [Prod.snd_add, Int.cast_add]; exact abs_add_le _ _
  linarith

lemma w_ge (k : G) : 1 ≤ w k := by
  unfold w; nlinarith [s_ge k]

lemma c_bound (m n : G) : w (m + n) / (w m * w n) ≤ 2 * (1 / w m + 1 / w n) := by
  have hm := s_ge m
  have hn := s_ge n
  have ha := s_add m n
  have hpos : 0 ≤ s (m + n) := le_trans zero_le_one (s_ge _)
  unfold w
  rw [div_le_iff₀ (by positivity)]
  have key : s (m + n) ^ 2 ≤ (s m + s n) ^ 2 := pow_le_pow_left₀ hpos ha 2
  have : (s m + s n) ^ 2 ≤ 2 * (1 / s m ^ 2 + 1 / s n ^ 2) * (s m ^ 2 * s n ^ 2) := by
    have e : 2 * (1 / s m ^ 2 + 1 / s n ^ 2) * (s m ^ 2 * s n ^ 2) = 2 * (s n ^ 2 + s m ^ 2) := by
      field_simp
    rw [e]; nlinarith [sq_nonneg (s m - s n)]
  linarith

lemma summable_int : Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 2) := by
  have h := (Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (h.add (summable_of_ne_finset_zero
    (s := {0}) (f := fun n : ℤ => if n = 0 then (1 : ℝ) else 0) (by intro b hb; simp at hb; simp [hb])))
  by_cases h0 : n = 0
  · subst h0; simp
  · simp only [h0, if_false, add_zero]
    have : (0 : ℝ) < |(n : ℝ)| := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : (n : ℝ) ^ 2 = |(n : ℝ)| ^ 2 := (sq_abs _).symm
    rw [this]; nlinarith

lemma summable_w : Summable (fun k : G => 1 / w k ^ 2) := by
  have hp := summable_int.mul_of_nonneg summable_int (fun n => by positivity) (fun n => by positivity)
  refine Summable.of_nonneg_of_le (fun k => by unfold w; positivity) (fun k => ?_) hp
  unfold w s
  have a := abs_nonneg (k.1 : ℝ)
  have b := abs_nonneg (k.2 : ℝ)
  rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul]
  have : (1 + |(k.1 : ℝ)|) * (1 + |(k.2 : ℝ)|) ≤ (1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ 2 := by nlinarith
  calc (1 + |(k.1 : ℝ)|) ^ 2 * (1 + |(k.2 : ℝ)|) ^ 2 = ((1 + |(k.1 : ℝ)|) * (1 + |(k.2 : ℝ)|)) ^ 2 := by ring
    _ ≤ ((1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) this 2

noncomputable def cE (m n : G) : ℝ≥0∞ := ENNReal.ofReal (w (m + n) / (w m * w n))

noncomputable def iw (k : G) : ℝ≥0∞ := ENNReal.ofReal (1 / w k)

lemma cE_bound (m n : G) : cE m n ≤ 2 * (iw m + iw n) := by
  unfold cE iw
  rw [← ENNReal.ofReal_add (by have := w_ge m; positivity) (by have := w_ge n; positivity)]
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (c_bound m n)

noncomputable def maj (a b : G → ℝ≥0∞) (k : G) : ℝ≥0∞ := ∑' m, a m * b (k - m) * cE m (k - m)

lemma maj_le (a b : G → ℝ≥0∞) (k : G) :
    maj a b k ≤ 2 * (∑' m, (a m * iw m) * b (k - m)) + 2 * (∑' m, (b m * iw m) * a (k - m)) := by
  unfold maj
  have h2 : ∑' m, (b m * iw m) * a (k - m) = ∑' m, a m * (b (k - m) * iw (k - m)) := by
    rw [← (Equiv.subLeft k).tsum_eq]
    congr 1; ext m; simp [Equiv.subLeft]; ring
  rw [h2, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum (fun m => ?_)
  calc a m * b (k - m) * cE m (k - m) ≤ a m * b (k - m) * (2 * (iw m + iw (k - m))) := by
        gcongr; have := cE_bound m (k - m); simpa using this
    _ = _ := by ring

lemma sq_add_le (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  have h := cs (ι := Bool) (fun _ => 1) (fun i => if i then x else y)
  simp only [tsum_bool, one_mul, one_pow, if_true, if_false] at h
  calc (x + y) ^ 2 = (y + x) ^ 2 := by rw [add_comm]
    _ ≤ (1 + 1) * (y ^ 2 + x ^ 2) := h
    _ = _ := by ring

lemma maj_sq (a b : G → ℝ≥0∞) :
    ∑' k, maj a b k ^ 2 ≤ 16 * (∑' k, iw k ^ 2) * (∑' k, a k ^ 2) * (∑' k, b k ^ 2) := by
  have hA := young (fun m => a m * iw m) b
  have hB := young (fun m => b m * iw m) a
  have ca := cs a iw
  have cb := cs b iw
  calc ∑' k, maj a b k ^ 2
      ≤ ∑' k, (2 * (2 * (∑' m, (a m * iw m) * b (k - m))) ^ 2
          + 2 * (2 * (∑' m, (b m * iw m) * a (k - m))) ^ 2) :=
        ENNReal.tsum_le_tsum (fun k => (pow_le_pow_left₀ zero_le (maj_le a b k) 2).trans (sq_add_le _ _))
    _ = 8 * ∑' k, (∑' m, (a m * iw m) * b (k - m)) ^ 2
          + 8 * ∑' k, (∑' m, (b m * iw m) * a (k - m)) ^ 2 := by
        rw [ENNReal.tsum_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1 <;> (congr 1; ext k; ring)
    _ ≤ 8 * ((∑' m, a m * iw m) ^ 2 * ∑' k, b k ^ 2) + 8 * ((∑' m, b m * iw m) ^ 2 * ∑' k, a k ^ 2) := by
        gcongr
    _ ≤ 8 * (((∑' k, a k ^ 2) * (∑' k, iw k ^ 2)) * ∑' k, b k ^ 2)
          + 8 * (((∑' k, b k ^ 2) * (∑' k, iw k ^ 2)) * ∑' k, a k ^ 2) := by
        gcongr
    _ = _ := by ring

noncomputable def th (m n : G) : ℂ := Complex.exp (((m.1 * n.2 : ℤ) : ℝ) * Complex.I)

noncomputable def cr (m n : G) : ℝ := w (m + n) / (w m * w n)

noncomputable def term (x y : G → ℂ) (k m : G) : ℂ :=
  th m (k - m) * (cr m (k - m) : ℂ) * (x m * y (k - m))

noncomputable def pf (x y : G → ℂ) (k : G) : ℂ := ∑' m, term x y k m

lemma cr_nonneg (m n : G) : 0 ≤ cr m n := by
  unfold cr; have := w_ge (m + n); have := w_ge m; have := w_ge n; positivity

lemma enorm_term (x y : G → ℂ) (k m : G) :
    ‖term x y k m‖ₑ = ‖x m‖ₑ * ‖y (k - m)‖ₑ * cE m (k - m) := by
  unfold term
  rw [enorm_mul, enorm_mul, enorm_mul]
  have h1 : ‖th m (k - m)‖ₑ = 1 := by
    unfold th
    rw [← ofReal_norm, Complex.norm_exp_ofReal_mul_I]; simp
  have h2 : ‖(cr m (k - m) : ℂ)‖ₑ = cE m (k - m) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cr_nonneg _ _)]
    rfl
  rw [h1, h2]; ring

lemma enorm_pf_le (x y : G → ℂ) (k : G) :
    ‖pf x y k‖ₑ ≤ maj (fun m => ‖x m‖ₑ) (fun m => ‖y m‖ₑ) k := by
  unfold pf maj
  refine enorm_tsum_le_tsum_enorm.trans (le_of_eq ?_)
  congr 1; ext m; exact enorm_term x y k m


noncomputable abbrev X := lp (fun _ : G => ℂ) 2

lemma enorm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ((‖z‖₊ ^ 2 : NNReal) : ℝ≥0∞) := by
  rw [enorm_eq_nnnorm]; push_cast; rfl

lemma lp_enorm (x : X) : ∑' k, ‖x k‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp x
  have hs := (lp.memℓp x).summable hp
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 hs
  rw [h1, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs]
  congr 1; ext k
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma memℓp_of_enorm (f : G → ℂ) (h : ∑' k, ‖f k‖ₑ ^ 2 ≠ ∞) : Memℓp f 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  simp only [enorm_sq] at h
  have := ENNReal.tsum_coe_ne_top_iff_summable.1 h
  have := NNReal.summable_coe.2 this
  simpa using this


noncomputable def Wc : ℝ := ∑' k, 1 / w k ^ 2

lemma Wc_nonneg : 0 ≤ Wc := tsum_nonneg (fun k => by have := w_ge k; positivity)

lemma iw_sum : ∑' k, iw k ^ 2 = ENNReal.ofReal Wc := by
  unfold Wc iw
  rw [ENNReal.ofReal_tsum_of_nonneg (fun k => by have := w_ge k; positivity) summable_w]
  congr 1; ext k
  rw [← ENNReal.ofReal_pow (by have := w_ge k; positivity), one_div_pow]

lemma pf_bound (x y : X) : ∑' k, ‖pf x y k‖ₑ ^ 2 ≤
    ENNReal.ofReal (16 * Wc * ‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  refine (ENNReal.tsum_le_tsum (fun k => pow_le_pow_left₀ zero_le (enorm_pf_le x y k) 2)).trans ?_
  refine (maj_sq _ _).trans (le_of_eq ?_)
  rw [iw_sum, lp_enorm, lp_enorm, ENNReal.ofReal_mul (by have := Wc_nonneg; positivity),
    ENNReal.ofReal_mul (by have := Wc_nonneg; positivity), ENNReal.ofReal_mul (by norm_num)]
  simp

lemma pf_ne_top (x y : X) : ∑' k, ‖pf x y k‖ₑ ^ 2 ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (pf_bound x y)

lemma term_summable (x y : X) (k : G) : Summable (term x y k) := by
  apply Summable.of_norm
  rw [← tsum_enorm_ne_top_iff_summable_norm]
  have h : (∑' m, ‖term x y k m‖ₑ) = maj (fun m => ‖x m‖ₑ) (fun m => ‖y m‖ₑ) k := by
    unfold maj; congr 1; ext m; exact enorm_term x y k m
  rw [h]
  intro htop
  have h1 := (ENNReal.le_tsum k).trans (maj_sq (fun m => ‖x m‖ₑ) (fun m => ‖y m‖ₑ))
  rw [htop, iw_sum, lp_enorm, lp_enorm] at h1
  simp at h1
  exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top)
    (ENNReal.pow_ne_top enorm_ne_top)) (ENNReal.pow_ne_top enorm_ne_top)) h1

noncomputable def mulFun (x y : X) : X := ⟨pf x y, memℓp_of_enorm _ (pf_ne_top x y)⟩

lemma mulFun_norm (x y : X) : ‖mulFun x y‖ ≤ (4 * Real.sqrt Wc) * ‖x‖ * ‖y‖ := by
  have h := pf_bound x y
  have e : ∑' k, ‖pf x y k‖ₑ ^ 2 = ENNReal.ofReal (‖mulFun x y‖ ^ 2) := lp_enorm (mulFun x y)
  rw [e, ENNReal.ofReal_le_ofReal_iff (by have := Wc_nonneg; positivity)] at h
  have hc : 0 ≤ (4 * Real.sqrt Wc) * ‖x‖ * ‖y‖ := by positivity
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) hc (two_ne_zero)).1 (h.trans (le_of_eq ?_))
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Wc_nonneg]; ring


lemma mulFun_apply (x y : X) (k : G) : (mulFun x y) k = pf x y k := rfl

lemma mulFun_add_left (x x' y : X) : mulFun (x + x') y = mulFun x y + mulFun x' y := by
  ext k
  rw [lp.coeFn_add, Pi.add_apply, mulFun_apply, mulFun_apply, mulFun_apply]
  unfold pf
  rw [← Summable.tsum_add (term_summable x y k) (term_summable x' y k)]
  congr 1; ext m; unfold term; rw [lp.coeFn_add]; simp only [Pi.add_apply]; ring

lemma mulFun_add_right (x y y' : X) : mulFun x (y + y') = mulFun x y + mulFun x y' := by
  ext k
  rw [lp.coeFn_add, Pi.add_apply, mulFun_apply, mulFun_apply, mulFun_apply]
  unfold pf
  rw [← Summable.tsum_add (term_summable x y k) (term_summable x y' k)]
  congr 1; ext m; unfold term; rw [lp.coeFn_add]; simp only [Pi.add_apply]; ring

lemma mulFun_smul_left (c : ℂ) (x y : X) : mulFun (c • x) y = c • mulFun x y := by
  ext k
  rw [lp.coeFn_smul, Pi.smul_apply, mulFun_apply, mulFun_apply]
  unfold pf
  rw [smul_eq_mul, ← tsum_mul_left]
  congr 1; ext m; unfold term; rw [lp.coeFn_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma mulFun_smul_right (c : ℂ) (x y : X) : mulFun x (c • y) = c • mulFun x y := by
  ext k
  rw [lp.coeFn_smul, Pi.smul_apply, mulFun_apply, mulFun_apply]
  unfold pf
  rw [smul_eq_mul, ← tsum_mul_left]
  congr 1; ext m; unfold term; rw [lp.coeFn_smul]; simp only [Pi.smul_apply, smul_eq_mul]; ring

noncomputable def mulL : X →L[ℂ] X →L[ℂ] X :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ mulFun mulFun_add_left mulFun_smul_left mulFun_add_right mulFun_smul_right)
    (4 * Real.sqrt Wc) (fun x y => mulFun_norm x y)

lemma mulL_apply (x y : X) : mulL x y = mulFun x y := rfl


lemma ext_single {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (T S : X →L[ℂ] F)
    (h : ∀ i a, T (lp.single 2 i a) = S (lp.single 2 i a)) : T = S := by
  ext f
  have hs := lp.hasSum_single (p := 2) (by norm_num) f
  exact (hs.mapL T).unique (by simpa [h] using hs.mapL S)

lemma mul_single_left (m : G) (a : ℂ) (y : X) (k : G) :
    mulL (lp.single 2 m a) y k = th m (k - m) * (cr m (k - m) : ℂ) * (a * y (k - m)) := by
  rw [mulL_apply, mulFun_apply]
  unfold pf
  rw [tsum_eq_single m]
  · unfold term; rw [lp.single_apply_self]
  · intro j hj; unfold term
    have h0 : (lp.single 2 m a : X) j = 0 := lp.single_apply_ne (E := fun _ : G => ℂ) 2 m a hj
    rw [h0]; ring

lemma mul_single (m n : G) (a b : ℂ) :
    mulL (lp.single 2 m a) (lp.single 2 n b) = lp.single 2 (m + n) (th m n * (cr m n : ℂ) * (a * b)) := by
  ext k
  rw [mul_single_left]
  by_cases hk : k = m + n
  · subst hk; simp [lp.single_apply_self]
  · have h0 : (lp.single 2 (m + n) (th m n * (cr m n : ℂ) * (a * b)) : X) k = 0 :=
      lp.single_apply_ne (E := fun _ : G => ℂ) 2 _ _ hk
    have h1 : (lp.single 2 n b : X) (k - m) = 0 :=
      lp.single_apply_ne (E := fun _ : G => ℂ) 2 n b (by intro h; apply hk; rw [← h]; abel)
    rw [h0, h1]; ring


lemma w_pos (k : G) : 0 < w k := lt_of_lt_of_le zero_lt_one (w_ge k)

lemma th_cocycle (m n p : G) : th m n * th (m + n) p = th m (n + p) * th n p := by
  unfold th
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

lemma cr_cocycle (m n p : G) : cr m n * cr (m + n) p = cr m (n + p) * cr n p := by
  unfold cr
  have := w_pos m; have := w_pos n; have := w_pos p; have := w_pos (m + n); have := w_pos (n + p)
  rw [show m + n + p = m + (n + p) by abel]
  field_simp

lemma assoc_single (m n p : G) (a b c : ℂ) :
    mulL (mulL (lp.single 2 m a) (lp.single 2 n b)) (lp.single 2 p c) =
      mulL (lp.single 2 m a) (mulL (lp.single 2 n b) (lp.single 2 p c)) := by
  rw [mul_single, mul_single, mul_single, mul_single, add_assoc]
  congr 1
  have h1 := th_cocycle m n p
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (cr_cocycle m n p)
  push_cast at h2
  linear_combination (a * b * c * cr m n * cr (m + n) p) * h1 + (th m (n + p) * th n p * a * b * c) * h2

lemma assoc (x y z : X) : mulL (mulL x y) z = mulL x (mulL y z) := by
  have key : (mulL.flip z).comp (mulL.flip y) = mulL.flip (mulL y z) := by
    refine ext_single _ _ (fun m a => ?_)
    change mulL (mulL (lp.single 2 m a) y) z = mulL (lp.single 2 m a) (mulL y z)
    have k2 : (mulL.flip z).comp (mulL (lp.single 2 m a)) = (mulL (lp.single 2 m a)).comp (mulL.flip z) := by
      refine ext_single _ _ (fun n b => ?_)
      change mulL (mulL (lp.single 2 m a) (lp.single 2 n b)) z =
        mulL (lp.single 2 m a) (mulL (lp.single 2 n b) z)
      have k3 : mulL (mulL (lp.single 2 m a) (lp.single 2 n b)) =
          (mulL (lp.single 2 m a)).comp (mulL (lp.single 2 n b)) :=
        ext_single _ _ (fun p c => assoc_single m n p a b c)
      exact congrArg (fun T : X →L[ℂ] X => T z) k3
    exact congrArg (fun T : X →L[ℂ] X => T y) k2
  exact congrArg (fun T : X →L[ℂ] X => T x) key


lemma wc_ne (k : G) : (w k : ℂ) ≠ 0 := by exact_mod_cast (w_pos k).ne'

lemma th_zero_left (n : G) : th 0 n = 1 := by unfold th; simp
lemma th_zero_right (n : G) : th n 0 = 1 := by unfold th; simp

noncomputable def e1 : X := lp.single 2 0 (w 0 : ℂ)

lemma one_mulL : mulL e1 = ContinuousLinearMap.id ℂ X := by
  refine ext_single _ _ (fun m a => ?_)
  unfold e1
  rw [mul_single, zero_add, th_zero_left]
  simp only [ContinuousLinearMap.id_apply]
  congr 1
  unfold cr
  have := wc_ne m; have := wc_ne (0 : G)
  rw [zero_add]; push_cast; field_simp

lemma mulL_one (x : X) : mulL x e1 = x := by
  have h : mulL.flip e1 = ContinuousLinearMap.id ℂ X := by
    refine ext_single _ _ (fun m a => ?_)
    change mulL (lp.single 2 m a) e1 = lp.single 2 m a
    unfold e1
    rw [mul_single, add_zero, th_zero_right]
    congr 1
    unfold cr
    have := wc_ne m; have := wc_ne (0 : G)
    rw [add_zero]; push_cast; field_simp
  exact congrArg (fun T : X →L[ℂ] X => T x) h

lemma inv_single (m : G) (hm : th m (-m) = 1) (hm' : th (-m) m = 1) :
    mulL (lp.single 2 m 1) (lp.single 2 (-m) ((w m * w (-m) : ℝ) : ℂ)) = e1 ∧
    mulL (lp.single 2 (-m) ((w m * w (-m) : ℝ) : ℂ)) (lp.single 2 m 1) = e1 := by
  have := wc_ne m; have := wc_ne (-m); have := wc_ne (0 : G)
  constructor
  · rw [mul_single, hm, add_neg_cancel]; unfold e1; congr 1; unfold cr
    rw [add_neg_cancel]; push_cast; field_simp
  · rw [mul_single, hm', neg_add_cancel]; unfold e1; congr 1; unfold cr
    rw [neg_add_cancel]; push_cast; field_simp

lemma hl (n : ℕ) (hn : 0 < n) : Complex.exp Complex.I ^ n ≠ 1 := by
  rw [← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
  rintro ⟨k, hk⟩
  have h2 : (n : ℝ) = k * (2 * Real.pi) := by
    have := congrArg Complex.im hk
    simpa using this
  have hk0 : (k : ℝ) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h2; have : (0 : ℝ) < n := by exact_mod_cast hn
    linarith
  apply irrational_pi
  refine ⟨(n : ℚ) / (2 * k), ?_⟩
  push_cast
  field_simp
  linarith

lemma rel : mulL (lp.single 2 ((1, 0) : G) 1) (lp.single 2 ((0, 1) : G) 1) =
    Complex.exp Complex.I • mulL (lp.single 2 ((0, 1) : G) 1) (lp.single 2 ((1, 0) : G) 1) := by
  rw [mul_single, mul_single, ← lp.single_smul]
  have e : ((1, 0) : G) + (0, 1) = (0, 1) + (1, 0) := by abel
  rw [e]
  congr 1
  unfold th cr
  rw [e]
  simp [mul_comm]

lemma nontriv : Nontrivial X := by
  refine ⟨⟨lp.single 2 (0 : G) 1, 0, fun h => ?_⟩⟩
  have := congrArg (fun f : X => (f : G → ℂ) 0) h
  simp [lp.single_apply_self] at this

noncomputable def S0 : HAlg X where
  mul := mulL
  e := e1
  assoc := assoc
  one_mul := fun x => by rw [one_mulL]; rfl
  mul_one := mulL_one
  u := lp.single 2 ((1, 0) : G) 1
  v := lp.single 2 ((0, 1) : G) 1
  u' := lp.single 2 (-((1, 0) : G)) ((w (1, 0) * w (-((1, 0) : G)) : ℝ) : ℂ)
  v' := lp.single 2 (-((0, 1) : G)) ((w (0, 1) * w (-((0, 1) : G)) : ℝ) : ℂ)
  hu := (inv_single _ (by unfold th; simp) (by unfold th; simp)).1
  hu' := (inv_single _ (by unfold th; simp) (by unfold th; simp)).2
  hv := (inv_single _ (by unfold th; simp) (by unfold th; simp)).1
  hv' := (inv_single _ (by unfold th; simp) (by unfold th; simp)).2
  l := Complex.exp Complex.I
  hl := hl
  rel := rel


theorem concrete : ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X)
    (_ : CompleteSpace X), Nontrivial X ∧ Nonempty (HAlg X) :=
  ⟨X, inferInstance, inferInstance, inferInstance, nontriv, ⟨S0⟩⟩

end H392059

theorem OMA.solution : type_of% @OMA.S_mo_392059.main := by
  obtain ⟨X, i1, i2, i3, i4, ⟨S⟩⟩ := H392059.concrete
  exact S.main
