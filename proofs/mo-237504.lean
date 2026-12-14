import OMAStatements.S_mo_237504
import Mathlib

open OMA.S_mo_237504
open scoped InnerProductSpace
open Filter Topology

universe u

namespace Cex

abbrev I : Type u := ULift.{u} (Fin 2)
abbrev V : Type u := EuclideanSpace ℂ I.{u}
noncomputable abbrev HV : HilbertSpace.{u} := ⟨V.{u}, inferInstance, inferInstance, inferInstance⟩
abbrev W : Type u := lp (fun _ : ℕ => V.{u}) 2
noncomputable abbrev HW : HilbertSpace.{u} := ⟨W.{u}, inferInstance, inferInstance, inferInstance⟩

def i0 : I.{u} := ⟨0⟩
def i1 : I.{u} := ⟨1⟩

lemma h01 : (i0 : I.{u}) ≠ i1 := by
  intro h
  have := congrArg ULift.down h
  simp [i0, i1] at this

lemma h10 : (i1 : I.{u}) ≠ i0 := h01.symm

lemma hk (k : I.{u}) : k = i0 ∨ k = i1 := by
  obtain ⟨k⟩ := k
  fin_cases k
  · exact Or.inl rfl
  · exact Or.inr rfl

noncomputable def e (i : I.{u}) : V.{u} := WithLp.toLp 2 (Pi.single i 1)

noncomputable def op (i j : I.{u}) : V.{u} →L[ℂ] V.{u} :=
  (EuclideanSpace.proj j : V.{u} →L[ℂ] ℂ).smulRight (e i)

lemma op_apply (i j k : I.{u}) (v : V.{u}) : (op i j v) k = if k = i then v j else 0 := by
  change v j * (Pi.single i (1 : ℂ) : I.{u} → ℂ) k = _
  rw [Pi.single_apply]
  split_ifs <;> simp

lemma inner_e (i : I.{u}) (v : V.{u}) : ⟪e i, v⟫_ℂ = v i := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i]
  · simp [e]
  · intro b _ hb
    simp [e, hb]
  · simp

noncomputable abbrev N : V.{u} →L[ℂ] V.{u} := op i0 i1
noncomputable abbrev M : V.{u} →L[ℂ] V.{u} := op i1 i0
noncomputable def U : V.{u} →L[ℂ] V.{u} := 1 - (2 : ℂ) • op i1 i1

lemma U_apply (v : V.{u}) (k : I.{u}) :
    (U v) k = v k - 2 * (if k = i1 then v i1 else 0) := by
  rw [← op_apply]
  rfl

lemma NN : (N : V.{u} →L[ℂ] V.{u}) * N = 0 := by
  ext v k
  change (N (N v)) k = 0
  simp [op_apply, h10]

lemma UU : (U : V.{u} →L[ℂ] V.{u}) * U = 1 := by
  ext v k
  change (U (U v)) k = v k
  rcases hk k with h | h <;> subst h <;> simp [U_apply, h01] <;> ring

lemma UNU : (U : V.{u} →L[ℂ] V.{u}) * N * U = -N := by
  ext v k
  change (U (N (U v))) k = -((N v) k)
  rcases hk k with h | h <;> subst h <;> simp [U_apply, op_apply, h01, h10] <;> ring

lemma NMN (v : V.{u}) : N (M (N v)) = N v := by
  ext k
  simp [op_apply]

lemma U_norm (v : V.{u}) : ‖U v‖ = ‖v‖ := by
  have hs : ∀ k : I.{u}, ‖(U v) k‖ = ‖v k‖ := by
    intro k
    rcases hk k with h | h
    · subst h
      simp [U_apply, h01]
    · subst h
      have : (U v) i1 = -(v i1) := by
        rw [U_apply, if_pos rfl]; ring
      rw [this, norm_neg]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [hs]

lemma mul_form (a b c d : ℂ) :
    (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) * (c • 1 + d • N)
      = (a * c) • 1 + (a * d + b * c) • N := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, NN,
    smul_zero, add_zero, smul_smul]
  module

lemma alg_form (r : ℂ) :
    algebraMap ℂ (V.{u} →L[ℂ] V.{u}) r = r • (1 : V.{u} →L[ℂ] V.{u}) + (0 : ℂ) • N := by
  rw [Algebra.algebraMap_eq_smul_one]
  module

noncomputable def A : Subalgebra ℂ (Operators HV.{u}) where
  carrier := {T | ∃ a b : ℂ, T = a • (1 : V.{u} →L[ℂ] V.{u}) + b • N}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c, a * d + b * c, mul_form a b c d⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by module⟩
  algebraMap_mem' := by
    intro r
    exact ⟨r, 0, alg_form r⟩

noncomputable def n : A.{u} := ⟨N, 0, 1, by simp⟩

lemma coef (a b : ℂ) :
    ⟪e i0, (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) (e i0)⟫_ℂ = a ∧
    ⟪e i0, (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) (e i1)⟫_ℂ = b ∧
    ⟪e i1, (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) (e i0)⟫_ℂ = 0 ∧
    ⟪e i1, (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) (e i1)⟫_ℂ = a := by
  have h : ∀ i j : I.{u}, ⟪e i, (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) (e j)⟫_ℂ
      = a * (e j) i + b * (N (e j)) i := by
    intro i j
    rw [inner_e]
    rfl
  have he : ∀ i j : I.{u}, (e j) i = if i = j then 1 else 0 := by
    intro i j
    change (Pi.single j (1 : ℂ) : I.{u} → ℂ) i = _
    rw [Pi.single_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;> simp [op_apply, he, h01, h10]

lemma coef_cont (H : HilbertSpace.{u}) (x y : H) :
    @Continuous (Operators H) ℂ (ultraweak H) _ (fun T => ⟪x, T y⟫_ℂ) := by
  letI := ultraweak H
  have hs : ∀ z : H, Summable (fun k : ℕ => ‖(Pi.single 0 z : ℕ → H) k‖ ^ 2) := by
    intro z
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk'
    have : k ≠ 0 := by simpa using hk'
    simp [this]
  have h1 : Continuous (fun (T : Operators H)
      (p : {p : (ℕ → H) × (ℕ → H) //
        Summable (fun k => ‖p.1 k‖ ^ 2) ∧ Summable (fun k => ‖p.2 k‖ ^ 2)}) =>
      ∑' k, ⟪p.val.1 k, T (p.val.2 k)⟫_ℂ) := continuous_induced_dom
  have h2 := (continuous_apply
    (⟨(Pi.single 0 x, Pi.single 0 y), hs x, hs y⟩ :
      {p : (ℕ → H) × (ℕ → H) //
        Summable (fun k => ‖p.1 k‖ ^ 2) ∧ Summable (fun k => ‖p.2 k‖ ^ 2)})).comp h1
  refine h2.congr fun T => ?_
  change ∑' k : ℕ, ⟪(Pi.single 0 x : ℕ → H) k, T ((Pi.single 0 y : ℕ → H) k)⟫_ℂ = ⟪x, T y⟫_ℂ
  rw [tsum_eq_single 0]
  · simp
  · intro k hk'
    simp [hk']

lemma closedA : @IsClosed (Operators HV.{u}) (ultraweak HV) (A.{u} : Set (Operators HV.{u})) := by
  letI := ultraweak HV.{u}
  have hset : (A.{u} : Set (Operators HV.{u})) =
      {T | ⟪e i1, T (e i0)⟫_ℂ = 0} ∩ {T | ⟪e i0, T (e i0)⟫_ℂ = ⟪e i1, T (e i1)⟫_ℂ} := by
    ext T
    constructor
    · rintro ⟨a, b, rfl⟩
      obtain ⟨c1, _, c3, c4⟩ := coef.{u} a b
      exact ⟨c3, c1.trans c4.symm⟩
    · rintro ⟨h1, h2⟩
      change ⟪e i1, T (e i0)⟫_ℂ = 0 at h1
      change ⟪e i0, T (e i0)⟫_ℂ = ⟪e i1, T (e i1)⟫_ℂ at h2
      rw [inner_e] at h1
      rw [inner_e, inner_e] at h2
      refine ⟨(T (e i0)) i0, (T (e i1)) i0, ?_⟩
      have hv : ∀ v : V.{u}, v = v i0 • e i0 + v i1 • e i1 := by
        intro v
        ext k
        change v k = v i0 * (Pi.single i0 (1 : ℂ) : I.{u} → ℂ) k
          + v i1 * (Pi.single i1 (1 : ℂ) : I.{u} → ℂ) k
        rcases hk k with h | h <;> subst h <;> simp [h01, h10]
      refine ContinuousLinearMap.ext fun v => ?_
      change T v = (T (e i0)) i0 • v + (T (e i1)) i0 • N v
      have hT : T v = v i0 • T (e i0) + v i1 • T (e i1) := by
        conv_lhs => rw [hv v]
        rw [map_add, map_smul, map_smul]
      rw [hT]
      ext k
      change v i0 * (T (e i0)) k + v i1 * (T (e i1)) k
        = (T (e i0)) i0 * v k + (T (e i1)) i0 * (N v) k
      rcases hk k with h | h
      · subst h
        rw [op_apply, if_pos rfl]
        ring
      · subst h
        rw [op_apply, if_neg h10, h1, ← h2]
        ring
  rw [hset]
  exact (isClosed_eq (coef_cont HV _ _) continuous_const).inter
    (isClosed_eq (coef_cont HV _ _) (coef_cont HV _ _))

lemma summ_prod {ι : Type*} {E : Type*} [SeminormedAddCommGroup E] (x y : ι → E)
    (hx : Summable fun k => ‖x k‖ ^ 2) (hy : Summable fun k => ‖y k‖ ^ 2) :
    Summable fun k => ‖x k‖ * ‖y k‖ := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hx.add hy)
  nlinarith [sq_nonneg (‖x k‖ - ‖y k‖), norm_nonneg (x k), norm_nonneg (y k)]

lemma bound_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (x y : E) : ‖⟪x, T y⟫_ℂ‖ ≤ ‖T‖ * (‖x‖ * ‖y‖) := by
  calc ‖⟪x, T y⟫_ℂ‖ ≤ ‖x‖ * ‖T y‖ := norm_inner_le_norm _ _
    _ ≤ ‖x‖ * (‖T‖ * ‖y‖) := by gcongr; exact T.le_opNorm y
    _ = ‖T‖ * (‖x‖ * ‖y‖) := by ring

lemma summ_inner (L : HilbertSpace.{u}) (T : Operators L) (x y : ℕ → L)
    (hx : Summable fun k => ‖x k‖ ^ 2) (hy : Summable fun k => ‖y k‖ ^ 2) :
    Summable fun k => ⟪x k, T (y k)⟫_ℂ :=
  Summable.of_norm_bounded ((summ_prod x y hx hy).mul_left ‖T‖)
    (fun k => bound_inner T (x k) (y k))

lemma mkCover (L : HilbertSpace.{u}) (ρ : A.{u} →ₐ[ℂ] Operators L)
    (hiso : ∀ (m : ℕ) (X : Matrix (Fin m) (Fin m) A.{u}),
      ‖blockOperator L (fun i j => ρ (X i j))‖ =
        ‖blockOperator HV (fun i j => (X i j).val)‖) :
    ∃ C : WStarCover A.{u} L, ∀ a, (C.embed a).val = ρ a := by
  let S : StarSubalgebra ℂ (Operators L) := StarAlgebra.adjoin ℂ (Set.range ρ)
  let s : Set (Operators L) := Set.centralizer (S : Set (Operators L))
  have hs : s ∪ star s = s := by
    apply Set.union_eq_self_of_subset_right
    intro z hz
    rw [Set.mem_star] at hz
    intro g hg
    have := hz (star g) (star_mem (s := S) hg)
    have := congrArg star this
    simp only [star_mul, star_star] at this
    exact this.symm
  let T : StarSubalgebra ℂ (Operators L) := StarSubalgebra.centralizer ℂ s
  have h : (T : Set (Operators L)) = Set.centralizer s := by
    rw [StarSubalgebra.coe_centralizer, hs]
  let alg : VonNeumannAlgebra L :=
    { toStarSubalgebra := T
      centralizer_centralizer' := by
        change Set.centralizer (Set.centralizer (T : Set (Operators L)))
          = (T : Set (Operators L))
        rw [h, Set.centralizer_centralizer_centralizer] }
  have hmem : ∀ a, ρ a ∈ T := by
    intro a
    rw [← SetLike.mem_coe, h]
    exact Set.subset_centralizer_centralizer
      (StarAlgebra.subset_adjoin ℂ (Set.range ρ) ⟨a, rfl⟩)
  let emb : A.{u} →ₐ[ℂ] alg.toStarSubalgebra :=
    { toFun := fun a => ⟨ρ a, hmem a⟩
      map_one' := Subtype.ext (map_one ρ)
      map_mul' := fun a b => Subtype.ext (map_mul ρ a b)
      map_zero' := Subtype.ext (map_zero ρ)
      map_add' := fun a b => Subtype.ext (map_add ρ a b)
      commutes' := fun r => Subtype.ext (ρ.commutes r) }
  refine ⟨{ algebra := alg, embed := emb, normal := ?_,
            completelyIsometric := hiso, generates := h.symm }, fun a => rfl⟩
  letI := ultraweak HV.{u}
  letI := ultraweak L
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun p => ?_))
  have hc : ∀ x y : V.{u}, Continuous (fun a : A.{u} => ⟪x, a.val y⟫_ℂ) :=
    fun x y => (coef_cont HV x y).comp continuous_subtype_val
  have key : ∀ a : A.{u}, ρ a = ⟪e i0, a.val (e i0)⟫_ℂ • (1 : Operators L)
      + ⟪e i0, a.val (e i1)⟫_ℂ • ρ n := by
    intro a
    obtain ⟨α, β, hab⟩ := a.2
    have ha : a = α • (1 : A.{u}) + β • n := Subtype.ext hab
    obtain ⟨c1, c2, _, _⟩ := coef.{u} α β
    have d1 : ⟪e i0, a.val (e i0)⟫_ℂ = α := by rw [hab]; exact c1
    have d2 : ⟪e i0, a.val (e i1)⟫_ℂ = β := by rw [hab]; exact c2
    rw [d1, d2]
    conv_lhs => rw [ha]
    rw [map_add, map_smul, map_smul, map_one]
  have hf : Continuous (fun a : A.{u} =>
      ⟪e i0, a.val (e i0)⟫_ℂ * (∑' k, ⟪p.val.1 k, (1 : Operators L) (p.val.2 k)⟫_ℂ)
      + ⟪e i0, a.val (e i1)⟫_ℂ * (∑' k, ⟪p.val.1 k, (ρ n) (p.val.2 k)⟫_ℂ)) :=
    ((hc _ _).mul continuous_const).add ((hc _ _).mul continuous_const)
  refine hf.congr fun a => ?_
  change _ = ∑' k, ⟪p.val.1 k, (ρ a) (p.val.2 k)⟫_ℂ
  have s1 := summ_inner L 1 _ _ p.2.1 p.2.2
  have s2 := summ_inner L (ρ n) _ _ p.2.1 p.2.2
  rw [← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (s1.mul_left _) (s2.mul_left _)]
  refine tsum_congr fun k => ?_
  rw [key a]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    inner_add_right, inner_smul_right]

noncomputable def t (m : ℕ) : ℝ := 1 - 1 / ((m : ℝ) + 2)

lemma t_nonneg (m : ℕ) : 0 ≤ t m := by
  have : 1 / ((m : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  unfold t; linarith

lemma t_lt (m : ℕ) : t m < 1 := by
  have : 0 < 1 / ((m : ℝ) + 2) := by positivity
  unfold t; linarith

lemma t_tendsto : Tendsto t atTop (𝓝 1) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 2)) atTop (𝓝 0) := by
    refine h.congr fun m => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    ring
  have h3 := h2.const_sub 1
  rw [sub_zero] at h3
  exact h3

noncomputable def c1 (s : ℝ) : ℂ := (((1 + s) / 2 : ℝ) : ℂ)
noncomputable def c2 (s : ℝ) : ℂ := (((1 - s) / 2 : ℝ) : ℂ)

noncomputable def P (s : ℝ) (T : V.{u} →L[ℂ] V.{u}) : V.{u} →L[ℂ] V.{u} :=
  c1 s • T + c2 s • (U * T * U)

lemma P_form (s : ℝ) (a b : ℂ) :
    P s (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) = a • 1 + ((s : ℂ) * b) • N := by
  have h : (U : V.{u} →L[ℂ] V.{u}) * (a • 1 + b • N) * U = a • 1 - b • N := by
    rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
      mul_one, UU, UNU, smul_neg, sub_eq_add_neg]
  unfold P c1 c2
  rw [h]
  push_cast
  module

lemma P_add (s : ℝ) (S T : V.{u} →L[ℂ] V.{u}) : P s (S + T) = P s S + P s T := by
  unfold P
  rw [mul_add, add_mul]
  module

lemma P_smul (s : ℝ) (r : ℂ) (T : V.{u} →L[ℂ] V.{u}) : P s (r • T) = r • P s T := by
  unfold P
  rw [mul_smul_comm, smul_mul_assoc, smul_add, smul_comm r (c1 s), smul_comm r (c2 s)]

lemma P_one (s : ℝ) : P s (1 : V.{u} →L[ℂ] V.{u}) = 1 := by
  unfold P c1 c2
  rw [mul_one, UU]
  push_cast
  module

lemma P_N (s : ℝ) : P s (N : V.{u} →L[ℂ] V.{u}) = (s : ℂ) • N := by
  unfold P c1 c2
  rw [UNU]
  push_cast
  module

lemma P_mul (s : ℝ) (S T : A.{u}) : P s (S.val * T.val) = P s S.val * P s T.val := by
  obtain ⟨a, b, hS⟩ := S.2
  obtain ⟨c, d, hT⟩ := T.2
  have hm : ∀ a b c d : ℂ, (a • (1 : V.{u} →L[ℂ] V.{u}) + b • N) * (c • 1 + d • N)
      = (a * c) • 1 + (a * d + b * c) • N := fun a b c d => mul_form a b c d
  rw [hS, hT]
  erw [hm, P_form, P_form, P_form, hm]
  congr 2
  ring

lemma c_norm (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖c1 s‖ = (1 + s) / 2 ∧ ‖c2 s‖ = (1 - s) / 2 := by
  unfold c1 c2
  rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    Real.norm_of_nonneg (by linarith)]
  exact ⟨rfl, rfl⟩

lemma P_le (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) (T : V.{u} →L[ℂ] V.{u}) : ‖P s T‖ ≤ ‖T‖ := by
  have hU : ‖U * T * U‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    change ‖U (T (U v))‖ ≤ ‖T‖ * ‖v‖
    rw [U_norm]
    exact (T.le_opNorm _).trans_eq (by rw [U_norm])
  obtain ⟨n1, n2⟩ := c_norm s h0 h1
  unfold P
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, n1, n2]
  have := mul_le_mul_of_nonneg_left hU (show 0 ≤ (1 - s) / 2 by linarith)
  linarith

lemma W_sq (f : W.{u}) : ‖f‖ ^ 2 = ∑' m, ‖f m‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simpa [Real.rpow_two] using h

lemma W_summ (f : W.{u}) : Summable fun m => ‖f m‖ ^ 2 := by
  have h := (lp.memℓp f).summable (by norm_num)
  simpa [Real.rpow_two] using h

lemma dg_mem (S : ℕ → V.{u} →L[ℂ] V.{u}) (C : ℝ) (hC : 0 ≤ C) (h : ∀ m, ‖S m‖ ≤ C)
    (f : W.{u}) : Memℓp (fun m => S m (f m)) 2 := by
  apply memℓp_gen
  have : Summable fun m => ‖S m (f m)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((W_summ f).mul_left (C ^ 2))
    rw [← mul_pow]
    gcongr
    exact (S m).le_of_opNorm_le (h m) _
  simpa [Real.rpow_two] using this

noncomputable def dg (S : ℕ → V.{u} →L[ℂ] V.{u}) (C : ℝ) (hC : 0 ≤ C) (h : ∀ m, ‖S m‖ ≤ C) :
    W.{u} →L[ℂ] W.{u} :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun m => S m (f m), dg_mem S C hC h f⟩
      map_add' := fun f g => by
        refine lp.ext (funext fun m => ?_)
        change S m (f m + g m) = S m (f m) + S m (g m)
        rw [map_add]
      map_smul' := fun r f => by
        refine lp.ext (funext fun m => ?_)
        change S m (r • f m) = r • S m (f m)
        rw [map_smul] }
    C (fun f => by
      have h2 : ∀ g : W.{u}, (∀ m, g m = S m (f m)) → ‖g‖ ≤ C * ‖f‖ := by
        intro g hg
        have hsq : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
          rw [mul_pow, W_sq g, W_sq f, ← tsum_mul_left]
          refine Summable.tsum_le_tsum (fun m => ?_) (W_summ g) ((W_summ f).mul_left _)
          rw [hg, ← mul_pow]
          gcongr
          exact (S m).le_of_opNorm_le (h m) _
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).1 hsq
      exact h2 _ (fun m => rfl))

noncomputable def D (T : A.{u}) : W.{u} →L[ℂ] W.{u} :=
  dg (fun m => P (t m) T.val) ‖(T.val : V.{u} →L[ℂ] V.{u})‖ (norm_nonneg _)
    (fun m => P_le _ (t_nonneg m) (t_lt m).le _)

lemma D_apply (T : A.{u}) (f : W.{u}) (m : ℕ) : (D T f) m = P (t m) T.val (f m) := rfl

noncomputable def ρ : A.{u} →ₐ[ℂ] Operators HW.{u} :=
  AlgHom.ofLinearMap
    { toFun := fun T => D T
      map_add' := fun S T => by
        refine ContinuousLinearMap.ext fun f => lp.ext (funext fun m => ?_)
        change P (t m) (S.val + T.val) (f m) = P (t m) S.val (f m) + P (t m) T.val (f m)
        erw [P_add]
        try rfl
      map_smul' := fun r T => by
        refine ContinuousLinearMap.ext fun f => lp.ext (funext fun m => ?_)
        change P (t m) (r • T.val) (f m) = r • P (t m) T.val (f m)
        erw [P_smul]
        try rfl }
    (by
      refine ContinuousLinearMap.ext fun f => lp.ext (funext fun m => ?_)
      change P (t m) (1 : V.{u} →L[ℂ] V.{u}) (f m) = f m
      rw [P_one]
      try rfl)
    (fun S T => by
      refine ContinuousLinearMap.ext fun f => lp.ext (funext fun m => ?_)
      change P (t m) (S.val * T.val) (f m) = P (t m) S.val (P (t m) T.val (f m))
      erw [P_mul]
      try rfl)

lemma block_apply (H : HilbertSpace.{u}) {k : ℕ} (X : Matrix (Fin k) (Fin k) (Operators H))
    (w : PiLp 2 (fun _ : Fin k => H)) (i : Fin k) :
    (blockOperator H X w) i = ∑ j, X i j (w j) := by
  simp [blockOperator]

lemma block_P (k : ℕ) (X : Matrix (Fin k) (Fin k) A.{u}) (s : ℝ)
    (w : PiLp 2 (fun _ : Fin k => V.{u})) :
    blockOperator HV (fun i j => P s (X i j).val) w
      = c1 s • blockOperator HV (fun i j => (X i j).val) w
        + c2 s • blockOperator HV (fun i j => U * (X i j).val * U) w := by
  refine PiLp.ext fun i => ?_
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
  erw [block_apply, block_apply, block_apply]
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  try rfl

lemma block_U (k : ℕ) (X : Matrix (Fin k) (Fin k) A.{u})
    (w : PiLp 2 (fun _ : Fin k => V.{u})) :
    ‖blockOperator HV (fun i j => U * (X i j).val * U) w‖
      ≤ ‖blockOperator HV (fun i j => (X i j).val)‖ * ‖w‖ := by
  let Uw : PiLp 2 (fun _ : Fin k => V.{u}) := WithLp.toLp 2 (fun j => U (w j))
  have hn : ∀ (x y : PiLp 2 (fun _ : Fin k => V.{u})), (∀ i, ‖x i‖ = ‖y i‖) → ‖x‖ = ‖y‖ := by
    intro x y h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2]
    simp only [h]
  have h1 : ‖Uw‖ = ‖w‖ := hn _ _ (fun i => U_norm (w i))
  have h2 : ‖blockOperator HV (fun i j => U * (X i j).val * U) w‖
      = ‖blockOperator HV (fun i j => (X i j).val) Uw‖ := by
    refine hn _ _ (fun i => ?_)
    erw [block_apply, block_apply]
    have : (∑ j, (U * (X i j).val * U : V.{u} →L[ℂ] V.{u}) (w j))
        = U (∑ j, ((X i j).val : V.{u} →L[ℂ] V.{u}) (U (w j))) := by
      rw [map_sum]
      try rfl
    exact (congrArg norm this).trans (U_norm _)
  rw [h2, ← h1]
  exact ContinuousLinearMap.le_opNorm _ _

lemma block_P_le (k : ℕ) (X : Matrix (Fin k) (Fin k) A.{u}) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (w : PiLp 2 (fun _ : Fin k => V.{u})) :
    ‖blockOperator HV (fun i j => P s (X i j).val) w‖
      ≤ ‖blockOperator HV (fun i j => (X i j).val)‖ * ‖w‖ := by
  obtain ⟨n1, n2⟩ := c_norm s h0 h1
  rw [block_P]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, n1, n2]
  have a1 := mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_opNorm (blockOperator HV (fun i j => (X i j).val)) w)
    (show 0 ≤ (1 + s) / 2 by linarith)
  have a2 := mul_le_mul_of_nonneg_left (block_U k X w) (show 0 ≤ (1 - s) / 2 by linarith)
  refine (add_le_add a1 a2).trans_eq ?_
  ring

lemma iso (k : ℕ) (X : Matrix (Fin k) (Fin k) A.{u}) :
    ‖blockOperator HW (fun i j => ρ (X i j))‖ =
      ‖blockOperator HV (fun i j => (X i j).val)‖ := by
  set B := blockOperator HV (fun i j => (X i j).val) with hB
  set Y := blockOperator HW (fun i j => ρ (X i j)) with hY
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    let v' : Fin k → W.{u} := fun j => v j
    let z : Fin k → W.{u} := fun i => Y v i
    have hz : ∀ i m, z i m = ∑ j, P (t m) (X i j).val (v' j m) := by
      intro i m
      have : z i = ∑ j, D (X i j) (v' j) := by
        change (Y v) i = _
        rw [hY]
        erw [block_apply]
        try rfl
      rw [this, lp.coeFn_sum, Finset.sum_apply]
      try rfl
    have hsq : ‖Y v‖ ^ 2 ≤ (‖B‖ * ‖v‖) ^ 2 := by
      have e1 : ‖Y v‖ ^ 2 = ∑' m, ∑ i, ‖z i m‖ ^ 2 := by
        rw [Summable.tsum_finsetSum (fun i _ => W_summ (z i))]
        refine (PiLp.norm_sq_eq_of_L2 _ _).trans ?_
        exact Finset.sum_congr rfl (fun i _ => W_sq (z i))
      have e2 : ‖v‖ ^ 2 = ∑' m, ∑ j, ‖v' j m‖ ^ 2 := by
        rw [Summable.tsum_finsetSum (fun j _ => W_summ (v' j))]
        refine (PiLp.norm_sq_eq_of_L2 _ _).trans ?_
        exact Finset.sum_congr rfl (fun j _ => W_sq (v' j))
      rw [mul_pow, e1, e2, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun m => ?_)
        (summable_sum (fun i _ => W_summ (z i)))
        ((summable_sum (fun j _ => W_summ (v' j))).mul_left _)
      let w : PiLp 2 (fun _ : Fin k => V.{u}) := WithLp.toLp 2 (fun j => v' j m)
      have h := block_P_le k X (t m) (t_nonneg m) (t_lt m).le w
      have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at h'
      refine le_trans (le_of_eq ?_) h'
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hz]
      erw [block_apply]
      try rfl
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hsq
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
    have step : ∀ m, ‖blockOperator HV (fun i j => P (t m) (X i j).val) w‖ ≤ ‖Y‖ * ‖w‖ := by
      intro m
      let v : PiLp 2 (fun _ : Fin k => W.{u}) :=
        WithLp.toLp 2 (fun j => lp.single 2 m (w j))
      let z := blockOperator HV (fun i j => P (t m) (X i j).val) w
      have hv : ‖v‖ = ‖w‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        change ‖(lp.single 2 m (w j) : W.{u})‖ ^ 2 = ‖w j‖ ^ 2
        rw [lp.norm_single (by norm_num)]
      have hYv : ∀ i, (Y v) i = (lp.single 2 m (z i) : W.{u}) := by
        intro i
        have e1 : (Y v) i = ∑ j, D (X i j) (lp.single 2 m (w j)) := by
          rw [hY]
          erw [block_apply]
          try rfl
        have e2 : z i = ∑ j, P (t m) (X i j).val (w j) := by
          change (blockOperator HV (fun i j => P (t m) (X i j).val) w) i = _
          erw [block_apply]
          try rfl
        rw [e1]
        refine lp.ext (funext fun l => ?_)
        rw [lp.coeFn_sum, Finset.sum_apply]
        simp only [D_apply]
        by_cases hl : l = m
        · subst hl
          simp only [lp.single_apply_self]
          exact e2.symm
        · simp [lp.single_apply, hl]
      have hz : ‖Y v‖ = ‖z‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hYv i, lp.norm_single (by norm_num)]
      change ‖z‖ ≤ _
      rw [← hz, ← hv]
      exact Y.le_opNorm v
    have lim : Tendsto (fun m => blockOperator HV (fun i j => P (t m) (X i j).val) w) atTop
        (𝓝 (B w)) := by
      have l1 : Tendsto (fun m => c1 (t m)) atTop (𝓝 1) := by
        have h : Tendsto (fun m => (1 + t m) / 2) atTop (𝓝 ((1 + 1) / 2)) :=
          (t_tendsto.const_add 1).div_const 2
        have h' := (Complex.continuous_ofReal.tendsto _).comp h
        have e : ((((1 + 1) / 2 : ℝ)) : ℂ) = 1 := by norm_num
        rw [e] at h'
        exact h'
      have l2 : Tendsto (fun m => c2 (t m)) atTop (𝓝 0) := by
        have h : Tendsto (fun m => (1 - t m) / 2) atTop (𝓝 ((1 - 1) / 2)) :=
          (t_tendsto.const_sub 1).div_const 2
        have h' := (Complex.continuous_ofReal.tendsto _).comp h
        have e : ((((1 - 1) / 2 : ℝ)) : ℂ) = 0 := by norm_num
        rw [e] at h'
        exact h'
      have h := (l1.smul_const (B w)).add
        (l2.smul_const (blockOperator HV (fun i j => U * (X i j).val * U) w))
      rw [one_smul, zero_smul, add_zero] at h
      refine h.congr fun m => ?_
      exact (block_P k X (t m) w).symm
    exact le_of_tendsto' lim.norm step

noncomputable def Q : V.{u} →L[ℂ] V.{u} := M * N

lemma Q_idem (v : V.{u}) : Q (Q v) = Q v := by
  change M (N (M (N v))) = M (N v)
  rw [NMN]

lemma adj_MN (x y : V.{u}) : ⟪M x, y⟫_ℂ = ⟪x, N y⟫_ℂ := by
  have h1 : M x = x i0 • e i1 := rfl
  have h2 : N y = y i1 • e i0 := rfl
  rw [h1, h2, inner_smul_left, inner_smul_right, inner_e, ← inner_conj_symm x (e i0), inner_e,
    mul_comm]

lemma star_N : star (N : V.{u} →L[ℂ] V.{u}) = M := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  exact adj_MN

lemma core (K : HilbertSpace.{u}) (E : WStarCover A.{u} K)
    (hE : ∀ (L : HilbertSpace.{u}) (C : WStarCover A.{u} L),
      ∃ q : C.algebra.toStarSubalgebra →⋆ₐ[ℂ] E.algebra.toStarSubalgebra,
        Function.Surjective q ∧
        @Continuous C.algebra.toStarSubalgebra E.algebra.toStarSubalgebra
          (TopologicalSpace.induced Subtype.val (ultraweak L))
          (TopologicalSpace.induced Subtype.val (ultraweak K)) q ∧
        ∀ a : A.{u}, q (C.embed a) = E.embed a) : False := by
  obtain ⟨C0, h0⟩ := mkCover HV.{u} A.{u}.val (fun _ _ => rfl)
  obtain ⟨C1, h1⟩ := mkCover HW.{u} ρ iso
  obtain ⟨q0, _, _, hq0⟩ := hE HV C0
  obtain ⟨q1, _, hcont, hq1⟩ := hE HW C1
  set y := E.embed n with hy
  set p := star y * y with hp
  have v0 : (C0.embed n).val = (N : V.{u} →L[ℂ] V.{u}) := h0 n
  have idem0 : (star (C0.embed n) * C0.embed n) * (star (C0.embed n) * C0.embed n)
      = star (C0.embed n) * C0.embed n := by
    apply Subtype.ext
    change (star (C0.embed n).val * (C0.embed n).val) * (star (C0.embed n).val * (C0.embed n).val)
      = star (C0.embed n).val * (C0.embed n).val
    rw [v0]
    erw [star_N]
    exact ContinuousLinearMap.ext fun v => Q_idem v
  have idem : IsIdempotentElem p := by
    have h := congrArg q0 idem0
    simp only [map_mul, map_star, hq0] at h
    exact h
  set x := C1.embed n with hx
  set p1 := star x * x with hp1
  have hqp : q1 p1 = p := by
    rw [hp1, map_mul, map_star, hx, hq1]
  have xval : ∀ (f : W.{u}) (m : ℕ), (x.val f) m = (t m : ℂ) • N (f m) := by
    intro f m
    have : x.val = D n := h1 n
    rw [this]
    change P (t m) (N : V.{u} →L[ℂ] V.{u}) (f m) = _
    rw [P_N]
    try rfl
  have tn : ∀ m, ‖(t m : ℂ)‖ ≤ 1 := by
    intro m
    rw [Complex.norm_real, Real.norm_of_nonneg (t_nonneg m)]
    exact (t_lt m).le
  have hMb : ∀ m, ‖(t m : ℂ) • (M : V.{u} →L[ℂ] V.{u})‖ ≤ ‖(M : V.{u} →L[ℂ] V.{u})‖ := by
    intro m
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (tn m)
  let Z : W.{u} →L[ℂ] W.{u} := dg (fun m => (t m : ℂ) • M) _ (norm_nonneg _) hMb
  have hstar : star (x.val : W.{u} →L[ℂ] W.{u}) = Z := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro f g
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun m => ?_
    have e1 : (Z f) m = (t m : ℂ) • M (f m) := rfl
    erw [xval g m]
    rw [e1, inner_smul_left, inner_smul_right, adj_MN, Complex.conj_ofReal]
  have p1val : ∀ (f : W.{u}) (m : ℕ), (p1.val f) m = ((t m : ℂ) ^ 2) • Q (f m) := by
    intro f m
    change ((star (x.val : W.{u} →L[ℂ] W.{u})) (x.val f)) m = _
    rw [hstar]
    change ((t m : ℂ) • M) ((x.val f) m) = _
    rw [xval]
    change (t m : ℂ) • M ((t m : ℂ) • N (f m)) = (t m : ℂ) ^ 2 • M (N (f m))
    rw [map_smul, smul_smul, sq]
  have powval : ∀ (k : ℕ) (f : W.{u}) (m : ℕ),
      ((p1 ^ (k + 1)).val f) m = (((t m : ℂ) ^ 2) ^ (k + 1)) • Q (f m) := by
    intro k
    induction k with
    | zero =>
      intro f m
      rw [zero_add, pow_one, pow_one]
      exact p1val f m
    | succ k ih =>
      intro f m
      rw [pow_succ p1 (k + 1)]
      change ((p1 ^ (k + 1)).val (p1.val f)) m = _
      rw [ih, p1val, map_smul, Q_idem, smul_smul, ← pow_succ]
  have scal : ∀ m, Tendsto (fun k : ℕ => ((t m : ℂ) ^ 2) ^ (k + 1)) atTop (𝓝 0) := by
    intro m
    have : ‖(t m : ℂ) ^ 2‖ < 1 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (t_nonneg m)]
      exact pow_lt_one₀ (t_nonneg m) (t_lt m) two_ne_zero
    exact (tendsto_pow_atTop_nhds_zero_of_norm_lt_one this).comp (tendsto_add_atTop_nat 1)
  have scal_le : ∀ (m k : ℕ), ‖((t m : ℂ) ^ 2) ^ (k + 1)‖ ≤ 1 := by
    intro m k
    rw [norm_pow, norm_pow]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (tn m))
  have opb : ∀ k : ℕ, ‖((p1 ^ (k + 1)).val : W.{u} →L[ℂ] W.{u})‖ ≤ ‖(Q : V.{u} →L[ℂ] V.{u})‖ := by
    intro k
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
    have hsq : ‖((p1 ^ (k + 1)).val : W.{u} →L[ℂ] W.{u}) f‖ ^ 2
        ≤ (‖(Q : V.{u} →L[ℂ] V.{u})‖ * ‖f‖) ^ 2 := by
      rw [mul_pow]
      refine (W_sq _).trans_le ?_
      rw [W_sq f, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun m => ?_) (W_summ _) ((W_summ f).mul_left _)
      erw [powval k f m]
      rw [← mul_pow]
      gcongr
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (scal_le m k)).trans
        (ContinuousLinearMap.le_opNorm _ _)
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 hsq
  have weak : ∀ a b : W.{u},
      Tendsto (fun k : ℕ => ⟪a, ((p1 ^ (k + 1)).val : W.{u} →L[ℂ] W.{u}) b⟫_ℂ) atTop (𝓝 0) := by
    intro a b
    have h : Tendsto (fun k : ℕ => ∑' m, ⟪a m, (((t m : ℂ) ^ 2) ^ (k + 1)) • Q (b m)⟫_ℂ) atTop
        (𝓝 (∑' _ : ℕ, (0 : ℂ))) := by
      refine tendsto_tsum_of_dominated_convergence
        (bound := fun m => ‖(Q : V.{u} →L[ℂ] V.{u})‖ * (‖a m‖ * ‖b m‖))
        ((summ_prod _ _ (W_summ a) (W_summ b)).mul_left _) (fun m => ?_)
        (Eventually.of_forall fun k m => ?_)
      · have := (scal m).mul_const ⟪a m, Q (b m)⟫_ℂ
        rw [zero_mul] at this
        refine this.congr fun k => ?_
        rw [inner_smul_right]
      · rw [inner_smul_right, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (scal_le m k)).trans
          (bound_inner _ _ _)
    rw [tsum_zero] at h
    refine h.congr fun k => ?_
    rw [lp.inner_eq_tsum]
    exact tsum_congr fun m => by rw [powval k b m]
  letI := ultraweak HW.{u}
  letI := ultraweak K
  have T1 : Tendsto (fun k : ℕ => p1 ^ (k + 1)) atTop
      (@nhds C1.algebra.toStarSubalgebra
        (TopologicalSpace.induced Subtype.val (ultraweak HW)) 0) := by
    rw [nhds_induced, tendsto_comap_iff, nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    intro s
    change Tendsto (fun k : ℕ => ∑' i, ⟪s.val.1 i,
        ((p1 ^ (k + 1)).val : W.{u} →L[ℂ] W.{u}) (s.val.2 i)⟫_ℂ) atTop
      (𝓝 (∑' i, ⟪s.val.1 i, (0 : W.{u} →L[ℂ] W.{u}) (s.val.2 i)⟫_ℂ))
    have z : (∑' i, ⟪s.val.1 i, (0 : W.{u} →L[ℂ] W.{u}) (s.val.2 i)⟫_ℂ)
        = ∑' _ : ℕ, (0 : ℂ) :=
      tsum_congr fun i => by rw [ContinuousLinearMap.zero_apply, inner_zero_right]
    rw [z]
    refine tendsto_tsum_of_dominated_convergence
      (bound := fun i => ‖(Q : V.{u} →L[ℂ] V.{u})‖ * (‖s.val.1 i‖ * ‖s.val.2 i‖))
      ((summ_prod _ _ s.2.1 s.2.2).mul_left _) (fun i => weak _ _)
      (Eventually.of_forall fun k i => ?_)
    exact (bound_inner _ _ _).trans (mul_le_mul_of_nonneg_right (opb k) (by positivity))
  have T2 := (@Continuous.tendsto _ _
    (TopologicalSpace.induced Subtype.val (ultraweak HW))
    (TopologicalSpace.induced Subtype.val (ultraweak K)) q1 hcont 0).comp T1
  have hconst : (q1 ∘ fun k : ℕ => p1 ^ (k + 1)) = fun _ => p := by
    funext k
    rw [Function.comp_apply, map_pow, hqp]
    exact idem.pow_succ_eq k
  rw [hconst, map_zero] at T2
  have T3 : Tendsto (fun _ : ℕ => (p.val : Operators K)) atTop (𝓝 (0 : Operators K)) := by
    rw [nhds_induced, tendsto_comap_iff] at T2
    exact T2
  have pz : ∀ a b : K, ⟪a, (p.val : Operators K) b⟫_ℂ = 0 := by
    intro a b
    have h := ((coef_cont K a b).tendsto (0 : Operators K)).comp T3
    have h' := tendsto_nhds_unique tendsto_const_nhds h
    have z : ⟪a, (0 : Operators K) b⟫_ℂ = 0 := by
      rw [ContinuousLinearMap.zero_apply]
      exact inner_zero_right a
    exact h'.trans z
  have yz : (y.val : Operators K) = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h := pz v v
    change ⟪v, (star (y.val : Operators K)) ((y.val : Operators K) v)⟫_ℂ = 0 at h
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_zero] at h
    exact h
  have hi : ‖blockOperator K (fun _ _ : Fin 1 => (E.embed n).val)‖
      = ‖blockOperator HV (fun _ _ : Fin 1 => (n.{u}).val)‖ :=
    E.completelyIsometric 1 (fun _ _ => n)
  have z1 : blockOperator K (fun _ _ : Fin 1 => (E.embed n).val) = 0 := by
    have hX : (fun _ _ : Fin 1 => (E.embed n).val)
        = (fun _ _ : Fin 1 => (0 : Operators K)) := by
      funext _ _
      exact yz
    rw [hX]
    refine ContinuousLinearMap.ext fun w => PiLp.ext fun i => ?_
    refine (block_apply K _ w i).trans ?_
    exact Finset.sum_eq_zero (fun _ _ => rfl)
  rw [z1, norm_zero] at hi
  have z2 := norm_eq_zero.1 hi.symm
  let w : PiLp 2 (fun _ : Fin 1 => V.{u}) := WithLp.toLp 2 (fun _ => e i1)
  have z3 : (blockOperator HV (fun _ _ : Fin 1 => (n.{u}).val) w) 0 = 0 := by
    rw [z2]
    try rfl
  erw [block_apply] at z3
  rw [Fin.sum_univ_one] at z3
  change N (e i1) = (0 : V.{u}) at z3
  have z4 := congrArg (fun v : V.{u} => v i0) z3
  change (N (e i1)) i0 = 0 at z4
  rw [op_apply, if_pos rfl] at z4
  have : (e (i1 : I.{u})) i1 = 1 := by
    change (Pi.single i1 (1 : ℂ) : I.{u} → ℂ) i1 = 1
    simp
  rw [this] at z4
  exact one_ne_zero z4

end Cex

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_237504.main) := by
  intro hmain
  obtain ⟨K, E, hE⟩ := hmain Cex.HV Cex.A Cex.closedA
  exact Cex.core K E hE
