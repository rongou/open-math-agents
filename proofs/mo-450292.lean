import OMAStatements.S_mo_450292

open OMA.S_mo_450292
open scoped TensorProduct

namespace OMA.P_mo_450292

variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
variable (H : BialgebraR R M)

abbrev A (f : M →ₗ[R] M) := (gsDiff1 H f).1
abbrev B (f : M →ₗ[R] M) := (gsDiff1 H f).2
abbrev F (f : M →ₗ[R] M) : (M ⊗[R] M) →ₗ[R] (M ⊗[R] M) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id f

theorem a_eval (f : M →ₗ[R] M) (x y : M) :
    A H f x y = f (H.mul x y) - H.mul x (f y) - H.mul (f x) y := rfl

theorem b_eval (f : M →ₗ[R] M) (x : M) :
    B H f x = F f (H.comul x) - H.comul (f x) := rfl

theorem tensor_eval (m n : M →ₗ[R] M →ₗ[R] M) (a b c d : M) :
    tensorMul m n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = m a c ⊗ₜ[R] n b d := rfl

theorem tensor_zero (m : M →ₗ[R] M →ₗ[R] M) (u v : M ⊗[R] M) :
    tensorMul m 0 u v = 0 ∧ tensorMul 0 m u v = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp [hu, hw]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp [hv, hw]
    | tmul c d => simp [tensor_eval]

theorem tensor_gauge (f : M →ₗ[R] M) (u v : M ⊗[R] M) :
    F f (tensorMul H.mul H.mul u v) =
      tensorMul H.mul H.mul u (F f v) + tensorMul H.mul H.mul (F f u) v +
      tensorMul (A H f) H.mul u v + tensorMul H.mul (A H f) u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]; abel
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]; abel
    | tmul c d =>
      simp only [F, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add, tensor_eval, a_eval, TensorProduct.sub_tmul, TensorProduct.tmul_sub]
      abel

abbrev G (f : M →ₗ[R] M) :
    (M ⊗[R] (M ⊗[R] M)) →ₗ[R] (M ⊗[R] (M ⊗[R] M)) :=
  TensorProduct.map f LinearMap.id + TensorProduct.map LinearMap.id (F f)

theorem coal_gauge (f : M →ₗ[R] M) (u : M ⊗[R] M) :
    (TensorProduct.assoc R M M M
      (TensorProduct.map H.comul LinearMap.id (F f u) +
        TensorProduct.map (B H f) LinearMap.id u) =
      G f (TensorProduct.assoc R M M M (TensorProduct.map H.comul LinearMap.id u))) ∧
    (TensorProduct.map LinearMap.id H.comul (F f u) +
        TensorProduct.map LinearMap.id (B H f) u =
      G f (TensorProduct.map LinearMap.id H.comul u)) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, ← hu.1, ← hv.1, ← hu.2, ← hv.2]; constructor <;> abel
  | tmul a b =>
    have h (w : M ⊗[R] M) :
        (TensorProduct.assoc R M M M) (F f w ⊗ₜ[R] b + w ⊗ₜ[R] f b) =
          G f ((TensorProduct.assoc R M M M) (w ⊗ₜ[R] b)) := by
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add u v hu hv =>
        simp only [map_add, TensorProduct.add_tmul, ← hu, ← hv]
        abel
      | tmul c d =>
        simp [F, G, TensorProduct.add_tmul, TensorProduct.tmul_add, add_assoc]
    constructor
    · simp only [TensorProduct.map_tmul, LinearMap.id_apply]
      rw [← h]
      congr 1
      simp only [F, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add, b_eval, TensorProduct.add_tmul, TensorProduct.sub_tmul]
      abel
    · simp only [G, F, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        map_add, b_eval, TensorProduct.tmul_add, TensorProduct.tmul_sub]
      abel

theorem square_zero (f : M →ₗ[R] M) : gsDiff2 H (gsDiff1 H f) = 0 := by
  refine Prod.ext (LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_)
    (Prod.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_) (LinearMap.ext fun x => ?_))
  · change H.mul x (A H f y z) - A H f (H.mul x y) z + A H f x (H.mul y z) -
      H.mul (A H f x y) z = 0
    simp only [a_eval, map_add, map_sub, LinearMap.sub_apply, H.mul_assoc]
    abel
  · change H.comul (A H f x y) + B H f (H.mul x y) -
        tensorMul H.mul H.mul (H.comul x) (B H f y) -
        tensorMul H.mul H.mul (B H f x) (H.comul y) -
        tensorMul (A H f) H.mul (H.comul x) (H.comul y) -
        tensorMul H.mul (A H f) (H.comul x) (H.comul y) = 0
    simp only [a_eval, b_eval, map_sub, LinearMap.sub_apply]
    rw [H.bialg_compat x y, tensor_gauge, H.bialg_compat x (f y), H.bialg_compat (f x) y]
    abel
  · change (TensorProduct.assoc R M M M)
      (TensorProduct.map H.comul LinearMap.id (B H f x) +
        TensorProduct.map (B H f) LinearMap.id (H.comul x)) -
      (TensorProduct.map LinearMap.id H.comul (B H f x) +
        TensorProduct.map LinearMap.id (B H f) (H.comul x)) = 0
    let e := TensorProduct.assoc R M M M
    have h₁ := (coal_gauge H f (H.comul x)).1
    have h₂ := (coal_gauge H f (H.comul x)).2
    simp only [b_eval, map_sub, map_add]
    simp only [map_add, H.comul_coassoc] at h₁
    simp only [H.comul_coassoc]
    calc
      _ = (e (TensorProduct.map H.comul LinearMap.id (F f (H.comul x))) +
          e (TensorProduct.map (B H f) LinearMap.id (H.comul x))) -
          (TensorProduct.map LinearMap.id H.comul (F f (H.comul x)) +
          TensorProduct.map LinearMap.id (B H f) (H.comul x)) := by abel
      _ = 0 := by rw [h₁, h₂, sub_self]

abbrev C2 (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :=
  (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))

abbrev C3 (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] :=
  (M →ₗ[R] M →ₗ[R] M →ₗ[R] M) ×
  (M →ₗ[R] M →ₗ[R] (M ⊗[R] M)) × (M →ₗ[R] (M ⊗[R] (M ⊗[R] M)))

theorem deformation (μ : M →ₗ[R] M →ₗ[R] M) (Δ : M →ₗ[R] (M ⊗[R] M)) :
    IsFirstOrderBialgDef H μ Δ ↔ (μ, Δ) ∈ LinearMap.ker (gsDiff2 H) := by
  rw [LinearMap.mem_ker]
  constructor
  · rintro ⟨ha, hc, hm⟩
    refine Prod.ext (LinearMap.ext fun x => LinearMap.ext fun y => LinearMap.ext fun z => ?_)
      (Prod.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_) (LinearMap.ext fun x => ?_))
    · have h := congrArg Prod.snd (ha (x, 0) (y, 0) (z, 0))
      simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero, map_add, LinearMap.add_apply] at h
      have h' := sub_eq_zero.mpr h.symm
      change H.mul x (μ y z) - μ (H.mul x y) z + μ x (H.mul y z) - H.mul (μ x y) z = 0
      convert h' using 1 <;> abel
    · have h := congrArg Prod.snd (hm (x, 0) (y, 0))
      simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero] at h
      change H.comul (μ x y) + Δ (H.mul x y) -
          tensorMul H.mul H.mul (H.comul x) (Δ y) -
          tensorMul H.mul H.mul (Δ x) (H.comul y) -
          tensorMul μ H.mul (H.comul x) (H.comul y) -
          tensorMul H.mul μ (H.comul x) (H.comul y) = 0
      convert sub_eq_zero.mpr h using 1 <;> abel
    · have h := congrArg Prod.snd (hc (x, 0))
      simp only [map_zero, zero_add] at h
      exact sub_eq_zero.mpr h
  · intro h
    have ha (x y z : M) :
        H.mul x (μ y z) - μ (H.mul x y) z + μ x (H.mul y z) - H.mul (μ x y) z = 0 :=
      congrArg (fun p : C3 R M => p.1 x y z) h
    have hm (x y : M) :
        H.comul (μ x y) + Δ (H.mul x y) -
          tensorMul H.mul H.mul (H.comul x) (Δ y) -
          tensorMul H.mul H.mul (Δ x) (H.comul y) -
          tensorMul μ H.mul (H.comul x) (H.comul y) -
          tensorMul H.mul μ (H.comul x) (H.comul y) = 0 :=
      congrArg (fun p : C3 R M => p.2.1 x y) h
    have hc (x : M) :
        (TensorProduct.assoc R M M M)
          (TensorProduct.map H.comul LinearMap.id (Δ x) +
            TensorProduct.map Δ LinearMap.id (H.comul x)) -
          (TensorProduct.map LinearMap.id H.comul (Δ x) +
            TensorProduct.map LinearMap.id Δ (H.comul x)) = 0 :=
      congrArg (fun p : C3 R M => p.2.2 x) h
    refine ⟨fun x y z => Prod.ext (H.mul_assoc _ _ _) ?_,
      fun x => Prod.ext (H.comul_coassoc _) ?_, fun x y => Prod.ext (H.bialg_compat _ _) ?_⟩
    · apply sub_eq_zero.mp
      dsimp only
      simp only [map_add, LinearMap.add_apply, H.mul_assoc]
      calc
        _ = -(H.mul x.1 (μ y.1 z.1) - μ (H.mul x.1 y.1) z.1 +
          μ x.1 (H.mul y.1 z.1) - H.mul (μ x.1 y.1) z.1) := by abel
        _ = 0 := by rw [ha, neg_zero]
    · apply sub_eq_zero.mp
      dsimp only
      simp only [map_add, H.comul_coassoc] at hc ⊢
      convert hc x.1 using 1 <;> abel
    · apply sub_eq_zero.mp
      dsimp only
      simp only [map_add, LinearMap.add_apply, H.bialg_compat]
      convert hm x.1 y.1 using 1 <;> abel

theorem gauge
    (d d' : (M →ₗ[R] M →ₗ[R] M) × (M →ₗ[R] (M ⊗[R] M))) :
    AreGaugeEquiv H d d' ↔ d' - d ∈ LinearMap.range (gsDiff1 H) := by
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, hm, hc⟩
    refine ⟨f, Prod.ext (LinearMap.ext fun x => LinearMap.ext fun y => ?_)
      (LinearMap.ext fun x => ?_)⟩
    · have h := congrArg Prod.snd (hm (x, 0) (y, 0))
      simp only [map_zero, LinearMap.zero_apply, zero_add, add_zero] at h
      apply sub_eq_zero.mp
      change (A H f x y) - (d'.1 x y - d.1 x y) = 0
      rw [a_eval]
      convert sub_eq_zero.mpr h using 1 <;> abel
    · have h := congrArg Prod.snd (hc (x, 0))
      simp only [map_zero, zero_add] at h
      apply sub_eq_zero.mp
      change (B H f x) - (d'.2 x - d.2 x) = 0
      simp only [b_eval, F, LinearMap.add_apply]
      convert sub_eq_zero.mpr h using 1 <;> abel
  · rintro ⟨f, hf⟩
    have hm (x y : M) : A H f x y = d'.1 x y - d.1 x y :=
      congrArg (fun p : C2 R M => p.1 x y) hf
    have hc (x : M) : B H f x = d'.2 x - d.2 x :=
      congrArg (fun p : C2 R M => p.2 x) hf
    refine ⟨f, fun x y => Prod.ext rfl ?_, fun x => Prod.ext rfl ?_⟩
    · apply sub_eq_zero.mp
      dsimp only
      simp only [map_add, LinearMap.add_apply]
      have h := sub_eq_zero.mpr (hm x.1 y.1)
      rw [a_eval] at h
      convert h using 1 <;> abel
    · apply sub_eq_zero.mp
      dsimp only
      simp only [map_add]
      have h := sub_eq_zero.mpr (hc x.1)
      simp only [b_eval, F, LinearMap.add_apply] at h
      convert h using 1 <;> abel

theorem witness (R : Type) [CommRing R] [Nontrivial R] :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (H : BialgebraR R M)
      (Δ : M →ₗ[R] (M ⊗[R] M)), IsFirstOrderBialgDef H 0 Δ ∧ ¬ AreGaugeEquiv H (0, 0) (0, Δ) := by
  let H : BialgebraR R R := ⟨0, by simp, 0, by simp, by simp⟩
  let Δ := TensorProduct.mk R R R (1 : R)
  refine ⟨R, inferInstance, inferInstance, H, Δ, ?_, ?_⟩
  · refine ⟨fun x y z => ?_, fun x => ?_, fun x y => ?_⟩
    · simp [H]
    · simp [H, TensorProduct.map_zero_left, TensorProduct.map_zero_right]
    · simp [H, (tensor_zero 0 _ _).1]
  · rintro ⟨f, _, h⟩
    have h' := congrArg Prod.snd (h (1, 0))
    simp [H] at h'
    change (0 : R ⊗[R] R) = 1 ⊗ₜ[R] 1 at h'
    have := congrArg (TensorProduct.lid R R) h'
    simp at this

end OMA.P_mo_450292

open OMA.P_mo_450292

theorem OMA.solution : type_of% @OMA.S_mo_450292.main := by
  refine ⟨fun R M _ _ _ H f => square_zero H f, fun R M _ _ _ H μ Δ => deformation H μ Δ,
    fun R M _ _ _ H d d' => gauge H d d', ?_, fun R _ _ => witness R⟩
  intro R M _ _ _ H d d'
  rw [gauge H, Subtype.ext_iff]
  change Submodule.Quotient.mk d.1 = Submodule.Quotient.mk d'.1 ↔ _
  rw [eq_comm, Submodule.Quotient.eq]
