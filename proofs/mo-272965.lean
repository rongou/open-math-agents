import OMAStatements.S_mo_272965

namespace MaxTensorInductiveProof

open OMA.S_mo_272965
open scoped TensorProduct Topology CStarAlgebra

universe u

private theorem denseRange_stages {A : ℕ → Type u} {X : Type u} [TopologicalSpace X]
    (f : ∀ n, A n → X) (hd : Dense (⋃ n, Set.range (f n))) :
    DenseRange (fun p : Σ n, A n => f p.1 p.2) := by
  change Dense (Set.range (fun p : Σ n, A n => f p.1 p.2))
  refine Dense.mono ?_ hd
  intro x hx
  obtain ⟨n, a, ha⟩ := Set.mem_iUnion.mp hx
  exact ⟨⟨n, a⟩, ha⟩

private theorem compatible_advance {A : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (A n)]
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) {X : Type u}
    (f : ∀ n, A n → X) (hf : ∀ n x, f (n + 1) (φ n x) = f n x)
    (n : ℕ) (a : A n) (k : ℕ) :
    f (n + k) (advance φ n k a) = f n a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change f ((n + k) + 1) (φ (n + k) (advance φ n k a)) = f n a
    exact (hf (n + k) _).trans ih

section Stage

variable {A T : ℕ → Type u} {B L V : Type u}
    [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (T n)]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra V]

private theorem advance_tensor
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1))
    (stageTensor : ∀ n, MaxTensorProduct (A n) B (T n))
    (ψ : ∀ n, T n →⋆ₙₐ[ℂ] T (n + 1))
    (hψ : ∀ n a b, ψ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + 1)).includeTensor (φ n a ⊗ₜ[ℂ] b))
    (n : ℕ) (a : A n) (b : B) (k : ℕ) :
    advance ψ n k ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + k)).includeTensor (advance φ n k a ⊗ₜ[ℂ] b) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change ψ (n + k) (advance ψ n k ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))) =
      (stageTensor ((n + k) + 1)).includeTensor (φ (n + k) (advance φ n k a) ⊗ₜ[ℂ] b)
    rw [ih, hψ]

private theorem stage_bound
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) (ι : ∀ n, A n →⋆ₙₐ[ℂ] L)
    (hL : IsInductiveLimit φ ι)
    (stageTensor : ∀ n, MaxTensorProduct (A n) B (T n))
    (ψ : ∀ n, T n →⋆ₙₐ[ℂ] T (n + 1))
    (hψ : ∀ n a b, ψ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + 1)).includeTensor (φ n a ⊗ₜ[ℂ] b))
    (κ : ∀ n, T n →⋆ₙₐ[ℂ] V) (hV : IsInductiveLimit ψ κ)
    (n : ℕ) (a : A n) (b : B) :
    ‖κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))‖ ≤ ‖ι n a‖ * ‖b‖ := by
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds
    (Filter.Tendsto.mul_const ‖b‖ (hL.norm_limit n a)) ?_
  intro k
  let z := (stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)
  change ‖κ n z‖ ≤ ‖advance φ n k a‖ * ‖b‖
  calc
    ‖κ n z‖ = ‖κ (n + k) (advance ψ n k z)‖ :=
      congrArg (fun x : V => ‖x‖)
        (compatible_advance ψ (fun j x => κ j x) hV.compatible n z k).symm
    _ ≤ ‖advance ψ n k z‖ := NonUnitalStarAlgHom.norm_apply_le (κ (n + k)) _
    _ = ‖advance φ n k a‖ * ‖b‖ := by
      change ‖advance ψ n k ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))‖ = _
      rw [advance_tensor φ stageTensor ψ hψ, (stageTensor (n + k)).cross_norm]

end Stage

private theorem tensor_hom_of_pair {L B V : Type u}
    [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra V]
    (F : L →L[ℂ] B →L[ℂ] V)
    (hmul : ∀ a c b d, F (a * c) (b * d) = F a b * F c d)
    (hstar : ∀ a b, F (star a) (star b) = star (F a b)) :
    ∃ f : (L ⊗[ℂ] B) →⋆ₙₐ[ℂ] V, ∀ a b, f (a ⊗ₜ[ℂ] b) = F a b := by
  let pair : L →ₗ[ℂ] B →ₗ[ℂ] V :=
    (ContinuousLinearMap.coeLM ℂ : (B →L[ℂ] V) →ₗ[ℂ] B →ₗ[ℂ] V).comp F.toLinearMap
  let g : (L ⊗[ℂ] B) →ₗ[ℂ] V := TensorProduct.lift pair
  have hg (a : L) (b : B) : g (a ⊗ₜ[ℂ] b) = F a b := rfl
  have hg_mul (x y : L ⊗[ℂ] B) : g (x * y) = g x * g y := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [zero_mul, map_zero]
    | tmul a b =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [mul_zero, map_zero]
      | tmul c d => simpa only [Algebra.TensorProduct.tmul_mul_tmul, hg] using hmul a c b d
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  have hg_star (x : L ⊗[ℂ] B) : g (star x) = star (g x) := by
    induction x using TensorProduct.induction_on with
    | zero => simp only [star_zero, map_zero]
    | tmul a b => simpa only [TensorProduct.star_tmul, hg] using hstar a b
    | add x y hx hy => simp only [star_add, map_add, hx, hy]
  refine ⟨{ toFun := g
            map_zero' := g.map_zero
            map_add' := g.map_add
            map_smul' := g.map_smul
            map_mul' := hg_mul
            map_star' := hg_star }, ?_⟩
  exact hg

private theorem reverse_tensor_map
    {A T : ℕ → Type u} {B L V : Type u}
    [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (T n)]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra L] [NonUnitalCStarAlgebra V]
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) (ι : ∀ n, A n →⋆ₙₐ[ℂ] L)
    (hL : IsInductiveLimit φ ι)
    (stageTensor : ∀ n, MaxTensorProduct (A n) B (T n))
    (ψ : ∀ n, T n →⋆ₙₐ[ℂ] T (n + 1))
    (hψ : ∀ n a b, ψ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + 1)).includeTensor (φ n a ⊗ₜ[ℂ] b))
    (κ : ∀ n, T n →⋆ₙₐ[ℂ] V) (hV : IsInductiveLimit ψ κ) :
    ∃ f : (L ⊗[ℂ] B) →⋆ₙₐ[ℂ] V,
      ∀ n a b, f (ι n a ⊗ₜ[ℂ] b) = κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) := by
  let value (n : ℕ) (a : A n) (b : B) := κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))
  have hbound (n : ℕ) (a : A n) (b : B) : ‖value n a b‖ ≤ ‖ι n a‖ * ‖b‖ :=
    stage_bound φ ι hL stageTensor ψ hψ κ hV n a b
  let algebraic (n : ℕ) : A n →ₗ[ℂ] B →ₗ[ℂ] V :=
    (TensorProduct.mk ℂ (A n) B).compr₂
      ((κ n).comp (stageTensor n).includeTensor : (A n ⊗[ℂ] B) →ₗ[ℂ] V)
  let stage (n : ℕ) : A n →L[ℂ] B →L[ℂ] V :=
    (algebraic n).mkContinuous₂ 1 (by
      intro a b
      change ‖value n a b‖ ≤ 1 * ‖a‖ * ‖b‖
      rw [one_mul]
      exact (hbound n a b).trans
        (mul_le_mul_of_nonneg_right (NonUnitalStarAlgHom.norm_apply_le (ι n) a) (norm_nonneg b)))
  have stage_apply (n : ℕ) (a : A n) (b : B) : stage n a b = value n a b := rfl
  have stage_norm (n : ℕ) (a : A n) : ‖stage n a‖ ≤ ‖ι n a‖ := by
    refine (stage n a).opNorm_le_bound (norm_nonneg _) (fun b => ?_)
    rw [stage_apply]
    exact hbound n a b
  have stage_succ (n : ℕ) (a : A n) : stage (n + 1) (φ n a) = stage n a := by
    apply ContinuousLinearMap.ext
    intro b
    simp only [stage_apply, value, ← hψ n a b, hV.compatible]
  have move (n m : ℕ) (hnm : n ≤ m) (a : A n) :
      ∃ c : A m, ι m c = ι n a ∧ stage m c = stage n a := by
    refine Nat.le_induction (m := n)
      (P := fun j _ => ∃ c : A j, ι j c = ι n a ∧ stage j c = stage n a) ?_ ?_ m hnm
    · exact ⟨a, rfl, rfl⟩
    · intro j _ ih
      obtain ⟨c, hc, hc'⟩ := ih
      exact ⟨φ j c, (hL.compatible j c).trans hc, (stage_succ j c).trans hc'⟩
  have stage_eq (n m : ℕ) (a : A n) (c : A m) (h : ι n a = ι m c) :
      stage n a = stage m c := by
    obtain ⟨a', ha, ha'⟩ := move n (max n m) (le_max_left n m) a
    obtain ⟨c', hc, hc'⟩ := move m (max n m) (le_max_right n m) c
    have hz : stage (max n m) (a' - c') = 0 := by
      apply norm_le_zero_iff.mp
      simpa only [map_sub, ha, hc, h, sub_self, norm_zero] using stage_norm (max n m) (a' - c')
    rw [map_sub] at hz
    exact ha'.symm.trans ((sub_eq_zero.mp hz).trans hc')
  let S : Submodule ℂ L :=
    { carrier := { x | ∃ n, ∃ a : A n, ι n a = x }
      zero_mem' := ⟨0, 0, map_zero (ι 0)⟩
      add_mem' := by
        rintro x y ⟨n, a, ha⟩ ⟨m, c, hc⟩
        obtain ⟨a', h₁, _⟩ := move n (max n m) (le_max_left n m) a
        obtain ⟨c', h₂, _⟩ := move m (max n m) (le_max_right n m) c
        exact ⟨max n m, a' + c', by rw [map_add, h₁, h₂, ha, hc]⟩
      smul_mem' := by
        rintro r x ⟨n, a, ha⟩
        exact ⟨n, r • a, by rw [LinearMapClass.map_smul (ι n), ha]⟩ }
  have hS : DenseRange S.subtype := by
    change Dense (Set.range (S.subtype : S → L))
    refine Dense.mono ?_ hL.dense
    intro x hx
    obtain ⟨n, a, ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨x, ⟨n, a, ha⟩⟩, rfl⟩
  have hasRep (x : S) : ∃ p : Σ n, A n, ι p.1 p.2 = (x : L) := by
    obtain ⟨n, a, ha⟩ := x.property
    exact ⟨⟨n, a⟩, ha⟩
  let rep (x : S) := Classical.choose (hasRep x)
  have rep_eq (x : S) : ι (rep x).1 (rep x).2 = (x : L) :=
    Classical.choose_spec (hasRep x)
  let onUnion (x : S) := stage (rep x).1 (rep x).2
  have onUnion_eq (x : S) (n : ℕ) (a : A n) (ha : ι n a = (x : L)) :
      onUnion x = stage n a :=
    stage_eq (rep x).1 n (rep x).2 a ((rep_eq x).trans ha.symm)
  let G₀ : S →ₗ[ℂ] B →L[ℂ] V :=
    { toFun := onUnion
      map_add' := by
        intro x y
        obtain ⟨n, a, ha⟩ := x.property
        obtain ⟨m, c, hc⟩ := y.property
        let j := max n m
        obtain ⟨a', h₁, _⟩ := move n j (le_max_left n m) a
        obtain ⟨c', h₂, _⟩ := move m j (le_max_right n m) c
        have hsum : ι j (a' + c') = ((x + y : S) : L) := by
          change ι j (a' + c') = (x : L) + (y : L)
          rw [map_add, h₁, h₂, ha, hc]
        change onUnion (x + y) = onUnion x + onUnion y
        rw [onUnion_eq _ j _ hsum, onUnion_eq x j a' (h₁.trans ha),
          onUnion_eq y j c' (h₂.trans hc), map_add]
      map_smul' := by
        intro r x
        obtain ⟨n, a, ha⟩ := x.property
        have hsmul : ι n (r • a) = ((r • x : S) : L) := by
          change ι n (r • a) = r • (x : L)
          rw [LinearMapClass.map_smul (ι n), ha]
        change onUnion (r • x) = r • onUnion x
        rw [onUnion_eq _ n _ hsmul, onUnion_eq x n a ha, (stage n).map_smul] }
  have hG₀ (x : S) : ‖G₀ x‖ ≤ 1 * ‖S.subtype x‖ := by
    change ‖stage (rep x).1 (rep x).2‖ ≤ 1 * ‖(x : L)‖
    simpa only [rep_eq x, one_mul] using stage_norm (rep x).1 (rep x).2
  let G := G₀.extendOfNorm S.subtype
  have hG (n : ℕ) (a : A n) (b : B) : G (ι n a) b = value n a b := by
    let x : S := ⟨ι n a, ⟨n, a, rfl⟩⟩
    have hx : G (ι n a) = G₀ x :=
      LinearMap.extendOfNorm_eq (f := G₀) (e := S.subtype) hS ⟨1, hG₀⟩ x
    rw [hx]
    change onUnion x b = value n a b
    rw [onUnion_eq x n a rfl, stage_apply]
  have hcont (b : B) : Continuous (fun a : L => G a b) :=
    (ContinuousLinearMap.apply ℂ V b).continuous.comp G.continuous
  have hd := denseRange_stages (fun n a => ι n a) hL.dense
  have hmul (a c : L) (b d : B) : G (a * c) (b * d) = G a b * G c d := by
    refine hd.induction_on₂ (p := fun x y => G (x * y) (b * d) = G x b * G y d) ?_ ?_ a c
    · exact isClosed_eq ((hcont (b * d)).comp (continuous_fst.mul continuous_snd))
        (((hcont b).comp continuous_fst).mul ((hcont d).comp continuous_snd))
    · rintro ⟨n, x⟩ ⟨m, y⟩
      change G (ι n x * ι m y) (b * d) = G (ι n x) b * G (ι m y) d
      let j := max n m
      obtain ⟨x', hx, _⟩ := move n j (le_max_left n m) x
      obtain ⟨y', hy, _⟩ := move m j (le_max_right n m) y
      rw [← hx, ← hy, ← map_mul (ι j) x' y']
      simp only [hG, value, ← map_mul (κ j), ← map_mul (stageTensor j).includeTensor,
        Algebra.TensorProduct.tmul_mul_tmul]
  have hstar (a : L) (b : B) : G (star a) (star b) = star (G a b) := by
    refine hd.induction_on (p := fun x => G (star x) (star b) = star (G x b)) a ?_ ?_
    · exact isClosed_eq ((hcont (star b)).comp continuous_star) ((hcont b).star)
    · rintro ⟨n, x⟩
      change G (star (ι n x)) (star b) = star (G (ι n x) b)
      rw [← map_star (ι n) x]
      simp only [hG, value, ← map_star (κ n), ← map_star (stageTensor n).includeTensor,
        TensorProduct.star_tmul]
  obtain ⟨f, hf⟩ := tensor_hom_of_pair G hmul hstar
  exact ⟨f, fun n a b => (hf (ι n a) b).trans (hG n a b)⟩

theorem main_proof : ∀ {A T : ℕ → Type u} {B L U V : Type u}
    [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (T n)]
    [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra L]
    [NonUnitalCStarAlgebra U] [NonUnitalCStarAlgebra V]
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] A (n + 1)) (ι : ∀ n, A n →⋆ₙₐ[ℂ] L)
    (hL : IsInductiveLimit φ ι)
    (stageTensor : ∀ n, MaxTensorProduct (A n) B (T n))
    (limitTensor : MaxTensorProduct L B U)
    (ψ : ∀ n, T n →⋆ₙₐ[ℂ] T (n + 1))
    (hψ : ∀ n a b, ψ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b)) =
      (stageTensor (n + 1)).includeTensor (φ n a ⊗ₜ[ℂ] b))
    (κ : ∀ n, T n →⋆ₙₐ[ℂ] V) (hV : IsInductiveLimit ψ κ)
    (comparison : V →⋆ₙₐ[ℂ] U)
    (hComparison : ∀ n a b, comparison (κ n ((stageTensor n).includeTensor (a ⊗ₜ[ℂ] b))) =
      limitTensor.includeTensor (ι n a ⊗ₜ[ℂ] b)),
    Function.Injective comparison := by
  intro A T B L U V _ _ _ _ _ _ φ ι hL stageTensor limitTensor ψ hψ κ hV comparison hComparison
  obtain ⟨f, hf⟩ := reverse_tensor_map φ ι hL stageTensor ψ hψ κ hV
  let liftStage (n : ℕ) : (A n ⊗[ℂ] B) →ₗ[ℂ] (L ⊗[ℂ] B) :=
    TensorProduct.map (ι n : A n →ₗ[ℂ] L) (LinearMap.id : B →ₗ[ℂ] B)
  have hLift (n : ℕ) (a : A n) (b : B) :
      liftStage n (a ⊗ₜ[ℂ] b) = ι n a ⊗ₜ[ℂ] b :=
    TensorProduct.map_tmul _ _ a b
  have hAlgebraic (n : ℕ) (z : A n ⊗[ℂ] B) :
      f (liftStage n z) = κ n ((stageTensor n).includeTensor z) ∧
        comparison (κ n ((stageTensor n).includeTensor z)) =
          limitTensor.includeTensor (liftStage n z) := by
    induction z using TensorProduct.induction_on with
    | zero => constructor <;> simp only [map_zero]
    | tmul a b =>
      rw [hLift]
      exact ⟨hf n a b, hComparison n a b⟩
    | add x y hx hy => constructor <;> simp only [map_add, hx.1, hx.2, hy.1, hy.2]
  have hκ (n : ℕ) : Continuous (κ n : T n → V) := map_continuous (κ n)
  have hcomparison : Continuous (comparison : V → U) := map_continuous comparison
  have hStage (n : ℕ) (z : T n) : ‖κ n z‖ ≤ ‖comparison (κ n z)‖ := by
    refine (stageTensor n).dense.induction_on
      (p := fun x => ‖κ n x‖ ≤ ‖comparison (κ n x)‖) z ?_ ?_
    · exact isClosed_le (hκ n).norm (hcomparison.comp (hκ n)).norm
    · intro z'
      have h := limitTensor.maximal V f (liftStage n z')
      rw [(hAlgebraic n z').1, ← (hAlgebraic n z').2] at h
      exact h
  have hAll (x : V) : ‖x‖ ≤ ‖comparison x‖ := by
    refine (denseRange_stages (fun n z => κ n z) hV.dense).induction_on
      (p := fun y => ‖y‖ ≤ ‖comparison y‖) x ?_ ?_
    · exact isClosed_le continuous_norm hcomparison.norm
    · rintro ⟨n, z⟩
      exact hStage n z
  intro x y hxy
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  simpa only [map_sub, hxy, sub_self, norm_zero] using hAll (x - y)

end MaxTensorInductiveProof

theorem OMA.solution : type_of% @OMA.S_mo_272965.main := MaxTensorInductiveProof.main_proof
