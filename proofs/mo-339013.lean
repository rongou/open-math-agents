import OMAStatements.S_mo_339013

open scoped TensorProduct InnerProductSpace
open CategoryTheory

namespace OMA.Virasoro

open OMA.S_mo_339013

noncomputable section

private lemma desc_mem {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (v : V) (w : List ℕ) :
    descendant L v w ∈ cyclic L v :=
  Submodule.subset_span ⟨w, rfl⟩

private lemma cyclic_closed {V : Type} [AddCommGroup V] [Module ℂ V]
    (L : ℤ → Module.End ℂ V) (c h : ℝ) (v : V)
    (rel : ∀ m n x, L m (L n x) - L n (L m x) =
      ((m : ℂ) - (n : ℂ)) • L (m + n) x + (centralTerm m n * (c : ℂ)) • x)
    (kill : ∀ n : ℤ, 0 < n → L n v = 0) (energy : L 0 v = (h : ℂ) • v) :
    ∀ n x, x ∈ cyclic L v → L n x ∈ cyclic L v := by
  have neg (k : ℕ) (x : V) (hx : x ∈ cyclic L v) :
      L (-(k : ℤ) - 1) x ∈ cyclic L v := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨w, rfl⟩ := hy
        exact desc_mem L v (k :: w)
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
    | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx
  have gen (w : List ℕ) (n : ℤ) : L n (descendant L v w) ∈ cyclic L v := by
    induction w generalizing n with
    | nil =>
        change L n v ∈ cyclic L v
        rcases lt_trichotomy n 0 with hn | rfl | hn
        · have hk : -(((-n - 1).toNat : ℕ) : ℤ) - 1 = n := by omega
          rw [← hk]
          exact neg _ _ (desc_mem L v [])
        · rw [energy]
          exact Submodule.smul_mem _ _ (desc_mem L v [])
        · rw [kill n hn]
          exact Submodule.zero_mem _
    | cons k w ih =>
        let j : ℤ := -(k : ℤ) - 1
        change L n (L j (descendant L v w)) ∈ cyclic L v
        rw [sub_eq_iff_eq_add.mp (rel n j (descendant L v w))]
        exact Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (ih _))
            (Submodule.smul_mem _ _ (desc_mem L v w))) (neg k _ (ih n))
  intro n x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact gen w n
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

private lemma generated_induction (X : HighestWeightModule) {P : X.V → Prop}
    (gen : ∀ w, P (descendant X.L X.topVector w)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x + y))
    (smul : ∀ (a : ℂ) x, P x → P (a • x)) (x : X.V) : P x := by
  have hx : x ∈ cyclic X.L X.topVector := by rw [X.generated]; trivial
  exact Submodule.span_induction (fun _ ⟨w, hw⟩ => hw ▸ gen w) zero
    (fun x y _ _ => add x y) (fun a x _ => smul a x) hx

private lemma desc_map {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {L : ℤ → Module.End ℂ V}
    {K : ℤ → Module.End ℂ U} (f : V →ₗ[ℂ] U)
    (hf : ∀ n x, f (L n x) = K n (f x)) (v : V) (w : List ℕ) :
    f (descendant L v w) = descendant K (f v) w := by
  induction w with
  | nil => rfl
  | cons n w ih => simp only [descendant, hf, ih]

private lemma map_mem_cyclic {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {L : ℤ → Module.End ℂ V}
    {K : ℤ → Module.End ℂ U} (f : V →ₗ[ℂ] U)
    (hf : ∀ n x, f (L n x) = K n (f x)) {v : V} {u : U} {a : ℂ}
    (ht : f v = a • u) {x : V} (hx : x ∈ cyclic L v) :
    f x ∈ cyclic K u := by
  have hs (w : List ℕ) : descendant K (a • u) w = a • descendant K u w := by
    induction w with
    | nil => rfl
    | cons n w ih => simp only [descendant, ih, map_smul]
  induction hx using Submodule.span_induction with
  | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [desc_map f hf, ht, hs]
      exact Submodule.smul_mem _ _ (desc_mem K u w)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Submodule.add_mem _ hx hy
  | smul a x _ hx => simpa only [map_smul] using Submodule.smul_mem _ a hx

private lemma hom_ext {X Y : HighestWeightModule} {f g : X ⟶ Y}
    (h : f.linear X.topVector = g.linear X.topVector) : f = g := by
  have hh : f.linear = g.linear := by
    apply LinearMap.ext
    intro x
    apply generated_induction X (P := fun x => f.linear x = g.linear x)
    · intro w
      rw [desc_map f.linear f.modes, desc_map g.linear g.modes, h]
    · simp
    · intro x y hx hy
      simp only [map_add, hx, hy]
    · intro a x hx
      simp only [map_smul, hx]
  change Intertwiner X Y at f g
  cases f
  cases g
  cases hh
  rfl

private lemma inner_cons (X : HighestWeightModule) (n : ℕ) (w : List ℕ) :
    ⟪X.topVector, descendant X.L X.topVector (n :: w)⟫_ℂ = 0 := by
  rw [descendant, show -(n : ℤ) - 1 = -((n : ℤ) + 1) by ring, ← X.adjoint,
    X.positive_kills _ (by omega), inner_zero_left]

private def topCoeff (X : HighestWeightModule) (x : X.V) : ℂ :=
  ⟪X.topVector, x⟫_ℂ / ⟪X.topVector, X.topVector⟫_ℂ

private lemma topInner_ne (X : HighestWeightModule) :
    ⟪X.topVector, X.topVector⟫_ℂ ≠ 0 :=
  fun h => X.top_ne_zero (inner_self_eq_zero.mp h)

private lemma singular (X : HighestWeightModule) (x : X.V)
    (hx : ∀ n : ℤ, 0 < n → X.L n x = 0) : x = topCoeff X x • X.topVector := by
  let y := x - topCoeff X x • X.topVector
  suffices hi : ∀ z, ⟪z, y⟫_ℂ = 0 by
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hi y))
  intro z
  apply generated_induction X (P := fun z => ⟪z, y⟫_ℂ = 0)
  · intro w
    cases w with
    | nil =>
        simp only [descendant, y, inner_sub_right, inner_smul_right, topCoeff,
          div_mul_cancel₀ _ (topInner_ne X), sub_self]
    | cons n w =>
        have hn : (0 : ℤ) < -(-(n : ℤ) - 1) := by omega
        have h₁ : ⟪descendant X.L X.topVector (n :: w), x⟫_ℂ = 0 := by
          rw [descendant, X.adjoint, hx _ hn, inner_zero_right]
        simp only [y, inner_sub_right, inner_smul_right, h₁,
          inner_eq_zero_symm.mp (inner_cons X n w), mul_zero, sub_self]
  · simp
  · intro a b ha hb
    simp [ha, hb]
  · intro a b hb
    simp [hb]

private lemma hom_top {X Y : HighestWeightModule} (f : X ⟶ Y) :
    f.linear X.topVector = topCoeff Y (f.linear X.topVector) • Y.topVector := by
  apply singular
  intro n hn
  rw [← f.modes, X.positive_kills n hn, map_zero]

private def level : List ℕ → ℕ
  | [] => 0
  | n :: w => n + 1 + level w

private lemma energy_desc (X : HighestWeightModule) (w : List ℕ) :
    X.L 0 (descendant X.L X.topVector w) =
      ((X.h : ℂ) + (level w : ℂ)) • descendant X.L X.topVector w := by
  induction w with
  | nil => simpa [descendant, level] using X.energy_top
  | cons n w ih =>
      let j : ℤ := -(n : ℤ) - 1
      have hj : j ≠ 0 := by dsimp [j]; omega
      change X.L 0 (X.L j (descendant X.L X.topVector w)) = _
      rw [sub_eq_iff_eq_add.mp (X.relations 0 j (descendant X.L X.topVector w)), ih]
      simp only [centralTerm, zero_add, hj, if_false, zero_mul, zero_smul, add_zero,
        Int.cast_zero, zero_sub, map_smul, ← add_smul, descendant, level, Nat.cast_add,
        Nat.cast_one, j, Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
      congr 1
      ring

private def step (X : HighestWeightModule) (k : ℕ) : Module.End ℂ X.V :=
  LinearMap.id - ((k : ℂ) + 1)⁻¹ • (X.L 0 - (X.h : ℂ) • LinearMap.id)

private def cut (X : HighestWeightModule) : ℕ → Module.End ℂ X.V
  | 0 => LinearMap.id
  | k + 1 => (cut X k).comp (step X k)

private lemma step_desc (X : HighestWeightModule) (k : ℕ) (w : List ℕ) :
    step X k (descendant X.L X.topVector w) =
      (1 - ((k : ℂ) + 1)⁻¹ * (level w : ℂ)) • descendant X.L X.topVector w := by
  simp only [step, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply, energy_desc,
    ← sub_smul, add_sub_cancel_left, smul_smul]
  rw [sub_smul, one_smul]

private lemma cut_top (X : HighestWeightModule) (k : ℕ) :
    cut X k X.topVector = X.topVector := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change cut X k (step X k (descendant X.L X.topVector [])) = _
      rw [step_desc]
      simpa only [level, Nat.cast_zero, mul_zero, sub_zero, one_smul, descendant] using ih

private lemma cut_desc (X : HighestWeightModule) (k : ℕ) (w : List ℕ)
    (hw : 0 < level w) (hk : level w ≤ k) :
    cut X k (descendant X.L X.topVector w) = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
      rw [cut, LinearMap.comp_apply, step_desc, map_smul]
      by_cases h : level w ≤ k
      · rw [ih h, smul_zero]
      · have he : level w = k + 1 := by omega
        have hn : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
        simp [he, hn]

private lemma cut_eventually (X : HighestWeightModule) (x : X.V) :
    ∃ N : ℕ, ∀ k ≥ N, cut X k x = topCoeff X x • X.topVector := by
  apply generated_induction X (P := fun x => ∃ N : ℕ, ∀ k ≥ N,
    cut X k x = topCoeff X x • X.topVector)
  · intro w
    cases w with
    | nil =>
        exact ⟨0, fun k _ => by simp only [descendant, cut_top, topCoeff,
          div_self (topInner_ne X), one_smul]⟩
    | cons n w =>
        refine ⟨level (n :: w), fun k hk => ?_⟩
        rw [cut_desc X k _ (by simp [level]) hk, topCoeff, inner_cons, zero_div, zero_smul]
  · exact ⟨0, fun _ _ => by simp [topCoeff]⟩
  · rintro a b ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun k hk => ?_⟩
    rw [map_add, hN k (by omega), hM k (by omega), ← add_smul]
    simp [topCoeff, add_div]
  · rintro a b ⟨N, hN⟩
    exact ⟨N, fun k hk => by rw [map_smul, hN k hk]; simp [topCoeff, mul_div_assoc, smul_smul]⟩

private lemma cut_mem (X : HighestWeightModule) (W : Submodule ℂ X.V)
    (stable : ∀ n x, x ∈ W → X.L n x ∈ W) (k : ℕ) (x : X.V) (hx : x ∈ W) :
    cut X k x ∈ W := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih =>
      apply ih
      exact W.sub_mem hx (W.smul_mem _ (W.sub_mem (stable 0 x hx) (W.smul_mem _ hx)))

private lemma irreducible (X : HighestWeightModule) : Irreducible X := by
  intro W stable
  by_cases ht : X.topVector ∈ W
  · right
    apply top_unique
    rw [← X.generated]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, rfl⟩
    induction w with
    | nil => exact ht
    | cons n w ih => exact stable _ _ ih
  · left
    have orth_top (x : X.V) (hx : x ∈ W) : ⟪X.topVector, x⟫_ℂ = 0 := by
      obtain ⟨N, hN⟩ := cut_eventually X x
      have hm := cut_mem X W stable N x hx
      rw [hN N le_rfl] at hm
      by_contra hn
      have hc : topCoeff X x ≠ 0 := div_ne_zero hn (topInner_ne X)
      exact ht (by simpa [smul_smul, hc] using W.smul_mem (topCoeff X x)⁻¹ hm)
    have orth_word (w : List ℕ) (x : X.V) (hx : x ∈ W) :
        ⟪descendant X.L X.topVector w, x⟫_ℂ = 0 := by
      induction w generalizing x with
      | nil => exact orth_top x hx
      | cons n w ih =>
          rw [descendant, X.adjoint]
          exact ih _ (stable _ _ hx)
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Submodule.mem_bot]
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    exact generated_induction X (P := fun y => ⟪y, x⟫_ℂ = 0)
      (fun w => orth_word w x hx) (by simp) (fun a b ha hb => by simp [ha, hb])
      (fun a b hb => by simp [hb]) x

private def sumModes {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (L : ℤ → Module.End ℂ V)
    (K : ℤ → Module.End ℂ U) (n : ℤ) : Module.End ℂ (V ⊗[ℂ] U) :=
  (L n).rTensor U + (K n).lTensor V

private lemma sum_tmul {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (L : ℤ → Module.End ℂ V)
    (K : ℤ → Module.End ℂ U) (n : ℤ) (x : V) (y : U) :
    sumModes L K n (x ⊗ₜ[ℂ] y) = (L n x ⊗ₜ[ℂ] y) + (x ⊗ₜ[ℂ] K n y) := by
  simp [sumModes]

private lemma tensor_pure (X Y : HighestWeightModule) (n : ℤ) (x : X.V) (y : Y.V) :
    tensorModes X Y n (x ⊗ₜ[ℂ] y) = (X.L n x ⊗ₜ[ℂ] y) + (x ⊗ₜ[ℂ] Y.L n y) :=
  sum_tmul X.L Y.L n x y

private lemma tensor_rel (X Y : HighestWeightModule) (m n : ℤ) (z : X.V ⊗[ℂ] Y.V) :
    tensorModes X Y m (tensorModes X Y n z) - tensorModes X Y n (tensorModes X Y m z) =
      ((m : ℂ) - (n : ℂ)) • tensorModes X Y (m + n) z +
        (centralTerm m n * ((X.c + Y.c : ℝ) : ℂ)) • z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      simp only [tensor_pure, map_add]
      rw [sub_eq_iff_eq_add.mp (X.relations m n x), sub_eq_iff_eq_add.mp (Y.relations m n y)]
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
        TensorProduct.tmul_smul, Complex.ofReal_add]
      module
  | add z w hz hw =>
      simp only [map_add, smul_add]
      convert congrArg₂ (· + ·) hz hw using 1 <;> abel

private lemma tensor_adj (X Y : HighestWeightModule) (n : ℤ) (z w : X.V ⊗[ℂ] Y.V) :
    ⟪tensorModes X Y n z, w⟫_ℂ = ⟪z, tensorModes X Y (-n) w⟫_ℂ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | tmul x' y' =>
          simp only [tensor_pure, inner_add_left, inner_add_right, TensorProduct.inner_tmul,
            X.adjoint, Y.adjoint]
      | add w w' hw hw' => simp only [map_add, inner_add_right, hw, hw']
  | add z z' hz hz' => simp only [map_add, inner_add_left, hz, hz']

private def tensorTop (X Y : HighestWeightModule) : X.V ⊗[ℂ] Y.V :=
  X.topVector ⊗ₜ[ℂ] Y.topVector

private lemma tensor_kill (X Y : HighestWeightModule) (n : ℤ) (hn : 0 < n) :
    tensorModes X Y n (tensorTop X Y) = 0 := by
  simp [tensorTop, tensor_pure, X.positive_kills n hn, Y.positive_kills n hn]

private lemma tensor_energy (X Y : HighestWeightModule) :
    tensorModes X Y 0 (tensorTop X Y) = ((X.h + Y.h : ℝ) : ℂ) • tensorTop X Y := by
  simp [tensorTop, tensor_pure, X.energy_top, Y.energy_top, TensorProduct.smul_tmul',
    Complex.ofReal_add, add_smul]

private def tensorSpan (X Y : HighestWeightModule) : Submodule ℂ (X.V ⊗[ℂ] Y.V) :=
  cyclic (tensorModes X Y) (tensorTop X Y)

private def restrictedModes (X Y : HighestWeightModule) (n : ℤ) :
    Module.End ℂ (tensorSpan X Y) :=
  (tensorModes X Y n).restrict (fun x hx =>
    cyclic_closed _ _ _ _ (tensor_rel X Y) (tensor_kill X Y) (tensor_energy X Y) n x hx)

private def restrictedTop (X Y : HighestWeightModule) : tensorSpan X Y :=
  ⟨tensorTop X Y, desc_mem _ _ []⟩

private lemma range_cyclic (X : HighestWeightModule) {U : Type} [AddCommGroup U] [Module ℂ U]
    (K : ℤ → Module.End ℂ U) (f : X.V →ₗ[ℂ] U)
    (hf : ∀ n x, f (X.L n x) = K n (f x)) :
    LinearMap.range f = cyclic K (f X.topVector) := by
  apply le_antisymm
  · rintro y ⟨x, rfl⟩
    exact map_mem_cyclic f hf (one_smul ℂ _).symm (by rw [X.generated]; trivial)
  · apply Submodule.span_le.mpr
    rintro y ⟨w, rfl⟩
    exact ⟨descendant X.L X.topVector w, desc_map f hf _ w⟩

private def tensor (X Y : HighestWeightModule) : HighestWeightModule where
  V := tensorSpan X Y
  L := restrictedModes X Y
  c := X.c + Y.c
  relations m n z := Subtype.ext (tensor_rel X Y m n (z : X.V ⊗[ℂ] Y.V))
  adjoint n z w := tensor_adj X Y n (z : X.V ⊗[ℂ] Y.V) (w : X.V ⊗[ℂ] Y.V)
  h := X.h + Y.h
  topVector := restrictedTop X Y
  top_ne_zero := by
    intro h
    have hz : tensorTop X Y = 0 := congrArg Subtype.val h
    have hn := congrArg norm hz
    simp [tensorTop, TensorProduct.norm_tmul, mul_eq_zero, X.top_ne_zero, Y.top_ne_zero] at hn
  positive_kills n hn := Subtype.ext (tensor_kill X Y n hn)
  energy_top := Subtype.ext (tensor_energy X Y)
  generated := by
    apply top_unique
    intro x _
    let j := (tensorSpan X Y).subtype
    have hj : ∀ n z, j (restrictedModes X Y n z) = tensorModes X Y n (j z) :=
      fun _ _ => rfl
    have hmap (z) (hz : z ∈ tensorSpan X Y) :
        ∃ y ∈ cyclic (restrictedModes X Y) (restrictedTop X Y), j y = z := by
      induction hz using Submodule.span_induction with
      | mem z hz =>
          obtain ⟨w, rfl⟩ := hz
          exact ⟨_, desc_mem _ _ w, desc_map j hj (restrictedTop X Y) w⟩
      | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
      | add z w _ _ hz hw =>
          obtain ⟨a, ha, rfl⟩ := hz
          obtain ⟨b, hb, rfl⟩ := hw
          exact ⟨a + b, Submodule.add_mem _ ha hb, map_add _ _ _⟩
      | smul a z _ hz =>
          obtain ⟨b, hb, rfl⟩ := hz
          exact ⟨a • b, Submodule.smul_mem _ a hb, map_smul _ _ _⟩
    obtain ⟨y, hy, he⟩ := hmap x.1 x.2
    exact (Subtype.ext he : y = x) ▸ hy

private def incl (X Y : HighestWeightModule) :
    (tensor X Y).V →ₗ[ℂ] (X.V ⊗[ℂ] Y.V) :=
  (tensorSpan X Y).subtype

private lemma incl_injective (X Y : HighestWeightModule) : Function.Injective (incl X Y) :=
  Subtype.val_injective

private lemma incl_tensor (X Y : HighestWeightModule) :
    IsCyclicTensor X Y (tensor X Y) (incl X Y) :=
  ⟨incl_injective X Y, rfl, fun _ _ => rfl, Submodule.range_subtype _, rfl, rfl⟩

private def liftMap {U : Type} [AddCommGroup U] [Module ℂ U]
    {X Y : HighestWeightModule} (j : Y.V →ₗ[ℂ] U) (hj : Function.Injective j)
    (f : X.V →ₗ[ℂ] U) (hf : ∀ x, f x ∈ LinearMap.range j) : X.V →ₗ[ℂ] Y.V :=
  (LinearEquiv.ofInjective j hj).symm.toLinearMap.comp (f.codRestrict _ hf)

private lemma liftMap_apply {U : Type} [AddCommGroup U] [Module ℂ U]
    {X Y : HighestWeightModule} (j : Y.V →ₗ[ℂ] U) (hj : Function.Injective j)
    (f : X.V →ₗ[ℂ] U) (hf : ∀ x, f x ∈ LinearMap.range j) (x : X.V) :
    j (liftMap j hj f hf x) = f x := by
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective j hj).apply_symm_apply (f.codRestrict _ hf x))

private lemma range_lift {U : Type} [AddCommGroup U] [Module ℂ U]
    {X Y : HighestWeightModule} (K : ℤ → Module.End ℂ U)
    (j : Y.V →ₗ[ℂ] U) (hj : ∀ n y, j (Y.L n y) = K n (j y))
    (f : X.V →ₗ[ℂ] U) (hf : ∀ n x, f (X.L n x) = K n (f x))
    {a : ℂ} (ht : f X.topVector = a • j Y.topVector) (x : X.V) :
    f x ∈ LinearMap.range j := by
  rw [range_cyclic Y K j hj]
  exact map_mem_cyclic f hf ht (by rw [X.generated]; trivial)

private def liftHom {U : Type} [AddCommGroup U] [Module ℂ U]
    {X Y : HighestWeightModule} (K : ℤ → Module.End ℂ U)
    (j : Y.V →ₗ[ℂ] U) (hinj : Function.Injective j)
    (hj : ∀ n y, j (Y.L n y) = K n (j y))
    (f : X.V →ₗ[ℂ] U) (hf : ∀ n x, f (X.L n x) = K n (f x))
    (hc : ∀ x, f ((X.c : ℂ) • x) = (Y.c : ℂ) • f x)
    {a : ℂ} (ht : f X.topVector = a • j Y.topVector) : X ⟶ Y where
  linear := liftMap j hinj f (range_lift K j hj f hf ht)
  modes n x := hinj (by rw [liftMap_apply, hj, liftMap_apply, hf])
  center x := hinj (by rw [liftMap_apply, j.map_smul, liftMap_apply, hc])

private lemma liftHom_apply {U : Type} [AddCommGroup U] [Module ℂ U]
    {X Y : HighestWeightModule} (K : ℤ → Module.End ℂ U)
    (j : Y.V →ₗ[ℂ] U) (hinj : Function.Injective j)
    (hj : ∀ n y, j (Y.L n y) = K n (j y))
    (f : X.V →ₗ[ℂ] U) (hf : ∀ n x, f (X.L n x) = K n (f x))
    (hc : ∀ x, f ((X.c : ℂ) • x) = (Y.c : ℂ) • f x)
    {a : ℂ} (ht : f X.topVector = a • j Y.topVector) (x : X.V) :
    j ((liftHom K j hinj hj f hf hc ht).linear x) = f x :=
  liftMap_apply _ _ _ _ _

private lemma map_modes {V V' U U' : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup U'] [Module ℂ U'] {L : ℤ → Module.End ℂ V}
    {L' : ℤ → Module.End ℂ V'} {K : ℤ → Module.End ℂ U} {K' : ℤ → Module.End ℂ U'}
    (f : V →ₗ[ℂ] V') (g : U →ₗ[ℂ] U')
    (hf : ∀ n x, f (L n x) = L' n (f x)) (hg : ∀ n x, g (K n x) = K' n (g x))
    (n : ℤ) (z : V ⊗[ℂ] U) :
    TensorProduct.map f g (sumModes L K n z) = sumModes L' K' n (TensorProduct.map f g z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp only [sum_tmul, map_add, TensorProduct.map_tmul, hf, hg]
  | add z w hz hw => simp only [map_add, hz, hw]

private lemma map_center {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : X.V ⊗[ℂ] Y.V) :
    TensorProduct.map f.linear g.linear (((X.c + Y.c : ℝ) : ℂ) • z) =
      ((X'.c + Y'.c : ℝ) : ℂ) • TensorProduct.map f.linear g.linear z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
      simp only [Complex.ofReal_add, add_smul, map_add, TensorProduct.map_tmul]
      congr 1
      · rw [TensorProduct.smul_tmul', TensorProduct.map_tmul, f.center,
          ← TensorProduct.smul_tmul']
      · rw [← TensorProduct.tmul_smul, TensorProduct.map_tmul, g.center, TensorProduct.tmul_smul]
  | add z w hz hw => simp only [smul_add, map_add, hz, hw]

private def tensorMap {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') :
    tensor X Y ⟶ tensor X' Y' :=
  liftHom (tensorModes X' Y') (incl X' Y') (incl_injective X' Y') (fun _ _ => rfl)
    ((TensorProduct.map f.linear g.linear).comp (incl X Y))
    (fun n z => map_modes f.linear g.linear f.modes g.modes n (incl X Y z))
    (fun z => map_center f g (incl X Y z))
    (a := topCoeff X' (f.linear X.topVector) * topCoeff Y' (g.linear Y.topVector))
    (by
      change TensorProduct.map f.linear g.linear (tensorTop X Y) = _ • tensorTop X' Y'
      conv_lhs => rw [tensorTop, TensorProduct.map_tmul, hom_top f, hom_top g,
        TensorProduct.smul_tmul_smul]
      rfl)

private lemma tensorMap_incl {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : (tensor X Y).V) :
    incl X' Y' ((tensorMap f g).linear z) = TensorProduct.map f.linear g.linear (incl X Y z) :=
  liftHom_apply _ _ _ _ _ _ _ _ _

private lemma tensorMap_top {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y')
    {a b : ℂ} (hf : f.linear X.topVector = a • X'.topVector)
    (hg : g.linear Y.topVector = b • Y'.topVector) :
    (tensorMap f g).linear (tensor X Y).topVector = (a * b) • (tensor X' Y').topVector := by
  apply incl_injective
  rw [tensorMap_incl, map_smul]
  change TensorProduct.map f.linear g.linear (X.topVector ⊗ₜ[ℂ] Y.topVector) =
    (a * b) • (X'.topVector ⊗ₜ[ℂ] Y'.topVector)
  rw [TensorProduct.map_tmul, hf, hg, TensorProduct.smul_tmul_smul]

private def unit : HighestWeightModule where
  V := ℂ
  L := fun _ => 0
  c := 0
  relations := by simp
  adjoint := by simp
  h := 0
  topVector := 1
  top_ne_zero := one_ne_zero
  positive_kills := by simp
  energy_top := by simp
  generated := by
    apply top_unique
    intro x _
    simpa [descendant] using Submodule.smul_mem _ x (desc_mem (fun _ => 0) (1 : ℂ) [])

private lemma incl_top (X Y : HighestWeightModule) :
    incl X Y (tensor X Y).topVector = X.topVector ⊗ₜ[ℂ] Y.topVector := rfl

private def isoOfHom {X Y : HighestWeightModule} (f : X ⟶ Y)
    (hi : Function.Injective f.linear) (ht : f.linear X.topVector = Y.topVector) : X ≅ Y := by
  have hs : Function.Surjective f.linear := by
    rw [← LinearMap.range_eq_top, range_cyclic X Y.L f.linear f.modes, ht, Y.generated]
  let e := LinearEquiv.ofBijective f.linear ⟨hi, hs⟩
  have he (y : Y.V) : f.linear (e.symm y) = y := e.apply_symm_apply y
  exact
    { hom := f
      inv := ⟨e.symm.toLinearMap, fun n y => hi (by
        change f.linear (e.symm (Y.L n y)) = f.linear (X.L n (e.symm y))
        rw [f.modes, he, he]), fun y => hi (by
        change f.linear (e.symm ((Y.c : ℂ) • y)) = f.linear ((X.c : ℂ) • e.symm y)
        rw [f.center, he, he])⟩
      hom_inv_id := by
        apply hom_ext
        exact e.symm_apply_apply _
      inv_hom_id := by
        apply hom_ext
        exact he _ }

private lemma isoOfHom_top {X Y : HighestWeightModule} (f : X ⟶ Y)
    (hi : Function.Injective f.linear) (ht : f.linear X.topVector = Y.topVector) :
    (isoOfHom f hi ht).hom.linear X.topVector = Y.topVector :=
  ht

private lemma assoc_modes (X Y Z : HighestWeightModule) (n : ℤ)
    (z : (X.V ⊗[ℂ] Y.V) ⊗[ℂ] Z.V) :
    TensorProduct.assoc ℂ X.V Y.V Z.V (sumModes (tensorModes X Y) Z.L n z) =
      sumModes X.L (tensorModes Y Z) n (TensorProduct.assoc ℂ X.V Y.V Z.V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul xy z =>
      induction xy using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
          simp only [sum_tmul, tensor_pure, TensorProduct.add_tmul, TensorProduct.tmul_add,
            map_add, TensorProduct.assoc_tmul, add_assoc]
      | add x y hx hy =>
          simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add z w hz hw => simp only [map_add, hz, hw]

private def rightEmbedding (X Y Z : HighestWeightModule) :
    (tensor X (tensor Y Z)).V →ₗ[ℂ] (X.V ⊗[ℂ] (Y.V ⊗[ℂ] Z.V)) :=
  (TensorProduct.map LinearMap.id (incl Y Z)).comp (incl X (tensor Y Z))

private def leftEmbedding (X Y Z : HighestWeightModule) :
    (tensor (tensor X Y) Z).V →ₗ[ℂ] (X.V ⊗[ℂ] (Y.V ⊗[ℂ] Z.V)) :=
  (TensorProduct.assoc ℂ X.V Y.V Z.V).toLinearMap.comp
    ((TensorProduct.map (incl X Y) LinearMap.id).comp (incl (tensor X Y) Z))

private lemma rightEmbedding_modes (X Y Z : HighestWeightModule) (n : ℤ)
    (z : (tensor X (tensor Y Z)).V) :
    rightEmbedding X Y Z ((tensor X (tensor Y Z)).L n z) =
      sumModes X.L (tensorModes Y Z) n (rightEmbedding X Y Z z) :=
  map_modes (L := X.L) (L' := X.L) (K := (tensor Y Z).L) (K' := tensorModes Y Z)
    LinearMap.id (incl Y Z) (fun _ _ => rfl) (fun _ _ => rfl) n (incl X (tensor Y Z) z)

private lemma leftEmbedding_modes (X Y Z : HighestWeightModule) (n : ℤ)
    (z : (tensor (tensor X Y) Z).V) :
    leftEmbedding X Y Z ((tensor (tensor X Y) Z).L n z) =
      sumModes X.L (tensorModes Y Z) n (leftEmbedding X Y Z z) := by
  change TensorProduct.assoc ℂ X.V Y.V Z.V
    (TensorProduct.map (incl X Y) LinearMap.id
      (sumModes (tensor X Y).L Z.L n (incl (tensor X Y) Z z))) = _
  rw [map_modes (incl X Y) (LinearMap.id : Z.V →ₗ[ℂ] Z.V)
    (L' := tensorModes X Y) (K' := Z.L) (fun _ _ => rfl) (fun _ _ => rfl), assoc_modes]
  rfl

private lemma rightEmbedding_top (X Y Z : HighestWeightModule) :
    rightEmbedding X Y Z (tensor X (tensor Y Z)).topVector =
      X.topVector ⊗ₜ[ℂ] (Y.topVector ⊗ₜ[ℂ] Z.topVector) := by
  simp only [rightEmbedding, LinearMap.comp_apply, incl_top, TensorProduct.map_tmul,
    LinearMap.id_apply]

private lemma leftEmbedding_top (X Y Z : HighestWeightModule) :
    leftEmbedding X Y Z (tensor (tensor X Y) Z).topVector =
      X.topVector ⊗ₜ[ℂ] (Y.topVector ⊗ₜ[ℂ] Z.topVector) := by
  simp only [leftEmbedding, LinearMap.comp_apply, incl_top, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul]

private lemma rightEmbedding_inj (X Y Z : HighestWeightModule) :
    Function.Injective (rightEmbedding X Y Z) :=
  (TensorProduct.map_injective_of_flat_flat_of_isDomain
    (f := LinearMap.id) (g := incl Y Z) Function.injective_id (incl_injective Y Z)).comp
      (incl_injective X (tensor Y Z))

private lemma leftEmbedding_inj (X Y Z : HighestWeightModule) :
    Function.Injective (leftEmbedding X Y Z) :=
  (TensorProduct.assoc ℂ X.V Y.V Z.V).injective.comp
    ((TensorProduct.map_injective_of_flat_flat_of_isDomain
      (f := incl X Y) (g := LinearMap.id) (incl_injective X Y) Function.injective_id).comp
        (incl_injective (tensor X Y) Z))

private def assocMap (X Y Z : HighestWeightModule) :
    tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z) :=
  liftHom (sumModes X.L (tensorModes Y Z)) (rightEmbedding X Y Z)
    (rightEmbedding_inj X Y Z) (rightEmbedding_modes X Y Z)
    (leftEmbedding X Y Z) (leftEmbedding_modes X Y Z) (fun z => by
      change leftEmbedding X Y Z (((X.c + Y.c + Z.c : ℝ) : ℂ) • z) =
        ((X.c + (Y.c + Z.c) : ℝ) : ℂ) • leftEmbedding X Y Z z
      rw [map_smul, add_assoc]) (a := 1) (by
      rw [one_smul, leftEmbedding_top, rightEmbedding_top])

private lemma assocMap_apply (X Y Z : HighestWeightModule) (z : (tensor (tensor X Y) Z).V) :
    rightEmbedding X Y Z ((assocMap X Y Z).linear z) = leftEmbedding X Y Z z :=
  liftHom_apply _ _ _ _ _ _ _ _ _

private def associator (X Y Z : HighestWeightModule) :
    tensor (tensor X Y) Z ≅ tensor X (tensor Y Z) := by
  refine isoOfHom (assocMap X Y Z) ?_ ?_
  · intro a b hab
    apply leftEmbedding_inj X Y Z
    simpa only [assocMap_apply] using congrArg (rightEmbedding X Y Z) hab
  · apply rightEmbedding_inj X Y Z
    rw [assocMap_apply, leftEmbedding_top, rightEmbedding_top]

private lemma associator_top (X Y Z : HighestWeightModule) :
    (associator X Y Z).hom.linear (tensor (tensor X Y) Z).topVector =
      (tensor X (tensor Y Z)).topVector :=
  show (assocMap X Y Z).linear _ = _ from rightEmbedding_inj X Y Z (by
    rw [assocMap_apply, leftEmbedding_top, rightEmbedding_top])

private lemma lid_modes (X : HighestWeightModule) (n : ℤ) (z : ℂ ⊗[ℂ] X.V) :
    TensorProduct.lid ℂ X.V (tensorModes unit X n z) =
      X.L n (TensorProduct.lid ℂ X.V z) := by
  change TensorProduct.lid ℂ X.V (sumModes (V := ℂ) (fun _ => 0) X.L n z) = _
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp [sum_tmul]
  | add z w hz hw => simp only [map_add, hz, hw]

private lemma rid_modes (X : HighestWeightModule) (n : ℤ) (z : X.V ⊗[ℂ] ℂ) :
    TensorProduct.rid ℂ X.V (tensorModes X unit n z) =
      X.L n (TensorProduct.rid ℂ X.V z) := by
  change TensorProduct.rid ℂ X.V (sumModes (U := ℂ) X.L (fun _ => 0) n z) = _
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x a => simp [sum_tmul]
  | add z w hz hw => simp only [map_add, hz, hw]

private def leftMap (X : HighestWeightModule) : tensor unit X ⟶ X where
  linear := (TensorProduct.lid ℂ X.V).toLinearMap.comp (incl unit X)
  modes n z := lid_modes X n (incl unit X z)
  center z := by
    change ((TensorProduct.lid ℂ X.V).toLinearMap.comp (incl unit X))
      (((0 + X.c : ℝ) : ℂ) • z) = _
    rw [zero_add, map_smul]

private def rightMap (X : HighestWeightModule) : tensor X unit ⟶ X where
  linear := (TensorProduct.rid ℂ X.V).toLinearMap.comp (incl X unit)
  modes n z := rid_modes X n (incl X unit z)
  center z := by
    change ((TensorProduct.rid ℂ X.V).toLinearMap.comp (incl X unit))
      (((X.c + 0 : ℝ) : ℂ) • z) = _
    rw [add_zero, map_smul]

private def leftUnitor (X : HighestWeightModule) : tensor unit X ≅ X :=
  isoOfHom (leftMap X) ((TensorProduct.lid ℂ X.V).injective.comp (incl_injective unit X))
    (by change TensorProduct.lid ℂ X.V (1 ⊗ₜ[ℂ] X.topVector) = X.topVector; simp)

private def rightUnitor (X : HighestWeightModule) : tensor X unit ≅ X :=
  isoOfHom (rightMap X) ((TensorProduct.rid ℂ X.V).injective.comp (incl_injective X unit))
    (by change TensorProduct.rid ℂ X.V (X.topVector ⊗ₜ[ℂ] (1 : ℂ)) = X.topVector; simp)

private lemma leftUnitor_top (X : HighestWeightModule) :
    (leftUnitor X).hom.linear (tensor unit X).topVector = X.topVector :=
  isoOfHom_top _ _ _

private lemma rightUnitor_top (X : HighestWeightModule) :
    (rightUnitor X).hom.linear (tensor X unit).topVector = X.topVector :=
  isoOfHom_top _ _ _

private def coefficient {X Y : HighestWeightModule} (f : X ⟶ Y) : ℂ :=
  topCoeff Y (f.linear X.topVector)

private lemma coefficient_top {X Y : HighestWeightModule} (f : X ⟶ Y) :
    f.linear X.topVector = coefficient f • Y.topVector :=
  hom_top f

private lemma coefficient_eq {X Y : HighestWeightModule} (f : X ⟶ Y) (a : ℂ)
    (h : f.linear X.topVector = a • Y.topVector) : coefficient f = a := by
  rw [coefficient, h, topCoeff, inner_smul_right, mul_div_cancel_right₀ _ (topInner_ne Y)]

private lemma coefficient_injective {X Y : HighestWeightModule} :
    Function.Injective (coefficient (X := X) (Y := Y)) := by
  intro f g h
  apply hom_ext
  rw [coefficient_top f, coefficient_top g, h]

private lemma coefficient_id (X : HighestWeightModule) :
    coefficient (𝟙 X) = 1 := by
  apply coefficient_eq
  exact (one_smul ℂ X.topVector).symm

private lemma comp_apply {X Y Z : HighestWeightModule} (f : X ⟶ Y) (g : Y ⟶ Z)
    (x : X.V) : (f ≫ g).linear x = g.linear (f.linear x) := rfl

private lemma coefficient_comp {X Y Z : HighestWeightModule} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coefficient (f ≫ g) = coefficient f * coefficient g := by
  apply coefficient_eq
  rw [comp_apply, coefficient_top f, map_smul, coefficient_top g, smul_smul]

private lemma coefficient_tensor {X X' Y Y' : HighestWeightModule} (f : X ⟶ X') (g : Y ⟶ Y') :
    coefficient (tensorMap f g) = coefficient f * coefficient g :=
  coefficient_eq _ _ (tensorMap_top f g (coefficient_top f) (coefficient_top g))

private lemma coefficient_assoc (X Y Z : HighestWeightModule) :
    coefficient (associator X Y Z).hom = 1 :=
  coefficient_eq _ _ ((associator_top X Y Z).trans (one_smul ℂ _).symm)

private lemma coefficient_left (X : HighestWeightModule) :
    coefficient (leftUnitor X).hom = 1 :=
  coefficient_eq _ _ ((leftUnitor_top X).trans (one_smul ℂ _).symm)

private lemma coefficient_right (X : HighestWeightModule) :
    coefficient (rightUnitor X).hom = 1 :=
  coefficient_eq _ _ ((rightUnitor_top X).trans (one_smul ℂ _).symm)

private abbrev monoidal : MonoidalCategory HighestWeightModule := by
  refine
    { tensorObj := tensor
      tensorHom := fun f g => tensorMap f g
      whiskerLeft := fun X {_ _} f => tensorMap (𝟙 X) f
      whiskerRight := fun f Y => tensorMap f (𝟙 Y)
      tensorUnit := unit
      associator := associator
      leftUnitor := leftUnitor
      rightUnitor := rightUnitor
      tensorHom_def := ?_
      id_tensorHom_id := ?_
      tensorHom_comp_tensorHom := ?_
      whiskerLeft_id := ?_
      id_whiskerRight := ?_
      associator_naturality := ?_
      leftUnitor_naturality := ?_
      rightUnitor_naturality := ?_
      pentagon := ?_
      triangle := ?_ } <;>
    intros <;> apply coefficient_injective <;>
    simp only [coefficient_id, coefficient_comp, coefficient_tensor, coefficient_assoc,
      coefficient_left, coefficient_right, one_mul, mul_one] <;> ring

end
end OMA.Virasoro

open OMA.Virasoro in
theorem OMA.solution : type_of% @OMA.S_mo_339013.main := by
  refine ⟨irreducible, monoidal, incl, incl_tensor, ?_, ?_⟩
  · intro X X' Y Y' f g z
    exact tensorMap_incl f g z
  · exact ⟨rfl, rfl, fun _ => rfl⟩
