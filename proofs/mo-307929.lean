import OMAStatements.S_mo_307929

-- Crux. For every field k, dg k-algebra A, dg A-bimodules M and N,
-- natural numbers n and b, integer q, and semifree basis (deg, stage, e)
-- of M indexed by Fin n, let f : M → N be any degree-q bimodule map.
-- If f (e s) = 0 for every s with stage s < b and f (e s) is a boundary
-- of N in degree deg s + q for every s with stage s = b, then there
-- exists a degree-(q-1) bimodule map g : M → N such that
-- (f - D g) (e s) = 0 for every s with stage s ≤ b.

namespace OMA.Mo307929

open OMA.S_mo_307929
open scoped DirectSum
universe u v
variable {k : Type u} [Field k] {A : DGAlgebra k}

private theorem sg_add (a b : ℤ) :
    sign (k := k) (a + b) = sign (k := k) a * sign (k := k) b := by
  unfold sign
  split_ifs <;> first | (solve | ring) | (exfalso; simp only [Int.even_iff] at *; omega)

private theorem sg_sq (a : ℤ) : sign (k := k) a * sign (k := k) a = 1 := by
  unfold sign
  split_ifs <;> ring

private theorem sg_succ (a : ℤ) : sign (k := k) (a + 1) = -sign (k := k) a := by
  rw [sg_add]
  have h : ¬ Even (1 : ℤ) := by decide
  simp [sign, h]

private theorem sg_pred (a : ℤ) : sign (k := k) (a - 1) = -sign (k := k) a := by
  have h := sg_succ (k := k) (a - 1)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

private theorem sg_twice (a : ℤ) : sign (k := k) (a + a) = 1 := by
  rw [sg_add, sg_sq]

private theorem sg_zero : sign (k := k) 0 = 1 := by simp [sign]

private theorem sg_act (a : ℤ) {V : Type*} [AddCommGroup V] [Module k V] (x : V) :
    sign (k := k) a • (sign (k := k) a • x) = x := by
  rw [smul_smul, sg_sq, one_smul]

private theorem graded_induct {V : Type*} [AddCommGroup V] [Module k V]
    {part : ℤ → Submodule k V} (h : DirectSum.IsInternal part)
    (S : Submodule k V) (hS : ∀ j, part j ≤ S) (x : V) : x ∈ S := by
  have ht : (⨆ j, part j) ≤ S := iSup_le hS
  rw [h.submodule_iSup_eq_top] at ht
  exact ht Submodule.mem_top

private noncomputable def gradedMap {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {part : ℤ → Submodule k V}
    (h : DirectSum.IsInternal part) (f : ∀ j, part j →ₗ[k] W) : V →ₗ[k] W :=
  (DirectSum.toModule k ℤ W f).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap part) h).symm.toLinearMap

private theorem gradedMap_apply {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {part : ℤ → Submodule k V}
    (h : DirectSum.IsInternal part) (f : ∀ j, part j →ₗ[k] W)
    {j : ℤ} {x : V} (hx : x ∈ part j) :
    gradedMap h f x = f j ⟨x, hx⟩ := by
  unfold gradedMap
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have h' : (LinearEquiv.ofBijective (DirectSum.coeLinearMap part) h).symm x =
      DirectSum.lof k ℤ (fun j => ↥(part j)) j ⟨x, hx⟩ := by
    apply (LinearEquiv.ofBijective (DirectSum.coeLinearMap part) h).injective
    rw [LinearEquiv.apply_symm_apply]
    change x = DirectSum.coeLinearMap part (DirectSum.lof k ℤ (fun j => ↥(part j)) j ⟨x, hx⟩)
    simp
  rw [h', DirectSum.toModule_lof]

private theorem graded_ext {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {part : ℤ → Submodule k V}
    (h : DirectSum.IsInternal part) {f g : V →ₗ[k] W}
    (he : ∀ j, ∀ x ∈ part j, f x = g x) : f = g := by
  ext x
  have hx := graded_induct h (LinearMap.ker (f - g)) (fun j y hy => by
    simp [he j y hy]) x
  simpa [sub_eq_zero] using hx

private noncomputable def twist (A : DGAlgebra k) (q : ℤ) : A.A →ₗ[k] A.A :=
  gradedMap A.internal (fun j => sign (k := k) (q * j) • (A.part j).subtype)

private theorem twist_apply (q j : ℤ) (a : A.A) (ha : a ∈ A.part j) :
    twist A q a = sign (k := k) (q * j) • a := by
  rw [twist, gradedMap_apply A.internal _ ha]
  rfl

private theorem twist_one (q : ℤ) : twist A q 1 = 1 := by
  rw [twist_apply q 0 1 A.one_mem, mul_zero, sg_zero, one_smul]

private theorem twist_mul (q : ℤ) (a b : A.A) :
    twist A q (a * b) = twist A q a * twist A q b := by
  have h : (fun a : A.A => ∀ b : A.A, twist A q (a * b) = twist A q a * twist A q b) a := by
    have ha := Submodule.iSup_induction A.part
      (x := a) (motive := fun a => ∀ b : A.A, twist A q (a * b) = twist A q a * twist A q b)
      (by rw [A.internal.submodule_iSup_eq_top]; exact Submodule.mem_top)
    apply ha
    · intro j a ha b
      have hb := Submodule.iSup_induction A.part
        (x := b) (motive := fun b => twist A q (a * b) = twist A q a * twist A q b)
        (by rw [A.internal.submodule_iSup_eq_top]; exact Submodule.mem_top)
      apply hb
      · intro l b hb
        rw [twist_apply q (j+l) _ (A.mul_mem _ _ _ ha _ hb), twist_apply q j a ha,
          twist_apply q l b hb, mul_add, sg_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      · simp
      · intro x y hx hy
        simp [mul_add, hx, hy]
    · simp
    · intro x y hx hy b
      simp [add_mul, hx b, hy b]
  exact h b

private theorem shifted_internal {V : Type*} [AddCommGroup V] [Module k V]
    {p : ℤ → Submodule k V} (hp : DirectSum.IsInternal p) (q : ℤ) :
    DirectSum.IsInternal (fun j => p (j + q)) := by
  let e : ℤ ≃ ℤ := Equiv.addRight q
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hp ⊢
  exact ⟨hp.1.comp e.injective, (e.surjective.iSup_comp p).trans hp.2⟩

private noncomputable def shiftGraded (N : GradedBimodule A) (q : ℤ) : GradedBimodule A where
  X := N.X
  part j := N.part (j + q)
  internal := shifted_internal N.internal q
  left := N.left.comp (twist A q)
  right := N.right
  left_one x := by simp [twist_one, N.left_one]
  right_one := N.right_one
  left_mul a b x := by simp [twist_mul, N.left_mul]
  right_mul := N.right_mul
  commute a b x := N.commute _ b x
  left_mem i j a ha x hx := by
    change N.left (twist A q a) x ∈ N.part ((i + j) + q)
    rw [twist_apply q i a ha, map_smul, LinearMap.smul_apply, add_assoc]
    exact Submodule.smul_mem _ _ (N.left_mem i (j+q) a ha x hx)
  right_mem i j x hx a ha := by
    change N.right a x ∈ N.part ((i + j) + q)
    rw [show i + j + q = i + q + j by omega]
    exact N.right_mem (i+q) j x hx a ha

private theorem isMap_shift {M N : GradedBimodule A} {q : ℤ} {f : M.X →ₗ[k] N.X} :
    IsBimoduleMap M (shiftGraded N q) 0 f ↔ IsBimoduleMap M N q f := by
  constructor <;> rintro ⟨hdeg, hl, hr⟩ <;> refine ⟨?_, ?_, hr⟩
  · intro j x hx
    have h := hdeg j x hx
    change f x ∈ N.part ((j + 0) + q) at h
    simpa only [add_zero] using h
  · intro j a ha x
    have h := hl j a ha x
    change f (M.left a x) = sign (k := k) (0 * j) • N.left (twist A q a) (f x) at h
    rwa [zero_mul, sg_zero, one_smul, twist_apply q j a ha, map_smul, LinearMap.smul_apply] at h
  · intro j x hx
    change f x ∈ N.part ((j + 0) + q)
    simpa only [add_zero] using hdeg j x hx
  · intro j a ha x
    change f (M.left a x) = sign (k := k) (0 * j) • N.left (twist A q a) (f x)
    rw [zero_mul, sg_zero, one_smul, twist_apply q j a ha, map_smul, LinearMap.smul_apply]
    exact hl j a ha x

private noncomputable def evalBasis {M N : DGBimodule A} {ι : Type v}
    (deg : ι → ℤ) (e : ι → M.X) (he : ∀ t, e t ∈ M.part (deg t))
    (univ : ∀ (T : GradedBimodule A) (x : ι → T.X),
      (∀ t, x t ∈ T.part (deg t)) →
      ∃! f : M.X →ₗ[k] T.X, IsBimoduleMap M.toGradedBimodule T 0 f ∧ ∀ t, f (e t) = x t)
    (q : ℤ) :
    BimoduleMaps M.toGradedBimodule N.toGradedBimodule q ≃ₗ[k]
      (∀ t, N.part (deg t + q)) := by
  let ev : BimoduleMaps M.toGradedBimodule N.toGradedBimodule q →ₗ[k]
      (∀ t, N.part (deg t + q)) :=
    { toFun := fun f t => ⟨f.val (e t), f.property.1 _ _ (he t)⟩
      map_add' := fun f g => rfl
      map_smul' := fun c f => rfl }
  refine LinearEquiv.ofBijective ev ⟨?_, ?_⟩
  · intro f g hfg
    obtain ⟨_, _, hu⟩ :=
      univ (shiftGraded N.toGradedBimodule q) (fun t => f.val (e t))
        (fun t => f.property.1 _ _ (he t))
    apply Subtype.ext
    exact (hu _ ⟨isMap_shift.mpr f.property, fun _ => rfl⟩).trans
      (hu _ ⟨isMap_shift.mpr g.property, fun t =>
        (congrArg (fun z : ∀ t, N.part (deg t + q) => (z t).val) hfg).symm⟩).symm
  · intro x
    obtain ⟨f, ⟨hf, hfx⟩, _⟩ :=
      univ (shiftGraded N.toGradedBimodule q) (fun t => (x t).val) (fun t => (x t).property)
    exact ⟨⟨f, isMap_shift.mp hf⟩, funext fun t => Subtype.ext (hfx t)⟩

private theorem evalBasis_symm_apply {M N : DGBimodule A} {ι : Type v}
    {deg : ι → ℤ} {e : ι → M.X} {he : ∀ t, e t ∈ M.part (deg t)}
    {univ : ∀ (T : GradedBimodule A) (x : ι → T.X),
      (∀ t, x t ∈ T.part (deg t)) →
      ∃! f : M.X →ₗ[k] T.X, IsBimoduleMap M.toGradedBimodule T 0 f ∧ ∀ t, f (e t) = x t}
    {q : ℤ} (x : ∀ t, N.part (deg t + q)) (t : ι) :
    ((evalBasis deg e he univ q).symm x).val (e t) = (x t).val := by
  exact congrArg (fun z : ∀ t, N.part (deg t + q) => (z t).val)
    ((evalBasis deg e he univ q).apply_symm_apply x)

private theorem differential_apply (M N : DGBimodule A) (q : ℤ)
    (f : M.X →ₗ[k] N.X) (x : M.X) :
    homDifferential M N q f x = N.d (f x) - sign (k := k) q • f (M.d x) := rfl

private theorem d_sq_apply (M : DGBimodule A) (x : M.X) : M.d (M.d x) = 0 :=
  LinearMap.congr_fun M.sq x

private theorem differential_mem {M N : DGBimodule A} {q : ℤ} {f : M.X →ₗ[k] N.X}
    (hf : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule q f) :
    IsBimoduleMap M.toGradedBimodule N.toGradedBimodule (q+1) (homDifferential M N q f) := by
  obtain ⟨hf, hl, hr⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro j x hx
    rw [differential_apply]
    apply Submodule.sub_mem
    · rw [← add_assoc]
      exact N.d_mem _ _ (hf _ _ hx)
    · apply Submodule.smul_mem
      rw [show j + (q+1) = j+1+q by omega]
      exact hf _ _ (M.d_mem _ _ hx)
  · intro j a ha x
    rw [differential_apply, hl _ _ ha, map_smul, N.d_left _ _ ha, M.d_left _ _ ha,
      map_add, map_smul, hl _ _ (A.d_mem _ _ ha), hl _ _ ha, differential_apply,
      map_sub, map_smul, add_mul, one_mul, mul_add, mul_one, sg_add (q*j) j, sg_add (q*j) q]
    simp only [smul_add, smul_sub, smul_smul]
    rw [show sign (k := k) q * (sign (k := k) (q*j) * sign (k := k) q) =
        sign (k := k) (q*j) by
      rw [mul_comm (sign (k := k) (q*j)), ← mul_assoc, sg_sq, one_mul]]
    module
  · intro a x
    have h := Submodule.iSup_induction M.part (x := x)
      (motive := fun x => homDifferential M N q f (M.right a x) =
        N.right a (homDifferential M N q f x))
      (by rw [M.internal.submodule_iSup_eq_top]; exact Submodule.mem_top)
    apply h
    · intro j x hx
      have hd := N.d_right _ _ (hf _ _ hx) a
      rw [differential_apply, differential_apply, hr, hd, M.d_right _ _ hx, map_add,
        map_smul, hr, hr, map_sub, map_smul, sg_add j q]
      module
    · simp
    · intro x y hx hy
      simp only [map_add] at hx hy ⊢
      rw [hx, hy]

private theorem differential_sq (M N : DGBimodule A) (q : ℤ) (f : M.X →ₗ[k] N.X) :
    homDifferential M N (q+1) (homDifferential M N q f) = 0 := by
  ext x
  simp only [differential_apply, map_sub, map_smul, d_sq_apply, map_zero, smul_zero,
    sub_zero, zero_sub, sg_succ, neg_smul, sub_neg_eq_add, neg_add_cancel, LinearMap.zero_apply]

private theorem comp_mem {M N L : GradedBimodule A} {p q : ℤ}
    {f : M.X →ₗ[k] N.X} {g : N.X →ₗ[k] L.X}
    (hf : IsBimoduleMap M N p f) (hg : IsBimoduleMap N L q g) :
    IsBimoduleMap M L (p+q) (g.comp f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j x hx
    rw [← add_assoc]
    exact hg.1 _ _ (hf.1 _ _ hx)
  · intro j a ha x
    simp only [LinearMap.comp_apply, hf.2.1 j a ha, hg.2.1 j a ha, map_smul]
    rw [smul_smul, add_mul, sg_add]
  · intro a x
    simp only [LinearMap.comp_apply, hf.2.2, hg.2.2]

private theorem post_mem {M N L : DGBimodule A} {q : ℤ}
    {f : M.X →ₗ[k] N.X} {g : N.X →ₗ[k] L.X}
    (hf : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule q f)
    (hg : IsChainBimoduleMap N L g) :
    IsBimoduleMap M.toGradedBimodule L.toGradedBimodule q (g.comp f) := by
  simpa only [add_zero] using comp_mem hf hg.1

private theorem post_differential {M N L : DGBimodule A} {q : ℤ}
    {f : M.X →ₗ[k] N.X} {g : N.X →ₗ[k] L.X} (hg : IsChainBimoduleMap N L g) :
    homDifferential M L q (g.comp f) = g.comp (homDifferential M N q f) := by
  ext x
  have h := LinearMap.congr_fun hg.2 (f x)
  simp only [LinearMap.comp_apply] at h
  simp only [differential_apply, LinearMap.comp_apply, ← h, map_sub, map_smul]

private theorem earlier_eq {M N : DGBimodule A} {ι : Type v} {stage : ι → ℕ}
    {e : ι → M.X} {q : ℤ} {f g : M.X →ₗ[k] N.X}
    (hf : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule q f)
    (hg : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule q g)
    {n : ℕ} (hfg : ∀ s, stage s < n → f (e s) = g (e s)) {y : M.X}
    (hy : y ∈ Submodule.span k
      {z | ∃ s, stage s < n ∧ ∃ a b, z = M.left a (M.right b (e s))}) :
    f y = g y := by
  apply sub_eq_zero.mp
  change y ∈ LinearMap.ker (f - g)
  apply (Submodule.span_le.mpr ?_) hy
  rintro _ ⟨s, hs, a, b, rfl⟩
  change M.left a (M.right b (e s)) ∈ LinearMap.ker (f - g)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  have h := Submodule.iSup_induction A.part (x := a)
    (motive := fun a => f (M.left a (M.right b (e s))) = g (M.left a (M.right b (e s))))
    (by rw [A.internal.submodule_iSup_eq_top]; exact Submodule.mem_top)
  apply h
  · intro j a ha
    rw [hf.2.1 _ _ ha, hg.2.1 _ _ ha, hf.2.2, hg.2.2, hfg s hs]
  · simp
  · intro x y hx hy
    simp [LinearMap.add_apply, hx, hy]

private theorem qi_liftPair {N L : DGBimodule A} {t : N.X →ₗ[k] L.X}
    (ht : IsChainBimoduleMap N L t) (hqi : IsQuasiIso N.complex L.complex t)
    (j : ℤ) (x : N.X) (y : L.X)
    (hx : x ∈ N.part (j+1)) (hy : y ∈ L.part j)
    (hdx : N.d x = 0) (hdy : L.d y = t x) :
    ∃ a : N.part j, ∃ b : L.part (j-1), N.d a.val = x ∧ t a.val + L.d b.val = y := by
  have hcyc : x ∈ N.complex.cycles (j+1) := ⟨hx, hdx⟩
  have hbdy : t x ∈ L.complex.boundaries (j+1) := by
    exact ⟨y, by change y ∈ L.part (j+1-1); simpa only [add_sub_cancel_right] using hy, hdy⟩
  obtain ⟨a, ha, hax⟩ := (hqi.2.2 (j+1)).1 x hcyc hbdy
  change N.d a = x at hax
  have ha' : a ∈ N.part j := by
    change a ∈ N.part (j+1-1) at ha
    simpa only [add_sub_cancel_right] using ha
  have hch := LinearMap.congr_fun ht.2 a
  change t (N.d a) = L.d (t a) at hch
  have hz : y - t a ∈ L.complex.cycles j := by
    refine ⟨Submodule.sub_mem _ hy ?_, ?_⟩
    · have h := ht.1.1 j a ha'
      change t a ∈ L.part j
      simpa only [add_zero] using h
    · change L.d (y - t a) = 0
      rw [map_sub, hdy, ← hch, hax, sub_self]
  obtain ⟨c, hc, hbc⟩ := (hqi.2.2 j).2 _ hz
  change y - t a - t c ∈ (L.part (j-1)).map L.d at hbc
  obtain ⟨b, hb, hb'⟩ := hbc
  change L.d b = y - t a - t c at hb'
  refine ⟨⟨a+c, Submodule.add_mem _ ha' hc.1⟩, ⟨b, hb⟩, ?_, ?_⟩
  · change N.d (a+c) = x
    exact (map_add N.d (a : N.X) (c : N.X)).trans
      ((congrArg₂ (fun z v : N.X => z + v) hax (show N.d c = 0 from hc.2)).trans
        (add_zero x))
  · change t (a+c) + L.d b = y
    calc
      _ = t a + t c + L.d b :=
        congrArg (fun z : L.X => z + L.d b) (map_add t (a : N.X) (c : N.X))
      _ = y := by rw [hb']; abel

private theorem semifree_compare {M N L : DGBimodule A} {ι : Type v}
    (hM : SemifreeBasis M ι) {t : N.X →ₗ[k] L.X}
    (ht : IsChainBimoduleMap N L t) (hqi : IsQuasiIso N.complex L.complex t)
    (q : ℤ) {f : M.X →ₗ[k] N.X} {g : M.X →ₗ[k] L.X}
    (hf : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule (q+1) f)
    (hg : IsBimoduleMap M.toGradedBimodule L.toGradedBimodule q g)
    (hfc : homDifferential M N (q+1) f = 0)
    (hfg : t.comp f = homDifferential M L q g) :
    ∃ (a : BimoduleMaps M.toGradedBimodule N.toGradedBimodule q)
      (b : BimoduleMaps M.toGradedBimodule L.toGradedBimodule (q-1)),
      homDifferential M N q a.val = f ∧
      t.comp a.val + homDifferential M L (q-1) b.val = g := by
  classical
  obtain ⟨deg, stage, e, he, univ, hstage⟩ := hM
  let U := evalBasis (N := N) deg e he univ q
  let V := evalBasis (N := L) deg e he univ (q-1)
  let D (s : ι) := N.part (deg s + q) × L.part (deg s + (q-1))
  let a (p : ∀ s, D s) := U.symm (fun s => (p s).1)
  let b (p : ∀ s, D s) := V.symm (fun s => (p s).2)
  have ha (p : ∀ s, D s) (s : ι) : (a p).val (e s) = (p s).1.val :=
    evalBasis_symm_apply (fun s => (p s).1) s
  have hb (p : ∀ s, D s) (s : ι) : (b p).val (e s) = (p s).2.val :=
    evalBasis_symm_apply (fun s => (p s).2) s
  let X (p : ∀ s, D s) (s : ι) :=
    f (e s) + sign (k := k) q • (a p).val (M.d (e s))
  let Y (p : ∀ s, D s) (s : ι) :=
    g (e s) + sign (k := k) (q-1) • (b p).val (M.d (e s))
  let ok (p : ∀ s, D s) (s : ι) (v : D s) :=
    N.d v.1.val = X p s ∧ t v.1.val + L.d v.2.val = Y p s
  have hsame (p p' : ∀ s, D s) (s : ι)
      (h : ∀ r, stage r < stage s → p r = p' r) (v : D s) :
      ok p s v ↔ ok p' s v := by
    have hA := earlier_eq (a p).property (a p').property
      (fun r hr => by rw [ha, ha, h r hr]) (hstage s)
    have hB := earlier_eq (b p).property (b p').property
      (fun r hr => by rw [hb, hb, h r hr]) (hstage s)
    simp only [ok, X, Y, hA, hB]
  have localLift (p : ∀ s, D s) (s : ι)
      (hp : ∀ r, stage r < stage s → ok p r (p r)) :
      ∃ v : D s, ok p s v := by
    let au := (a p).val
    let bv := (b p).val
    have dA : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule (q+1)
        (homDifferential M N q au) := differential_mem (a p).property
    have dB : IsBimoduleMap M.toGradedBimodule L.toGradedBimodule q
        (homDifferential M L (q-1) bv) := by
      simpa only [sub_add_cancel] using differential_mem (b p).property
    have dB' : IsBimoduleMap M.toGradedBimodule L.toGradedBimodule q
        (t.comp au + homDifferential M L (q-1) bv) :=
      (BimoduleMaps M.toGradedBimodule L.toGradedBimodule q).add_mem
        (post_mem (a p).property ht) dB
    have E₁ := earlier_eq dA hf (fun r hr => by
      have h := (hp r hr).1
      change N.d (p r).1.val = f (e r) + sign (k := k) q • au (M.d (e r)) at h
      rw [differential_apply, show au (e r) = (p r).1.val from ha p r, h]
      abel) (hstage s)
    have E₂ := earlier_eq dB' hg (fun r hr => by
      have h := (hp r hr).2
      change t (p r).1.val + L.d (p r).2.val =
        g (e r) + sign (k := k) (q-1) • bv (M.d (e r)) at h
      rw [LinearMap.add_apply, LinearMap.comp_apply, differential_apply,
        show au (e r) = (p r).1.val from ha p r, show bv (e r) = (p r).2.val from hb p r]
      rw [← add_sub_assoc, h]
      abel) (hstage s)
    have hd : M.d (e s) ∈ M.part (deg s + 1) := M.d_mem _ _ (he s)
    have hX : X p s ∈ N.part (deg s+q+1) := by
      rw [show deg s + q + 1 = deg s + (q+1) by omega]
      refine Submodule.add_mem _ (hf.1 _ _ (he s)) (Submodule.smul_mem _ _ ?_)
      rw [show deg s + (q+1) = deg s + 1 + q by omega]
      exact (a p).property.1 _ _ hd
    have hY : Y p s ∈ L.part (deg s+q) := by
      refine Submodule.add_mem _ (hg.1 _ _ (he s)) (Submodule.smul_mem _ _ ?_)
      rw [show deg s + q = deg s + 1 + (q-1) by omega]
      exact (b p).property.1 _ _ hd
    have hf₀ := LinearMap.congr_fun hfc (e s)
    have hfg₀ := LinearMap.congr_fun hfg (e s)
    simp only [differential_apply, LinearMap.zero_apply, LinearMap.comp_apply] at hf₀ hfg₀
    simp only [differential_apply, d_sq_apply, map_zero, smul_zero, sub_zero,
      LinearMap.add_apply, LinearMap.comp_apply] at E₁ E₂
    have hXd : N.d (X p s) = 0 := by
      change N.d (f (e s) + sign (k := k) q • au (M.d (e s))) = 0
      rw [map_add, map_smul, E₁, sub_eq_zero.mp hf₀, sg_succ, neg_smul, neg_add_cancel]
    have hYd : L.d (Y p s) = t (X p s) := by
      change L.d (g (e s) + sign (k := k) (q-1) • bv (M.d (e s))) =
        t (f (e s) + sign (k := k) q • au (M.d (e s)))
      rw [map_add, map_smul, map_add, map_smul, hfg₀, ← E₂, sg_pred]
      module
    obtain ⟨x, y, hx, hy⟩ := qi_liftPair ht hqi _ _ _ hX hY hXd hYd
    refine ⟨(x, ⟨y.val, ?_⟩), hx, hy⟩
    rw [show deg s + (q-1) = deg s + q - 1 by omega]
    exact y.property
  let wf : WellFounded (fun r s => stage r < stage s) := (measure stage).wf
  let rest (s : ι) (p : ∀ r, stage r < stage s → D r) : ∀ r, D r :=
    fun r => if hr : stage r < stage s then p r hr else 0
  let step (s : ι) (p : ∀ r, stage r < stage s → D r) : D s :=
    if h : ∃ v, ok (rest s p) s v then h.choose else 0
  let final := wf.fix step
  have H (s : ι) : ok final s (final s) := by
    induction s using wf.induction with
    | h s ih =>
      let p := rest s (fun r _ => final r)
      have hcut (r : ι) (hr : stage r < stage s) : p r = final r := dif_pos hr
      have hp (r : ι) (hr : stage r < stage s) : ok p r (p r) := by
        rw [hcut r hr]
        exact (hsame p final r (fun x hx => hcut x (lt_trans hx hr)) _).2 (ih r hr)
      have hsol := localLift p s hp
      have hfinal : final s = hsol.choose := by
        change wf.fix step s = _
        rw [WellFounded.fix_eq]
        exact dif_pos hsol
      rw [hfinal]
      exact (hsame p final s hcut _).1 hsol.choose_spec
  refine ⟨a final, b final, ?_, ?_⟩
  · have hEq : (⟨_, differential_mem (a final).property⟩ :
        BimoduleMaps M.toGradedBimodule N.toGradedBimodule (q+1)) = ⟨f, hf⟩ := by
      apply (evalBasis deg e he univ (q+1)).injective
      funext s
      apply Subtype.ext
      change homDifferential M N q (a final).val (e s) = f (e s)
      have hs := (H s).1
      change N.d (final s).1.val = X final s at hs
      rw [differential_apply, ha, hs]
      dsimp only [X]
      abel
    exact congrArg Subtype.val hEq
  · have hd : IsBimoduleMap M.toGradedBimodule L.toGradedBimodule q
        (homDifferential M L (q-1) (b final).val) := by
      simpa only [sub_add_cancel] using differential_mem (b final).property
    have hsum := (BimoduleMaps M.toGradedBimodule L.toGradedBimodule q).add_mem
      (post_mem (a final).property ht) hd
    have hEq : (⟨_, hsum⟩ : BimoduleMaps M.toGradedBimodule L.toGradedBimodule q) =
        ⟨g, hg⟩ := by
      apply (evalBasis deg e he univ q).injective
      funext s
      apply Subtype.ext
      change (t.comp (a final).val + homDifferential M L (q-1) (b final).val) (e s) = g (e s)
      rw [LinearMap.add_apply, LinearMap.comp_apply, differential_apply, ha, hb, ← add_sub_assoc,
        (H s).2]
      dsimp only [Y]
      abel
    exact congrArg Subtype.val hEq

private def homCycles (M N : DGBimodule A) (q : ℤ) :
    Submodule k (M.X →ₗ[k] N.X) :=
  BimoduleMaps M.toGradedBimodule N.toGradedBimodule q ⊓ LinearMap.ker (homDifferential M N q)

private def homBound (M N : DGBimodule A) (q : ℤ) :
    Submodule k (M.X →ₗ[k] N.X) :=
  (BimoduleMaps M.toGradedBimodule N.toGradedBimodule (q-1)).map
    (homDifferential M N (q-1))

private abbrev homCoh (M N : DGBimodule A) (q : ℤ) :=
  homCycles M N q ⧸ (homBound M N q).comap (homCycles M N q).subtype

private theorem homBound_le (M N : DGBimodule A) (q : ℤ) :
    homBound M N q ≤ homCycles M N q := by
  rintro _ ⟨f, hf, rfl⟩
  constructor
  · change IsBimoduleMap M.toGradedBimodule N.toGradedBimodule q _
    simpa only [sub_add_cancel] using differential_mem hf
  · change homDifferential M N q (homDifferential M N (q-1) f) = 0
    simpa only [sub_add_cancel] using differential_sq M N (q-1) f

private def cyclesPost {M N L : DGBimodule A} (q : ℤ)
    {t : N.X →ₗ[k] L.X} (ht : IsChainBimoduleMap N L t) :
    homCycles M N q →ₗ[k] homCycles M L q :=
  ((LinearMap.llcomp k M.X N.X L.X) t ∘ₗ (homCycles M N q).subtype).codRestrict _
    (fun f => by
      refine ⟨post_mem (show IsBimoduleMap M.toGradedBimodule N.toGradedBimodule q f.val from f.property.1) ht, ?_⟩
      change homDifferential M L q (t.comp f.val) = 0
      rw [post_differential ht, show homDifferential M N q f.val = 0 from f.property.2]
      simp)

private def cohPost {M N L : DGBimodule A} (q : ℤ)
    {t : N.X →ₗ[k] L.X} (ht : IsChainBimoduleMap N L t) :
    homCoh M N q →ₗ[k] homCoh M L q :=
  Submodule.mapQ _ _ (cyclesPost q ht) (by
    rintro f ⟨g, hg, hgf⟩
    refine ⟨t.comp g, post_mem hg ht, ?_⟩
    change homDifferential M L (q-1) (t.comp g) = t.comp f.val
    rw [post_differential ht, hgf]
    rfl)

private noncomputable def cohCompare {M N L : DGBimodule A} {ι : Type v}
    (hM : SemifreeBasis M ι) {t : N.X →ₗ[k] L.X} (ht : IsChainBimoduleMap N L t)
    (hqi : IsQuasiIso N.complex L.complex t) (q : ℤ) :
    homCoh M N q ≃ₗ[k] homCoh M L q := by
  refine LinearEquiv.ofBijective (cohPost q ht) ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change Submodule.Quotient.mk (cyclesPost q ht f) = 0 at hz
    obtain ⟨g, hg, hgf⟩ := (Submodule.Quotient.mk_eq_zero _).mp hz
    have he : q-1+1 = q := sub_add_cancel q 1
    have hfb : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule (q-1+1) f.val := by
      rw [he]
      exact f.property.1
    have hfc : homDifferential M N (q-1+1) f.val = 0 := by
      rw [he]
      exact f.property.2
    obtain ⟨a, _, ha, _⟩ := semifree_compare hM ht hqi (q-1) hfb hg hfc hgf.symm
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a.val, a.property, ha⟩
  · intro z
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    have H : t.comp (0 : M.X →ₗ[k] N.X) = homDifferential M L q g.val := by
      rw [show homDifferential M L q g.val = 0 from g.property.2]
      simp
    obtain ⟨a, b, ha, hb⟩ := semifree_compare hM ht hqi q
      ((BimoduleMaps M.toGradedBimodule N.toGradedBimodule (q+1)).zero_mem)
      g.property.1 (map_zero _) H
    let f : homCycles M N q := ⟨a.val, a.property, ha⟩
    refine ⟨Submodule.Quotient.mk f, ?_⟩
    change Submodule.Quotient.mk (cyclesPost q ht f) = Submodule.Quotient.mk g
    apply (Submodule.Quotient.eq _).mpr
    refine ⟨-b.val, (BimoduleMaps _ _ _).neg_mem b.property, ?_⟩
    change homDifferential M L (q-1) (-b.val) = t.comp a.val - g.val
    rw [map_neg, ← hb]
    abel

private def annPart (A : DGAlgebra k) (j : ℤ) : Submodule k (A.A →ₗ[k] k) :=
  LinearMap.ker ((LinearMap.llcomp k (A.part j) A.A k).flip (A.part j).subtype)

private def dualPiece (A : DGAlgebra k) (w j : ℤ) : Submodule k (A.A →ₗ[k] k) :=
  ⨅ (l : ℤ) (_ : l ≠ w-j), annPart A l

private def dualCarrier (A : DGAlgebra k) (w : ℤ) : Submodule k (A.A →ₗ[k] k) :=
  ⨆ j, dualPiece A w j

private theorem dualPiece_le (w j : ℤ) : dualPiece A w j ≤ dualCarrier A w :=
  le_iSup _ j

private theorem dualPiece_intro {w j : ℤ} {p : A.A →ₗ[k] k}
    (h : ∀ l, l ≠ w-j → ∀ y ∈ A.part l, p y = 0) : p ∈ dualPiece A w j := by
  simp only [dualPiece, Submodule.mem_iInf]
  intro l hl
  change p.comp (A.part l).subtype = 0
  ext y
  exact h l hl y.val y.property

private theorem dualPiece_zero {w j : ℤ} {p : A.A →ₗ[k] k}
    (hp : p ∈ dualPiece A w j) (l : ℤ) (hl : l ≠ w-j) (y : A.A) (hy : y ∈ A.part l) :
    p y = 0 := by
  have H : dualPiece A w j ≤ annPart A l := (iInf_le _ l).trans (iInf_le _ hl)
  have h : p.comp (A.part l).subtype = 0 := H hp
  exact LinearMap.congr_fun h ⟨y, hy⟩

private def restrictedPiece (A : DGAlgebra k) (w j : ℤ) : Submodule k (dualCarrier A w) :=
  (dualPiece A w j).comap (dualCarrier A w).subtype


private theorem internal_sup {V : Type*} [AddCommGroup V] [Module k V]
    (p : ℤ → Submodule k V) (hi : iSupIndep p) :
    DirectSum.IsInternal (fun j => (p j).comap (⨆ i, p i).subtype) := by
  let S := ⨆ i, p i
  let q : ℤ → Submodule k S := fun j => (p j).comap S.subtype
  have hmap (j : ℤ) : (q j).map S.subtype = p j := by
    rw [show q j = (p j).comap S.subtype from rfl, Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr (le_iSup p j)
  change DirectSum.IsInternal q
  apply (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top q).2
  constructor
  · rw [iSupIndep_def] at hi ⊢
    intro i
    rw [Submodule.disjoint_def]
    intro x hx hy
    have hm : x.val ∈ (⨆ j, ⨆ (_ : j ≠ i), p j) := by
      have H := Submodule.mem_map_of_mem (f := S.subtype) hy
      rw [Submodule.map_iSup] at H
      simp only [Submodule.map_iSup, hmap] at H
      exact H
    exact Subtype.ext ((Submodule.disjoint_def.mp (hi i)) x.val hx hm)
  · apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    exact iSup_congr hmap

private theorem restricted_internal (A : DGAlgebra k) (w : ℤ) :
    DirectSum.IsInternal (restrictedPiece A w) := by
  refine internal_sup (dualPiece A w) ?_
  rw [iSupIndep_def]
  intro i
  rw [Submodule.disjoint_def]
  intro p hi ho
  have hothers : (⨆ j, ⨆ (_ : j ≠ i), dualPiece A w j) ≤ annPart A (w-i) := by
    refine iSup_le (fun j => iSup_le (fun hj => ?_))
    exact (iInf_le _ (w-i)).trans (iInf_le _ (by omega))
  have hzero : p.comp (A.part (w-i)).subtype = 0 := hothers ho
  apply graded_ext A.internal
  intro l y hy
  change p y = 0
  by_cases hl : l = w-i
  · subst l
    exact LinearMap.congr_fun hzero ⟨y, hy⟩
  · exact dualPiece_zero hi l hl y hy

private noncomputable def dualL (A : DGAlgebra k) (w : ℤ) :
    A.A →ₗ[k] (A.A →ₗ[k] k) →ₗ[k] (A.A →ₗ[k] k) :=
  (LinearMap.llcomp k A.A A.A k).flip.comp ((LinearMap.mul k A.A).flip.comp (twist A (w-1)))

private def dualR (A : DGAlgebra k) :
    A.A →ₗ[k] (A.A →ₗ[k] k) →ₗ[k] (A.A →ₗ[k] k) :=
  (LinearMap.llcomp k A.A A.A k).flip.comp (LinearMap.mul k A.A)

private noncomputable def dualD (A : DGAlgebra k) (w : ℤ) :
    (A.A →ₗ[k] k) →ₗ[k] (A.A →ₗ[k] k) :=
  sign (k := k) w • LinearMap.lcomp k k (A.d.comp (twist A 1))

private theorem dualL_apply (w : ℤ) (a : A.A) (p : A.A →ₗ[k] k) (y : A.A) :
    dualL A w a p y = p (y * twist A (w-1) a) := rfl

private theorem dualR_apply (a : A.A) (p : A.A →ₗ[k] k) (y : A.A) :
    dualR A a p y = p (a * y) := rfl

private theorem dualD_apply (w : ℤ) (p : A.A →ₗ[k] k) (y : A.A) :
    dualD A w p y = sign (k := k) w * p (A.d (twist A 1 y)) := rfl

private theorem sg_neg (j : ℤ) : sign (k := k) (-j) = sign j := by
  have h : Even (-j) ↔ Even j := by simp only [Int.even_iff]; omega
  simp only [sign, h]

private theorem dualD_at {w j : ℤ} {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w j)
    (y : A.A) : dualD A w p y = -(sign (k := k) j * p (A.d y)) := by
  have h : dualD A w p = -(sign (k := k) j • p.comp A.d) := by
    apply graded_ext A.internal
    intro l x hx
    rw [dualD_apply, twist_apply 1 l x hx, one_mul, map_smul, map_smul, smul_eq_mul,
      LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    by_cases hl : l+1 = w-j
    · have hw : w = j + l + 1 := by omega
      nth_rewrite 1 [hw]
      rw [sg_succ, sg_add]
      have hl' := sg_sq (k := k) l
      linear_combination - sign (k := k) j * p (A.d x) * hl'
    · rw [dualPiece_zero hp (l+1) hl _ (A.d_mem _ _ hx)]
      ring
  exact LinearMap.congr_fun h y

private theorem dualL_mem {w i j : ℤ} {a : A.A} (ha : a ∈ A.part i)
    {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w j) :
    dualL A w a p ∈ dualPiece A w (i+j) := by
  apply dualPiece_intro
  intro l hl y hy
  rw [dualL_apply, twist_apply _ _ _ ha, mul_smul_comm, map_smul,
    dualPiece_zero hp (l+i) (by omega) _ (A.mul_mem _ _ _ hy _ ha), smul_zero]

private theorem dualR_mem {w i j : ℤ} {a : A.A} (ha : a ∈ A.part i)
    {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w j) :
    dualR A a p ∈ dualPiece A w (j+i) := by
  apply dualPiece_intro
  intro l hl y hy
  rw [dualR_apply, dualPiece_zero hp (i+l) (by omega) _ (A.mul_mem _ _ _ ha _ hy)]

private theorem dualD_mem {w j : ℤ} {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w j) :
    dualD A w p ∈ dualPiece A w (j+1) := by
  apply dualPiece_intro
  intro l hl y hy
  rw [dualD_at hp, dualPiece_zero hp (l+1) (by omega) _ (A.d_mem _ _ hy), mul_zero, neg_zero]

private theorem restrict_action (w : ℤ)
    (act : A.A →ₗ[k] (A.A →ₗ[k] k) →ₗ[k] (A.A →ₗ[k] k))
    (h : ∀ i j, ∀ a ∈ A.part i, ∀ p ∈ dualPiece A w j,
      act a p ∈ dualPiece A w (i+j)) (a : A.A) (p : dualCarrier A w) :
    act a p.val ∈ dualCarrier A w := by
  apply graded_induct A.internal ((dualCarrier A w).comap (act.flip p.val)) _ a
  intro i a ha
  change act a p.val ∈ dualCarrier A w
  have H : dualCarrier A w ≤ (dualCarrier A w).comap (act a) :=
    iSup_le fun j p hp => dualPiece_le _ _ (h i j a ha p hp)
  exact H p.property

private noncomputable def restrictAction (w : ℤ)
    (act : A.A →ₗ[k] (A.A →ₗ[k] k) →ₗ[k] (A.A →ₗ[k] k))
    (h : ∀ i j, ∀ a ∈ A.part i, ∀ p ∈ dualPiece A w j,
      act a p ∈ dualPiece A w (i+j)) :
    A.A →ₗ[k] dualCarrier A w →ₗ[k] dualCarrier A w where
  toFun a := (act a).restrict (fun p hp => restrict_action w act h a ⟨p, hp⟩)
  map_add' a b := by ext p y; exact LinearMap.congr_fun (LinearMap.congr_fun (map_add act a b) p.val) y
  map_smul' c a := by ext p y; exact LinearMap.congr_fun (LinearMap.congr_fun (map_smul act c a) p.val) y

private noncomputable def dualGraded (A : DGAlgebra k) (w : ℤ) : GradedBimodule A where
  X := ModuleCat.of k (dualCarrier A w)
  part := restrictedPiece A w
  internal := restricted_internal A w
  left := restrictAction w (dualL A w) (fun _ _ _ ha _ hp => dualL_mem ha hp)
  right := restrictAction w (dualR A) (fun i j _ ha _ hp => by
    rw [add_comm i j]
    exact dualR_mem ha hp)
  left_one p := by
    apply Subtype.ext
    ext y
    change p.val (y * twist A (w-1) 1) = p.val y
    rw [twist_one, mul_one]
  right_one p := by
    apply Subtype.ext
    ext y
    change p.val (1 * y) = p.val y
    rw [one_mul]
  left_mul a b p := by
    apply Subtype.ext
    ext y
    change p.val (y * twist A (w-1) (a*b)) = p.val ((y * twist A (w-1) a) * twist A (w-1) b)
    rw [twist_mul, mul_assoc]
  right_mul a b p := by
    apply Subtype.ext
    ext y
    change p.val ((a*b) * y) = p.val (a * (b * y))
    rw [mul_assoc]
  commute a b p := by
    apply Subtype.ext
    ext y
    change p.val (b * (y * twist A (w-1) a)) = p.val ((b*y) * twist A (w-1) a)
    rw [mul_assoc]
  left_mem _ _ _ ha _ hp := dualL_mem ha hp
  right_mem _ _ _ hp _ ha := dualR_mem ha hp

private theorem dualDL {w i j : ℤ} {a : A.A} (ha : a ∈ A.part i)
    {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w j) :
    dualD A w (dualL A w a p) =
      dualL A w (A.d a) p + sign (k := k) i • dualL A w a (dualD A w p) := by
  apply graded_ext A.internal
  intro l y hy
  rw [dualD_at (dualL_mem ha hp), LinearMap.add_apply, LinearMap.smul_apply,
    dualL_apply, dualL_apply, dualL_apply, twist_apply _ _ _ ha,
    twist_apply _ _ _ (A.d_mem _ _ ha), mul_smul_comm, mul_smul_comm, mul_smul_comm,
    map_smul, map_smul, map_smul, dualD_at hp, A.leibniz _ _ hy, map_add, map_smul]
  simp only [smul_eq_mul, sg_add i j, mul_add (w-1) i 1, mul_one, sg_add ((w-1)*i) (w-1)]
  by_cases h : i+j+l+1 = w
  · have hw : w-1 = i+j+l := by omega
    have hs : sign (k := k) (w-1) = sign (k := k) i * sign (k := k) j * sign (k := k) l := by
      rw [hw, sg_add, sg_add]
    rw [hs]
    ring
  · rw [dualPiece_zero hp (l+(i+1)) (by omega) _ (A.mul_mem _ _ _ hy _ (A.d_mem _ _ ha))]
    ring

private theorem dualDR {w i j : ℤ} {a : A.A} (ha : a ∈ A.part j)
    {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w i) :
    dualD A w (dualR A a p) =
      dualR A a (dualD A w p) + sign (k := k) i • dualR A (A.d a) p := by
  ext y
  rw [dualD_at (dualR_mem ha hp), LinearMap.add_apply, LinearMap.smul_apply,
    dualR_apply, dualR_apply, dualR_apply, dualD_at hp, A.leibniz _ _ ha, map_add, map_smul]
  simp only [smul_eq_mul, sg_add i j]
  ring


private theorem dualCarrier_ext (A : DGAlgebra k) (w : ℤ)
    (f g : (A.A →ₗ[k] k) →ₗ[k] (A.A →ₗ[k] k))
    (h : ∀ j, ∀ x ∈ dualPiece A w j, f x = g x)
    (x : dualCarrier A w) : f x.val = g x.val :=
  Submodule.iSup_induction (dualPiece A w) (motive := fun y => f y = g y) x.property h
    (by simp) (fun a b ha hb => by simp [ha, hb])

private theorem dualDD (A : DGAlgebra k) (w : ℤ) (x : dualCarrier A w) :
    dualD A w (dualD A w x.val) = 0 := by
  refine dualCarrier_ext A w ((dualD A w).comp (dualD A w)) 0 ?_ x
  intro j y hy
  ext z
  change dualD A w (dualD A w y) z = 0
  rw [dualD_at (dualD_mem hy), dualD_at hy]
  have hs : A.d (A.d z) = 0 := LinearMap.congr_fun A.sq z
  simp only [hs, map_zero, mul_zero, neg_zero]

private noncomputable def dualDG (A : DGAlgebra k) (w : ℤ) : DGBimodule A where
  toGradedBimodule := dualGraded A w
  d := (dualD A w).restrict (fun p hp =>
    (show dualCarrier A w ≤ (dualCarrier A w).comap (dualD A w) from
      iSup_le fun j p hp => dualPiece_le _ _ (dualD_mem hp)) hp)
  sq := by
    apply LinearMap.ext
    intro p
    exact Subtype.ext (dualDD A w p)
  d_mem _ _ hp := dualD_mem hp
  d_left i a ha p := by
    apply Subtype.ext
    change dualD A w (dualL A w a p.val) =
      dualL A w (A.d a) p.val + sign (k := k) i • dualL A w a (dualD A w p.val)
    exact dualCarrier_ext A w ((dualD A w).comp (dualL A w a))
      (dualL A w (A.d a) + sign (k := k) i • (dualL A w a).comp (dualD A w))
      (fun _ _ hx => dualDL ha hx) p
  d_right i p hp a := by
    apply Subtype.ext
    change dualD A w (dualR A a p.val) =
      dualR A a (dualD A w p.val) + sign (k := k) i • dualR A (A.d a) p.val
    have H : (dualD A w).comp ((dualR A).flip p.val) =
        (dualR A).flip (dualD A w p.val) +
          sign (k := k) i • ((dualR A).flip p.val).comp A.d := by
      apply graded_ext A.internal
      intro j x hx
      exact dualDR hx (show p.val ∈ dualPiece A w i from hp)
    exact LinearMap.congr_fun H a

private theorem factor_extend {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module k E] [Module k F] (d : E →ₗ[k] F) (f : E →ₗ[k] k)
    (hf : d.ker ≤ f.ker) : ∃ g : F →ₗ[k] k, g.comp d = f := by
  let fr : d.range →ₗ[k] k := (d.ker.liftQ f hf).comp d.quotKerEquivRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fr
  refine ⟨g, ?_⟩
  ext x
  have he := LinearMap.congr_fun hg (d.quotKerEquivRange (Submodule.Quotient.mk x))
  have hfr : fr (d.quotKerEquivRange (Submodule.Quotient.mk x)) = f x := by
    change d.ker.liftQ f hf (d.quotKerEquivRange.symm
      (d.quotKerEquivRange (Submodule.Quotient.mk x))) = f x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  exact he.trans hfr

private noncomputable def extendPiece {V : Type*} [AddCommGroup V] [Module k V]
    {p : ℤ → Submodule k V} (h : DirectSum.IsInternal p) {j : ℤ}
    (f : p j →ₗ[k] k) : V →ₗ[k] k :=
  gradedMap h (fun l => if hl : l = j then hl ▸ f else 0)

private theorem extendPiece_at {V : Type*} [AddCommGroup V] [Module k V]
    {p : ℤ → Submodule k V} (h : DirectSum.IsInternal p) {j : ℤ}
    (f : p j →ₗ[k] k) (x : p j) : extendPiece h f x.val = f x := by
  rw [extendPiece, gradedMap_apply h _ x.property, dif_pos rfl]

private theorem extendPiece_zero {V : Type*} [AddCommGroup V] [Module k V]
    {p : ℤ → Submodule k V} (h : DirectSum.IsInternal p) {j : ℤ}
    (f : p j →ₗ[k] k) {l : ℤ} (hl : l ≠ j) (x : p l) :
    extendPiece h f x.val = 0 := by
  rw [extendPiece, gradedMap_apply h _ x.property, dif_neg hl, LinearMap.zero_apply]

private theorem sg_lact (i j l w : ℤ) (h : i+j+l = w) :
    sign (k := k) ((w-1)*i) = sign (k := k) (i*(j+l)) := by
  have he : Even (i*(i-1)) := by
    rw [Int.even_iff, Int.mul_emod]
    have h₀ : i % 2 = 0 ∨ (i-1) % 2 = 0 := by omega
    rcases h₀ with h₀ | h₀ <;> simp [h₀]
  rw [← h, show (i+j+l-1)*i = i*(j+l) + i*(i-1) by ring, sg_add]
  have hs : sign (k := k) (i*(i-1)) = 1 := if_pos he
  rw [hs, mul_one]

private theorem dualLeftAt {w i j l : ℤ} {a : A.A} (ha : a ∈ A.part i)
    {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w j)
    {y : A.A} (hy : y ∈ A.part l) :
    dualL A w a p y = sign (k := k) (i*(j+l)) * p (y*a) := by
  rw [dualL_apply, twist_apply _ _ _ ha, mul_smul_comm, map_smul, smul_eq_mul]
  by_cases h : i+j+l = w
  · rw [sg_lact i j l w h]
  · rw [dualPiece_zero hp (l+i) (by omega) _ (A.mul_mem _ _ _ hy _ ha), mul_zero, mul_zero]

private theorem dual_exact {w j : ℤ} {p : A.A →ₗ[k] k} (hp : p ∈ dualPiece A w j)
    (hv : ∀ y ∈ (diagonal A).complex.cycles (w-j), p y = 0) :
    ∃ a ∈ dualPiece A w (j-1), dualD A w a = p := by
  let f := p.comp (A.part (w-j)).subtype
  let d := A.d.comp (A.part (w-j)).subtype
  have hk : d.ker ≤ f.ker := by
    intro x hx
    exact hv x.val ⟨x.property, hx⟩
  obtain ⟨g, hg⟩ := factor_extend d f hk
  let r := w-(j-1)
  let a := extendPiece A.internal (-sign (k := k) (j-1) • g.comp (A.part r).subtype)
  have ha : a ∈ dualPiece A w (j-1) := by
    apply dualPiece_intro
    intro l hl y hy
    exact extendPiece_zero A.internal _ hl ⟨y, hy⟩
  refine ⟨a, ha, ?_⟩
  apply graded_ext A.internal
  intro l y hy
  by_cases hl : l = w-j
  · subst l
    have hdy : A.d y ∈ A.part r := by
      dsimp only [r]
      rw [show w-(j-1) = w-j+1 by omega]
      exact A.d_mem _ _ hy
    have h₀ : a (A.d y) = -sign (k := k) (j-1) * p y := by
      have h := extendPiece_at A.internal (-sign (k := k) (j-1) • g.comp (A.part r).subtype)
        ⟨A.d y, hdy⟩
      change a (A.d y) = -sign (k := k) (j-1) * g (A.d y) at h
      rw [h]
      have h' := LinearMap.congr_fun hg ⟨y, hy⟩
      change g (A.d y) = p y at h'
      rw [h']
    rw [dualD_at ha, h₀, neg_mul, mul_neg, neg_neg, ← mul_assoc, sg_sq, one_mul]
  · have hd := dualD_mem ha
    rw [sub_add_cancel] at hd
    rw [dualPiece_zero hd l hl y hy, dualPiece_zero hp l hl y hy]

set_option maxHeartbeats 1200000 in
private theorem pairing_comparison (R : DiagonalResolution A) (w : ℤ)
    (h : ShiftedDuality R w) :
    ∃ t : R.P.X →ₗ[k] (dualDG A w).X,
    IsChainBimoduleMap R.P (dualDG A w) t ∧ IsQuasiIso R.P.complex (dualDG A w).complex t := by
  obtain ⟨b, hdeg, hl, hr, hd, hnon⟩ := h
  have hpart (j : ℤ) (x : R.P.X) (hx : x ∈ R.P.part j) : b x ∈ dualPiece A w j := by
    apply dualPiece_intro
    intro l hl y hy
    exact hdeg j l (by omega) x hx y hy
  let t : R.P.X →ₗ[k] (dualDG A w).X :=
    b.codRestrict (dualCarrier A w) (fun x => graded_induct R.P.internal
      ((dualCarrier A w).comap b) (fun j y hy => dualPiece_le w j (hpart j y hy)) x)
  have hgr (i : ℤ) (x : R.P.X) (hx : x ∈ R.P.part i) :
      t x ∈ (dualDG A w).part i := hpart i x hx
  have hchain : t.comp R.P.d = (dualDG A w).d.comp t := by
    apply graded_ext R.P.internal
    intro i x hx
    apply Subtype.ext
    ext y
    change b (R.P.d x) y = dualD A w (b x) y
    rw [dualD_at (hpart i x hx), hd i x hx]
  refine ⟨t, ⟨⟨?_, ?_, ?_⟩, hchain⟩, ⟨hgr, hchain, ?_⟩⟩
  · intro i x hx
    simpa only [add_zero] using hgr i x hx
  · intro i a ha x
    rw [zero_mul, sg_zero, one_smul]
    have e : b.comp (R.P.left a) = (dualL A w a).comp b := by
      apply graded_ext R.P.internal
      intro j x hx
      apply graded_ext A.internal
      intro l y hy
      change b (R.P.left a x) y = dualL A w a (b x) y
      rw [dualLeftAt ha (hpart j x hx) hy, hl i j l a ha x hx y hy]
    exact Subtype.ext (LinearMap.congr_fun e x)
  · intro a x
    apply Subtype.ext
    ext y
    exact hr a x y
  · intro j
    constructor
    · intro x hx htx
      apply (hnon j).1 x hx
      intro y hy
      obtain ⟨p, hp, hp'⟩ := htx
      have hp₀ : p.val ∈ dualPiece A w (j-1) := hp
      have hpy : dualD A w p.val y = b x y := LinearMap.congr_fun (congrArg Subtype.val hp') y
      have hz := dualD_at hp₀ (y : A.A)
      have hdy : A.d y = 0 := hy.2
      rw [hdy, map_zero, mul_zero, neg_zero] at hz
      exact hpy.symm.trans hz
    · intro p hp
      have hp₀ : p.val ∈ dualPiece A w j := hp.1
      have hp₁ : dualD A w p.val = 0 := congrArg Subtype.val
        (show (dualDG A w).d p = 0 from hp.2)
      let C := (diagonal A).complex.cycles (w-j)
      let B := ((diagonal A).complex.boundaries (w-j)).comap C.subtype
      have hb : B ≤ (p.val.comp C.subtype).ker := by
        intro y hy
        obtain ⟨z, _, hz⟩ := hy
        have h := LinearMap.congr_fun hp₁ z
        change dualD A w p.val z = 0 at h
        have h' := (dualD_at hp₀ (z : A.A)).symm.trans h
        rw [neg_eq_zero, mul_eq_zero] at h'
        have hs : sign (k := k) j ≠ 0 := by unfold sign; split_ifs <;> simp
        exact (congrArg p.val hz).symm.trans (h'.resolve_left hs)
      let f : (diagonal A).complex.cohomology (w-j) →ₗ[k] k := B.liftQ _ hb
      obtain ⟨x, hx, hxf⟩ := (hnon j).2 f
      have hdiff : p.val - b x ∈ dualPiece A w j := Submodule.sub_mem _ hp₀ (hpart j x hx.1)
      have hv (y : A.A) (hy : y ∈ C) : (p.val - b x) y = 0 := by
        have h := hxf ⟨y, hy⟩
        change b x y = p.val y at h
        exact sub_eq_zero.mpr h.symm
      obtain ⟨a, ha, ha'⟩ := dual_exact hdiff hv
      exact ⟨x, hx, ⟨⟨a, dualPiece_le _ _ ha⟩, ha, Subtype.ext ha'⟩⟩

private noncomputable def traceEval (P : DGBimodule A) (w : ℤ) :
    (P.X →ₗ[k] (dualDG A w).X) →ₗ[k] (P.X →ₗ[k] k) :=
  LinearMap.llcomp k P.X (dualDG A w).X k
    ((LinearMap.applyₗ (R := k) (M₂ := k) (1 : A.A)).comp (dualCarrier A w).subtype)

private theorem traceEval_at {P : DGBimodule A} {w : ℤ} (f : P.X →ₗ[k] (dualDG A w).X)
    (x : P.X) : traceEval P w f x = (f x).val 1 := rfl

private theorem traceEval_right {P : DGBimodule A} {w q : ℤ}
    {f : P.X →ₗ[k] (dualDG A w).X}
    (hf : IsBimoduleMap P.toGradedBimodule (dualDG A w).toGradedBimodule q f) (x : P.X) (a : A.A) :
    traceEval P w f (P.right a x) = (f x).val a := by
  rw [traceEval_at, hf.2.2]
  change (f x).val (a*1) = _
  rw [mul_one]

private theorem traceEval_inj {P : DGBimodule A} {w q : ℤ}
    {f g : P.X →ₗ[k] (dualDG A w).X}
    (hf : IsBimoduleMap P.toGradedBimodule (dualDG A w).toGradedBimodule q f)
    (hg : IsBimoduleMap P.toGradedBimodule (dualDG A w).toGradedBimodule q g)
    (h : traceEval P w f = traceEval P w g) : f = g := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  ext a
  rw [← traceEval_right hf, h, traceEval_right hg]

private theorem traceEval_support {P : DGBimodule A} {w q : ℤ}
    {f : P.X →ₗ[k] (dualDG A w).X}
    (hf : IsBimoduleMap P.toGradedBimodule (dualDG A w).toGradedBimodule q f)
    (j : ℤ) (hj : j ≠ w-q) (x : P.X) (hx : x ∈ P.part j) : traceEval P w f x = 0 :=
  dualPiece_zero (show (f x).val ∈ dualPiece A w (j+q) from hf.1 j x hx)
    0 (by omega) 1 A.one_mem

private theorem traceEval_comm {P : DGBimodule A} {w q : ℤ}
    {f : P.X →ₗ[k] (dualDG A w).X}
    (hf : IsBimoduleMap P.toGradedBimodule (dualDG A w).toGradedBimodule q f) :
    P.commutators ≤ (traceEval P w f).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, a, ha, x, hx, rfl⟩
  change traceEval P w f (P.left a x - sign (k := k) (i*j) • P.right a x) = 0
  rw [map_sub, map_smul, traceEval_right hf, traceEval_at, hf.2.1 i a ha]
  change sign (k := k) (q*i) * dualL A w a (f x).val 1 -
    sign (k := k) (i*j) * (f x).val a = 0
  rw [dualLeftAt ha (show (f x).val ∈ dualPiece A w (j+q) from hf.1 j x hx) A.one_mem,
    add_zero, one_mul, ← mul_assoc, ← sg_add]
  have he : q*i + i*(j+q) = i*j + (q*i+q*i) := by ring
  rw [he, sg_add, sg_twice, mul_one, sub_self]

private theorem algebra_d_one (A : DGAlgebra k) : A.d 1 = 0 := by
  have h := A.leibniz 0 1 A.one_mem 1
  rw [one_mul, mul_one, one_mul, sg_zero, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero (A.d 1)).symm)

private theorem traceEval_d (P : DGBimodule A) (w q : ℤ)
    (f : P.X →ₗ[k] (dualDG A w).X) (x : P.X) :
    traceEval P w (homDifferential P (dualDG A w) q f) x =
      -sign (k := k) q * traceEval P w f (P.d x) := by
  rw [traceEval_at, differential_apply]
  change dualD A w (f x).val 1 - sign (k := k) q * (f (P.d x)).val 1 =
    -sign (k := k) q * traceEval P w f (P.d x)
  rw [dualD_apply, twist_one, algebra_d_one, map_zero, mul_zero, zero_sub, traceEval_at, neg_mul]

private theorem sg_balance (i j q : ℤ) :
    sign (k := k) (q*i) * sign (k := k) (i*(j+q)) = sign (k := k) (i*j) := by
  rw [← sg_add, show q*i+i*(j+q) = i*j+(q*i+q*i) by ring, sg_add, sg_twice, mul_one]

private theorem traceEval_lift (P : DGBimodule A) (w q : ℤ) (χ : P.X →ₗ[k] k)
    (hχ : ∀ j, j ≠ w-q → ∀ x ∈ P.part j, χ x = 0)
    (hcomm : P.commutators ≤ χ.ker) :
    ∃ f : P.X →ₗ[k] (dualDG A w).X,
      IsBimoduleMap P.toGradedBimodule (dualDG A w).toGradedBimodule q f ∧ traceEval P w f = χ := by
  let F : P.X →ₗ[k] A.A →ₗ[k] k :=
    ((LinearMap.llcomp k A.A P.X k) χ).comp P.right.flip
  have F_at (x : P.X) (y : A.A) : F x y = χ (P.right y x) := rfl
  have hF (j : ℤ) (x : P.X) (hx : x ∈ P.part j) : F x ∈ dualPiece A w (j+q) := by
    apply dualPiece_intro
    intro l hl y hy
    exact hχ (j+l) (by omega) _ (P.right_mem _ _ _ hx _ hy)
  let f : P.X →ₗ[k] (dualDG A w).X :=
    F.codRestrict _ (fun x => graded_induct P.internal ((dualCarrier A w).comap F)
      (fun j y hy => dualPiece_le _ _ (hF j y hy)) x)
  refine ⟨f, ⟨hF, ?_, ?_⟩, ?_⟩
  · intro i a ha x
    have H : F.comp (P.left a) = sign (k := k) (q*i) • (dualL A w a).comp F := by
      apply graded_ext P.internal
      intro j z hz
      apply graded_ext A.internal
      intro l y hy
      change χ (P.right y (P.left a z)) =
        sign (k := k) (q*i) * dualL A w a (F z) y
      rw [dualLeftAt ha (hF j z hz) hy, ← mul_assoc, show j+q+l = (j+l)+q by omega, sg_balance, F_at,
        P.right_mul, ← P.commute]
      have hmem : P.left a (P.right y z) -
          sign (k := k) (i*(j+l)) • P.right a (P.right y z) ∈ P.commutators :=
        Submodule.subset_span ⟨i, j+l, a, ha, P.right y z, P.right_mem _ _ _ hz _ hy, rfl⟩
      have hh : χ (P.left a (P.right y z) -
        sign (k := k) (i*(j+l)) • P.right a (P.right y z)) = 0 := hcomm hmem
      rw [map_sub, map_smul, sub_eq_zero] at hh
      exact hh
    exact Subtype.ext (LinearMap.congr_fun H x)
  · intro a x
    apply Subtype.ext
    ext y
    change χ (P.right y (P.right a x)) = χ (P.right (a*y) x)
    rw [P.right_mul]
  · ext x
    change χ (P.right 1 x) = χ x
    rw [P.right_one]

private abbrev hhRelations (P : DGBimodule A) (i : ℤ) :=
  (P.part (-i-1)).map P.d ⊔ P.commutators

private noncomputable def projectFunctional (P : DGBimodule A) (n : ℤ) (χ : P.X →ₗ[k] k) :
    P.X →ₗ[k] k :=
  extendPiece P.internal (χ.comp (P.part n).subtype)

private theorem project_comm (P : DGBimodule A) (n : ℤ) (χ : P.X →ₗ[k] k)
    (hχ : P.commutators ≤ χ.ker) : P.commutators ≤ (projectFunctional P n χ).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, j, a, ha, x, hx, rfl⟩
  let y := P.left a x - sign (k := k) (i*j) • P.right a x
  have hy : y ∈ P.part (i+j) := by
    refine Submodule.sub_mem _ (P.left_mem _ _ _ ha _ hx) (Submodule.smul_mem _ _ ?_)
    rw [add_comm]
    exact P.right_mem _ _ _ hx _ ha
  change projectFunctional P n χ y = 0
  by_cases h : i+j = n
  · rw [h] at hy
    change extendPiece P.internal (χ.comp (P.part n).subtype) y = 0
    rw [extendPiece_at P.internal _ ⟨y, hy⟩]
    exact hχ (Submodule.subset_span ⟨i, j, a, ha, x, hx, rfl⟩)
  · exact extendPiece_zero P.internal _ h ⟨y, hy⟩

private theorem trace_cycle_d {P : DGBimodule A} {w q : ℤ}
    (f : homCycles P (dualDG A w) q) (x : P.X) :
    traceEval P w f.val (P.d x) = 0 := by
  have hD : homDifferential P (dualDG A w) q f.val = 0 := f.property.2
  have h := traceEval_d P w q f.val x
  rw [hD, map_zero, LinearMap.zero_apply, eq_comm, mul_eq_zero] at h
  have hs : -sign (k := k) q ≠ 0 := by unfold sign; split_ifs <;> simp
  exact h.resolve_left hs

private noncomputable def traceOnCycles (R : DiagonalResolution A) (w i : ℤ) :
    homCycles R.P (dualDG A w) (w+i) →ₗ[k] Module.Dual k (HochschildHomology R i) where
  toFun f := ((hhRelations R.P i).comap (HochschildCycles R.P i).subtype).liftQ
    ((traceEval R.P w f.val).comp (HochschildCycles R.P i).subtype) (by
      have ht : hhRelations R.P i ≤ (traceEval R.P w f.val).ker := by
        apply sup_le
        · rintro _ ⟨x, _, rfl⟩
          exact trace_cycle_d f x
        · exact traceEval_comm f.property.1
      exact fun x hx => ht hx)
  map_add' f g := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change traceEval R.P w (f.val+g.val) x.val =
      traceEval R.P w f.val x.val + traceEval R.P w g.val x.val
    rw [map_add, LinearMap.add_apply]
  map_smul' a f := by
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change traceEval R.P w (a • f.val) x.val = a • traceEval R.P w f.val x.val
    rw [map_smul, LinearMap.smul_apply]

private noncomputable def traceOnCoh (R : DiagonalResolution A) (w i : ℤ) :
    homCoh R.P (dualDG A w) (w+i) →ₗ[k] Module.Dual k (HochschildHomology R i) :=
  ((homBound R.P (dualDG A w) (w+i)).comap (homCycles R.P (dualDG A w) (w+i)).subtype).liftQ
    (traceOnCycles R w i) (by
      intro f hf
      obtain ⟨g, hg, hgf⟩ := hf
      apply LinearMap.ext
      intro z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      change traceEval R.P w f.val x.val = 0
      change homDifferential R.P (dualDG A w) (w+i-1) g = f.val at hgf
      rw [← hgf, traceEval_d, show traceEval R.P w g (R.P.d x.val) = 0 from
        traceEval_comm hg x.property.2, mul_zero])

set_option maxHeartbeats 1200000 in
private noncomputable def traceEquiv (R : DiagonalResolution A) (w i : ℤ) :
    homCoh R.P (dualDG A w) (w+i) ≃ₗ[k] Module.Dual k (HochschildHomology R i) := by
  classical
  let P := R.P
  let q := w+i
  let S := P.commutators
  let C := HochschildCycles P i
  let K := hhRelations P i
  have hk : S ≤ K := le_sup_right
  have hq : w-q = -i := by dsimp [q]; omega
  refine LinearEquiv.ofBijective (traceOnCoh R w i) ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    let χ := traceEval P w f.val
    have hχ (x : C) : χ x.val = 0 := by
      have h := LinearMap.congr_fun hz (Submodule.Quotient.mk x)
      exact h
    let d := (S.mkQ.comp P.d).comp (P.part (-i)).subtype
    have hker : d.ker ≤ (χ.comp (P.part (-i)).subtype).ker := by
      intro x hx
      have hdx : P.d x.val ∈ S := (Submodule.Quotient.mk_eq_zero S).mp hx
      exact hχ ⟨x.val, x.property, hdx⟩
    obtain ⟨ψ, hψ⟩ := factor_extend d (χ.comp (P.part (-i)).subtype) hker
    let χ' := -sign (k := k) (q-1) • ψ.comp S.mkQ
    have hχ' : S ≤ χ'.ker := by
      intro x hx
      have h := (Submodule.Quotient.mk_eq_zero S).mpr hx
      change -sign (k := k) (q-1) * ψ (S.mkQ x) = 0
      rw [Submodule.mkQ_apply, h, map_zero, mul_zero]
    have hdeg : w-(q-1) = -i+1 := by omega
    let η := projectFunctional P (-i+1) χ'
    obtain ⟨g, hg, hgχ⟩ := traceEval_lift P w (q-1) η
      (fun j hj x hx => extendPiece_zero P.internal _ (by omega) ⟨x, hx⟩)
      (project_comm P (-i+1) χ' hχ')
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨g, hg, ?_⟩
    have hD : IsBimoduleMap P.toGradedBimodule (dualDG A w).toGradedBimodule q
        (homDifferential P (dualDG A w) (q-1) g) := by
      simpa only [sub_add_cancel] using differential_mem hg
    apply traceEval_inj hD f.property.1
    apply graded_ext P.internal
    intro j x hx
    by_cases hj : j = -i
    · subst j
      rw [traceEval_d, hgχ]
      have hh := LinearMap.congr_fun hψ (⟨x, hx⟩ : P.part (-i))
      change ψ (S.mkQ (P.d x)) = χ x at hh
      have hdy := P.d_mem _ _ hx
      change _ * extendPiece P.internal (χ'.comp (P.part (-i+1)).subtype) (P.d x) = χ x
      rw [extendPiece_at P.internal _ ⟨P.d x, hdy⟩]
      change -sign (k := k) (q-1) * (-sign (k := k) (q-1) * ψ (S.mkQ (P.d x))) = χ x
      rw [hh, ← mul_assoc, neg_mul_neg, sg_sq, one_mul]
    · rw [traceEval_support hD j (by omega) x hx,
        traceEval_support (show IsBimoduleMap _ _ q f.val from f.property.1) j (by omega) x hx]
  · intro f
    let π : C →ₗ[k] P.X ⧸ K := K.mkQ.comp C.subtype
    have hker : π.ker ≤ (f.comp (K.comap C.subtype).mkQ).ker := by
      intro x hx
      have hx' : x.val ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hx
      change f (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero (K.comap C.subtype)).mpr hx', map_zero]
    obtain ⟨ψ, hψ⟩ := factor_extend π (f.comp (K.comap C.subtype).mkQ) hker
    let χ := ψ.comp K.mkQ
    have hk' : K ≤ χ.ker := by
      intro x hx
      change ψ (Submodule.Quotient.mk x) = 0
      rw [(Submodule.Quotient.mk_eq_zero K).mpr hx, map_zero]
    let η := projectFunctional P (-i) χ
    obtain ⟨g, hg, hgχ⟩ := traceEval_lift P w q η
      (fun j hj x hx => extendPiece_zero P.internal _ (by omega) ⟨x, hx⟩)
      (project_comm P (-i) χ (hk.trans hk'))
    have hD : homDifferential P (dualDG A w) q g = 0 := by
      apply traceEval_inj (differential_mem hg) ((BimoduleMaps _ _ (q+1)).zero_mem)
      apply graded_ext P.internal
      intro j x hx
      rw [traceEval_d, hgχ, map_zero, LinearMap.zero_apply]
      have hdx := P.d_mem _ _ hx
      by_cases hj : j+1 = -i
      · have hmem : P.d x ∈ K := by
          exact (show (P.part (-i-1)).map P.d ≤ K from le_sup_left)
            ⟨x, by rwa [show -i-1 = j by omega], rfl⟩
        rw [hj] at hdx
        change _ * extendPiece P.internal (χ.comp (P.part (-i)).subtype) (P.d x) = 0
        rw [extendPiece_at P.internal _ ⟨P.d x, hdx⟩]
        change -sign (k := k) q * χ (P.d x) = 0
        rw [show χ (P.d x) = 0 from hk' hmem, mul_zero]
      · change _ * extendPiece P.internal (χ.comp (P.part (-i)).subtype) (P.d x) = 0
        rw [extendPiece_zero P.internal _ hj ⟨P.d x, hdx⟩, mul_zero]
    refine ⟨Submodule.Quotient.mk (⟨g, hg, hD⟩ : homCycles P (dualDG A w) q), ?_⟩
    apply LinearMap.ext
    intro z
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change traceEval P w g x.val = f (Submodule.Quotient.mk x)
    rw [hgχ]
    change extendPiece P.internal (χ.comp (P.part (-i)).subtype) x.val = _
    rw [extendPiece_at P.internal _ ⟨x.val, x.property.1⟩]
    exact LinearMap.congr_fun hψ x

private theorem pre_mem {M N L : DGBimodule A} {q : ℤ}
    {s : M.X →ₗ[k] N.X} {f : N.X →ₗ[k] L.X}
    (hs : IsChainBimoduleMap M N s)
    (hf : IsBimoduleMap N.toGradedBimodule L.toGradedBimodule q f) :
    IsBimoduleMap M.toGradedBimodule L.toGradedBimodule q (f.comp s) := by
  simpa only [zero_add] using comp_mem hs.1 hf

private theorem pre_differential {M N L : DGBimodule A} {q : ℤ}
    {s : M.X →ₗ[k] N.X} {f : N.X →ₗ[k] L.X} (hs : IsChainBimoduleMap M N s) :
    homDifferential M L q (f.comp s) = (homDifferential N L q f).comp s := by
  ext x
  have h := LinearMap.congr_fun hs.2 x
  simp only [LinearMap.comp_apply] at h
  simp only [differential_apply, LinearMap.comp_apply, h]

private def cyclesPre {M N L : DGBimodule A} (q : ℤ)
    {s : M.X →ₗ[k] N.X} (hs : IsChainBimoduleMap M N s) :
    homCycles N L q →ₗ[k] homCycles M L q :=
  ((LinearMap.llcomp k M.X N.X L.X).flip s ∘ₗ (homCycles N L q).subtype).codRestrict _
    (fun f => by
      refine ⟨pre_mem hs (show IsBimoduleMap N.toGradedBimodule L.toGradedBimodule q f.val from f.property.1), ?_⟩
      change homDifferential M L q (f.val.comp s) = 0
      rw [pre_differential hs, show homDifferential N L q f.val = 0 from f.property.2]
      simp)

private def cohPre {M N L : DGBimodule A} (q : ℤ)
    {s : M.X →ₗ[k] N.X} (hs : IsChainBimoduleMap M N s) :
    homCoh N L q →ₗ[k] homCoh M L q :=
  Submodule.mapQ _ _ (cyclesPre q hs) (by
    rintro f ⟨g, hg, hgf⟩
    refine ⟨g.comp s, pre_mem hs hg, ?_⟩
    change homDifferential M L (q-1) (g.comp s) = f.val.comp s
    rw [pre_differential hs, hgf]
    rfl)

private theorem finite_retract {P F N : DGBimodule A} (hR : HomotopyRetract P F)
    (q : ℤ) [Module.Finite k (homCoh F N q)] : Module.Finite k (homCoh P N q) := by
  obtain ⟨s, r, h, hs, hr, hh, he⟩ := hR
  apply Module.Finite.of_injective (cohPre (L := N) q hr)
  have hleft : Function.LeftInverse (cohPre (L := N) q hs) (cohPre (L := N) q hr) := by
    intro z
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change Submodule.Quotient.mk (cyclesPre q hs (cyclesPre q hr f)) = Submodule.Quotient.mk f
    apply (Submodule.Quotient.eq _).mpr
    have hf : IsBimoduleMap P.toGradedBimodule N.toGradedBimodule q f.val := f.property.1
    have hfh : IsBimoduleMap P.toGradedBimodule N.toGradedBimodule (q-1) (f.val.comp h) := by
      simpa only [show -1+q = q-1 by omega] using comp_mem hh hf
    refine ⟨sign (k := k) q • f.val.comp h,
      (BimoduleMaps _ _ _).smul_mem _ hfh, ?_⟩
    change homDifferential P N (q-1) (sign (k := k) q • f.val.comp h) =
      (f.val.comp r).comp s - f.val
    ext x
    have hx := LinearMap.congr_fun he x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      LinearMap.add_apply] at hx
    have hx' := congrArg f.val (sub_eq_iff_eq_add.mp hx)
    simp only [map_add] at hx'
    have hfx := LinearMap.congr_fun (show homDifferential P N q f.val = 0 from f.property.2) (h x)
    simp only [differential_apply, LinearMap.zero_apply] at hfx
    rw [differential_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, map_smul, sub_eq_zero.mp hfx,
      sg_act, sg_pred, neg_smul, smul_smul, sg_sq, one_smul, sub_neg_eq_add,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, hx']
    abel
  exact hleft.injective

private theorem finite_range_of_kernel_image {E W H : Type*}
    [AddCommGroup E] [AddCommGroup W] [AddCommGroup H]
    [Module k E] [Module k W] [Module k H] [Module.Finite k W]
    (f : E →ₗ[k] W) (g : E →ₗ[k] H) (S : Submodule k H) [Module.Finite k S]
    (hk : f.ker.map g ≤ S) (hs : S ≤ g.range) : Module.Finite k g.range := by
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl f.ker
  have hCfin : Module.Finite k C := by
    apply Module.Finite.of_injective (f.comp C.subtype)
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext ((Submodule.disjoint_def.mp hC.disjoint) x.val hx x.property)
  let G : S × C →ₗ[k] H :=
    S.subtype.comp (LinearMap.fst k S C) + (g.comp C.subtype).comp (LinearMap.snd k S C)
  let T : S × C →ₗ[k] g.range := G.codRestrict _
    (fun x => g.range.add_mem (hs x.1.property) ⟨x.2.val, rfl⟩)
  apply Module.Finite.of_surjective T
  rintro ⟨y, x, rfl⟩
  have hx : x ∈ f.ker ⊔ C := by rw [hC.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, h⟩ := Submodule.mem_sup.mp hx
  refine ⟨(⟨g a, hk ⟨a, ha, rfl⟩⟩, ⟨b, hb⟩), Subtype.ext ?_⟩
  change g a + g b = g x
  rw [← map_add, h]

private theorem finite_filtered_ranges {E : ℕ → Type*} {W H : Type*}
    [∀ b, AddCommGroup (E b)] [AddCommGroup W] [AddCommGroup H]
    [∀ b, Module k (E b)] [Module k W] [Module k H] [Module.Finite k W]
    (T : ∀ b, E b →ₗ[k] W) (G : ∀ b, E b →ₗ[k] H)
    (hker : ∀ b, (T b).ker.map (G b) ≤ (G (b+1)).range)
    (hsub : ∀ b, (G (b+1)).range ≤ (G b).range)
    (top : ℕ) (htop : Module.Finite k (G top).range) : Module.Finite k (G 0).range := by
  refine Nat.decreasingInduction' (P := fun b => Module.Finite k (G b).range) ?_
    (Nat.zero_le top) htop
  intro b _ _ hb
  letI := hb
  exact finite_range_of_kernel_image (T b) (G b) (G (b+1)).range (hker b) (hsub b)

private theorem finite_components (A : DGAlgebra k) (h : Compact A) (q : ℤ) :
    Module.Finite k ((diagonal A).complex.cohomology q) := by
  let J := fun i : ℤ => (diagonal A).complex.cohomology i
  letI : Module.Finite k (⨁ i : ℤ, J i) := h
  exact Module.Finite.of_surjective (DirectSum.component k ℤ J q)
    (fun x => ⟨DirectSum.lof k ℤ J q x, DirectSum.component.lof_self k (M := J) q x⟩)

set_option maxHeartbeats 2300000 in
private theorem finite_semifree {M N : DGBimodule A} {m : ℕ}
    (hM : SemifreeBasis M (Fin m)) (q : ℤ)
    (hN : ∀ j, Module.Finite k (N.complex.cohomology j)) :
    Module.Finite k (homCoh M N q) := by
  classical
  obtain ⟨deg, stage, e, he, univ, hstage⟩ := hM
  let Cy := homCycles M N q
  let B := (homBound M N q).comap Cy.subtype
  let E (s : Fin m) : Cy →ₗ[k] N.X := (LinearMap.applyₗ (R := k) (e s)).comp Cy.subtype
  let Z (b : ℕ) : Submodule k Cy := ⨅ (s : Fin m) (_ : stage s < b), (E s).ker
  let G (b : ℕ) : Z b →ₗ[k] homCoh M N q := B.mkQ.comp (Z b).subtype
  have test (b : ℕ) (f : Cy) :
      f ∈ Z b ↔ ∀ s, stage s < b → f.val (e s) = 0 := by
    simp only [Z, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hsub (b : ℕ) : (G (b+1)).range ≤ (G b).range := by
    rintro _ ⟨f, rfl⟩
    have hf := (test _ _).mp f.property
    exact ⟨⟨f.val, (test _ _).mpr (fun s hs => hf s (by omega))⟩, rfl⟩
  have early (b : ℕ) (f : Z b) (s : Fin m) (hs : stage s ≤ b) :
      f.val.val (M.d (e s)) = 0 := by
    have hf := (test _ _).mp f.property
    have hh := earlier_eq (show IsBimoduleMap _ _ q f.val.val from f.val.property.1)
      ((BimoduleMaps _ _ q).zero_mem)
      (fun t ht => (hf t (by omega)).trans (LinearMap.zero_apply _).symm) (hstage s)
    exact hh
  have evCyc (b : ℕ) (f : Z b) (s : Fin m) (hs : stage s = b) :
      f.val.val (e s) ∈ N.complex.cycles (deg s+q) := by
    have hf : IsBimoduleMap M.toGradedBimodule N.toGradedBimodule q f.val.val :=
      f.val.property.1
    refine ⟨hf.1 _ _ (he s), ?_⟩
    have h := LinearMap.congr_fun (show homDifferential M N q f.val.val = 0 from
      f.val.property.2) (e s)
    rw [differential_apply, early b f s (le_of_eq hs), smul_zero, sub_zero,
      LinearMap.zero_apply] at h
    exact h
  let J := fun s : Fin m => N.complex.cohomology (deg s+q)
  letI (s : Fin m) : Module.Finite k (J s) := hN _
  letI : Module.Finite k (∀ s, J s) := inferInstance
  let T (b : ℕ) : Z b →ₗ[k] (∀ s, J s) :=
    LinearMap.pi fun s => if hs : stage s = b then
      (((N.complex.boundaries (deg s+q)).comap (N.complex.cycles (deg s+q)).subtype).mkQ).comp
        (((E s).comp (Z b).subtype).codRestrict _ (fun f => evCyc b f s hs))
    else 0
  have hker (b : ℕ) : (T b).ker.map (G b) ≤ (G (b+1)).range := by
    rintro _ ⟨f, hf, rfl⟩
    have hz (s : Fin m) (hs : stage s = b) :
        f.val.val (e s) ∈ N.complex.boundaries (deg s+q) := by
      have h := congrFun (show T b f = 0 from hf) s
      change (if hs : stage s = b then
        (((N.complex.boundaries (deg s+q)).comap (N.complex.cycles (deg s+q)).subtype).mkQ).comp
          (((E s).comp (Z b).subtype).codRestrict _ (fun f => evCyc b f s hs))
        else 0) f = 0 at h
      rw [dif_pos hs] at h
      let z : N.complex.cycles (deg s+q) := ⟨f.val.val (e s), evCyc b f s hs⟩
      let B' := (N.complex.boundaries (deg s+q)).comap (N.complex.cycles (deg s+q)).subtype
      have h' : (Submodule.Quotient.mk z : _ ⧸ B') = 0 := h
      exact (Submodule.Quotient.mk_eq_zero B').mp h'
    have lift (s : Fin m) : ∃ y : N.part (deg s+(q-1)),
        (stage s = b → N.d y.val = f.val.val (e s)) ∧ (stage s ≠ b → y = 0) := by
      by_cases hs : stage s = b
      · obtain ⟨y, hy, hdy⟩ := hz s hs
        have hy' : y ∈ N.part (deg s+(q-1)) := by
          change y ∈ N.part (deg s+q-1) at hy
          rw [show deg s+(q-1) = deg s+q-1 by omega]
          exact hy
        exact ⟨⟨y, hy'⟩, fun _ => hdy, fun h => (h hs).elim⟩
      · exact ⟨0, fun h => (hs h).elim, fun _ => rfl⟩
    choose y hy₁ hy₂ using lift
    let g := (evalBasis (N := N) deg e he univ (q-1)).symm y
    have g_at (s : Fin m) : g.val (e s) = (y s).val := evalBasis_symm_apply y s
    let Dg : Cy := ⟨homDifferential M N (q-1) g.val, homBound_le M N q ⟨g.val, g.property, rfl⟩⟩
    have hDg : Dg ∈ B := ⟨g.val, g.property, rfl⟩
    have hnext : f.val - Dg ∈ Z (b+1) := by
      apply (test _ _).mpr
      intro s hs
      have hdy : g.val (M.d (e s)) = 0 := by
        have hh := earlier_eq g.property ((BimoduleMaps _ _ (q-1)).zero_mem)
          (fun t ht => by rw [g_at, hy₂ t (by omega)]; rfl) (hstage s)
        exact hh
      change f.val.val (e s) - homDifferential M N (q-1) g.val (e s) = 0
      rw [differential_apply, hdy, smul_zero, sub_zero, g_at]
      by_cases h : stage s = b
      · rw [hy₁ s h, sub_self]
      · rw [hy₂ s h, show N.d (0 : N.part (deg s+(q-1))).val = 0 from map_zero _,
          sub_zero]
        exact (test _ _).mp f.property s (by omega)
    refine ⟨⟨f.val-Dg, hnext⟩, ?_⟩
    change B.mkQ (f.val-Dg) = B.mkQ f.val
    rw [map_sub, Submodule.mkQ_apply B Dg, (Submodule.Quotient.mk_eq_zero B).mpr hDg, sub_zero]
  let topStage := (Finset.univ.sup stage)+1
  have topBound (s : Fin m) : stage s < topStage :=
    Nat.lt_succ_of_le (Finset.le_sup (f := stage) (Finset.mem_univ s))
  have htop : Module.Finite k (G topStage).range := by
    have hzero : (G topStage).range = ⊥ := by
      apply le_antisymm _ bot_le
      rintro _ ⟨f, rfl⟩
      have H : (⟨f.val.val, f.val.property.1⟩ : BimoduleMaps M.toGradedBimodule N.toGradedBimodule q) = 0 := by
        apply (evalBasis deg e he univ q).injective
        funext s
        apply Subtype.ext
        exact (test _ _).mp f.property s (topBound s)
      have h0 := congrArg
        (fun x : BimoduleMaps M.toGradedBimodule N.toGradedBimodule q => x.val) H
      have H' : f.val = 0 := Subtype.ext h0
      change B.mkQ f.val ∈ (⊥ : Submodule k (homCoh M N q))
      rw [H', map_zero]
      exact Submodule.zero_mem _
    rw [hzero]
    infer_instance
  letI : Module.Finite k (G 0).range :=
    finite_filtered_ranges (E := fun b => ↥(Z b)) (W := ∀ s, J s)
      (H := homCoh M N q) T G hker hsub topStage htop
  apply Module.Finite.of_surjective (G 0).range.subtype
  intro x
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨⟨Submodule.Quotient.mk f, ?_⟩, rfl⟩
  exact ⟨⟨f, (test _ _).mpr (fun _ hs => (Nat.not_lt_zero _ hs).elim)⟩, rfl⟩

private theorem solve {k : Type u} [Field k] (A : DGAlgebra k) (w : ℤ) (R : DiagonalResolution A)
    (hs : Smooth R) (hc : Compact A) (hd : ShiftedDuality R w) (i : ℤ) :
    Nonempty (HochschildHomology R i ≃ₗ[k] HochschildCohomology R (w+i)) := by
  classical
  obtain ⟨ι, hP⟩ := R.basis_exists
  obtain ⟨F, n, hF, hret⟩ := hs
  obtain ⟨t, ht, hqi⟩ := pairing_comparison R w hd
  let eA := cohCompare hP R.bimodule_map R.quasi_iso (w+i)
  let eD := cohCompare hP ht hqi (w+i)
  let e : HochschildCohomology R (w+i) ≃ₗ[k] Module.Dual k (HochschildHomology R i) :=
    eA.symm.trans (eD.trans (traceEquiv R w i))
  letI : Module.Finite k (homCoh F (diagonal A) (w+i)) :=
    finite_semifree hF (w+i) (finite_components A hc)
  letI : Module.Finite k (HochschildCohomology R (w+i)) := finite_retract hret (w+i)
  letI : Module.Finite k (Module.Dual k (HochschildHomology R i)) :=
    Module.Finite.of_surjective e.toLinearMap e.surjective
  letI : Module.Finite k (HochschildHomology R i) := by
    apply Module.Finite.of_injective (Module.Dual.eval k (HochschildHomology R i))
    exact LinearMap.ker_eq_bot.mp
      (LinearMap.separatingLeft_iff_ker_eq_bot.mp
        (LinearMap.eval_nondegenerate (K := k) (V := HochschildHomology R i)).1)
  have hdim : Module.finrank k (HochschildHomology R i) =
      Module.finrank k (HochschildCohomology R (w+i)) := by
    exact (Subspace.dual_finrank_eq (K := k) (V := HochschildHomology R i)).symm.trans
      e.finrank_eq.symm
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim

end OMA.Mo307929

theorem OMA.solution : type_of% @OMA.S_mo_307929.main := by
  intro k hk A w R hs hc hd i
  exact OMA.Mo307929.solve A w R hs hc hd i
