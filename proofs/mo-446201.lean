import OMAStatements.S_mo_446201

namespace OMA_mo_446201_aux

abbrev A := TrivSqZeroExt ℚ (Fin 2 → ℚ)

def A₀ : Submodule ℚ A where
  carrier := {x | x.snd = 0}
  add_mem' {x y} hx hy := by
    change (x + y).snd = 0
    have hx' : x.snd = 0 := hx
    have hy' : y.snd = 0 := hy
    simp [hx', hy']
  zero_mem' := by change (0 : A).snd = 0; simp
  smul_mem' c {x} hx := by
    change (c • x).snd = 0
    have hx' : x.snd = 0 := hx
    simp [hx']

def A₁ : Submodule ℚ A where
  carrier := {x | x.fst = 0}
  add_mem' {x y} hx hy := by
    change (x + y).fst = 0
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    simp [hx', hy']
  zero_mem' := by change (0 : A).fst = 0; simp
  smul_mem' c {x} hx := by
    change (c • x).fst = 0
    have hx' : x.fst = 0 := hx
    simp [hx']

def equiv_A : A ≃ₗ[ℚ] ℚ × (Fin 2 → ℚ) :=
  { toFun := fun x => (x.fst, x.snd)
    invFun := fun p => TrivSqZeroExt.inl p.1 + TrivSqZeroExt.inr p.2
    left_inv := fun x => by
      apply TrivSqZeroExt.ext <;> simp
    right_inv := fun p => by
      ext <;> simp
    map_add' := fun x y => by simp
    map_smul' := fun c x => by simp }

lemma finrank_A : Module.finrank ℚ A = 3 := by
  rw [equiv_A.finrank_eq, Module.finrank_prod, Module.finrank_self, Module.finrank_pi]
  norm_num

/-- A 4-dimensional exterior algebra `⋀(ℚ²)` realized on `ℚ⁴`. -/
structure Ext2 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

instance : Zero Ext2 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One Ext2 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add Ext2 := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg Ext2 := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub Ext2 := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul Ext2 :=
  ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.a, x.a * y.c + x.c * y.a,
    x.a * y.d + x.d * y.a + x.b * y.c - x.c * y.b⟩⟩
instance : SMul ℚ Ext2 := ⟨fun q x => ⟨q * x.a, q * x.b, q * x.c, q * x.d⟩⟩

@[simp] lemma zero_a : (0 : Ext2).a = 0 := rfl
@[simp] lemma zero_b : (0 : Ext2).b = 0 := rfl
@[simp] lemma zero_c : (0 : Ext2).c = 0 := rfl
@[simp] lemma zero_d : (0 : Ext2).d = 0 := rfl
@[simp] lemma one_a : (1 : Ext2).a = 1 := rfl
@[simp] lemma one_b : (1 : Ext2).b = 0 := rfl
@[simp] lemma one_c : (1 : Ext2).c = 0 := rfl
@[simp] lemma one_d : (1 : Ext2).d = 0 := rfl
@[simp] lemma add_a (x y : Ext2) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_b (x y : Ext2) : (x + y).b = x.b + y.b := rfl
@[simp] lemma add_c (x y : Ext2) : (x + y).c = x.c + y.c := rfl
@[simp] lemma add_d (x y : Ext2) : (x + y).d = x.d + y.d := rfl
@[simp] lemma neg_a (x : Ext2) : (-x).a = -x.a := rfl
@[simp] lemma neg_b (x : Ext2) : (-x).b = -x.b := rfl
@[simp] lemma neg_c (x : Ext2) : (-x).c = -x.c := rfl
@[simp] lemma neg_d (x : Ext2) : (-x).d = -x.d := rfl
@[simp] lemma sub_a (x y : Ext2) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_b (x y : Ext2) : (x - y).b = x.b - y.b := rfl
@[simp] lemma sub_c (x y : Ext2) : (x - y).c = x.c - y.c := rfl
@[simp] lemma sub_d (x y : Ext2) : (x - y).d = x.d - y.d := rfl
@[simp] lemma mul_a (x y : Ext2) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_b (x y : Ext2) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] lemma mul_c (x y : Ext2) : (x * y).c = x.a * y.c + x.c * y.a := rfl
@[simp] lemma mul_d (x y : Ext2) : (x * y).d = x.a * y.d + x.d * y.a + x.b * y.c - x.c * y.b := rfl
@[simp] lemma smul_a (q : ℚ) (x : Ext2) : (q • x).a = q * x.a := rfl
@[simp] lemma smul_b (q : ℚ) (x : Ext2) : (q • x).b = q * x.b := rfl
@[simp] lemma smul_c (q : ℚ) (x : Ext2) : (q • x).c = q * x.c := rfl
@[simp] lemma smul_d (q : ℚ) (x : Ext2) : (q • x).d = q * x.d := rfl

lemma ext2_eq {x y : Ext2} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) :
    x = y := by
  cases x; cases y; simp only at ha hb hc hd; subst ha hb hc hd; rfl

instance : Ring Ext2 where
  add_assoc x y z := ext2_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  zero_add x := ext2_eq (by simp) (by simp) (by simp) (by simp)
  add_zero x := ext2_eq (by simp) (by simp) (by simp) (by simp)
  nsmul := nsmulRec
  add_comm x y := ext2_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  zsmul := zsmulRec
  neg_add_cancel x := ext2_eq (by simp) (by simp) (by simp) (by simp)
  sub_eq_add_neg x y := ext2_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  mul_assoc x y z := ext2_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  one_mul x := ext2_eq (by simp) (by simp) (by simp) (by simp)
  mul_one x := ext2_eq (by simp) (by simp) (by simp) (by simp)
  left_distrib x y z := ext2_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  right_distrib x y z := ext2_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)
  zero_mul x := ext2_eq (by simp) (by simp) (by simp) (by simp)
  mul_zero x := ext2_eq (by simp) (by simp) (by simp) (by simp)

instance : Algebra ℚ Ext2 where
  algebraMap :=
    { toFun := fun q => ⟨q, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => ext2_eq (by simp) (by simp) (by simp) (by simp)
      map_zero' := rfl
      map_add' := fun x y => ext2_eq (by simp) (by simp) (by simp) (by simp) }
  smul := (· • ·)
  smul_def' q x := ext2_eq (by simp) (by simp) (by simp) (by simp)
  commutes' q x := ext2_eq (by simp; ring) (by simp; ring) (by simp; ring) (by simp; ring)

lemma finrank_ext2 : Module.finrank ℚ Ext2 = 4 := by
  have e : Ext2 ≃ₗ[ℚ] (Fin 4 → ℚ) :=
    { toFun := fun x => ![x.a, x.b, x.c, x.d]
      invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun x => by cases x; rfl
      right_inv := fun f => by ext i; fin_cases i <;> rfl
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun q x => by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_pi]
  norm_num

lemma no_equiv_exterior (r : ℕ) :
    IsEmpty (A ≃ₗ[ℚ] ExteriorAlgebra ℚ (Fin r → ℚ)) := by
  have : Module.Finite ℚ A := Module.Finite.equiv equiv_A.symm
  refine ⟨fun e => ?_⟩
  rcases Nat.lt_or_ge r 2 with hr | hr
  · interval_cases r
    · have hmem : ∀ x : ExteriorAlgebra ℚ (Fin 0 → ℚ), ∃ q : ℚ, q • (1 : _) = x := by
        intro x
        induction x using ExteriorAlgebra.induction with
        | algebraMap q => exact ⟨q, (Algebra.algebraMap_eq_smul_one q).symm⟩
        | ι v =>
          have hv : v = 0 := Subsingleton.elim v 0
          exact ⟨0, by rw [hv, map_zero, zero_smul]⟩
        | mul a b ha hb =>
          rcases ha with ⟨q1, rfl⟩
          rcases hb with ⟨q2, rfl⟩
          exact ⟨q1 * q2, by rw [smul_mul_smul_comm, mul_one]⟩
        | add a b ha hb =>
          rcases ha with ⟨q1, rfl⟩
          rcases hb with ⟨q2, rfl⟩
          exact ⟨q1 + q2, add_smul q1 q2 1⟩
      let g : ℚ →ₗ[ℚ] A :=
        { toFun := fun q => e.symm (q • 1)
          map_add' := fun q1 q2 => by rw [add_smul, map_add]
          map_smul' := fun c q => by simp [smul_smul] }
      have hsurj : Function.Surjective g := by
        intro a
        rcases hmem (e a) with ⟨q, hq⟩
        exact ⟨q, by change e.symm (q • 1) = a; rw [hq, e.symm_apply_apply]⟩
      have hle : Module.finrank ℚ A ≤ Module.finrank ℚ ℚ :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
      rw [finrank_A, Module.finrank_self] at hle
      omega
    · let e0 : ExteriorAlgebra ℚ (Fin 1 → ℚ) := ExteriorAlgebra.ι ℚ (Pi.single 0 1)
      have hmem : ∀ x : ExteriorAlgebra ℚ (Fin 1 → ℚ),
          ∃ p : ℚ × ℚ, p.1 • (1 : _) + p.2 • e0 = x := by
        intro x
        induction x using ExteriorAlgebra.induction with
        | algebraMap q => exact ⟨(q, 0), by simp [Algebra.algebraMap_eq_smul_one]⟩
        | ι v =>
          have hv : v = v 0 • Pi.single (0 : Fin 1) (1 : ℚ) := by
            ext i; fin_cases i; simp
          exact ⟨(0, v 0), by rw [hv, map_smul]; simp [e0]⟩
        | mul a b ha hb =>
          rcases ha with ⟨⟨a1, a2⟩, rfl⟩
          rcases hb with ⟨⟨b1, b2⟩, rfl⟩
          have he0 : e0 * e0 = 0 := ExteriorAlgebra.ι_sq_zero _
          refine ⟨(a1 * b1, a1 * b2 + a2 * b1), ?_⟩
          simp only [add_mul, mul_add, smul_mul_smul_comm, mul_one, one_mul, he0, smul_zero,
            add_zero, add_smul]
          abel
        | add a b ha hb =>
          rcases ha with ⟨⟨a1, a2⟩, rfl⟩
          rcases hb with ⟨⟨b1, b2⟩, rfl⟩
          refine ⟨(a1 + b1, a2 + b2), ?_⟩
          simp only [add_smul]
          abel
      let g : (ℚ × ℚ) →ₗ[ℚ] A :=
        { toFun := fun p => e.symm (p.1 • 1 + p.2 • e0)
          map_add' := fun p q => by
            simp only [Prod.fst_add, Prod.snd_add, add_smul, ← map_add]
            congr 1; abel
          map_smul' := fun c p => by
            simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← map_smul, smul_add, smul_smul]
            rfl }
      have hsurj : Function.Surjective g := by
        intro a
        rcases hmem (e a) with ⟨p, hp⟩
        exact ⟨p, by change e.symm (p.1 • 1 + p.2 • e0) = a; rw [hp, e.symm_apply_apply]⟩
      have hle : Module.finrank ℚ A ≤ Module.finrank ℚ (ℚ × ℚ) :=
        LinearMap.finrank_le_finrank_of_surjective hsurj
      rw [finrank_A, Module.finrank_prod, Module.finrank_self] at hle
      omega
  · let i0 : Fin r := ⟨0, by omega⟩
    let i1 : Fin r := ⟨1, by omega⟩
    let f : (Fin r → ℚ) →ₗ[ℚ] Ext2 :=
      { toFun := fun v => ⟨0, v i0, v i1, 0⟩
        map_add' := fun u v => ext2_eq (by simp) (by simp) (by simp) (by simp)
        map_smul' := fun q v => ext2_eq (by simp) (by simp) (by simp) (by simp) }
    have hf : ∀ v : Fin r → ℚ, f v * f v = 0 := fun v =>
      ext2_eq (by simp [f]) (by simp [f]) (by simp [f]) (by simp [f]; ring)
    let F : ExteriorAlgebra ℚ (Fin r → ℚ) →ₐ[ℚ] Ext2 := ExteriorAlgebra.lift ℚ ⟨f, hf⟩
    have hsurj : Function.Surjective (F.toLinearMap.comp e.toLinearMap) := by
      intro y
      let v0 : Fin r → ℚ := Pi.single i0 1
      let v1 : Fin r → ℚ := Pi.single i1 1
      let z : ExteriorAlgebra ℚ (Fin r → ℚ) :=
        y.a • 1 + y.b • ExteriorAlgebra.ι ℚ v0 + y.c • ExteriorAlgebra.ι ℚ v1 +
        y.d • (ExteriorAlgebra.ι ℚ v0 * ExteriorAlgebra.ι ℚ v1)
      refine ⟨e.symm z, ?_⟩
      have hv0 : F (ExteriorAlgebra.ι ℚ v0) = ⟨0, 1, 0, 0⟩ := by
        simp only [F, ExteriorAlgebra.lift_ι_apply, f, LinearMap.coe_mk, AddHom.coe_mk, v0]
        have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        exact ext2_eq rfl (by simp) (by simp [Pi.single_eq_of_ne hne]) rfl
      have hv1 : F (ExteriorAlgebra.ι ℚ v1) = ⟨0, 0, 1, 0⟩ := by
        simp only [F, ExteriorAlgebra.lift_ι_apply, f, LinearMap.coe_mk, AddHom.coe_mk, v1]
        have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
        exact ext2_eq rfl (by simp [Pi.single_eq_of_ne hne]) (by simp) rfl
      change F (e (e.symm z)) = y
      rw [e.apply_symm_apply]
      simp only [z, map_add, map_smul, map_one, map_mul, hv0, hv1]
      exact ext2_eq (by simp) (by simp) (by simp) (by simp)
    have hge : 4 ≤ Module.finrank ℚ A := by
      rw [← finrank_ext2]
      exact LinearMap.finrank_le_finrank_of_surjective hsurj
    rw [finrank_A] at hge
    omega

end OMA_mo_446201_aux

theorem OMA.solution : type_of% @OMA.S_mo_446201.main := by
  refine ⟨OMA_mo_446201_aux.A, inferInstance, inferInstance,
    OMA_mo_446201_aux.A₀, OMA_mo_446201_aux.A₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by
      apply TrivSqZeroExt.ext <;> simp
    rw [hx]
    refine Submodule.add_mem_sup ?_ ?_
    · change (TrivSqZeroExt.inl x.fst).snd = 0; simp
    · change (TrivSqZeroExt.inr x.snd).fst = 0; simp
  · rw [eq_bot_iff]
    intro x hx
    rcases hx with ⟨h0, h1⟩
    have h0' : x.snd = 0 := h0
    have h1' : x.fst = 0 := h1
    rw [Submodule.mem_bot]
    apply TrivSqZeroExt.ext <;> simp [h0', h1']
  · change (1 : OMA_mo_446201_aux.A).snd = 0; simp
  · intro x hx y hy
    have hx' : x.snd = 0 := hx
    have hy' : y.snd = 0 := hy
    change (x * y).snd = 0
    simp [hx', hy']
  · intro x hx y hy
    have hx' : x.snd = 0 := hx
    have hy' : y.fst = 0 := hy
    change (x * y).fst = 0
    simp [hy']
  · intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.snd = 0 := hy
    change (x * y).fst = 0
    simp [hx']
  · intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    change (x * y).snd = 0
    simp [hx', hy']
  · intro x _ y
    exact mul_comm x y
  · intro x hx y hy
    have hx' : x.fst = 0 := hx
    have hy' : y.fst = 0 := hy
    apply TrivSqZeroExt.ext <;> simp [hx', hy']
  · let f : OMA_mo_446201_aux.A →ₐ[ℚ] ℚ := TrivSqZeroExt.fstHom ℚ ℚ (Fin 2 → ℚ)
    have hker : RingHom.ker f = Ideal.span (OMA_mo_446201_aux.A₁ : Set OMA_mo_446201_aux.A) := by
      apply le_antisymm
      · intro x hx
        apply Ideal.subset_span
        exact hx
      · rw [Ideal.span_le]
        intro x hx
        exact hx
    have hsurj : Function.Surjective f := fun q => ⟨TrivSqZeroExt.inl q, by simp [f]⟩
    refine ⟨(Ideal.quotientEquivAlgOfEq ℚ hker.symm).trans
      (Ideal.quotientKerAlgEquivOfSurjective hsurj)⟩
  · exact OMA_mo_446201_aux.no_equiv_exterior
