import OMAStatements.S_mo_474501

/-
Crux: For every finite-dimensional simple complex Lie algebra G with no complex Lie
algebra equivalence to the trace-zero two-by-two matrices, and every complex bilinear
form B on G, if for all x y z in G we have
B(x,y) = B(y,x) and B([x,y],z) + B([y,z],x) + B([z,x],y) = 0,
then B(x,y) = 0 for all x y in G.
-/

open LieAlgebra LieModule
open LieAlgebra.IsKilling
open scoped Matrix TensorProduct

namespace OMA

universe u v

private noncomputable def bracketMap {G : Type u} [AddCommGroup G] [Module ℂ G]
    {L : Type v} [LieRing L] [LieAlgebra ℂ L] (j k : G →ₗ[ℂ] L) :
    G →ₗ[ℂ] G →ₗ[ℂ] L :=
  LinearMap.mk₂ ℂ (fun x y => ⁅j x, k y⁆)
    (fun x y z => by simp [add_lie])
    (fun r x y => by simp [smul_lie])
    (fun x y z => by simp [lie_add])
    (fun r x y => by simp [lie_smul])

section RootDecomposition

variable {G : Type u} [LieRing G] [LieAlgebra ℂ G]

private theorem slOfTriple {h e f : G} (t : IsSl2Triple h e f)
    (hspan : ∀ x : G, ∃ a b c : ℂ, x = a • h + b • e + c • f) :
    Nonempty (G ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) := by
  let S := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
  have diag (X : S) : X.val 1 1 = -X.val 0 0 := by
    have ht : Matrix.trace X.val = 0 := X.property
    rw [Matrix.trace, Fin.sum_univ_two] at ht
    exact eq_neg_of_add_eq_zero_right ht
  have he : ⁅h, e⁆ = (2 : ℂ) • e := t.lie_h_e_smul ℂ
  have hf : ⁅h, f⁆ = -((2 : ℂ) • f) := t.lie_lie_smul_f ℂ
  have eh : ⁅e, h⁆ = -((2 : ℂ) • e) := by rw [← lie_skew, he]
  have fh : ⁅f, h⁆ = (2 : ℂ) • f := by rw [← lie_skew, hf, neg_neg]
  have fe : ⁅f, e⁆ = -h := by rw [← lie_skew, t.lie_e_f]
  let F : S →ₗ⁅ℂ⁆ G :=
    { toFun := fun X => X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f
      map_add' := by
        intro X Y
        change (X.val 0 0 + Y.val 0 0) • h + (X.val 0 1 + Y.val 0 1) • e +
          (X.val 1 0 + Y.val 1 0) • f = _
        simp only [add_smul]
        abel
      map_smul' := by
        intro r X
        change (r * X.val 0 0) • h + (r * X.val 0 1) • e + (r * X.val 1 0) • f = _
        simp only [mul_smul, smul_add, RingHom.id_apply]
      map_lie' := by
        intro X Y
        change (⁅X, Y⁆ : S).val 0 0 • h + (⁅X, Y⁆ : S).val 0 1 • e +
          (⁅X, Y⁆ : S).val 1 0 • f =
          ⁅X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f,
           Y.val 0 0 • h + Y.val 0 1 • e + Y.val 1 0 • f⁆
        have hmat : (⁅X, Y⁆ : S).val = X.val * Y.val - Y.val * X.val := rfl
        rw [hmat]
        simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
          diag, add_lie, lie_add, smul_lie, lie_smul, lie_self, he, hf, eh, fh, fe,
          t.lie_e_f, smul_zero]
        module }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro X hx
    change X.val 0 0 • h + X.val 0 1 • e + X.val 1 0 • f = 0 at hx
    have h1 : (2 * X.val 0 1) • e - (2 * X.val 1 0) • f = 0 := by
      have hh := congrArg (fun x => ⁅h, x⁆) hx
      simp only [lie_add, lie_smul, lie_self, he, hf, lie_zero, smul_zero, zero_add] at hh
      convert hh using 1 <;> module
    have h2 : (4 * X.val 0 1) • e + (4 * X.val 1 0) • f = 0 := by
      have hh := congrArg (fun x => ⁅h, x⁆) h1
      simp only [lie_sub, lie_smul, he, hf, lie_zero] at hh
      convert hh using 1 <;> module
    have b : X.val 0 1 = 0 := (smul_eq_zero.mp (show X.val 0 1 • e = 0 from calc
      _ = (1/8 : ℂ) • ((4 * X.val 0 1) • e + (4 * X.val 1 0) • f) + (1/4 : ℂ) • ((2 * X.val 0 1) • e - (2 * X.val 1 0) • f) := by module
      _ = 0 := by rw [h1, h2]; simp)).resolve_right t.e_ne_zero
    have c : X.val 1 0 = 0 := (smul_eq_zero.mp (show X.val 1 0 • f = 0 from calc
      _ = (1/8 : ℂ) • ((4 * X.val 0 1) • e + (4 * X.val 1 0) • f) - (1/4 : ℂ) • ((2 * X.val 0 1) • e - (2 * X.val 1 0) • f) := by module
      _ = 0 := by rw [h1, h2]; simp)).resolve_right t.f_ne_zero
    have a : X.val 0 0 = 0 := (smul_eq_zero.mp (by simpa [b,c] using hx)).resolve_right
      t.h_ne_zero
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a, b, c, diag]
  have surj : Function.Surjective F := by
    intro x
    obtain ⟨a, b, c, rfl⟩ := hspan x
    refine ⟨⟨!![a, b; c, -a], ?_⟩, rfl⟩
    change Matrix.trace !![a, b; c, -a] = 0
    simp [Matrix.trace, Fin.sum_univ_two]
  exact ⟨(LieEquiv.ofBijective F ⟨inj, surj⟩).symm⟩

section Roots

variable [FiniteDimensional ℂ G] [LieAlgebra.IsSimple ℂ G]
variable {H : LieSubalgebra ℂ G} [H.IsCartanSubalgebra]

private theorem rootOutsideLine
    (hG : ¬ Nonempty (G ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)) (a : H.root) :
    ∃ b : H.root, (b : Module.Dual ℂ H) ∉ ℂ ∙ (a : Module.Dual ℂ H) ∧
      a.val (coroot b.val) ≠ 0 := by
  classical
  by_contra! hh
  -- Irreducibility forces the roots to span a line if all other roots are orthogonal to a.
  let P := rootSystem H
  have hspan : ℂ ∙ (a : Module.Dual ℂ H) = ⊤ := by
    have h := P.span_root_image_eq_top_of_forall_orthogonal {a}
      (Set.singleton_nonempty a) (fun j hj i hi => by
        obtain rfl : i = a := hi
        rw [P.isOrthogonal_symm, P.isOrthogonal_iff_pairing_eq_zero]
        simp only [Set.image_singleton] at hj
        exact hh j hj)
    simpa only [Set.image_singleton, P, rootSystem_root_apply] using h
  have hsign (b : H.root) : b.val = a.val ∨ b.val = -a.val := by
    have hb : (b : Module.Dual ℂ H) ∈ ℂ ∙ (a : Module.Dual ℂ H) := by
      rw [hspan]; exact Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hb
    exact (eq_neg_or_eq_of_eq_smul a.val b.val (H.isNonZero_coe_root b) r
      (funext fun t => LinearMap.congr_fun hr.symm t)).symm
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero (H.isNonZero_coe_root a)
  apply hG (slOfTriple ht _)
  intro x
  have hall : (⊤ : LieSubmodule ℂ H G) ≤ sl2SubmoduleOfRoot (H.isNonZero_coe_root a) := by
    have h := (⊤ : LieIdeal ℂ G).restr_eq_iSup_sl2SubmoduleOfRoot (H := H)
    have htop : (⊤ : LieIdeal ℂ G).restr H = ⊤ := by ext; simp
    rw [htop] at h
    rw [h]
    refine iSup₂_le fun b _ => ?_
    rcases hsign b with hb | hb
    · rw [sl2SubmoduleOfRoot_eq_sup, sl2SubmoduleOfRoot_eq_sup, hb]
    · rw [sl2SubmoduleOfRoot_eq_sup, sl2SubmoduleOfRoot_eq_sup, hb, Weight.coe_neg, neg_neg]
      have hcor : corootSubmodule (-a.val) = corootSubmodule a.val := by
        have hc : corootSpace (-a.val) = corootSpace a.val := by
          rw [← LieSubmodule.toSubmodule_inj, coe_corootSpace_eq_span_singleton,
              coe_corootSpace_eq_span_singleton, coroot_neg, ← neg_one_smul ℂ (coroot a.val)]
          exact Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (by norm_num)) _
        unfold corootSubmodule
        rw [hc]
      rw [hcor, sup_comm (genWeightSpace G (-(a.val : H → ℂ)))]
  obtain ⟨b, c, a', hx⟩ := (mem_sl2SubalgebraOfRoot_iff (H.isNonZero_coe_root a) ht he hf).mp
    (hall (LieSubmodule.mem_top x))
  refine ⟨a', b, c, ?_⟩
  rw [hx, ht.lie_e_f]
  abel

private theorem rootSpaceOfBracket
    {α β : Module.Dual ℂ H} {x y : G}
    (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) :
    ⁅x, y⁆ ∈ rootSpace H (α + β : Module.Dual ℂ H) :=
  lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy

private theorem scaleRoot {α : Weight ℂ H G} (ha : α.IsNonZero)
    {x y : G} (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H α) (hy0 : y ≠ 0) :
    ∃ r : ℂ, x = r • y := by
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨y, hy⟩ : rootSpace H α) (by simpa using hy0)).mp
      (finrank_rootSpace_eq_one α ha) ⟨x, hx⟩
  exact ⟨r, by simpa using (congrArg Subtype.val hr).symm⟩

private theorem decomposeRoot
    (hG : ¬ Nonempty (G ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ)) (a : H.root)
    {x : G} (hx : x ∈ rootSpace H a.val) (hx0 : x ≠ 0) :
    ∃ β γ : Module.Dual ℂ H, β + γ = (a : Module.Dual ℂ H) ∧
      (∃ k : H, a.val k = 0 ∧ β k ≠ 0) ∧
      ∃ y z : G, y ∈ rootSpace H β ∧ z ∈ rootSpace H γ ∧ ⁅y, z⁆ = x := by
  obtain ⟨b, hb, hpair⟩ := rootOutsideLine hG a
  obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_notMem hb
  let k := (Module.evalEquiv ℂ H).symm φ
  have hk : a.val k = 0 := by
    change (a : Module.Dual ℂ H) k = 0
    rw [Module.apply_evalEquiv_symm_apply]
    exact hker (Submodule.mem_span_singleton_self _)
  have hb0 : (b : Module.Dual ℂ H) k ≠ 0 := by
    rwa [Module.apply_evalEquiv_symm_apply]
  obtain ⟨h, e, f, ht, he, hf⟩ := exists_isSl2Triple_of_weight_isNonZero
    (H.isNonZero_coe_root b)
  let α : Module.Dual ℂ H := a
  let β : Module.Dual ℂ H := b
  change β k ≠ 0 at hb0
  have hact : ⁅h, x⁆ = (a.val (coroot b.val)) • x := by
    rw [ht.h_eq_coroot (H.isNonZero_coe_root b) he hf]
    exact lie_eq_smul_of_mem_rootSpace hx _
  have hy₁ : ⁅e, ⁅f, x⁆⁆ ∈ rootSpace H α := by
    have h := rootSpaceOfBracket (α := β) he
      (rootSpaceOfBracket (α := -β) (β := α) hf hx)
    rwa [← add_assoc, add_neg_cancel, zero_add] at h
  have hy₂ : ⁅f, ⁅e, x⁆⁆ ∈ rootSpace H α := by
    have h := rootSpaceOfBracket (α := -β) hf
      (rootSpaceOfBracket (α := β) (β := α) he hx)
    rwa [← add_assoc, neg_add_cancel, zero_add] at h
  -- The commutator of the two root operators acts by a nonzero scalar on x.
  by_cases hne : ⁅e, ⁅f, x⁆⁆ = 0
  · have hne' : ⁅f, ⁅e, x⁆⁆ ≠ 0 := by
      intro hh
      rw [← ht.lie_e_f, lie_lie, hne, hh, sub_self] at hact
      exact (smul_ne_zero hpair hx0) hact.symm
    obtain ⟨r, hr⟩ := scaleRoot (H.isNonZero_coe_root a) hx hy₂ hne'
    refine ⟨-β, β + α, by abel, ⟨k, hk, by simpa using hb0⟩, r • f, ⁅e, x⁆,
      (rootSpace H (-β : Module.Dual ℂ H)).smul_mem r hf, rootSpaceOfBracket he hx, ?_⟩
    rw [smul_lie, ← hr]
  · obtain ⟨r, hr⟩ := scaleRoot (H.isNonZero_coe_root a) hx hy₁ hne
    refine ⟨β, -β + α, by abel, ⟨k, hk, hb0⟩, r • e, ⁅f, x⁆,
      (rootSpace H β).smul_mem r he, rootSpaceOfBracket hf hx, ?_⟩
    rw [smul_lie, ← hr]

private theorem linearZeroOfRootSpaces {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : G →ₗ[ℂ] V) (hF : ∀ (α : Weight ℂ H G) x, x ∈ rootSpace H α → F x = 0) :
    ∀ x, F x = 0 := by
  intro x
  have hx : x ∈ ⨆ α : Weight ℂ H G, rootSpace H α := by
    rw [iSup_genWeightSpace_eq_top']
    exact LieSubmodule.mem_top x
  exact LieSubmodule.iSup_induction _ (motive := fun y => F y = 0) hx hF (map_zero F)
    (fun x y hx hy => by simp [hx, hy])

private theorem rootIndex {α : Module.Dual ℂ H} (hα : α ≠ 0)
    {x : G} (hx : x ∈ rootSpace H α) (hx0 : x ≠ 0) :
    ∃ a : H.root, (a : Module.Dual ℂ H) = α := by
  have hn : rootSpace H α ≠ ⊥ := fun e => hx0 (by simpa [e] using hx)
  let a : Weight ℂ H G := ⟨α, hn⟩
  have ha : a.IsNonZero := fun h => hα (LinearMap.ext fun t => congrFun h t)
  exact ⟨⟨a, by simpa only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and] using ha⟩, rfl⟩

end Roots

end RootDecomposition

section Forms

variable {G : Type u} [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
  [LieAlgebra.IsSimple ℂ G]

private noncomputable def killingDual : G ≃ₗ[ℂ] Module.Dual ℂ G :=
  (killingForm ℂ G).toDual (IsKilling.killingForm_nondegenerate ℂ G)

private theorem killingDual_apply (x y : G) :
    killingDual x y = killingForm ℂ G x y := rfl

private theorem cyclicEquation (B : LinearMap.BilinForm ℂ G)
    (hc : ∀ x y z, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0)
    (D E : G →ₗ[ℂ] G)
    (hD : ∀ x y, killingForm ℂ G (D x) y = B x y)
    (hE : ∀ x y, killingForm ℂ G (E x) y = B y x)
    (x y : G) : D ⁅x, y⁆ + ⁅E x, y⁆ + ⁅x, E y⁆ = 0 := by
  apply (IsKilling.killingForm_nondegenerate ℂ G).1
  intro z
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hD,
    LieModule.traceForm_apply_lie_apply ℂ G G, hE]
  have h : killingForm ℂ G ⁅x, E y⁆ z = B ⁅z, x⁆ y := calc
    _ = killingForm ℂ G z ⁅x, E y⁆ := LieModule.traceForm_comm ℂ G G _ _
    _ = killingForm ℂ G ⁅z, x⁆ (E y) := (LieModule.traceForm_apply_lie_apply ℂ G G _ _ _).symm
    _ = killingForm ℂ G (E y) ⁅z, x⁆ := LieModule.traceForm_comm ℂ G G _ _
    _ = _ := hE _ _
  rw [h]
  exact hc x y z

set_option maxHeartbeats 1000000 in
private theorem symmetricCyclicZeroCartan
    {H : LieSubalgebra ℂ G} [H.IsCartanSubalgebra]
    (hG : ¬ Nonempty (G ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 2) ℂ))
    (B : LinearMap.BilinForm ℂ G) (hs : ∀ x y, B x y = B y x)
    (hc : ∀ x y z, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0) :
    ∀ x y, B x y = 0 := by
  let Ω := Module.Dual ℂ H
  have eigen {α : Ω} {x : G} (hx : x ∈ rootSpace H α) (h : H) :
      ⁅(h : G), x⁆ = α h • x := lie_eq_smul_of_mem_rootSpace hx h
  have rootZero {x : G} : x ∈ rootSpace H (0 : Ω) ↔ x ∈ H := by
    change x ∈ rootSpace H (0 : H → ℂ) ↔ x ∈ H
    rw [rootSpace_zero_eq, LieSubalgebra.mem_toLieSubmodule]
  have pair (h : H) {α β : Ω} {x y : G}
      (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) :
      (α h - β h) * B x y + B ⁅x, y⁆ h = 0 := by
    have ht := hc (h : G) x y
    rw [eigen hx h, ← lie_skew y (h : G), eigen hy h] at ht
    simp only [map_smul, map_neg, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul] at ht
    rw [hs y x] at ht
    linear_combination ht
  have splitRoot {α : Ω} (hα : α ≠ 0) {x : G} (hx : x ∈ rootSpace H α) (hx0 : x ≠ 0) :
      ∃ β γ : Ω, β + γ = α ∧ (∃ k : H, α k = 0 ∧ β k ≠ 0) ∧
        ∃ y z : G, y ∈ rootSpace H β ∧ z ∈ rootSpace H γ ∧ ⁅y, z⁆ = x := by
    obtain ⟨a, rfl⟩ := rootIndex (H := H) hα hx hx0
    exact decomposeRoot hG a hx hx0
  -- The cyclic identity first controls pairings with the Cartan subalgebra.
  have cartanRoot {α : Ω} (hα : α ≠ 0) {x : G} (hx : x ∈ rootSpace H α) (h : H) :
      B x h = 0 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨β, γ, hsum, ⟨k, hk, hb⟩, y, z, hy, hz, hyz⟩ := splitRoot hα hx hx0
    have hab (h' : H) : ⁅(h' : G), (k : G)⁆ = 0 := by
      exact (eigen (α := 0) (rootZero.mpr k.property) h').trans (zero_smul ℂ (k : G))
    have hkx : ⁅(k : G), x⁆ = 0 := by rw [eigen hx, hk, zero_smul]
    obtain ⟨h', h'ne⟩ : ∃ h' : H, α h' ≠ 0 := by
      by_contra! ha
      exact hα (LinearMap.ext ha)
    have hc' := hc (h' : G) (k : G) x
    rw [hab, hkx, ← lie_skew x (h' : G), eigen hx] at hc'
    simp only [map_zero, LinearMap.zero_apply, zero_add, map_neg, map_smul,
      LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul, neg_eq_zero] at hc'
    have hxk : B x k = 0 := (mul_eq_zero.mp hc').resolve_left h'ne
    have hs' : β k + γ k = 0 := (LinearMap.congr_fun hsum k).trans hk
    have hne : β k - γ k ≠ 0 := by
      intro heq
      apply hb
      linear_combination (hs' + heq) / 2
    have hp := pair k hy hz
    rw [hyz, hxk, add_zero] at hp
    have hB : B y z = 0 := (mul_eq_zero.mp hp).resolve_left hne
    simpa only [hB, mul_zero, zero_add, hyz] using pair h hy hz
  have distinctZero {α β : Ω} (hne : α ≠ β) (hsum : α + β ≠ 0) {x y : G}
      (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) :
      B x y = 0 := by
    obtain ⟨h, hh⟩ : ∃ h : H, α h ≠ β h := by
      by_contra! h
      exact hne (LinearMap.ext h)
    have hp := pair h hx hy
    rw [cartanRoot hsum (rootSpaceOfBracket hx hy), add_zero] at hp
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hh)
  have sameZero {α : Ω} (hα : α ≠ 0) {x x' : G}
      (hx : x ∈ rootSpace H α) (hx' : x' ∈ rootSpace H α) :
      B x x' = 0 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨β, γ, hsum, ⟨k, hk, hb⟩, y, z, hy, hz, hyz⟩ := splitRoot hα hx hx0
    have hs' : β k + γ k = 0 := (LinearMap.congr_fun hsum k).trans hk
    have h₁ : γ + α ≠ β := by
      intro he
      have he' : γ k + α k = β k := LinearMap.congr_fun he k
      apply hb
      linear_combination (hs' - he' + hk) / 2
    have h₂ : α + β ≠ γ := by
      intro he
      have he' : α k + β k = γ k := LinearMap.congr_fun he k
      apply hb
      linear_combination (hs' + he' - hk) / 2
    have h₃ : γ + α + β = (2 : ℂ) • α := by rw [← hsum]; module
    have h₄ : α + β + γ = (2 : ℂ) • α := by rw [← hsum]; module
    have h₃' : γ + α + β ≠ 0 := by rw [h₃]; exact smul_ne_zero (by norm_num) hα
    have h₄' : α + β + γ ≠ 0 := by rw [h₄]; exact smul_ne_zero (by norm_num) hα
    have ht := hc y z x'
    rw [hyz, distinctZero h₁ h₃' (rootSpaceOfBracket hz hx') hy,
      distinctZero h₂ h₄' (rootSpaceOfBracket hx' hy) hz, add_zero, add_zero] at ht
    exact ht
  have supportB {α β : Ω} (hsum : α + β ≠ 0) {x y : G}
      (hx : x ∈ rootSpace H α) (hy : y ∈ rootSpace H β) :
      B x y = 0 := by
    by_cases h : α = β
    · subst β
      exact sameZero (fun h => hsum (by simp [h])) hx hy
    · exact distinctZero h hsum hx hy
  -- Killing duality converts the support condition into preservation of root spaces.
  let A : G →ₗ[ℂ] G := killingDual.symm.toLinearMap.comp B
  have hA (x y : G) : killingForm ℂ G (A x) y = B x y := by
    change killingDual (killingDual.symm (B x)) y = B x y
    rw [LinearEquiv.apply_symm_apply]
  have anti (x y : G) := cyclicEquation B hc A A hA (fun x y => (hA x y).trans (hs x y)) x y
  have preserves {α : Ω} {x : G} (hx : x ∈ rootSpace H α) : A x ∈ rootSpace H α := by
    apply weightSpace_le_genWeightSpace G _
    apply (mem_weightSpace _ _).mpr
    intro h
    change ⁅(h : G), A x⁆ = α h • A x
    apply sub_eq_zero.mp
    apply (IsKilling.killingForm_nondegenerate ℂ G).1
    apply linearZeroOfRootSpaces (H := H)
    intro β y hy
    let β' : Ω := β
    rw [map_sub, LinearMap.sub_apply, LieModule.traceForm_apply_lie_apply' ℂ G G,
      eigen (α := β') hy h, map_smul, map_smul, LinearMap.smul_apply, hA]
    simp only [smul_eq_mul]
    by_cases hb : α + β' = 0
    · have he : α h + β' h = 0 := LinearMap.congr_fun hb h
      linear_combination -he * B x y
    · rw [supportB hb hx hy]
      ring
  let AH (h : H) : H := ⟨A h, rootZero.mp (preserves (rootZero.mpr h.property))⟩
  have scale {α : Ω} (hα : α ≠ 0) {x : G} (hx : x ∈ rootSpace H α) (hx0 : x ≠ 0) :
      ∃ r : ℂ, A x = r • x := by
    obtain ⟨a, ha⟩ := rootIndex (H := H) hα hx hx0
    have hx' : x ∈ rootSpace H (a : Module.Dual ℂ H) := by
      rw [ha]
      exact hx
    have hAx' : A x ∈ rootSpace H (a : Module.Dual ℂ H) := by
      rw [ha]
      exact preserves (α := α) hx
    exact scaleRoot (H.isNonZero_coe_root a) hAx' hx' hx0
  have coeff {α : Ω} {x : G} (hx : x ∈ rootSpace H α) (hx0 : x ≠ 0)
      {r : ℂ} (hr : A x = r • x) (h : H) : α (AH h) = -2 * r * α h := by
    have ht := anti (h : G) x
    change A ⁅(h : G), x⁆ + ⁅(AH h : G), x⁆ + ⁅(h : G), A x⁆ = 0 at ht
    rw [eigen hx h, eigen hx (AH h), map_smul, hr, lie_smul, eigen hx h,
      smul_smul, smul_smul, ← add_smul, ← add_smul] at ht
    have he := (smul_eq_zero.mp ht).resolve_right hx0
    linear_combination he
  have zeroOnRoot {α : Ω} (hα : α ≠ 0) {x : G} (hx : x ∈ rootSpace H α) : A x = 0 := by
    by_cases hx0 : x = 0
    · simp [hx0]
    obtain ⟨β, γ, hsum, ⟨k, hk, hb⟩, y, z, hy, hz, hyz⟩ := splitRoot hα hx hx0
    have hh (h : H) : β h + γ h = α h := LinearMap.congr_fun hsum h
    have hc' : γ k ≠ 0 := by
      intro he
      apply hb
      linear_combination hh k + hk - he
    have hβ : β ≠ 0 := fun e => hb (LinearMap.congr_fun e k)
    have hγ : γ ≠ 0 := fun e => hc' (LinearMap.congr_fun e k)
    have hy0 : y ≠ 0 := fun h => hx0 (by simpa [h] using hyz.symm)
    have hz0 : z ≠ 0 := fun h => hx0 (by simpa [h] using hyz.symm)
    obtain ⟨r, hr⟩ := scale hα hx hx0
    obtain ⟨s, hs⟩ := scale hβ hy hy0
    obtain ⟨t, ht⟩ := scale hγ hz hz0
    have sum : r + s + t = 0 := by
      have he := anti y z
      rw [hyz, hr, hs, ht, smul_lie, lie_smul, hyz, ← add_smul, ← add_smul] at he
      exact (smul_eq_zero.mp he).resolve_right hx0
    -- Additivity of the weights on the Cartan forces all three eigenvalues to agree.
    have st : s = t := by
      have he := hh (AH k)
      rw [coeff hx hx0 hr, coeff hy hy0 hs, coeff hz hz0 ht, hk] at he
      have he' : (s - t) * β k = 0 := by linear_combination -he / 2 - t * (hh k + hk)
      exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hb)
    obtain ⟨h, hh0⟩ : ∃ h : H, α h ≠ 0 := by
      by_contra! ha
      exact hα (LinearMap.ext ha)
    have rs : r = s := by
      have he := hh (AH h)
      rw [coeff hx hx0 hr, coeff hy hy0 hs, coeff hz hz0 ht, ← st] at he
      have he' : (r - s) * α h = 0 := by linear_combination he / 2 + s * hh h
      exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_right hh0)
    have hr0 : r = 0 := by linear_combination (sum + 2 * rs + st) / 3
    rw [hr, hr0, zero_smul]
  have zeroOnCartan (h : H) : A h = 0 := by
    suffices he : AH h = 0 from congrArg Subtype.val he
    have hin : AH h ∈ ⨅ α : Weight ℂ H G, α.ker := by
      apply (Submodule.mem_iInf _).mpr
      intro α
      let α' : Ω := α
      change α' (AH h) = 0
      by_cases hα : α' = 0
      · exact (congrArg (fun f : Ω => f (AH h)) hα).trans rfl
      obtain ⟨x, hx, hx0⟩ := α.exists_ne_zero
      simpa using coeff (α := α') hx hx0 (r := 0) (by simp [zeroOnRoot hα hx]) h
    simpa only [iInf_ker_weight_eq_bot, Submodule.mem_bot] using hin
  have hAz : ∀ x, A x = 0 := linearZeroOfRootSpaces (H := H) A (fun α x hx => by
    let α' : Ω := α
    change x ∈ rootSpace H α' at hx
    by_cases hα : α' = 0
    · rw [hα] at hx
      exact zeroOnCartan ⟨x, rootZero.mp hx⟩
    · exact zeroOnRoot hα hx)
  intro x y
  rw [← hA, hAz, map_zero, LinearMap.zero_apply]

private theorem symmetricCyclicZero
    (hG : ¬ Nonempty (G ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (B : LinearMap.BilinForm ℂ G) (hs : ∀ x y, B x y = B y x)
    (hc : ∀ x y z, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0) :
    ∀ x y, B x y = 0 := by
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel ℂ G
  letI : (LieSubalgebra.engel ℂ x).IsCartanSubalgebra := hx
  exact symmetricCyclicZeroCartan (H := LieSubalgebra.engel ℂ x) hG B hs hc

private theorem alternatingCyclicFactor (B : LinearMap.BilinForm ℂ G)
    (hs : ∀ x y, B x y = - B y x)
    (hc : ∀ x y z, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0) :
    ∃ f : G →ₗ[ℂ] ℂ, ∀ x y, B x y = f ⁅x, y⁆ := by
  let D : G →ₗ[ℂ] G := killingDual.symm.toLinearMap.comp B
  have hD (x y : G) : killingForm ℂ G (D x) y = B x y := by
    change killingDual (killingDual.symm (B x)) y = B x y
    rw [LinearEquiv.apply_symm_apply]
  have hE (x y : G) : killingForm ℂ G ((-D) x) y = B y x := by
    simp [hD, hs y x]
  let δ : LieDerivation ℂ G G :=
    ⟨D, fun x y => by
      have h := cyclicEquation B hc D (-D) hD hE x y
      simp only [LinearMap.neg_apply, neg_lie, lie_neg, ← lie_skew (D x) y] at h
      apply eq_of_sub_eq_zero
      convert h using 1 <;> abel⟩
  obtain ⟨t, ht⟩ := LieDerivation.IsKilling.exists_eq_ad δ
  refine ⟨killingForm ℂ G t, fun x y => ?_⟩
  have hx : ⁅t, x⁆ = D x := by
    simpa [δ] using congrArg (fun f : LieDerivation ℂ G G => f x) ht
  rw [← hD, ← hx, LieModule.traceForm_apply_lie_apply]

private theorem cyclicSkew
    (hG : ¬ Nonempty (G ≃ₗ⁅ℂ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
    (B : LinearMap.BilinForm ℂ G)
    (hc : ∀ x y z, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0) :
    ∀ x y, B x y + B y x = 0 := by
  let D : G →ₗ[ℂ] G := killingDual.symm.toLinearMap.comp B
  let E : G →ₗ[ℂ] G := killingDual.symm.toLinearMap.comp B.flip
  have hD (x y : G) : killingForm ℂ G (D x) y = B x y := by
    change killingDual (killingDual.symm (B x)) y = B x y
    rw [LinearEquiv.apply_symm_apply]
  have hE (x y : G) : killingForm ℂ G (E x) y = B y x := by
    change killingDual (killingDual.symm (B.flip x)) y = B y x
    rw [LinearEquiv.apply_symm_apply]
    rfl
  let ρ := ad ℂ G
  let tr := LinearMap.trace ℂ G
  have hAd (x : G) : ρ (E x) = -(D * ρ x) - ρ x * E := by
    apply LinearMap.ext
    intro y
    have h := cyclicEquation B hc D E hD hE x y
    change ⁅E x, y⁆ = - D ⁅x, y⁆ - ⁅x, E y⁆
    apply eq_of_sub_eq_zero
    convert h using 1 <;> abel
  have htrace (x y : G) : B y x =
      - tr (D * (ρ x * ρ y)) - tr (E * (ρ y * ρ x)) := by
    rw [← hE, killingForm_apply_apply, ← Module.End.mul_eq_comp]
    change tr (ρ (E x) * ρ y) = _
    rw [hAd, sub_mul, neg_mul, map_sub, map_neg, mul_assoc D, mul_assoc (ρ x),
      ← LinearMap.trace_mul_cycle' ℂ E (ρ y) (ρ x)]
  have hdiff (x y : G) : B y x - B x y = tr ((E - D) * ρ ⁅x, y⁆) := by
    rw [htrace x y, htrace y x]
    simp only [ρ, LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub, map_sub]
    dsimp only [ρ, tr]
    ring
  have hflip (x y z : G) : B z ⁅x, y⁆ + B x ⁅y, z⁆ + B y ⁅z, x⁆ = 0 := by
    have h₁ := hdiff ⁅x, y⁆ z
    have h₂ := hdiff ⁅y, z⁆ x
    have h₃ := hdiff ⁅z, x⁆ y
    have hj : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      rw [lie_lie x y z, ← lie_skew ⁅y, z⁆ x, ← lie_skew z x, neg_lie,
        ← lie_skew ⁅x, z⁆ y]
      abel
    have ht : tr ((E - D) * ρ ⁅⁅x, y⁆, z⁆) + tr ((E - D) * ρ ⁅⁅y, z⁆, x⁆) +
        tr ((E - D) * ρ ⁅⁅z, x⁆, y⁆) = 0 := by
      rw [← map_add, ← map_add, ← mul_add, ← mul_add, ← map_add, ← map_add, hj,
        map_zero, mul_zero, map_zero]
    linear_combination h₁ + h₂ + h₃ + hc x y z + ht
  exact symmetricCyclicZero hG (B + B.flip)
    (fun x y => add_comm (B x y) (B y x)) (fun x y z => by
      change (B ⁅x, y⁆ z + B z ⁅x, y⁆) + (B ⁅y, z⁆ x + B x ⁅y, z⁆) +
        (B ⁅z, x⁆ y + B y ⁅z, x⁆) = 0
      linear_combination hc x y z + hflip x y z)

private theorem bracketFactor {V : Type v} [AddCommGroup V] [Module ℂ V]
    (B : G →ₗ[ℂ] G →ₗ[ℂ] V)
    (hs : ∀ x y, B x y = - B y x)
    (hc : ∀ x y z, B ⁅x, y⁆ z + B ⁅y, z⁆ x + B ⁅z, x⁆ y = 0) :
    ∃ f : G →ₗ[ℂ] V, ∀ x y, B x y = f ⁅x, y⁆ := by
  let b := TensorProduct.lift B
  let A := TensorProduct.lift (bracketMap (LinearMap.id : G →ₗ[ℂ] G) LinearMap.id)
  have hA : ∀ x y : G, A (x ⊗ₜ[ℂ] y) = ⁅x, y⁆ := fun _ _ => rfl
  have hr : LinearMap.range A = ⊤ := by
    let I : LieIdeal ℂ G := ⁅(⊤ : LieIdeal ℂ G), (⊤ : LieIdeal ℂ G)⁆
    have hI : I = ⊤ := by
      rcases IsSimple.eq_bot_or_eq_top I with h | h
      · exact (IsSimple.non_abelian (R := ℂ) (L := G)
          ((lie_abelian_iff_equiv_lie_abelian
            (LieIdeal.topEquiv : (⊤ : LieIdeal ℂ G) ≃ₗ⁅ℂ⁆ G)).mp
              ((LieSubmodule.lie_abelian_iff_lie_self_eq_bot _).mpr h))).elim
      · exact h
    have hle : I.toSubmodule ≤ LinearMap.range A := by
      change (⁅(⊤ : LieIdeal ℂ G), (⊤ : LieIdeal ℂ G)⁆ : LieIdeal ℂ G).toSubmodule ≤ _
      rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
      rintro _ ⟨x, _, y, _, rfl⟩
      exact ⟨x ⊗ₜ[ℂ] y, hA x y⟩
    rw [hI, LieSubmodule.top_toSubmodule] at hle
    exact top_le_iff.mp hle
  have hk : LinearMap.ker A ≤ LinearMap.ker b := by
    intro t ht
    change A t = 0 at ht
    apply (Module.forall_dual_apply_eq_zero_iff ℂ (b t)).mp
    intro φ
    obtain ⟨f, hf⟩ := alternatingCyclicFactor (B.compr₂ φ)
      (fun x y => by simp [hs x y])
      (fun x y z => by
        simpa only [LinearMap.compr₂_apply, map_add, map_zero] using congrArg φ (hc x y z))
    have he : φ.comp b = f.comp A := by
      apply TensorProduct.ext'
      intro x y
      exact hf x y
    change (φ.comp b) t = 0
    rw [he, LinearMap.comp_apply, ht, map_zero]
  obtain ⟨s, hs'⟩ := A.exists_rightInverse_of_surjective hr
  refine ⟨b.comp s, fun x y => ?_⟩
  have hh : A (x ⊗ₜ[ℂ] y - s ⁅x, y⁆) = 0 := by
    rw [map_sub, hA, ← LinearMap.comp_apply, hs', LinearMap.id_apply, sub_self]
  have hz := hk (show x ⊗ₜ[ℂ] y - s ⁅x, y⁆ ∈ LinearMap.ker A from hh)
  change b (x ⊗ₜ[ℂ] y - s ⁅x, y⁆) = 0 at hz
  rw [map_sub, sub_eq_zero] at hz
  exact hz

end Forms

end OMA

open OMA OMA.S_mo_474501

theorem OMA.solution : type_of% @OMA.S_mo_474501.main := by
  intro G _ _ _ _ hG a b c d
  let I := LieSubmodule.lieSpan ℂ (FreeJ G) (firstFourRelations G)
  let Q := FreeJ G ⧸ I
  let q : FreeJ G →ₗ[ℂ] Q := I.toSubmodule.mkQ
  have hzero (r : FreeJ G) (hr : r ∈ firstFourRelations G) : q r = 0 :=
    (Submodule.Quotient.mk_eq_zero I.toSubmodule).mpr (LieSubmodule.subset_lieSpan hr)
  have hlin (x y : G) (r s : ℂ) :
      q (degreeOne (r • x + s • y)) = r • q (degreeOne x) + s • q (degreeOne y) := by
    have hh : degreeOne (r • x + s • y) - (r • degreeOne x + s • degreeOne y) ∈
        firstFourRelations G := by
      apply Or.inl
      apply Or.inl
      apply Or.inr
      exact ⟨(x, y, r, s), rfl⟩
    have h := hzero _ hh
    simpa only [map_sub, map_add, map_smul, sub_eq_zero] using h
  let j : G →ₗ[ℂ] Q :=
    { toFun := fun x => q (degreeOne x)
      map_add' := fun x y => by simpa using hlin x y 1 1
      map_smul' := fun r x => by simpa using hlin x x r 0 }
  have hq (x y : FreeJ G) : q ⁅x, y⁆ = ⁅q x, q y⁆ := rfl
  have hfour (x y z : G) :
      ⁅j x, j ⁅y, z⁆⁆ + ⁅j y, j ⁅z, x⁆⁆ + ⁅j z, j ⁅x, y⁆⁆ = 0 := by
    have h := hzero _ (show _ + _ + _ ∈ firstFourRelations G from
      Or.inr ⟨(x, y, z), rfl⟩)
    change ⁅q (degreeOne x), q (degreeOne ⁅y, z⁆)⁆ +
      ⁅q (degreeOne y), q (degreeOne ⁅z, x⁆)⁆ + ⁅q (degreeOne z), q (degreeOne ⁅x, y⁆)⁆ = 0
    simpa only [map_add, hq] using h
  obtain ⟨k, hk⟩ := bracketFactor (bracketMap j j)
    (fun x y => (lie_skew (j x) (j y)).symm)
    (fun x y z => by
      change ⁅j ⁅x, y⁆, j z⁆ + ⁅j ⁅y, z⁆, j x⁆ + ⁅j ⁅z, x⁆, j y⁆ = 0
      rw [← lie_skew (j ⁅x, y⁆) (j z), ← lie_skew (j ⁅y, z⁆) (j x),
        ← lie_skew (j ⁅z, x⁆) (j y)]
      rw [← neg_add, ← neg_add]
      have h := hfour x y z
      convert congrArg Neg.neg h using 1
      · abel
      · simp)
  have hbr (x y : G) : ⁅j x, j y⁆ = k ⁅x, y⁆ := hk x y
  have hc (x y z : G) : ⁅k ⁅x, y⁆, j z⁆ + ⁅k ⁅y, z⁆, j x⁆ + ⁅k ⁅z, x⁆, j y⁆ = 0 := by
    rw [← hbr, ← hbr, ← hbr, lie_lie (j x) (j y) (j z),
      ← lie_skew ⁅j y, j z⁆ (j x), ← lie_skew (j z) (j x), neg_lie,
      ← lie_skew ⁅j x, j z⁆ (j y)]
    abel
  have hf (x y : G) : ⁅k x, j y⁆ + ⁅k y, j x⁆ = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro φ
    rw [map_add]
    exact cyclicSkew hG ((bracketMap k j).compr₂ φ) (fun a b c => by
      change φ ⁅k ⁅a, b⁆, j c⁆ + φ ⁅k ⁅b, c⁆, j a⁆ + φ ⁅k ⁅c, a⁆, j b⁆ = 0
      rw [← map_add, ← map_add, hc, map_zero]) x y
  apply (Submodule.Quotient.mk_eq_zero I.toSubmodule).mp
  change q (fifthRelation a b c d) = 0
  simp only [fifthRelation, map_add, hq]
  change ⁅⁅j a, j b⁆, j ⁅c, d⁆⁆ + ⁅⁅j c, j d⁆, j ⁅a, b⁆⁆ = 0
  rw [hbr, hbr]
  exact hf ⁅a, b⁆ ⁅c, d⁆

