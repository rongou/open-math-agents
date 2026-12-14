import OMAStatements.S_mo_263225

/- Crux. For every field k, every unital associative k-algebra A, and every
integer grading 𝒜 of A such that 𝒜 i is zero for i < 0 and finite-dimensional
over k for every i, there is an A ⊗[k] Aᵐᵒᵖ-linear bijection from the product
of the total-degree pieces of A ⊗[k] Aᵐᵒᵖ to the k-linear dual of
D(A) ⊗[k] D(Aᵐᵒᵖ). Here D(R) is the direct sum of the k-linear duals of the
homogeneous pieces of R, with right action induced by precomposition with
left multiplication. The full dual has the left action induced by that
right tensor product action. On the product, a homogeneous element of
degree d multiplies the input coordinate of degree n - d to give the
output coordinate of degree n. For every pair of degrees i and j and
every pair of functionals f and g on the corresponding pieces of A and
Aᵐᵒᵖ, the bijection evaluates at f ⊗ₜ g by applying those functionals
to the bidegree (i,j) component of the input coordinate of degree i + j. -/

open scoped TensorProduct DirectSum
open MulOpposite OMA.S_mo_263225

universe u

namespace OMA263225

noncomputable section

section Dual

variable {k R X : Type u} [Field k] [Ring R] [Algebra k R]
  [AddCommGroup X] [Module k X] [Module Rᵐᵒᵖ X] [IsScalarTower k Rᵐᵒᵖ X]

private def rightAct (r : R) : X →ₗ[k] X :=
  Algebra.lsmul k k X (op r)

private instance (priority := low) dualModule : Module R (Module.Dual k X) where
  smul r f := f.comp (rightAct r)
  one_smul f := by ext x; change f (op (1 : R) • x) = f x; simp
  mul_smul r s f := by
    ext x
    change f (op (r * s) • x) = f (op s • (op r • x))
    rw [op_mul, mul_smul]
  smul_zero r := by ext x; rfl
  smul_add r f g := by ext x; rfl
  add_smul r s f := by
    ext x
    change f (op (r + s) • x) = f (op r • x) + f (op s • x)
    rw [op_add, add_smul, map_add]
  zero_smul f := by
    ext x
    change f (op (0 : R) • x) = 0
    simp

private theorem dual_smul_apply (r : R) (f : Module.Dual k X) (x : X) :
    (r • f) x = f (op r • x) := rfl

local instance dualTower : IsScalarTower k R (Module.Dual k X) :=
  IsScalarTower.of_algebraMap_smul fun c f => by
    ext x
    rw [dual_smul_apply]
    change f (algebraMap k Rᵐᵒᵖ c • x) = c * f x
    rw [algebraMap_smul, map_smul, smul_eq_mul]

private def Orbit (k R X : Type u) [Field k] [Ring R] [Algebra k R]
    [AddCommGroup X] [Module k X] := R →ₗ[k] Module.Dual k X

local instance orbitAdd : AddCommGroup (Orbit k R X) :=
  inferInstanceAs (AddCommGroup (R →ₗ[k] Module.Dual k X))

local instance orbitField : Module k (Orbit k R X) :=
  inferInstanceAs (Module k (R →ₗ[k] Module.Dual k X))

private def orbitVal (F : Orbit k R X) : R →ₗ[k] Module.Dual k X := F

private def mulRight (r : R) : R →ₗ[k] R := LinearMap.mulRight k r

local instance orbitModule : Module R (Orbit k R X) where
  smul r F := (orbitVal F).comp (mulRight r)
  one_smul F := by
    change (orbitVal F).comp (mulRight 1) = orbitVal F
    ext b x
    change orbitVal F (b * 1) x = orbitVal F b x
    rw [mul_one]
  mul_smul r s F := by
    change (orbitVal F).comp (mulRight (r * s)) =
      ((orbitVal F).comp (mulRight s)).comp (mulRight r)
    ext b x
    change orbitVal F (b * (r * s)) x = orbitVal F ((b * r) * s) x
    rw [mul_assoc]
  smul_zero r := by
    change (0 : R →ₗ[k] Module.Dual k X).comp (mulRight r) = 0
    simp
  smul_add r F G := by
    change (orbitVal F + orbitVal G).comp (mulRight r) =
      (orbitVal F).comp (mulRight r) + (orbitVal G).comp (mulRight r)
    rfl
  add_smul r s F := by
    change (orbitVal F).comp (mulRight (r + s)) =
      (orbitVal F).comp (mulRight r) + (orbitVal F).comp (mulRight s)
    ext b x
    change orbitVal F (b * (r + s)) x =
      orbitVal F (b * r) x + orbitVal F (b * s) x
    rw [mul_add, map_add, LinearMap.add_apply]
  zero_smul F := by
    change (orbitVal F).comp (mulRight 0) = 0
    ext b x
    change orbitVal F (b * 0) x = 0
    rw [mul_zero, map_zero, LinearMap.zero_apply]

private theorem orbit_smul_apply (r b : R) (F : Orbit k R X) :
    orbitVal (r • F) b = orbitVal F (b * r) := rfl

local instance orbitTower : IsScalarTower k R (Orbit k R X) :=
  IsScalarTower.of_algebraMap_smul fun c F => by
    change (orbitVal F).comp (mulRight (algebraMap k R c)) = c • orbitVal F
    ext b x
    change orbitVal F (b * algebraMap k R c) x = c * orbitVal F b x
    rw [← (Algebra.commutes c b), ← Algebra.smul_def, map_smul, LinearMap.smul_apply, smul_eq_mul]

private def dualOrbit : Module.Dual k X →ₗ[R] Orbit k R X where
  toFun f := LinearMap.mk₂ k (fun (r : R) (x : X) => f (op r • x))
    (by intros; simp only [op_add, add_smul, map_add])
    (by
      intro c r x
      rw [op_smul, smul_assoc, map_smul])
    (by intros; simp only [smul_add, map_add])
    (by intro c r x; rw [smul_comm (op r) c, map_smul])
  map_add' f g := by
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro x
    rfl
  map_smul' r f := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro x
    change f (op r • (op b • x)) = f (op (b * r) • x)
    rw [op_mul, mul_smul]

private theorem dualOrbit_apply (f : Module.Dual k X) (r : R) (x : X) :
    orbitVal (dualOrbit f) r x = f (op r • x) := rfl

private theorem dualOrbit_injective :
    Function.Injective (dualOrbit (R := R) (k := k) (X := X)) := by
  intro f g h
  ext x
  have ht := congrArg (fun F : Orbit k R X => orbitVal F 1 x) h
  simpa only [dualOrbit_apply, op_one, one_smul] using ht

private theorem exists_orbit_retraction (h : Module.Injective R (Module.Dual k X)) :
    ∃ p : Orbit k R X →ₗ[R] Module.Dual k X,
      ∀ f, p (dualOrbit f) = f :=
  h.out dualOrbit dualOrbit_injective LinearMap.id

section Average

variable {M N Y : Type u} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N] [AddCommGroup Y] [Module k Y]

private def orbitLift (ρ : R →ₐ[k] Module.End k M) (F : M →ₗ[k] Module.Dual k X) :
    M →ₗ[k] Orbit k R X := by
  change M →ₗ[k] R →ₗ[k] Module.Dual k X
  exact LinearMap.mk₂ k (fun m r => F (ρ r m))
    (by intros; rw [map_add, map_add])
    (by intros; rw [map_smul, map_smul])
    (by intros; rw [map_add, LinearMap.add_apply, map_add])
    (by intros; rw [map_smul, LinearMap.smul_apply, map_smul])

private theorem orbitLift_apply (ρ : R →ₐ[k] Module.End k M)
    (F : M →ₗ[k] Module.Dual k X) (m : M) (r : R) :
    orbitVal (orbitLift ρ F m) r = F (ρ r m) := rfl

private def average (ρ : R →ₐ[k] Module.End k M)
    (p : Orbit k R X →ₗ[R] Module.Dual k X) :
    (M →ₗ[k] Module.Dual k X) →ₗ[k] M →ₗ[k] Module.Dual k X :=
  LinearMap.mk₂ k (fun F m => (p.restrictScalars k) (orbitLift ρ F m))
    (by
      intro F G m
      rw [← map_add]
      apply congrArg (p.restrictScalars k)
      change orbitVal (orbitLift ρ (F + G) m) =
        orbitVal (orbitLift ρ F m) + orbitVal (orbitLift ρ G m)
      ext r x
      rfl)
    (by
      intro c F m
      rw [← map_smul]
      apply congrArg (p.restrictScalars k)
      change orbitVal (orbitLift ρ (c • F) m) =
        c • orbitVal (orbitLift ρ F m)
      ext r x
      rfl)
    (by intros; rw [map_add, map_add])
    (by intros; rw [map_smul, map_smul])

private theorem average_apply (ρ : R →ₐ[k] Module.End k M)
    (p : Orbit k R X →ₗ[R] Module.Dual k X)
    (F : M →ₗ[k] Module.Dual k X) (m : M) :
    average ρ p F m = p (orbitLift ρ F m) := rfl

private theorem average_equivariant (ρ : R →ₐ[k] Module.End k M)
    (p : Orbit k R X →ₗ[R] Module.Dual k X) (F : M →ₗ[k] Module.Dual k X)
    (r : R) (m : M) :
    average ρ p F (ρ r m) = r • average ρ p F m := by
  rw [average_apply, average_apply, ← map_smul]
  apply congrArg p
  change orbitVal (orbitLift ρ F (ρ r m)) = orbitVal (r • orbitLift ρ F m)
  ext b x
  rw [orbit_smul_apply, orbitLift_apply, orbitLift_apply, map_mul]
  rfl

private theorem average_extends (ρ : R →ₐ[k] Module.End k M)
    (σ : R →ₐ[k] Module.End k N)
    (p : Orbit k R X →ₗ[R] Module.Dual k X) (hp : ∀ d, p (dualOrbit d) = d)
    (F : M →ₗ[k] Module.Dual k X) (G : N →ₗ[k] Module.Dual k X)
    (f : N →ₗ[k] M) (hf : ∀ r n, ρ r (f n) = f (σ r n))
    (h : ∀ n, F (f n) = G n) (hG : ∀ r n, G (σ r n) = r • G n)
    (n : N) : average ρ p F (f n) = G n := by
  rw [average_apply, ← hp (G n)]
  apply congrArg p
  change orbitVal (orbitLift ρ F (f n)) = orbitVal (dualOrbit (G n))
  ext r x
  change orbitVal (orbitLift ρ F (f n)) r x = orbitVal (dualOrbit (G n)) r x
  rw [orbitLift_apply, hf, h, hG, dual_smul_apply, dualOrbit_apply]

private theorem average_comp_apply (ρ : R →ₐ[k] Module.End k M)
    (p : Orbit k R X →ₗ[R] Module.Dual k X)
    (F : M →ₗ[k] Module.Dual k X) (f : M →ₗ[k] M)
    (hf : ∀ r m, f (ρ r m) = ρ r (f m)) (m : M) :
    average ρ p (F.comp f) m = average ρ p F (f m) := by
  rw [average_apply, average_apply]
  apply congrArg p
  change orbitVal (orbitLift ρ (F.comp f) m) = orbitVal (orbitLift ρ F (f m))
  ext r x
  change orbitVal (orbitLift ρ (F.comp f) m) r x = orbitVal (orbitLift ρ F (f m)) r x
  rw [orbitLift_apply, orbitLift_apply, LinearMap.comp_apply, hf]

private def averageLast (ρ : R →ₐ[k] Module.End k M)
    (p : Orbit k R X →ₗ[R] Module.Dual k X)
    (F : M →ₗ[k] Y →ₗ[k] Module.Dual k X) :
    M →ₗ[k] Y →ₗ[k] Module.Dual k X :=
  ((average ρ p).comp F.flip).flip

private theorem averageLast_apply (ρ : R →ₐ[k] Module.End k M)
    (p : Orbit k R X →ₗ[R] Module.Dual k X)
    (F : M →ₗ[k] Y →ₗ[k] Module.Dual k X) (m : M) (y : Y) :
    averageLast ρ p F m y = average ρ p (F.flip y) m := rfl

private def flipLast (F : M →ₗ[k] Y →ₗ[k] Module.Dual k X) :
    M →ₗ[k] X →ₗ[k] Module.Dual k Y where
  toFun m := (F m).flip
  map_add' := by intros; ext x y; simp only [LinearMap.flip_apply, map_add, LinearMap.add_apply]
  map_smul' := by
    intros
    ext x y
    simp only [LinearMap.flip_apply, RingHom.id_apply, map_smul, LinearMap.smul_apply]

private theorem flipLast_apply (F : M →ₗ[k] Y →ₗ[k] Module.Dual k X)
    (m : M) (x : X) (y : Y) : flipLast F m x y = F m y x := rfl

end Average

section Pairing

variable {S Y M N : Type u} [Ring S] [Algebra k S]
  [AddCommGroup Y] [Module k Y] [Module Sᵐᵒᵖ Y] [IsScalarTower k Sᵐᵒᵖ Y]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]

private theorem extend_pairing
    (hX : Module.Injective R (Module.Dual k X))
    (hY : Module.Injective S (Module.Dual k Y))
    (ρR : R →ₐ[k] Module.End k M) (ρS : S →ₐ[k] Module.End k M)
    (σR : R →ₐ[k] Module.End k N) (σS : S →ₐ[k] Module.End k N)
    (hc : ∀ r s m, ρS s (ρR r m) = ρR r (ρS s m))
    (f : N →ₗ[k] M) (hf : Function.Injective f)
    (hfR : ∀ r n, ρR r (f n) = f (σR r n))
    (hfS : ∀ s n, ρS s (f n) = f (σS s n))
    (G : N →ₗ[k] X →ₗ[k] Module.Dual k Y)
    (hGR : ∀ r n x y, G (σR r n) x y = G n (op r • x) y)
    (hGS : ∀ s n x y, G (σS s n) x y = G n x (op s • y)) :
    ∃ H : M →ₗ[k] X →ₗ[k] Module.Dual k Y,
      (∀ n x y, H (f n) x y = G n x y) ∧
      (∀ r m x y, H (ρR r m) x y = H m (op r • x) y) ∧
      (∀ s m x y, H (ρS s m) x y = H m x (op s • y)) := by
  obtain ⟨pR, hpR⟩ := exists_orbit_retraction hX
  obtain ⟨pS, hpS⟩ := exists_orbit_retraction hY
  obtain ⟨q, hq⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hq' (n : N) : q (f n) = n := DFunLike.congr_fun hq n
  let F₀ := G.comp q
  let F₁ := averageLast ρS pS F₀
  have hF₁ (n : N) (x : X) (y : Y) : F₁ (f n) x y = G n x y := by
    have h := average_extends ρS σS pS hpS (F₀.flip x) (G.flip x) f hfS
      (by intro n'; change G (q (f n')) x = G n' x; rw [hq'])
      (by intro s n'; ext y'; exact hGS s n' x y') n
    exact DFunLike.congr_fun h y
  have hF₁S (s : S) (m : M) (x : X) (y : Y) :
      F₁ (ρS s m) x y = F₁ m x (op s • y) :=
    DFunLike.congr_fun (average_equivariant ρS pS (F₀.flip x) s m) y
  let F₂ := averageLast ρR pR (flipLast F₁)
  refine ⟨flipLast F₂, ?_, ?_, ?_⟩
  · intro n x y
    have h := average_extends ρR σR pR hpR ((flipLast F₁).flip y) ((flipLast G).flip y)
      f hfR (by intro n'; ext x'; exact hF₁ n' x' y)
      (by intro r n'; ext x'; exact hGR r n' x' y) n
    exact DFunLike.congr_fun h x
  · intro r m x y
    exact DFunLike.congr_fun (average_equivariant ρR pR ((flipLast F₁).flip y) r m) x
  · intro s m x y
    have hy : (flipLast F₁).flip (op s • y) =
        ((flipLast F₁).flip y).comp (ρS s) := by
      ext m' x'
      exact (hF₁S s m' x' y).symm
    change average ρR pR ((flipLast F₁).flip y) (ρS s m) x =
      average ρR pR ((flipLast F₁).flip (op s • y)) m x
    rw [hy, average_comp_apply ρR pR _ _ (fun r m' => hc r s m')]

end Pairing

section TensorAction

variable {P Q U V : Type u} [Ring P] [Ring Q] [Algebra k P] [Algebra k Q]
  [AddCommGroup U] [Module k U] [Module P U] [IsScalarTower k P U]
  [AddCommGroup V] [Module k V] [Module Q V] [IsScalarTower k Q V]

private def tensorAction : P ⊗[k] Q →ₐ[k] Module.End k (U ⊗[k] V) :=
  Algebra.TensorProduct.lift
    ((Module.End.rTensorAlgHom k U V).comp (Algebra.lsmul k k U))
    ((Module.End.lTensorAlgHom k V U).comp (Algebra.lsmul k k V))
    (by
      intro a b
      change Commute ((Algebra.lsmul k k U a).rTensor V) ((Algebra.lsmul k k V b).lTensor U)
      change _ * _ = _ * _
      apply TensorProduct.ext'
      intro x y
      simp only [Module.End.mul_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul])

private theorem tensorAction_tmul (a : P) (b : Q) (x : U) (y : V) :
    tensorAction (a ⊗ₜ[k] b) (x ⊗ₜ[k] y) = (a • x) ⊗ₜ[k] (b • y) := by
  unfold tensorAction
  rw [Algebra.TensorProduct.lift_tmul]
  change (((Algebra.lsmul k k U a).rTensor V) *
    ((Algebra.lsmul k k V b).lTensor U)) (x ⊗ₜ[k] y) = _
  rw [Module.End.mul_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul]
  rfl

end TensorAction

section Dimension

open CategoryTheory

private theorem orbit_injective : Module.Injective R (Orbit k R X) where
  out N M _ _ _ _ f hf g := by
    letI : Module k M := Module.compHom M (algebraMap k R)
    letI : Module k N := Module.compHom N (algebraMap k R)
    letI : IsScalarTower k R M := IsScalarTower.of_compHom k R M
    letI : IsScalarTower k R N := IsScalarTower.of_compHom k R N
    let evalOne : Orbit k R X →ₗ[k] Module.Dual k X := LinearMap.applyₗ (1 : R)
    let G := evalOne.comp (g.restrictScalars k)
    obtain ⟨p, hp⟩ := (f.restrictScalars k).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hf)
    let F := G.comp p
    let ρ : R →ₐ[k] Module.End k M := Algebra.lsmul k k M
    let H := orbitLift ρ F
    refine ⟨{ H.toAddMonoidHom with map_smul' := ?_ }, ?_⟩
    · intro a m
      change H (a • m) = a • H m
      change orbitVal (H (a • m)) = orbitVal (a • H m)
      apply LinearMap.ext
      intro b
      rw [orbit_smul_apply, orbitLift_apply, orbitLift_apply]
      change F (b • (a • m)) = F ((b * a) • m)
      rw [mul_smul]
    · intro n
      change orbitVal (H (f n)) = orbitVal (g n)
      apply LinearMap.ext
      intro b
      rw [orbitLift_apply]
      change G (p (b • f n)) = orbitVal (g n) b
      rw [← f.map_smul]
      have hp' : p (f (b • n)) = b • n := DFunLike.congr_fun hp (b • n)
      rw [hp']
      change orbitVal (g (b • n)) 1 = orbitVal (g n) b
      rw [map_smul, orbit_smul_apply, one_mul]

variable {U V W : Type u}
  [AddCommGroup U] [Module k U] [Module Rᵐᵒᵖ U] [IsScalarTower k Rᵐᵒᵖ U]
  [AddCommGroup V] [Module k V] [Module Rᵐᵒᵖ V] [IsScalarTower k Rᵐᵒᵖ V]
  [AddCommGroup W] [Module k W] [Module Rᵐᵒᵖ W] [IsScalarTower k Rᵐᵒᵖ W]

private def moduleDualMap (f : U →ₗ[Rᵐᵒᵖ] V) : Module.Dual k V →ₗ[R] Module.Dual k U :=
  { (f.restrictScalars k).dualMap.toAddMonoidHom with
    map_smul' := by
      intro a d
      ext x
      change d (op a • f x) = d (f (op a • x))
      rw [f.map_smul] }

private theorem exact_dualMap (f : U →ₗ[k] V) (g : V →ₗ[k] W)
    (h : Function.Exact f g) : Function.Exact g.dualMap f.dualMap := by
  rw [LinearMap.exact_iff, LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    h.linearMap_ker_eq]
  ext d
  rw [Iff.comm, Submodule.mem_dualAnnihilator, LinearMap.mem_ker]
  change (∀ v ∈ LinearMap.range f, d v = 0) ↔ d.comp f = 0
  constructor
  · intro hd
    ext x
    exact hd (f x) ⟨x, rfl⟩
  · rintro hd v ⟨x, rfl⟩
    exact DFunLike.congr_fun hd x

private def dualShortComplex (f : U →ₗ[Rᵐᵒᵖ] V) (g : V →ₗ[Rᵐᵒᵖ] W)
    (h : Function.Exact f g) :=
  ModuleCat.shortComplexOfCompEqZero (moduleDualMap (k := k) g) (moduleDualMap (k := k) f)
    (LinearMap.ext fun d => LinearMap.ext fun x => by
      change d (g (f x)) = 0
      rw [h.apply_apply_eq_zero, map_zero])

private theorem dualShortComplex_shortExact (f : U →ₗ[Rᵐᵒᵖ] V) (g : V →ₗ[Rᵐᵒᵖ] W)
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (dualShortComplex (k := k) f g h).ShortExact :=
  ModuleCat.shortComplex_shortExact _ (exact_dualMap (f.restrictScalars k) (g.restrictScalars k) h)
    (LinearMap.dualMap_injective_of_surjective (f := g.restrictScalars k) hg)
    (LinearMap.dualMap_surjective_of_injective (f := f.restrictScalars k) hf)

private theorem dualDimShift (f : U →ₗ[Rᵐᵒᵖ] V) (g : V →ₗ[Rᵐᵒᵖ] W)
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (n : ℕ) (hI : Module.Injective R (Module.Dual k V)) :
    HasInjectiveDimensionLE (ModuleCat.of R (Module.Dual k W)) (n + 1) ↔
      HasInjectiveDimensionLE (ModuleCat.of R (Module.Dual k U)) n := by
  have hT := dualShortComplex_shortExact (k := k) f g h hf hg
  letI := hI
  exact (hT.hasInjectiveDimensionLT_X₃_iff n
    (Module.injective_object_of_injective_module R (Module.Dual k V))).symm

private theorem dualDimStep (f : U →ₗ[Rᵐᵒᵖ] V) (g : V →ₗ[Rᵐᵒᵖ] W)
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (n : ℕ) (hU : HasInjectiveDimensionLE (ModuleCat.of R (Module.Dual k U)) n)
    (hV : HasInjectiveDimensionLE (ModuleCat.of R (Module.Dual k V)) (n + 1)) :
    HasInjectiveDimensionLE (ModuleCat.of R (Module.Dual k W)) (n + 1) :=
  (dualShortComplex_shortExact (k := k) f g h hf hg).hasInjectiveDimensionLT_X₁
    (n + 1) hU hV

private def coverMap : Rᵐᵒᵖ ⊗[k] X →ₗ[Rᵐᵒᵖ] X := by
  let a : Rᵐᵒᵖ →ₐ[k] Module.End k X := Algebra.lsmul k k X
  let f := TensorProduct.lift a.toLinearMap
  refine { f.toAddMonoidHom with map_smul' := ?_ }
  intro a z
  change f (a • z) = a • f z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul b x =>
    change f ((a * b) ⊗ₜ[k] x) = a • f (b ⊗ₜ[k] x)
    change (a * b) • x = a • (b • x)
    rw [mul_smul]
  | add z w hz hw => rw [smul_add, map_add, hz, hw, map_add, smul_add]

private theorem coverMap_surjective : Function.Surjective (coverMap (k := k) (R := R) (X := X)) :=
  fun x => ⟨1 ⊗ₜ[k] x, one_smul Rᵐᵒᵖ x⟩

private def coverDualEquiv : Module.Dual k (Rᵐᵒᵖ ⊗[k] X) ≃ₗ[R] Orbit k R X := by
  let e := (TensorProduct.lift.equiv (RingHom.id k) Rᵐᵒᵖ X k).symm
  let v : (Rᵐᵒᵖ →ₗ[k] Module.Dual k X) ≃ₗ[k] (R →ₗ[k] Module.Dual k X) :=
    LinearEquiv.congrLeft (Module.Dual k X) k (opLinearEquiv k).symm
  exact
    { (e.trans v).toAddEquiv with
      map_smul' := by
        intro a d
        apply (show Function.Injective (orbitVal (k := k) (R := R) (X := X)) from fun _ _ h => h)
        apply LinearMap.ext
        intro b
        apply LinearMap.ext
        intro x
        change d ((op a * op b) ⊗ₜ[k] x) = d (op (b * a) ⊗ₜ[k] x)
        rw [op_mul] }

private theorem coverDual_injective : Module.Injective R (Module.Dual k (Rᵐᵒᵖ ⊗[k] X)) := by
  letI : Module.Injective R (Orbit k R X) := orbit_injective
  exact Module.Baer.iff_injective.mp
    ((Module.Baer.congr coverDualEquiv).mpr (Module.Baer.iff_injective.mpr inferInstance))

end Dimension

section TensorDual

variable {S Y : Type u} [Ring S] [Algebra k S]
  [AddCommGroup Y] [Module k Y] [Module Sᵐᵒᵖ Y] [IsScalarTower k Sᵐᵒᵖ Y]

private def rightTensorAction : (R ⊗[k] S)ᵐᵒᵖ →ₐ[k] Module.End k (X ⊗[k] Y) :=
  tensorAction.comp (Algebra.TensorProduct.opAlgEquiv k k R S).symm.toAlgHom

private instance rightTensorModule : Module (R ⊗[k] S)ᵐᵒᵖ (X ⊗[k] Y) :=
  Module.compHom (X ⊗[k] Y) (rightTensorAction (k := k) (R := R) (X := X)
    (S := S) (Y := Y)).toRingHom

private theorem rightTensor_smul (r : R) (s : S) (x : X) (y : Y) :
    op (r ⊗ₜ[k] s) • (x ⊗ₜ[k] y) = (op r • x) ⊗ₜ[k] (op s • y) := by
  change rightTensorAction (op (r ⊗ₜ[k] s)) (x ⊗ₜ[k] y) = _
  unfold rightTensorAction
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.opAlgEquiv_symm_tmul]
  exact tensorAction_tmul (op r) (op s) x y

private instance rightTensorTower : IsScalarTower k (R ⊗[k] S)ᵐᵒᵖ (X ⊗[k] Y) :=
  IsScalarTower.of_algebraMap_smul fun c z => by
    change rightTensorAction (algebraMap k (R ⊗[k] S)ᵐᵒᵖ c) z = c • z
    rw [AlgHom.commutes]
    rfl

private theorem tensorDual_smul_apply (r : R) (s : S) (d : Module.Dual k (X ⊗[k] Y))
    (x : X) (y : Y) :
    ((r ⊗ₜ[k] s) • d) (x ⊗ₜ[k] y) = d ((op r • x) ⊗ₜ[k] (op s • y)) := by
  rw [dual_smul_apply, rightTensor_smul]

private theorem injective_tensor_dual
    (hX : Module.Injective R (Module.Dual k X))
    (hY : Module.Injective S (Module.Dual k Y)) :
    Module.Injective (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y)) where
  out N M _ _ _ _ f hf g := by
    letI : Module k M := Module.compHom M (algebraMap k (R ⊗[k] S))
    letI : Module k N := Module.compHom N (algebraMap k (R ⊗[k] S))
    letI : IsScalarTower k (R ⊗[k] S) M := IsScalarTower.of_compHom k (R ⊗[k] S) M
    letI : IsScalarTower k (R ⊗[k] S) N := IsScalarTower.of_compHom k (R ⊗[k] S) N
    let l : R →ₐ[k] R ⊗[k] S := Algebra.TensorProduct.includeLeft
    let r : S →ₐ[k] R ⊗[k] S := Algebra.TensorProduct.includeRight
    let ρ : R ⊗[k] S →ₐ[k] Module.End k M := Algebra.lsmul k k M
    let σ : R ⊗[k] S →ₐ[k] Module.End k N := Algebra.lsmul k k N
    let G : N →ₗ[k] X →ₗ[k] Module.Dual k Y :=
      (TensorProduct.lcurry (RingHom.id k) X Y k).comp (g.restrictScalars k)
    have hcomm (a : R) (b : S) (m : M) :
        ρ (r b) (ρ (l a) m) = ρ (l a) (ρ (r b) m) := by
      change r b • (l a • m) = l a • (r b • m)
      rw [← mul_smul, ← mul_smul]
      congr 1
      change (1 ⊗ₜ[k] b) * (a ⊗ₜ[k] 1) = (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] b)
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    obtain ⟨H, hH, hHR, hHS⟩ := extend_pairing hX hY
      (ρ.comp l) (ρ.comp r) (σ.comp l) (σ.comp r) hcomm
      (f.restrictScalars k) hf
      (by intro a n; exact (f.map_smul (l a) n).symm)
      (by intro b n; exact (f.map_smul (r b) n).symm) G
      (by
        intro a n x y
        change g ((a ⊗ₜ[k] (1 : S)) • n) (x ⊗ₜ[k] y) = g n ((op a • x) ⊗ₜ[k] y)
        rw [map_smul, tensorDual_smul_apply, op_one, one_smul])
      (by
        intro b n x y
        change g (((1 : R) ⊗ₜ[k] b) • n) (x ⊗ₜ[k] y) = g n (x ⊗ₜ[k] (op b • y))
        rw [map_smul, tensorDual_smul_apply, op_one, one_smul])
    let H' := (TensorProduct.uncurry (RingHom.id k) X Y k).comp H
    have hH' (m : M) (x : X) (y : Y) : H' m (x ⊗ₜ[k] y) = H m x y := rfl
    refine ⟨{ H'.toAddMonoidHom with map_smul' := ?_ }, ?_⟩
    · intro t m
      change H' (t • m) = t • H' m
      induction t using TensorProduct.induction_on with
      | zero => simp only [zero_smul, map_zero]
      | tmul a b =>
        apply TensorProduct.ext'
        intro x y
        rw [hH', tensorDual_smul_apply, hH']
        have ht : a ⊗ₜ[k] b = l a * r b := by
          change a ⊗ₜ[k] b = (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] b)
          simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [ht, mul_smul]
        exact (hHR a (r b • m) x y).trans (hHS b m (op a • x) y)
      | add t v ht hv => rw [add_smul, map_add, ht, hv, add_smul]
    · intro n
      change H' (f n) = g n
      apply TensorProduct.ext'
      intro x y
      rw [hH']
      exact hH n x y

section TensorDimension

open CategoryTheory

variable {Y' X' : Type u}
  [AddCommGroup Y'] [Module k Y'] [Module Sᵐᵒᵖ Y'] [IsScalarTower k Sᵐᵒᵖ Y']
  [AddCommGroup X'] [Module k X'] [Module Rᵐᵒᵖ X'] [IsScalarTower k Rᵐᵒᵖ X']

private def tensorRightMap (f : X →ₗ[Rᵐᵒᵖ] X') :
    X ⊗[k] Y →ₗ[(R ⊗[k] S)ᵐᵒᵖ] X' ⊗[k] Y := by
  let h := (f.restrictScalars k).rTensor Y
  refine { h.toAddMonoidHom with map_smul' := ?_ }
  intro t z
  change h (t • z) = t • h z
  obtain ⟨t, rfl⟩ := op_surjective t
  induction t using TensorProduct.induction_on with
  | zero => rw [op_zero, zero_smul, zero_smul, map_zero]
  | add a b ha hb =>
    change h ((op a + op b) • z) = (op a + op b) • h z
    rw [add_smul, map_add, ha, hb, add_smul]
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul x y =>
      rw [rightTensor_smul]
      change f (op a • x) ⊗ₜ[k] (op b • y) =
        op (a ⊗ₜ[k] b) • (f x ⊗ₜ[k] y)
      rw [rightTensor_smul, map_smul]

private def tensorLeftMap (f : Y →ₗ[Sᵐᵒᵖ] Y') :
    X ⊗[k] Y →ₗ[(R ⊗[k] S)ᵐᵒᵖ] X ⊗[k] Y' := by
  let h := (f.restrictScalars k).lTensor X
  refine { h.toAddMonoidHom with map_smul' := ?_ }
  intro t z
  change h (t • z) = t • h z
  obtain ⟨t, rfl⟩ := op_surjective t
  induction t using TensorProduct.induction_on with
  | zero => rw [op_zero, zero_smul, zero_smul, map_zero]
  | add a b ha hb =>
    change h ((op a + op b) • z) = (op a + op b) • h z
    rw [add_smul, map_add, ha, hb, add_smul]
  | tmul a b =>
    induction z using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | tmul x y =>
      rw [rightTensor_smul]
      change (op a • x) ⊗ₜ[k] f (op b • y) =
        op (a ⊗ₜ[k] b) • (x ⊗ₜ[k] f y)
      rw [rightTensor_smul, map_smul]

section TensorShift

variable {Y'' : Type u} [AddCommGroup Y''] [Module k Y''] [Module Sᵐᵒᵖ Y'']
  [IsScalarTower k Sᵐᵒᵖ Y'']
  {X'' : Type u} [AddCommGroup X''] [Module k X''] [Module Rᵐᵒᵖ X'']
  [IsScalarTower k Rᵐᵒᵖ X'']

private theorem leftTensorDimShift
    (f : Y →ₗ[Sᵐᵒᵖ] Y') (g : Y' →ₗ[Sᵐᵒᵖ] Y'')
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (n : ℕ) (hI : Module.Injective (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y'))) :
    HasInjectiveDimensionLE (ModuleCat.of (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y''))) (n + 1) ↔
    HasInjectiveDimensionLE (ModuleCat.of (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y))) n := by
  apply dualDimShift (tensorLeftMap (k := k) (R := R) (X := X) f)
    (tensorLeftMap (k := k) (R := R) (X := X) g) _ _ _ n hI
  · exact lTensor_exact X (f := f.restrictScalars k) (g := g.restrictScalars k) h hg
  · exact Module.Flat.lTensor_preserves_injective_linearMap (M := X) (f.restrictScalars k) hf
  · exact LinearMap.lTensor_surjective X (g := g.restrictScalars k) hg

private theorem rightTensorDimStep
    (f : X →ₗ[Rᵐᵒᵖ] X') (g : X' →ₗ[Rᵐᵒᵖ] X'')
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (n : ℕ)
    (hU : HasInjectiveDimensionLE (ModuleCat.of (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y))) n)
    (hV : HasInjectiveDimensionLE (ModuleCat.of (R ⊗[k] S) (Module.Dual k (X' ⊗[k] Y))) (n + 1)) :
    HasInjectiveDimensionLE (ModuleCat.of (R ⊗[k] S) (Module.Dual k (X'' ⊗[k] Y))) (n + 1) := by
  apply dualDimStep (tensorRightMap (k := k) (S := S) (Y := Y) f)
    (tensorRightMap (k := k) (S := S) (Y := Y) g) _ _ _ n hU hV
  · exact rTensor_exact Y (f := f.restrictScalars k) (g := g.restrictScalars k) h hg
  · exact Module.Flat.rTensor_preserves_injective_linearMap (M := Y) (f.restrictScalars k) hf
  · exact LinearMap.rTensor_surjective Y (g := g.restrictScalars k) hg

end TensorShift

set_option maxHeartbeats 150000 in
private theorem tensorDual_bound_right (hX : Module.Injective R (Module.Dual k X)) (n : ℕ)
    (hY : HasInjectiveDimensionLE (ModuleCat.of S (Module.Dual k Y)) n) :
    HasInjectiveDimensionLE (ModuleCat.of (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y))) n := by
  induction n generalizing Y with
  | zero =>
    letI := hY
    have injY : Module.Injective S (Module.Dual k Y) :=
      Module.injective_module_of_injective_object S _
    letI := injective_tensor_dual hX injY
    letI := Module.injective_object_of_injective_module (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y))
    infer_instance
  | succ n ih =>
    let g := coverMap (k := k) (R := S) (X := Y)
    let f := g.ker.subtype
    have hg : Function.Surjective g := coverMap_surjective
    have hf : Function.Injective f := g.ker.injective_subtype
    have h : Function.Exact f g := g.exact_subtype_ker_map
    have hK := (dualDimShift (k := k) (R := S) (U := ↥g.ker) (V := Sᵐᵒᵖ ⊗[k] Y)
      (W := Y) f g h hf hg n coverDual_injective).mp hY
    have hK' := ih (Y := ↥g.ker) hK
    exact (leftTensorDimShift (k := k) (R := R) (S := S) (X := X)
      (Y := ↥g.ker) (Y' := Sᵐᵒᵖ ⊗[k] Y) (Y'' := Y) f g h hf hg n
      (injective_tensor_dual hX (coverDual_injective (k := k) (R := S) (X := Y)))).mpr hK'

set_option maxHeartbeats 150000 in
private theorem tensorDual_bound (m n : ℕ)
    (hX : HasInjectiveDimensionLE (ModuleCat.of R (Module.Dual k X)) m)
    (hY : HasInjectiveDimensionLE (ModuleCat.of S (Module.Dual k Y)) n) :
    HasInjectiveDimensionLE (ModuleCat.of (R ⊗[k] S) (Module.Dual k (X ⊗[k] Y))) (n + m) := by
  induction m generalizing X with
  | zero =>
    letI := hX
    exact tensorDual_bound_right (Module.injective_module_of_injective_object R _) n hY
  | succ m ih =>
    let g := coverMap (k := k) (R := R) (X := X)
    let f := g.ker.subtype
    have hg : Function.Surjective g := coverMap_surjective
    have hf : Function.Injective f := g.ker.injective_subtype
    have h : Function.Exact f g := g.exact_subtype_ker_map
    have hK := (dualDimShift (k := k) (R := R) (U := ↥g.ker) (V := Rᵐᵒᵖ ⊗[k] X)
      (W := X) f g h hf hg m coverDual_injective).mp hX
    have hK' := ih (X := ↥g.ker) hK
    have hV := tensorDual_bound_right (S := S) (Y := Y)
      (coverDual_injective (k := k) (R := R) (X := X)) n hY
    refine rightTensorDimStep (k := k) (R := R) (S := S) (Y := Y)
      (X := ↥g.ker) (X' := Rᵐᵒᵖ ⊗[k] X) (X'' := X) f g h hf hg (n + m) hK' ?_
    letI := hV
    exact hasInjectiveDimensionLT_of_ge _ (n + 1) _ (by omega)

end TensorDimension

end TensorDual

end Dual

section External

variable {k M : Type u} [Field k] [AddCommGroup M] [Module k M]

private def decompositionOfEquiv {E : ℤ → Type u} [∀ i, AddCommMonoid (E i)]
    [∀ i, Module k (E i)] (e : (⨁ i, E i) ≃ₗ[k] M) (P : ℤ → Submodule k M)
    (p : ∀ i, E i ≃ₗ[k] P i) (hp : ∀ i x, (p i x : M) = e (DirectSum.lof k ℤ E i x)) :
    DirectSum.Decomposition P := by
  let q := DirectSum.congrLinearEquiv p
  have h : DirectSum.coeLinearMap P ∘ₗ q.toLinearMap = e.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro i
    ext x
    change DirectSum.coeLinearMap P (q (DirectSum.lof k ℤ E i x)) = _
    dsimp only [q]
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
    exact hp i x
  have h' : DirectSum.coeLinearMap P = (q.symm.trans e).toLinearMap := by
    apply LinearMap.ext
    intro x
    obtain ⟨x, rfl⟩ := q.surjective x
    change DirectSum.coeLinearMap P (q x) = e (q.symm (q x))
    rw [q.symm_apply_apply]
    exact DFunLike.congr_fun h x
  refine DirectSum.Decomposition.ofLinearMap P (e.symm.trans q).toLinearMap ?_ ?_
  · rw [h']
    ext x
    change e (q.symm (q (e.symm x))) = x
    simp
  · rw [h']
    apply LinearMap.ext
    intro x
    change q (e.symm (e (q.symm x))) = x
    simp

private def regroup {ι : Type} (F : ι → ℤ) (E : ι → Type u)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module k (E i)] :
    (⨁ i, E i) ≃ₗ[k] ⨁ n : ℤ, ⨁ ij : {j // F j = n}, E ij.val :=
  (DirectSum.lequivCongrLeft k (Equiv.sigmaFiberEquiv F).symm).trans
    (DirectSum.sigmaLcurryEquiv (δ := fun n (ij : {j // F j = n}) => E ij.val) k)

private theorem regroup_of {ι : Type} (F : ι → ℤ) (E : ι → Type u)
    [∀ i, AddCommMonoid (E i)] [∀ i, Module k (E i)] [DecidableEq ι]
    (i : ι) (x : E i) :
    regroup (k := k) F E (DirectSum.of E i x) =
      DirectSum.of (fun n : ℤ => ⨁ ij : {j // F j = n}, E ij.val) (F i)
        (DirectSum.of (fun ij : {j // F j = F i} => E ij.val) ⟨i, rfl⟩ x) :=
  DirectSum.sigmaFiberAddEquiv_of (β := E) F i x

end External

section Grading

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

private def oppositePieceEquiv (i : ℤ) : 𝒜 i ≃ₗ[k] oppositeGrading 𝒜 i :=
  Submodule.equivMapOfInjective (opLinearEquiv k).toLinearMap (opLinearEquiv k).injective (𝒜 i)

private def oppositeGraded : GradedAlgebra (oppositeGrading 𝒜) where
  toDecomposition := decompositionOfEquiv
    ((DirectSum.decomposeLinearEquiv 𝒜).symm.trans (opLinearEquiv k))
    (oppositeGrading 𝒜) (oppositePieceEquiv 𝒜) (by
      intro i x
      change op (x : A) = op ((DirectSum.decomposeLinearEquiv 𝒜).symm (DirectSum.lof k ℤ _ i x))
      rw [DirectSum.decomposeLinearEquiv_symm_lof])
  one_mem := ⟨1, SetLike.one_mem_graded 𝒜, rfl⟩
  mul_mem i j := by
    rintro a b ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨b * a, ?_, rfl⟩
    change b * a ∈ 𝒜 (i + j)
    rw [add_comm i j]
    exact SetLike.mul_mem_graded hb ha

private abbrev envPair (ij : ℤ × ℤ) := 𝒜 ij.1 ⊗[k] 𝒜 ij.2

private abbrev envFiber (n : ℤ) := ⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = n}, envPair 𝒜 ij.val

private def envExternal : (A ⊗[k] Aᵐᵒᵖ) ≃ₗ[k] ⨁ n, envFiber 𝒜 n :=
  (TensorProduct.congr (DirectSum.decomposeLinearEquiv 𝒜)
      ((opLinearEquiv k).symm.trans (DirectSum.decomposeLinearEquiv 𝒜))).trans
    ((TensorProduct.directSum k k (fun i => 𝒜 i) (fun i => 𝒜 i)).trans
      (regroup (k := k) (fun ij : ℤ × ℤ => ij.1 + ij.2) (envPair 𝒜)))

private theorem envExternal_tmul {i j : ℤ} (a : 𝒜 i) (b : 𝒜 j) :
    envExternal 𝒜 ((a : A) ⊗ₜ[k] op (b : A)) =
      DirectSum.of (envFiber 𝒜) (i + j) (DirectSum.of
        (fun ij : {ij : ℤ × ℤ // ij.1 + ij.2 = i + j} => envPair 𝒜 ij.val)
        ⟨(i,j), rfl⟩ (a ⊗ₜ[k] b)) := by
  have hb : (opLinearEquiv k : A ≃ₗ[k] Aᵐᵒᵖ).symm (op (b : A)) = b := rfl
  simp only [envExternal, LinearEquiv.trans_apply, TensorProduct.congr_tmul, hb,
    DirectSum.decomposeLinearEquiv_apply_coe]
  change regroup (k := k) _ (envPair 𝒜)
    (TensorProduct.directSum k k (fun i => 𝒜 i) (fun i => 𝒜 i)
      (DirectSum.lof k ℤ (fun i => 𝒜 i) i a ⊗ₜ[k] DirectSum.lof k ℤ (fun i => 𝒜 i) j b)) = _
  rw [TensorProduct.directSum_lof_tmul_lof, DirectSum.lof_eq_of]
  exact regroup_of (k := k) (fun ij : ℤ × ℤ => ij.1 + ij.2) (envPair 𝒜) (i,j) (a ⊗ₜ[k] b)

private def envFiberInclusion (n : ℤ) : envFiber 𝒜 n →ₗ[k] A ⊗[k] Aᵐᵒᵖ :=
  (envExternal 𝒜).symm.toLinearMap.comp (DirectSum.lof k ℤ (envFiber 𝒜) n)

private theorem envFiberInclusion_tmul {n : ℤ}
    (ij : {ij : ℤ × ℤ // ij.1 + ij.2 = n}) (a : 𝒜 ij.val.1) (b : 𝒜 ij.val.2) :
    envFiberInclusion 𝒜 n (DirectSum.of _ ij (a ⊗ₜ[k] b)) = (a : A) ⊗ₜ[k] op (b : A) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := ij
  apply (envExternal 𝒜).injective
  rw [envExternal_tmul]
  change envExternal 𝒜 ((envExternal 𝒜).symm (DirectSum.lof k ℤ _ _ _)) = _
  rw [LinearEquiv.apply_symm_apply, DirectSum.lof_eq_of]

private theorem envFiberInclusion_range (n : ℤ) :
    (envFiberInclusion 𝒜 n).range = envelopingGrading 𝒜 n := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | of ij z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy
      | tmul a b =>
        rw [envFiberInclusion_tmul]
        exact Submodule.subset_span ⟨ij.val.1, ij.val.2, a, b, ij.property, a.property, b.property, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, j, a, b, rfl, ha, hb, rfl⟩
    exact ⟨DirectSum.of _ ⟨(i,j), rfl⟩ (⟨a, ha⟩ ⊗ₜ[k] ⟨b, hb⟩),
      envFiberInclusion_tmul 𝒜 _ _ _⟩

private def envDecomposition : DirectSum.Decomposition (envelopingGrading 𝒜) :=
  decompositionOfEquiv (E := envFiber 𝒜) (envExternal 𝒜).symm (envelopingGrading 𝒜)
    (fun n => (LinearEquiv.ofInjective (envFiberInclusion 𝒜 n)
      ((envExternal 𝒜).symm.injective.comp (DirectSum.of_injective n))).trans
      (LinearEquiv.ofEq _ _ (envFiberInclusion_range 𝒜 n))) (by intro i x; rfl)

end Grading

section LocalFinite

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

private theorem env_one_mem : (1 : A ⊗[k] Aᵐᵒᵖ) ∈ envelopingGrading 𝒜 0 :=
  Submodule.subset_span ⟨0, 0, 1, 1, zero_add 0, SetLike.one_mem_graded 𝒜,
    SetLike.one_mem_graded 𝒜, rfl⟩

private theorem env_mul_mem (i j : ℤ) {x y : A ⊗[k] Aᵐᵒᵖ}
    (hx : x ∈ envelopingGrading 𝒜 i) (hy : y ∈ envelopingGrading 𝒜 j) :
    x * y ∈ envelopingGrading 𝒜 (i + j) := by
  refine Submodule.span_induction₂ (p := fun x y _ _ => x * y ∈ envelopingGrading 𝒜 (i + j)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨a,b,r,s,rfl,hr,hs,rfl⟩ ⟨c,d,t,v,rfl,ht,hv,rfl⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul]
    exact Submodule.subset_span ⟨a+c,d+b,r*t,v*s,by abel,
      SetLike.mul_mem_graded hr ht, SetLike.mul_mem_graded hv hs,rfl⟩
  · intros; simpa only [zero_mul] using (envelopingGrading 𝒜 (i+j)).zero_mem
  · intros; simpa only [mul_zero] using (envelopingGrading 𝒜 (i+j)).zero_mem
  · intros; rw [add_mul]; exact add_mem ‹_› ‹_›
  · intros; rw [mul_add]; exact add_mem ‹_› ‹_›
  · intros; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ‹_›
  · intros; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ‹_›

private def envGraded : GradedAlgebra (envelopingGrading 𝒜) where
  toDecomposition := envDecomposition 𝒜
  one_mem := env_one_mem 𝒜
  mul_mem i j _ _ := env_mul_mem 𝒜 i j

local instance envAction : Module (A ⊗[k] Aᵐᵒᵖ) A := instModuleTensorProductMop k A

private theorem env_smul_tmul (a b x : A) : (a ⊗ₜ[k] op b) • x = a * x * b :=
  AlgHom.mulLeftRight_apply k A a (op b) x

private theorem env_smul_mem {i j : ℤ} {r : A ⊗[k] Aᵐᵒᵖ} {x : A}
    (hr : r ∈ envelopingGrading 𝒜 i) (hx : x ∈ 𝒜 j) : r • x ∈ 𝒜 (i+j) := by
  change r ∈ Submodule.span k _ at hr
  refine Submodule.span_induction (p := fun r _ => r • x ∈ 𝒜 (i+j)) ?_ ?_ ?_ ?_ hr
  all_goals try clear hr
  · intro r hr
    obtain ⟨a,b,u,v,rfl,hu,hv,rfl⟩ := hr
    rw [env_smul_tmul]
    have h := SetLike.mul_mem_graded (SetLike.mul_mem_graded hu hx) hv
    convert h using 1 <;> abel
  · change AlgHom.mulLeftRight k A 0 x ∈ 𝒜 (i + j)
    rw [map_zero]
    exact (𝒜 (i + j)).zero_mem
  · intro a b ha hb ia ib
    rw [add_smul]; exact add_mem ia ib
  · intro a b hb ih
    haveI : IsScalarTower k (A ⊗[k] Aᵐᵒᵖ) A :=
      ⟨fun r ab a => by
        change TensorProduct.Algebra.moduleAux _ _ = _ • TensorProduct.Algebra.moduleAux _ _
        simp⟩
    rw [smul_assoc]; exact Submodule.smul_mem _ _ ih

private abbrev envRegular [GradedAlgebra (envelopingGrading 𝒜)] :
    GradedLeftModule (fun i => (envelopingGrading 𝒜 i).toAddSubgroup) where
  carrier := A ⊗[k] Aᵐᵒᵖ
  piece i := (envelopingGrading 𝒜 i).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal (envelopingGrading 𝒜)
  smul_mem := fun hr hm => env_mul_mem 𝒜 _ _ hr hm

private abbrev envOnA (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] : GradedLeftModule (fun i => (envelopingGrading 𝒜 i).toAddSubgroup) where
  carrier := A
  piece i := (𝒜 i).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal 𝒜
  smul_mem := fun hr hm => env_smul_mem 𝒜 hr hm

private def envAugmentation [GradedAlgebra (envelopingGrading 𝒜)] :
    GradedHom (envRegular 𝒜) (envOnA 𝒜) where
  linear := LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) A 1
  preservesDegree i x hx := by
    change x • (1 : A) ∈ 𝒜 i
    rw [← add_zero i]
    exact env_smul_mem 𝒜 hx (SetLike.one_mem_graded 𝒜)

private theorem envAugmentation_surjective [GradedAlgebra (envelopingGrading 𝒜)] :
    Function.Surjective (envAugmentation 𝒜).linear := by
  intro x
  refine ⟨x ⊗ₜ[k] op 1, ?_⟩
  change (x ⊗ₜ[k] op (1 : A)) • (1 : A) = x
  rw [env_smul_tmul, mul_one, mul_one]

private theorem envAugmentation_ker_fg [GradedAlgebra (envelopingGrading 𝒜)]
    (h : HasBimoduleResolution 𝒜) : (envAugmentation 𝒜).linear.ker.FG := by
  obtain ⟨P, d, ε, hεdeg, hε, hex, _, hP⟩ := h
  let εg : GradedHom (P 0) (envOnA 𝒜) := ⟨ε, hεdeg⟩
  let μ := (envAugmentation 𝒜).linear
  obtain ⟨s, hs⟩ := (hP 0).1 (envRegular 𝒜) (envOnA 𝒜) (envAugmentation 𝒜) εg
    (envAugmentation_surjective 𝒜)
  obtain ⟨p, hp⟩ := hε 1
  let t := LinearMap.toSpanSingleton (A ⊗[k] Aᵐᵒᵖ) (P 0).carrier p
  have hst (x : (P 0).carrier) : μ (s.linear x) = ε x := DFunLike.congr_fun hs x
  have ht (x : A ⊗[k] Aᵐᵒᵖ) : ε (t x) = μ x := by
    change ε (x • p) = x • (1 : A)
    rw [map_smul, hp]
  let w := 1 - s.linear p
  let f := s.linear.comp (d 0).linear
  have hfg : (f.range ⊔ (A ⊗[k] Aᵐᵒᵖ) ∙ w).FG := by
    letI := (hP 1).2
    exact (Submodule.fg_range f).sup (Submodule.fg_span_singleton w)
  suffices μ.ker = f.range ⊔ (A ⊗[k] Aᵐᵒᵖ) ∙ w by
    rw [this]
    exact hfg
  apply le_antisymm
  · intro x hx
    have htx : ε (t x) = 0 := (ht x).trans hx
    obtain ⟨y, hy⟩ := (hex (t x)).mp htx
    have hxw : x = f y + x • w := by
      change x = s.linear ((d 0).linear y) + x • (1 - s.linear p)
      rw [hy]
      change x = s.linear (x • p) + x • (1 - s.linear p)
      rw [map_smul, smul_sub]
      change x = x * s.linear p + (x * 1 - x * s.linear p)
      rw [mul_one]
      abel
    exact Submodule.mem_sup.mpr ⟨f y, ⟨y,rfl⟩, x • w,
      Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w), hxw.symm⟩
  · apply sup_le
    · rintro _ ⟨x, rfl⟩
      change μ (s.linear ((d 0).linear x)) = 0
      rw [hst, hex.apply_apply_eq_zero]
    · apply Submodule.span_le.mpr
      rintro _ rfl
      change μ (1 - s.linear p) = 0
      rw [map_sub, hst, hp]
      change (1 : A ⊗[k] Aᵐᵒᵖ) • (1 : A) - 1 = 0
      rw [one_smul, sub_self]

private def gradeZeroEquiv (h : IsConnected 𝒜) : k ≃ₗ[k] 𝒜 0 :=
  (LinearEquiv.ofInjective (Algebra.linearMap k A) h.2.2).trans
    (LinearEquiv.ofEq _ _ h.2.1.symm)

private theorem zeroProjection_mul (h : IsConnected 𝒜) (x y : A) :
    GradedAlgebra.proj 𝒜 0 (x*y) = GradedAlgebra.proj 𝒜 0 x * GradedAlgebra.proj 𝒜 0 y := by
  let p := GradedAlgebra.proj 𝒜 0
  change p (x*y) = p x * p y
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add a b ha hb => rw [add_mul, map_add, map_add, add_mul, ha, hb]
  | homogeneous a =>
    rename_i i
    induction y using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add a b ha hb => rw [mul_add, map_add, map_add, mul_add, ha, hb]
    | homogeneous b =>
      rename_i j
      change (DirectSum.decompose 𝒜 ((a:A)*b) 0 : A) =
        (DirectSum.decompose 𝒜 (a:A) 0 : A) * (DirectSum.decompose 𝒜 (b:A) 0 : A)
      by_cases hi : i < 0
      · have ha : (a : A) = 0 := (Submodule.mem_bot (R := k)).mp (h.1 i hi ▸ a.property : (a : A) ∈ (⊥ : Submodule k A))
        simp [ha]
      by_cases hj : j < 0
      · have hb : (b : A) = 0 := (Submodule.mem_bot (R := k)).mp (h.1 j hj ▸ b.property : (b : A) ∈ (⊥ : Submodule k A))
        simp [hb]
      by_cases hij : i + j = 0
      · have hi0 : i = 0 := by omega
        have hj0 : j = 0 := by omega
        subst i j
        rw [DirectSum.decompose_of_mem_same 𝒜 a.property, DirectSum.decompose_of_mem_same 𝒜 b.property]
        exact DirectSum.decompose_of_mem_same 𝒜 (by simpa using SetLike.mul_mem_graded a.property b.property)
      · rw [DirectSum.decompose_of_mem_ne 𝒜 (SetLike.mul_mem_graded a.property b.property) hij]
        by_cases hi0 : i = 0
        · rw [DirectSum.decompose_of_mem_ne 𝒜 b.property (by omega), mul_zero]
        · rw [DirectSum.decompose_of_mem_ne 𝒜 a.property hi0, zero_mul]

private def augmentationLinear (h : IsConnected 𝒜) : A →ₗ[k] k :=
  (gradeZeroEquiv 𝒜 h).symm.toLinearMap.comp
    ((DirectSum.component k ℤ (fun i => 𝒜 i) 0).comp (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap)

private theorem augmentationLinear_apply (h : IsConnected 𝒜) (x : A) :
    algebraMap k A (augmentationLinear 𝒜 h x) = GradedAlgebra.proj 𝒜 0 x := by
  change ((gradeZeroEquiv 𝒜 h ((gradeZeroEquiv 𝒜 h).symm _)) : A) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def augmentation (h : IsConnected 𝒜) : A →ₐ[k] k :=
  { (augmentationLinear 𝒜 h).toAddMonoidHom with
    map_one' := h.2.2 (by
      change algebraMap k A (augmentationLinear 𝒜 h 1) = algebraMap k A 1
      rw [augmentationLinear_apply, (algebraMap k A).map_one, GradedAlgebra.proj_apply,
        DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)])
    map_mul' := fun x y => h.2.2 (by
      change algebraMap k A (augmentationLinear 𝒜 h (x*y)) =
        algebraMap k A (augmentationLinear 𝒜 h x * augmentationLinear 𝒜 h y)
      rw [(algebraMap k A).map_mul, augmentationLinear_apply, augmentationLinear_apply, augmentationLinear_apply,
        zeroProjection_mul 𝒜 h])
    commutes' := fun c => h.2.2 (by
      change algebraMap k A (augmentationLinear 𝒜 h (algebraMap k A c)) = algebraMap k A c
      rw [augmentationLinear_apply, GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same 𝒜]
      rw [h.2.1]
      exact ⟨c, rfl⟩) }

private def augmentationOp (h : IsConnected 𝒜) : Aᵐᵒᵖ →ₐ[k] k where
  toFun a := augmentation 𝒜 h a.unop
  map_one' := map_one _
  map_mul' a b := by rw [unop_mul, map_mul, mul_comm]
  map_zero' := map_zero _
  map_add' a b := map_add _ a.unop b.unop
  commutes' c := (augmentation 𝒜 h).commutes c

private def applyRightAugmentation (h : IsConnected 𝒜) : A ⊗[k] Aᵐᵒᵖ →ₐ[k] A :=
  Algebra.TensorProduct.lift (AlgHom.id k A) ((Algebra.ofId k A).comp (augmentationOp 𝒜 h))
    (fun a b => ((Algebra.commutes (augmentationOp 𝒜 h b) a).symm :
      a * algebraMap k A (augmentationOp 𝒜 h b) = algebraMap k A (augmentationOp 𝒜 h b) * a))

private theorem applyRightAugmentation_tmul (h : IsConnected 𝒜) (a b : A) :
    applyRightAugmentation 𝒜 h (a ⊗ₜ[k] op b) = a * algebraMap k A (augmentation 𝒜 h b) := by
  exact Algebra.TensorProduct.lift_tmul _ _ _ _ _

private def applyRightAugmentationSemi (h : IsConnected 𝒜) :
    (A ⊗[k] Aᵐᵒᵖ) →ₛₗ[(applyRightAugmentation 𝒜 h).toRingHom] A :=
  { (applyRightAugmentation 𝒜 h).toAddMonoidHom with map_smul' := (applyRightAugmentation 𝒜 h).map_mul }

private theorem applyRightAugmentation_surjective (h : IsConnected 𝒜) :
    Function.Surjective (applyRightAugmentation 𝒜 h) := by
  intro a
  refine ⟨a ⊗ₜ[k] op 1, ?_⟩
  rw [applyRightAugmentation_tmul, map_one, map_one, mul_one]

private theorem augmentation_applyRight [GradedAlgebra (envelopingGrading 𝒜)]
    (h : IsConnected 𝒜) (x : A ⊗[k] Aᵐᵒᵖ) :
    augmentation 𝒜 h (applyRightAugmentation 𝒜 h x) =
      augmentation 𝒜 h ((envAugmentation 𝒜).linear x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    obtain ⟨b, rfl⟩ := op_surjective b
    change augmentation 𝒜 h (applyRightAugmentation 𝒜 h (a ⊗ₜ[k] op b)) =
      augmentation 𝒜 h ((a ⊗ₜ[k] op b) • (1 : A))
    rw [applyRightAugmentation_tmul, env_smul_tmul, mul_one, map_mul, map_mul, AlgHom.commutes]
    rfl

private theorem augmentationIdeal_fg [GradedAlgebra (envelopingGrading 𝒜)]
    (h : IsConnected 𝒜) (hres : HasBimoduleResolution 𝒜) : (RingHom.ker (augmentation 𝒜 h)).FG := by
  let σ := (applyRightAugmentation 𝒜 h).toRingHom
  letI : RingHomSurjective σ := ⟨applyRightAugmentation_surjective 𝒜 h⟩
  let f : (A ⊗[k] Aᵐᵒᵖ) →ₛₗ[σ] A := applyRightAugmentationSemi 𝒜 h
  let μ := (envAugmentation 𝒜).linear
  have hmap : μ.ker.map f = RingHom.ker (augmentation 𝒜 h) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change augmentation 𝒜 h (applyRightAugmentation 𝒜 h y) = 0
      rw [augmentation_applyRight 𝒜 h, show μ y = 0 from hy, map_zero]
    · intro hx
      change augmentation 𝒜 h x = 0 at hx
      refine ⟨(x ⊗ₜ[k] op 1) - (1 ⊗ₜ[k] op x), ?_, ?_⟩
      · change μ _ = 0
        rw [map_sub]
        change (x ⊗ₜ[k] op (1 : A)) • (1 : A) - ((1 : A) ⊗ₜ[k] op x) • (1 : A) = 0
        rw [env_smul_tmul, env_smul_tmul, mul_one, mul_one, one_mul, one_mul, sub_self]
      · change applyRightAugmentation 𝒜 h _ = x
        rw [map_sub, applyRightAugmentation_tmul, applyRightAugmentation_tmul, hx, map_zero,
          mul_zero, sub_zero, map_one, map_one, mul_one]
  rw [← hmap]
  exact (envAugmentation_ker_fg 𝒜 hres).map f

private theorem finitePieces [GradedAlgebra (envelopingGrading 𝒜)]
    (h : IsConnected 𝒜) (hres : HasBimoduleResolution 𝒜) :
    ∀ n, Module.Finite k (𝒜 n) := by
  classical
  obtain ⟨s, hs⟩ := augmentationIdeal_fg 𝒜 h hres
  let I := Σ g : s, ↥(DirectSum.decompose 𝒜 (g : A)).support
  haveI : Fintype I := inferInstanceAs (Fintype (Σ g : s, ↥(DirectSum.decompose 𝒜 (g : A)).support))
  let d (i : I) : ℤ := i.2
  let g (i : I) : 𝒜 (d i) := DirectSum.decompose 𝒜 (i.1 : A) (d i)
  have hd (i : I) : 0 < d i := by
    have hn : g i ≠ 0 := DFinsupp.mem_support_iff.mp i.2.property
    rcases lt_trichotomy (d i) 0 with hneg | heq | hpos
    · exfalso
      apply hn
      apply Subtype.ext
      exact (Submodule.mem_bot (R := k)).mp (show (g i : A) ∈ (⊥ : Submodule k A) from
        h.1 (d i) hneg ▸ (g i).property)
    · exfalso
      apply hn
      apply Subtype.ext
      have hg : (augmentation 𝒜 h) (i.1 : A) = 0 := by
        change (i.1 : A) ∈ RingHom.ker (augmentation 𝒜 h)
        rw [← hs]
        exact Submodule.subset_span i.1.property
      change (DirectSum.decompose 𝒜 (i.1 : A) (d i) : A) = 0
      rw [heq, ← GradedAlgebra.proj_apply, ← augmentationLinear_apply 𝒜 h]
      rw [show augmentationLinear 𝒜 h (i.1 : A) = 0 from hg, map_zero]
    · exact hpos
  have hspan : RingHom.ker (augmentation 𝒜 h) ≤ Submodule.span A (Set.range (fun i : I => (g i : A))) := by
    rw [← hs]
    apply Submodule.span_le.mpr
    intro x hx
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.subset_span ⟨⟨⟨x,hx⟩,⟨j,hj⟩⟩, rfl⟩
  have hnonpos (n : ℤ) (hn : n ≤ 0) : Module.Finite k (𝒜 n) := by
    rcases lt_or_eq_of_le hn with hn | rfl
    · rw [h.1 n hn]
      infer_instance
    · exact Module.Finite.of_surjective (gradeZeroEquiv 𝒜 h).toLinearMap
        (gradeZeroEquiv 𝒜 h).surjective
  have hstep (n : ℤ) (hn : 0 < n) (ih : ∀ m < n, Module.Finite k (𝒜 m)) :
      Module.Finite k (𝒜 n) := by
    let P := (DirectSum.component k ℤ (fun j => 𝒜 j) n).comp
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
    let F (i : I) : 𝒜 (n - d i) →ₗ[k] 𝒜 n :=
      P.comp ((LinearMap.mulRight k (g i : A)).comp (𝒜 (n - d i)).subtype)
    let J : Submodule k (𝒜 n) := ⨆ i, (F i).range
    have hJ : J.FG := Submodule.fg_iSup _ (fun i => by
      letI := ih (n - d i) (by have := hd i; omega)
      exact Submodule.fg_range (F i))
    letI : Module.Finite k J := Module.Finite.iff_fg.mpr hJ
    apply Module.Finite.of_surjective (f := J.subtype)
    · intro x
      suffices hx : x ∈ J by exact ⟨⟨x,hx⟩,rfl⟩
      have hz : (x : A) ∈ RingHom.ker (augmentation 𝒜 h) := by
        change augmentationLinear 𝒜 h x = 0
        apply h.2.2
        rw [augmentationLinear_apply, map_zero, GradedAlgebra.proj_apply]
        exact DirectSum.decompose_of_mem_ne 𝒜 x.property (by omega)
      obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (hspan hz)
      have hx : P x = x := by
        apply Subtype.ext
        exact DirectSum.decompose_of_mem_same 𝒜 x.property
      rw [← hx, ← hr, map_sum]
      apply Submodule.sum_mem
      intro i _
      change P (r i * (g i : A)) ∈ J
      rw [← DirectSum.sum_support_decompose 𝒜 (r i), Finset.sum_mul, map_sum]
      apply Submodule.sum_mem
      intro j hj
      by_cases hji : j = n - d i
      · subst j
        apply (le_iSup (fun i => (F i).range) i)
        exact ⟨DirectSum.decompose 𝒜 (r i) (n - d i), rfl⟩
      · have hm := SetLike.mul_mem_graded (DirectSum.decompose 𝒜 (r i) j).property (g i).property
        have hz' : P ((DirectSum.decompose 𝒜 (r i) j : A) * (g i : A)) = 0 := by
          apply Subtype.ext
          exact DirectSum.decompose_of_mem_ne 𝒜 hm (by omega)
        rw [hz']
        exact zero_mem _
  have hnat (n : ℕ) : Module.Finite k (𝒜 (n : ℤ)) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : (n : ℤ) ≤ 0
      · exact hnonpos _ hn
      · apply hstep _ (by omega)
        intro m hm
        by_cases hmn : m ≤ 0
        · exact hnonpos _ hmn
        · have h' := ih m.toNat (by omega)
          rwa [Int.toNat_of_nonneg (by omega : 0 ≤ m)] at h'
  intro n
  by_cases hn : n ≤ 0
  · exact hnonpos n hn
  · have h' := hnat n.toNat
    rwa [Int.toNat_of_nonneg (by omega : 0 ≤ n)] at h'

end LocalFinite

section Lift

variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
  (ℛ : ℤ → Submodule k R) [GradedAlgebra ℛ]
  (M : Type u) [AddCommGroup M] [Module R M]

private def Lift (_ℛ : ℤ → Submodule k R) (N : Type u) [AddCommGroup N] := ⨁ _i : ℤ, N

private instance liftAdd : AddCommGroup (Lift ℛ M) :=
  inferInstanceAs (AddCommGroup (⨁ _i : ℤ, M))

local instance liftGmodule : DirectSum.Gmodule (fun i => ℛ i) (fun _ : ℤ => M) where
  smul a m := (a : R) • m
  one_smul := fun ⟨i, m⟩ => Sigma.ext (zero_add i) (heq_of_eq (one_smul R m))
  mul_smul := fun ⟨i, a⟩ ⟨j, b⟩ ⟨l, m⟩ =>
    Sigma.ext (add_assoc i j l) (heq_of_eq (mul_smul (a : R) (b : R) m))
  smul_add a x y := smul_add (a : R) x y
  smul_zero a := smul_zero (a : R)
  add_smul a b x := add_smul (a : R) (b : R) x
  zero_smul x := zero_smul R x

private instance liftModule : Module R (Lift ℛ M) :=
  Module.compHom (⨁ _i : ℤ, M) (DirectSum.decomposeRingEquiv ℛ).toRingHom

private def liftOf (i : ℤ) : M →+ Lift ℛ M :=
  DirectSum.of (fun _ : ℤ => M) i

private theorem lift_smul_of {i : ℤ} (a : ℛ i) (j : ℤ) (m : M) :
    (a : R) • liftOf ℛ M j m = liftOf ℛ M (i + j) ((a : R) • m) := by
  change DirectSum.decompose ℛ (a : R) • DirectSum.of (fun _ : ℤ => M) j m = _
  rw [DirectSum.decompose_coe, DirectSum.Gmodule.of_smul_of]
  rfl

private abbrev liftPiece (i : ℤ) : AddSubgroup (Lift ℛ M) :=
  (liftOf ℛ M i).range

private def liftPieceEquiv (i : ℤ) : M ≃+ liftPiece ℛ M i :=
  AddEquiv.ofBijective ((liftOf ℛ M i).codRestrict (liftPiece ℛ M i) (fun m => ⟨m, rfl⟩))
    ⟨fun x y h => DirectSum.of_injective i (congrArg Subtype.val h),
      fun ⟨_, m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩

private theorem liftPieceInternal : DirectSum.IsInternal (liftPiece ℛ M) := by
  let e := DirectSum.congrAddEquiv (liftPieceEquiv ℛ M)
  have he : (DirectSum.coeAddMonoidHom (liftPiece ℛ M)).comp e.toAddMonoidHom =
      AddMonoidHom.id (Lift ℛ M) := by
    apply DirectSum.addHom_ext
    intro i x
    change DirectSum.coeAddMonoidHom (liftPiece ℛ M) (e (DirectSum.of _ i x)) = _
    rw [show e (DirectSum.of _ i x) = DirectSum.of _ i (liftPieceEquiv ℛ M i x) by
      simp [e, DirectSum.congrAddEquiv]]
    rw [DirectSum.coeAddMonoidHom_of]
    rfl
  have h : DirectSum.coeAddMonoidHom (liftPiece ℛ M) = e.symm.toAddMonoidHom := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x, rfl⟩ := e.surjective x
    change DirectSum.coeAddMonoidHom (liftPiece ℛ M) (e x) = e.symm (e x)
    rw [e.symm_apply_apply]
    exact DFunLike.congr_fun he x
  show Function.Bijective (DirectSum.coeAddMonoidHom (liftPiece ℛ M))
  rw [h]
  exact e.symm.bijective

private abbrev liftGraded : GradedLeftModule (fun i => (ℛ i).toAddSubgroup) where
  carrier := Lift ℛ M
  module := liftModule ℛ M
  piece := liftPiece ℛ M
  isInternal := liftPieceInternal ℛ M
  smul_mem := by
    rintro i j a _ ha ⟨m, rfl⟩
    exact ⟨a • m, (lift_smul_of ℛ M ⟨a,ha⟩ j m).symm⟩

end Lift

section Completion

variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
  (ℛ : ℤ → Submodule k R) [GradedAlgebra ℛ]

private abbrev Graded (ℛ : ℤ → Submodule k R) :=
  GradedLeftModule (fun i => (ℛ i).toAddSubgroup)

private abbrev Completion (M : Graded ℛ) := ∀ i, M.piece i

private def homogeneousAct (M : Graded ℛ) (i : ℤ) (a : ℛ i) :
    AddMonoid.End (Completion ℛ M) where
  toFun v j := ⟨(a : R) • (v (j - i) : M.carrier), by
    have h := M.smul_mem a.property (v (j - i)).property
    rwa [show i + (j - i) = j by omega] at h⟩
  map_zero' := by
    funext j
    exact Subtype.ext (smul_zero _)
  map_add' v w := by
    funext j
    exact Subtype.ext (smul_add _ _ _)

private def homoActAdd (M : Graded ℛ) (i : ℤ) : ℛ i →+ AddMonoid.End (Completion ℛ M) where
  toFun := homogeneousAct ℛ M i
  map_zero' := by
    apply AddMonoidHom.ext
    intro v
    funext j
    apply Subtype.ext
    exact zero_smul R _
  map_add' a b := by
    apply AddMonoidHom.ext
    intro v
    funext j
    apply Subtype.ext
    exact add_smul (a : R) (b : R) _

private def completionActionDirect (M : Graded ℛ) :
    (⨁ i, ℛ i) →+* AddMonoid.End (Completion ℛ M) :=
  DirectSum.toSemiring (homoActAdd ℛ M)
    (by
      apply AddMonoidHom.ext
      intro v
      funext j
      apply Subtype.ext
      change (1 : R) • (v (j - 0) : M.carrier) = v j
      rw [sub_zero, one_smul])
    (by
      intro i j a b
      ext v l
      change ((a : R) * (b : R)) • (v (l - (i + j)) : M.carrier) =
        (a : R) • (b : R) • (v (l - i - j) : M.carrier)
      rw [show l - (i + j) = l - i - j by omega, mul_smul])

private def completionAction (M : Graded ℛ) : R →+* AddMonoid.End (Completion ℛ M) :=
  (completionActionDirect ℛ M).comp (DirectSum.decomposeRingEquiv ℛ).toRingHom

private instance completionModule (M : Graded ℛ) : Module R (Completion ℛ M) where
  smul a v := completionAction ℛ M a v
  one_smul v := DFunLike.congr_fun ((completionAction ℛ M).map_one) v
  mul_smul a b v := DFunLike.congr_fun ((completionAction ℛ M).map_mul a b) v
  smul_zero a := map_zero _
  smul_add a v w := map_add _ _ _
  add_smul a b v := DFunLike.congr_fun ((completionAction ℛ M).map_add a b) v
  zero_smul v := DFunLike.congr_fun ((completionAction ℛ M).map_zero) v

private theorem completion_smul_of (M : Graded ℛ) {i : ℤ} (a : ℛ i) (v : Completion ℛ M) (j : ℤ) :
    (((a : R) • v) j : M.carrier) = (a : R) • (v (j - i) : M.carrier) := by
  change ((completionAction ℛ M a v) j : M.carrier) = _
  rw [show completionAction ℛ M a = homogeneousAct ℛ M i a by
    unfold completionAction
    rw [RingHom.comp_apply]
    change completionActionDirect ℛ M (DirectSum.decompose ℛ (a : R)) = _
    rw [DirectSum.decompose_coe]
    exact DirectSum.toAddMonoid_of (homoActAdd ℛ M) i a]
  rfl

private theorem homogeneous_ext {V : Type u} [AddCommGroup V] {f g : R →+ V}
    (h : ∀ i (a : ℛ i), f a = g a) : f = g := by
  have q : f.comp (DirectSum.coeAddMonoidHom ℛ) =
      g.comp (DirectSum.coeAddMonoidHom ℛ) := by
    apply DirectSum.addHom_ext
    intro i a
    simp only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    exact h i a
  ext r
  obtain ⟨a, rfl⟩ := (DirectSum.decomposeAddEquiv ℛ).symm.surjective r
  exact DFunLike.congr_fun q a

private def completionMap {M N : Graded ℛ} (f : GradedHom M N) :
    Completion ℛ M →ₗ[R] Completion ℛ N where
  toFun v j := ⟨f.linear (v j), f.preservesDegree j (v j).property⟩
  map_add' v w := funext fun j => Subtype.ext (f.linear.map_add (v j) (w j))
  map_smul' r v := by
    let g : R →+ Completion ℛ N :=
      { toFun := fun a j => ⟨f.linear ((a • v) j), f.preservesDegree j ((a • v) j).property⟩
        map_zero' := by
          funext j
          apply Subtype.ext
          change f.linear (((0 : R) • v) j) = 0
          rw [zero_smul]
          exact f.linear.map_zero
        map_add' := by
          intro a b
          rw [add_smul]
          exact funext fun j => Subtype.ext (f.linear.map_add _ _) }
    have h : g = (smulAddHom R (Completion ℛ N)).flip (fun j =>
        ⟨f.linear (v j), f.preservesDegree j (v j).property⟩) := by
      apply homogeneous_ext ℛ
      intro i a
      funext j
      apply Subtype.ext
      change f.linear (((a : R) • v) j) =
        ((((a : R) • fun j => (⟨f.linear (v j), f.preservesDegree j (v j).property⟩ : N.piece j)) j) : N.carrier)
      rw [completion_smul_of, completion_smul_of, map_smul]
    exact DFunLike.congr_fun h r

private def linearOfHomogeneous {U V : Type u} [AddCommGroup U] [Module R U]
    [AddCommGroup V] [Module R V] (f : U →+ V)
    (h : ∀ i (a : ℛ i) (x : U), f ((a : R) • x) = (a : R) • f x) : U →ₗ[R] V :=
  { f with
    map_smul' := fun r x => by
      have h' : f.comp ((smulAddHom R U).flip x) = (smulAddHom R V).flip (f x) :=
        homogeneous_ext ℛ (fun i a => h i a x)
      exact DFunLike.congr_fun h' r }

variable {U V : Type u} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

private def liftMapAdd (f : U →ₗ[R] V) : Lift ℛ U →+ Lift ℛ V :=
  DirectSum.map (fun _ => f.toAddMonoidHom)

private theorem liftMapAdd_of (f : U →ₗ[R] V) (i : ℤ) (x : U) :
    liftMapAdd ℛ f (liftOf ℛ U i x) = liftOf ℛ V i (f x) :=
  DirectSum.map_of _ _ _

private def liftLinear {B : Type u} [AddCommGroup B] [Module R B]
    (f : Lift ℛ U →+ B)
    (h : ∀ i (a : ℛ i) j x, f ((a : R) • liftOf ℛ U j x) =
      (a : R) • f (liftOf ℛ U j x)) : Lift ℛ U →ₗ[R] B :=
  linearOfHomogeneous ℛ f (by
    intro i a x
    let L := f.comp (smulAddHom R (Lift ℛ U) (a : R))
    let D := (smulAddHom R B (a : R)).comp f
    have e : L = D := by
      apply DirectSum.addHom_ext
      intro j y
      exact h i a j y
    exact DFunLike.congr_fun e x)

private def liftMap (f : U →ₗ[R] V) : GradedHom (liftGraded ℛ U) (liftGraded ℛ V) where
  linear := liftLinear ℛ (liftMapAdd ℛ f) (by
    intro i a j x
    rw [lift_smul_of, liftMapAdd_of, liftMapAdd_of, lift_smul_of, map_smul])
  preservesDegree := by
    rintro i _ ⟨x, rfl⟩
    exact ⟨f x, (liftMapAdd_of ℛ f i x).symm⟩

private theorem liftMap_injective {f : U →ₗ[R] V} (hf : Function.Injective f) :
    Function.Injective (liftMap ℛ f).linear :=
  (DirectSum.map_injective _).mpr (fun _ => hf)

private def uncarryPiece {I : Graded ℛ} (g : U →ₗ[R] Completion ℛ I) (i : ℤ) :
    U →+ I.carrier where
  toFun x := g x i
  map_zero' := by simp
  map_add' x y := by rw [map_add]; rfl

private def uncarry {I : Graded ℛ} (g : U →ₗ[R] Completion ℛ I) :
    GradedHom (liftGraded ℛ U) I := by
  let f : Lift ℛ U →+ I.carrier := DirectSum.toAddMonoid (uncarryPiece ℛ g)
  have hf (i : ℤ) (x : U) : f (liftOf ℛ U i x) = (g x i : I.carrier) :=
    DirectSum.toAddMonoid_of (uncarryPiece ℛ g) i x
  refine ⟨liftLinear ℛ f ?_, ?_⟩
  · intro i a j x
    rw [lift_smul_of, hf, hf, map_smul, completion_smul_of, show i + j - i = j by omega]
  · rintro i _ ⟨x, rfl⟩
    change f (liftOf ℛ U i x) ∈ I.piece i
    rw [hf]
    exact (g x i).property

private theorem uncarry_apply {I : Graded ℛ} (g : U →ₗ[R] Completion ℛ I) (i : ℤ) (x : U) :
    (uncarry ℛ g).linear (liftOf ℛ U i x) = (g x i : I.carrier) :=
  DirectSum.toAddMonoid_of (uncarryPiece ℛ g) i x

private def carry {I : Graded ℛ} (g : GradedHom (liftGraded ℛ U) I) :
    U →ₗ[R] Completion ℛ I := by
  let f : U →+ Completion ℛ I :=
    { toFun := fun x i => ⟨g.linear (liftOf ℛ U i x), g.preservesDegree i ⟨x,rfl⟩⟩
      map_zero' := funext fun i => Subtype.ext (by
        change g.linear (liftOf ℛ U i 0) = 0
        rw [map_zero, map_zero])
      map_add' := fun x y => funext fun i => Subtype.ext (by
        change g.linear (liftOf ℛ U i (x + y)) =
          g.linear (liftOf ℛ U i x) + g.linear (liftOf ℛ U i y)
        rw [map_add, map_add]) }
  refine linearOfHomogeneous ℛ f ?_
  intro i a x
  funext j
  apply Subtype.ext
  change g.linear (liftOf ℛ U j ((a : R) • x)) = (((a : R) • f x) j : I.carrier)
  rw [completion_smul_of]
  change g.linear (liftOf ℛ U j ((a : R) • x)) =
    (a : R) • g.linear (liftOf ℛ U (j - i) x)
  rw [← map_smul, lift_smul_of, show i + (j - i) = j by omega]

private theorem completion_injective {I : Graded ℛ} (hI : IsGradedInjective I) :
    Module.Injective R (Completion ℛ I) where
  out U V _ _ _ _ f hf g := by
    obtain ⟨h, hh⟩ := hI _ _ (liftMap ℛ f) (uncarry ℛ g) (liftMap_injective ℛ hf)
    refine ⟨carry ℛ h, fun x => funext fun i => Subtype.ext ?_⟩
    have q := DFunLike.congr_fun hh (liftOf ℛ U i x)
    change h.linear (liftMapAdd ℛ f (liftOf ℛ U i x)) =
      (uncarry ℛ g).linear (liftOf ℛ U i x) at q
    rw [liftMapAdd_of, uncarry_apply] at q
    exact q

private def coord {M : Graded ℛ} (i : ℤ) : M.carrier →+ M.piece i := by
  letI := M.isInternal.chooseDecomposition
  exact (DFinsupp.evalAddMonoidHom i).comp (DirectSum.decomposeAddEquiv M.piece).toAddMonoidHom

private theorem coord_same {M : Graded ℛ} {i : ℤ} {x : M.carrier} (hx : x ∈ M.piece i) :
    coord ℛ i x = ⟨x, hx⟩ := by
  apply Subtype.ext
  letI := M.isInternal.chooseDecomposition
  exact DirectSum.decompose_of_mem_same M.piece hx

private theorem coord_map {M N : Graded ℛ} (f : GradedHom M N) (i : ℤ) (x : M.carrier) :
    (coord ℛ i (f.linear x) : N.carrier) = f.linear (coord ℛ i x) := by
  letI := M.isInternal.chooseDecomposition
  letI := N.isInternal.chooseDecomposition
  let e := DirectSum.decomposeAddEquiv M.piece
  let F (i : ℤ) : M.piece i →+ N.piece i :=
    (f.linear.toAddMonoidHom.comp (M.piece i).subtype).codRestrict _
      (fun y => f.preservesDegree i y.property)
  have h : (DirectSum.decomposeAddEquiv N.piece).toAddMonoidHom.comp
      (f.linear.toAddMonoidHom.comp e.symm.toAddMonoidHom) = DirectSum.map F := by
    apply DirectSum.addHom_ext
    intro j y
    change DirectSum.decompose N.piece (f.linear ((DirectSum.decompose M.piece).symm
      (DirectSum.of _ j y))) = DirectSum.map F (DirectSum.of _ j y)
    rw [DirectSum.decompose_symm_of, DirectSum.map_of,
      DirectSum.decompose_of_mem _ (f.preservesDegree j y.property)]
    rfl
  obtain ⟨x, rfl⟩ := e.symm.surjective x
  have q := congrArg (fun z : ⨁ j, N.piece j => (z i : N.carrier)) (DFunLike.congr_fun h x)
  change (coord ℛ i (f.linear (e.symm x)) : N.carrier) = (DirectSum.map F x i : N.carrier) at q
  rw [DirectSum.map_apply] at q
  have hx : coord ℛ i (e.symm x) = x i :=
    congrArg (fun z : ⨁ j, M.piece j => z i) (e.apply_symm_apply x)
  rw [hx]
  exact q

private theorem completionMap_injective {M N : Graded ℛ} (f : GradedHom M N)
    (hf : Function.Injective f.linear) : Function.Injective (completionMap ℛ f) := by
  intro x y h
  exact funext fun i => Subtype.ext (hf (congrArg (fun z : Completion ℛ N => (z i : N.carrier)) h))

private theorem completionMap_exact {L M N : Graded ℛ} (f : GradedHom L M) (g : GradedHom M N)
    (h : Function.Exact f.linear g.linear) :
    Function.Exact (completionMap ℛ f) (completionMap ℛ g) := by
  classical
  intro x
  constructor
  · intro hx
    have hi (i : ℤ) : g.linear (x i) = 0 :=
      congrArg (fun z : Completion ℛ N => (z i : N.carrier)) hx
    choose y hy using fun i => (h (x i)).mp (hi i)
    refine ⟨fun i => coord ℛ i (y i), funext fun i => Subtype.ext ?_⟩
    change f.linear (coord ℛ i (y i)) = x i
    rw [← coord_map ℛ f, hy i, coord_same ℛ (x i).property]
  · rintro ⟨y, rfl⟩
    exact funext fun i => Subtype.ext (h.apply_apply_eq_zero (y i))

private theorem graded_addHom_ext {M : Graded ℛ} {U : Type u} [AddCommGroup U]
    {f g : M.carrier →+ U} (h : ∀ i (x : M.piece i), f x = g x) : f = g := by
  letI := M.isInternal.chooseDecomposition
  have e : f.comp (DirectSum.coeAddMonoidHom M.piece) =
      g.comp (DirectSum.coeAddMonoidHom M.piece) := by
    apply DirectSum.addHom_ext
    intro i x
    simpa only [AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of] using h i x
  ext x
  obtain ⟨z, rfl⟩ := M.isInternal.surjective x
  exact DFunLike.congr_fun e z

private theorem graded_linear_ext {M : Graded ℛ} {U : Type u} [AddCommGroup U] [Module R U]
    {f g : M.carrier →ₗ[R] U} (h : ∀ i (x : M.piece i), f x = g x) : f = g :=
  LinearMap.ext fun x => DFunLike.congr_fun
    (graded_addHom_ext ℛ (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) h) x

private def assembleAdd {M : Graded ℛ} {U : Type u} [AddCommGroup U]
    (f : ∀ i, M.piece i →+ U) : M.carrier →+ U := by
  letI := M.isInternal.chooseDecomposition
  exact (DirectSum.toAddMonoid f).comp (DirectSum.decomposeAddEquiv M.piece).toAddMonoidHom

private theorem assembleAdd_of {M : Graded ℛ} {U : Type u} [AddCommGroup U]
    (f : ∀ i, M.piece i →+ U) (i : ℤ) (x : M.piece i) :
    assembleAdd ℛ f x = f i x := by
  letI := M.isInternal.chooseDecomposition
  change DirectSum.toAddMonoid f (DirectSum.decompose M.piece (x : M.carrier)) = _
  rw [DirectSum.decompose_of_mem _ x.property, DirectSum.toAddMonoid_of]

private def assemble {M : Graded ℛ} {U : Type u} [AddCommGroup U] [Module R U]
    (f : ∀ i, M.piece i →+ U)
    (h : ∀ d (a : ℛ d) i (x : M.piece i),
      f (d + i) ⟨(a : R) • (x : M.carrier), M.smul_mem a.property x.property⟩ =
        (a : R) • f i x) : M.carrier →ₗ[R] U :=
  linearOfHomogeneous ℛ (assembleAdd ℛ f) (by
    intro d a x
    let L := (assembleAdd ℛ f).comp (smulAddHom R M.carrier (a : R))
    let D := (smulAddHom R U (a : R)).comp (assembleAdd ℛ f)
    have e : L = D := by
      apply graded_addHom_ext ℛ
      intro i y
      change assembleAdd ℛ f ((a : R) • (y : M.carrier)) = (a : R) • assembleAdd ℛ f y
      exact (assembleAdd_of ℛ f (d + i) ⟨_, M.smul_mem a.property y.property⟩).trans
        ((h d a i y).trans (congrArg (fun z : U => (a : R) • z) (assembleAdd_of ℛ f i y)).symm)
    exact DFunLike.congr_fun e x)

private def embedLift {M : Graded ℛ} : GradedHom M (liftGraded ℛ M.carrier) := by
  let f (i : ℤ) := (liftOf ℛ M.carrier i).comp (M.piece i).subtype
  have h : ∀ d (a : ℛ d) i (x : M.piece i),
      f (d + i) ⟨(a : R) • (x : M.carrier), M.smul_mem a.property x.property⟩ =
        (a : R) • f i x := fun d a i x => (lift_smul_of ℛ M.carrier a i x).symm
  refine ⟨assemble ℛ f h, ?_⟩
  intro i x hx
  change assembleAdd ℛ f x ∈ liftPiece ℛ M.carrier i
  exact ⟨x, (assembleAdd_of ℛ f i ⟨x,hx⟩).symm⟩

private theorem embedLift_of {M : Graded ℛ} (i : ℤ) (x : M.piece i) :
    (embedLift ℛ).linear x = liftOf ℛ M.carrier i x :=
  assembleAdd_of ℛ _ i x

private def collapse (U : Type u) [AddCommGroup U] [Module R U] : Lift ℛ U →ₗ[R] U := by
  let f : Lift ℛ U →+ U := DirectSum.toAddMonoid (fun _ => AddMonoidHom.id U)
  have hf (i : ℤ) (x : U) : f (liftOf ℛ U i x) = x :=
    DirectSum.toAddMonoid_of (fun _ => AddMonoidHom.id U) i x
  refine liftLinear ℛ f ?_
  intro d a i x
  rw [lift_smul_of, hf, hf]

private theorem collapse_of (U : Type u) [AddCommGroup U] [Module R U]
    (i : ℤ) (x : U) : collapse ℛ U (liftOf ℛ U i x) = x :=
  DirectSum.toAddMonoid_of (fun _ : ℤ => AddMonoidHom.id U) i x

private theorem embedLift_injective (M : Graded ℛ) : Function.Injective (embedLift ℛ (M := M)).linear := by
  have h : (collapse ℛ M.carrier).comp (embedLift ℛ).linear = LinearMap.id := by
    apply graded_linear_ext ℛ
    intro i x
    change collapse ℛ M.carrier ((embedLift ℛ).linear x) = x
    rw [embedLift_of, collapse_of]
  have hl : Function.LeftInverse (collapse ℛ M.carrier) (embedLift ℛ).linear :=
    fun x => DFunLike.congr_fun h x
  exact hl.injective

private theorem liftGraded_injective {U : Type u} [AddCommGroup U] [Module R U]
    (hU : Module.Injective R U) : IsGradedInjective (liftGraded ℛ U) := by
  intro M N f g hf
  obtain ⟨h, hh⟩ := hU.out f.linear hf ((collapse ℛ U).comp g.linear)
  refine ⟨⟨(liftMap ℛ h).linear.comp (embedLift ℛ).linear, ?_⟩, ?_⟩
  · intro i x hx
    exact (liftMap ℛ h).preservesDegree i ((embedLift ℛ).preservesDegree i hx)
  · apply graded_linear_ext ℛ
    intro i x
    let y : N.piece i := ⟨f.linear x, f.preservesDegree i x.property⟩
    change liftMapAdd ℛ h ((embedLift ℛ).linear y) = g.linear x
    rw [embedLift_of, liftMapAdd_of]
    obtain ⟨z, hz⟩ := g.preservesDegree i x.property
    change liftOf ℛ U i z = g.linear x at hz
    have he : h (f.linear x) = z := by
      have hv := hh x
      change h (f.linear x) = collapse ℛ U (g.linear x) at hv
      rw [← hz, collapse_of] at hv
      exact hv
    rw [show h y = z from he, hz]

private def completionSingle {M : Graded ℛ} (i : ℤ) : M.piece i →+ Completion ℛ M :=
  AddMonoidHom.single (fun j => M.piece j) i

private theorem completion_smul_single {M : Graded ℛ} (d i : ℤ) (a : ℛ d) (x : M.piece i) :
    (a : R) • completionSingle ℛ i x =
      completionSingle ℛ (d + i) ⟨a • (x : M.carrier), M.smul_mem a.property x.property⟩ := by
  funext j
  apply Subtype.ext
  change (((a : R) • (Pi.single i x : Completion ℛ M)) j : M.carrier) =
    (Pi.single (M := fun j => M.piece j) (d + i) (⟨(a : R) • (x : M.carrier), M.smul_mem a.property x.property⟩ :
      M.piece (d + i)) j : M.carrier)
  rw [completion_smul_of]
  by_cases h : j = d + i
  · subst j
    rw [show d + i - d = i by omega, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (show j - d ≠ i by omega), Pi.single_eq_of_ne h]
    exact smul_zero _

private def completionEmbed (M : Graded ℛ) : M.carrier →ₗ[R] Completion ℛ M :=
  assemble ℛ (completionSingle ℛ) (fun d a i x => (completion_smul_single ℛ d i a x).symm)

private theorem completionEmbed_of {M : Graded ℛ} (i : ℤ) (x : M.piece i) :
    completionEmbed ℛ M x = Pi.single i x :=
  assembleAdd_of ℛ (completionSingle ℛ) i x

private theorem graded_injective_of_completion {I : Graded ℛ}
    (hI : Module.Injective R (Completion ℛ I)) : IsGradedInjective I := by
  intro M N f g hf
  obtain ⟨h, hh⟩ := hI.out f.linear hf ((completionEmbed ℛ I).comp g.linear)
  refine ⟨⟨(uncarry ℛ h).linear.comp (embedLift ℛ).linear, ?_⟩, ?_⟩
  · intro i x hx
    exact (uncarry ℛ h).preservesDegree i ((embedLift ℛ).preservesDegree i hx)
  · apply graded_linear_ext ℛ
    intro i x
    let y : N.piece i := ⟨f.linear x, f.preservesDegree i x.property⟩
    change (uncarry ℛ h).linear ((embedLift ℛ).linear y) = g.linear x
    rw [embedLift_of, uncarry_apply]
    let z : I.piece i := ⟨g.linear x, g.preservesDegree i x.property⟩
    have hv : h y = completionEmbed ℛ I z := hh x
    rw [hv, completionEmbed_of, Pi.single_eq_same]

private theorem exists_graded_injective (M : Graded ℛ) :
    ∃ (I : Graded ℛ) (f : GradedHom M I), IsGradedInjective I ∧ Function.Injective f.linear := by
  obtain ⟨P⟩ := CategoryTheory.EnoughInjectives.presentation (ModuleCat.of R M.carrier)
  let f := P.f.hom
  have hP : Module.Injective R P.J := Module.injective_module_of_injective_object R P.J (inj := P.injective)
  have hf : Function.Injective f := (ModuleCat.mono_iff_injective P.f).mp inferInstance
  refine ⟨liftGraded ℛ P.J, ⟨(liftMap ℛ f).linear.comp (embedLift ℛ).linear, ?_⟩,
    liftGraded_injective ℛ hP, (liftMap_injective ℛ hf).comp (embedLift_injective ℛ M)⟩
  intro i x hx
  exact (liftMap ℛ f).preservesDegree i ((embedLift ℛ).preservesDegree i hx)

private theorem completionMap_surjective {M N : Graded ℛ} (f : GradedHom M N)
    (hf : Function.Surjective f.linear) : Function.Surjective (completionMap ℛ f) := by
  classical
  intro x
  choose y hy using fun i => hf (x i)
  refine ⟨fun i => coord ℛ i (y i), funext fun i => Subtype.ext ?_⟩
  change f.linear (coord ℛ i (y i)) = x i
  rw [← coord_map ℛ f, hy i, coord_same ℛ (x i).property]

section GradedQuotient

variable {M N : Graded ℛ} (f : GradedHom M N)

private abbrev GradedQuotient := N.carrier ⧸ f.linear.range

private def quotientPiece (i : ℤ) : AddSubgroup (GradedQuotient ℛ f) :=
  (N.piece i).map f.linear.range.mkQ.toAddMonoidHom

private def quotientAdd (i : ℤ) : N.piece i →+ quotientPiece ℛ f i :=
  (f.linear.range.mkQ.toAddMonoidHom.comp (N.piece i).subtype).codRestrict _
    (fun x => ⟨x, x.property, rfl⟩)

private theorem quotientAdd_surjective (i : ℤ) : Function.Surjective (quotientAdd ℛ f i) := by
  rintro ⟨y, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

private def quotientCoordinates : GradedQuotient ℛ f →+ ⨁ i, quotientPiece ℛ f i := by
  let p (i : ℤ) := (DirectSum.of (fun j => ↥(quotientPiece ℛ f j)) i).comp (quotientAdd ℛ f i)
  let g := assembleAdd ℛ p
  have hg : f.linear.range.toAddSubgroup ≤ g.ker := by
    have hz : g.comp f.linear.toAddMonoidHom = 0 := by
      apply graded_addHom_ext ℛ
      intro i x
      let y : N.piece i := ⟨f.linear x, f.preservesDegree i x.property⟩
      change g y = 0
      rw [show g y = p i y from assembleAdd_of ℛ p i y]
      have hy : quotientAdd ℛ f i y = 0 :=
        Subtype.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩)
      change DirectSum.of (fun j => ↥(quotientPiece ℛ f j)) i (quotientAdd ℛ f i y) = 0
      rw [hy, map_zero]
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun hz x
  exact QuotientAddGroup.lift f.linear.range.toAddSubgroup g hg

private theorem quotientCoordinates_of (i : ℤ) (x : N.piece i) :
    quotientCoordinates ℛ f (f.linear.range.mkQ x) =
      DirectSum.of _ i (quotientAdd ℛ f i x) :=
  assembleAdd_of ℛ _ i x

private theorem quotientInternal : DirectSum.IsInternal (quotientPiece ℛ f) := by
  let p := DirectSum.coeAddMonoidHom (quotientPiece ℛ f)
  let q := quotientCoordinates ℛ f
  have hqp : q.comp p = AddMonoidHom.id _ := by
    apply DirectSum.addHom_ext
    intro i y
    obtain ⟨x, rfl⟩ := quotientAdd_surjective ℛ f i y
    change q (p (DirectSum.of _ i (quotientAdd ℛ f i x))) = _
    rw [show p _ = f.linear.range.mkQ x from DirectSum.coeAddMonoidHom_of _ _ _]
    exact quotientCoordinates_of ℛ f i x
  have hpq : p.comp q = AddMonoidHom.id _ := by
    have h' : (p.comp q).comp f.linear.range.mkQ.toAddMonoidHom =
        f.linear.range.mkQ.toAddMonoidHom := by
      apply graded_addHom_ext ℛ
      intro i x
      change p (q (f.linear.range.mkQ x)) = f.linear.range.mkQ x
      rw [quotientCoordinates_of]
      exact DirectSum.coeAddMonoidHom_of _ _ _
    ext z
    obtain ⟨x, rfl⟩ := f.linear.range.mkQ_surjective z
    exact DFunLike.congr_fun h' x
  exact ⟨(show Function.LeftInverse q p from fun x => DFunLike.congr_fun hqp x).injective,
    (show Function.RightInverse q p from fun x => DFunLike.congr_fun hpq x).surjective⟩

private abbrev gradedQuotient : Graded ℛ where
  carrier := GradedQuotient ℛ f
  piece := quotientPiece ℛ f
  isInternal := quotientInternal ℛ f
  smul_mem := by
    rintro i j a _ ha ⟨x, hx, rfl⟩
    exact ⟨a • x, N.smul_mem ha hx, f.linear.range.mkQ.map_smul a x⟩

private def quotientMap : GradedHom N (gradedQuotient ℛ f) where
  linear := f.linear.range.mkQ
  preservesDegree _ x hx := ⟨x,hx,rfl⟩

private theorem quotient_exact : Function.Exact f.linear (quotientMap ℛ f).linear := by
  rw [LinearMap.exact_iff]
  exact Submodule.ker_mkQ _

end GradedQuotient

open CategoryTheory

private theorem moduleDimShift {U V W : Type u}
    [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    (f : U →ₗ[R] V) (g : V →ₗ[R] W)
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g)
    (n : ℕ) (hI : Module.Injective R V) :
    HasInjectiveDimensionLE (ModuleCat.of R U) (n + 1) ↔
      HasInjectiveDimensionLE (ModuleCat.of R W) n := by
  let S := ModuleCat.shortComplexOfCompEqZero f g
    (LinearMap.ext fun x => h.apply_apply_eq_zero x)
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact _ h hf hg
  exact (hS.hasInjectiveDimensionLT_X₃_iff n
    (Module.injective_object_of_injective_module R V (inj := hI))).symm

private theorem exactComplex_bound {U : Type u} [AddCommGroup U] [Module R U]
    (n : ℕ) (V : ℕ → ModuleCat.{u} R)
    (d : ∀ j, V j →ₗ[R] V (j + 1)) (ι : U →ₗ[R] V 0)
    (hι : Function.Injective ι) (h0 : Function.Exact ι (d 0))
    (he : ∀ j, Function.Exact (d j) (d (j + 1)))
    (hi : ∀ j, Module.Injective R (V j))
    (hz : ∀ j, n < j → Subsingleton (V j)) :
    HasInjectiveDimensionLE (ModuleCat.of R U) n := by
  induction n generalizing U V with
  | zero =>
    have hs := hz 1 (by omega)
    have hsurj : Function.Surjective ι := fun x => (h0 x).mp (hs.elim _ _)
    letI := Module.injective_object_of_injective_module R (V 0) (inj := hi 0)
    exact hasInjectiveDimensionLT_of_iso (LinearEquiv.ofBijective ι ⟨hι, hsurj⟩).symm.toModuleIso 1
  | succ n ih =>
    let q := (d 0).rangeRestrict
    have hq : Function.Exact ι q := by
      intro x
      exact (Subtype.ext_iff.trans (h0 x))
    have hex : Function.Exact (d 0).range.subtype (d 1) := by
      intro x
      rcases he 0 x with ⟨h₁,h₂⟩
      exact ⟨fun h => ⟨⟨x,h₁ h⟩,rfl⟩, fun ⟨y,hy⟩ => h₂ (hy ▸ y.property)⟩
    have htail : HasInjectiveDimensionLE (ModuleCat.of R (d 0).range) n :=
      ih (fun p => V (p+1)) (fun p => d (p+1)) (d 0).range.subtype
        (d 0).range.injective_subtype hex (fun p => he (p+1)) (fun p => hi (p+1))
        (fun p hp => hz (p+1) (by omega))
    exact (moduleDimShift ι q hq hι (LinearMap.surjective_rangeRestrict _) n (hi 0)).mpr htail

private theorem finite_completion {M : Graded ℛ}
    (h : HasFiniteGradedInjectiveDimension (fun i => (ℛ i).toAddSubgroup) M.piece) :
    ∃ n : ℕ, HasInjectiveDimensionLE (ModuleCat.of R (Completion ℛ M)) n := by
  obtain ⟨n,I,d,ι,hdeg,hι,h₀,he,hi,hz⟩ := h
  let g : GradedHom M (I 0) := ⟨ι,hdeg⟩
  refine ⟨n, exactComplex_bound n (fun j => ModuleCat.of R (Completion ℛ (I j)))
    (fun j => completionMap ℛ (d j)) (completionMap ℛ g)
    (completionMap_injective ℛ g hι) (completionMap_exact ℛ g (d 0) h₀)
    (fun j => completionMap_exact ℛ (d j) (d (j+1)) (he j))
    (fun j => completion_injective ℛ (hi j)) ?_⟩
  intro j hj
  letI := hz j hj
  exact ⟨fun x y => funext fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

private abbrev gradedZero : Graded ℛ where
  carrier := PUnit.{u+1}
  piece := fun _ => ⊥
  isInternal := by
    let G : ℤ → AddSubgroup PUnit.{u+1} := fun _ => ⊥
    change DirectSum.IsInternal G
    haveI : ∀ i, Subsingleton (G i) := fun _ => inferInstance
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  smul_mem := fun _ _ => (AddSubgroup.mem_bot).mpr (Subsingleton.elim _ _)

private theorem gradedZero_injective : IsGradedInjective (gradedZero ℛ) := by
  intro M N f g hf
  exact ⟨⟨0, fun _ _ _ => zero_mem _⟩, LinearMap.ext fun _ => Subsingleton.elim _ _⟩

private theorem finite_of_graded_injective {M : Graded ℛ} (h : IsGradedInjective M) :
    HasFiniteGradedInjectiveDimension (fun i => (ℛ i).toAddSubgroup) M.piece := by
  let I : ℕ → Graded ℛ
    | 0 => M
    | _+1 => gradedZero ℛ
  let d (j : ℕ) : GradedHom (I j) (I (j+1)) := ⟨0, fun _ _ _ => zero_mem _⟩
  refine ⟨0, I, d, LinearMap.id, fun _ _ hx => hx, fun _ _ e => e, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨fun _ => ⟨x, rfl⟩, fun _ => rfl⟩
  · intro j x
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => rfl⟩
  · intro j
    cases j with
    | zero => exact h
    | succ j => exact gradedZero_injective ℛ
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact inferInstanceAs (Subsingleton PUnit)

private theorem gradedResolution_prepend {M I Q : Graded ℛ}
    (f : GradedHom M I) (q : GradedHom I Q) (hI : IsGradedInjective I)
    (hf : Function.Injective f.linear) (hq : Function.Surjective q.linear)
    (he : Function.Exact f.linear q.linear)
    (hQ : HasFiniteGradedInjectiveDimension (fun i => (ℛ i).toAddSubgroup) Q.piece) :
    HasFiniteGradedInjectiveDimension (fun i => (ℛ i).toAddSubgroup) M.piece := by
  obtain ⟨n,J,d,ι,hdeg,hι,h₀,hE,hi,hz⟩ := hQ
  let V : ℕ → Graded ℛ
    | 0 => I
    | j+1 => J j
  let D : ∀ j, GradedHom (V j) (V (j+1))
    | 0 => ⟨ι.comp q.linear, fun i _ hx => hdeg i (q.preservesDegree i hx)⟩
    | j+1 => d j
  refine ⟨n+1,V,D,f.linear,f.preservesDegree,hf,?_,?_,?_,?_⟩
  · intro x
    exact ⟨fun hx => (he x).mp (hι (hx.trans ι.map_zero.symm)),
      fun hx => (congrArg ι ((he x).mpr hx)).trans ι.map_zero⟩
  · intro j
    cases j with
    | zero =>
      intro x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · obtain ⟨y,hy⟩ := (h₀ x).mp hx
        obtain ⟨z,hz⟩ := hq y
        exact ⟨z, (congrArg ι hz).trans hy⟩
      · obtain ⟨y,rfl⟩ := hx
        exact h₀.apply_apply_eq_zero (q.linear y)
    | succ j => exact hE j
  · intro j
    cases j with
    | zero => exact hI
    | succ j => exact hi j
  · intro j hj
    cases j with
    | zero => omega
    | succ j => exact hz j (by omega)

private theorem finite_graded_of_completion {M : Graded ℛ} (n : ℕ)
    (h : HasInjectiveDimensionLE (ModuleCat.of R (Completion ℛ M)) n) :
    HasFiniteGradedInjectiveDimension (fun i => (ℛ i).toAddSubgroup) M.piece := by
  induction n generalizing M with
  | zero =>
    letI := h
    exact finite_of_graded_injective ℛ
      (graded_injective_of_completion ℛ (Module.injective_module_of_injective_object R _))
  | succ n ih =>
    obtain ⟨I,f,hI,hf⟩ := exists_graded_injective ℛ M
    let q := quotientMap ℛ f
    have hq := f.linear.range.mkQ_surjective
    have he := quotient_exact ℛ f
    have hQ := (moduleDimShift (completionMap ℛ f) (completionMap ℛ q)
      (completionMap_exact ℛ f q he) (completionMap_injective ℛ f hf)
      (completionMap_surjective ℛ q hq) n (completion_injective ℛ hI)).mp h
    exact gradedResolution_prepend ℛ f q hI hf hq he (ih hQ)

end Completion

section RestrictedDual

variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
  (ℛ : ℤ → Submodule k R) [GradedAlgebra ℛ]

private abbrev regular : Graded ℛ where
  carrier := R
  piece i := (ℛ i).toAddSubgroup
  isInternal := DirectSum.Decomposition.isInternal ℛ
  smul_mem := fun hr hx => SetLike.mul_mem_graded (A := ℛ) hr hx

private def RestrictedDual := ⨁ i : ℤ, Module.Dual k (ℛ (-i))

private instance restrictedDualAdd : AddCommGroup (RestrictedDual ℛ) :=
  inferInstanceAs (AddCommGroup (⨁ i : ℤ, Module.Dual k (ℛ (-i))))

private instance restrictedDualField : Module k (RestrictedDual ℛ) :=
  inferInstanceAs (Module k (⨁ i : ℤ, Module.Dual k (ℛ (-i))))

private def dualOf (i : ℤ) : Module.Dual k (ℛ (-i)) →ₗ[k] RestrictedDual ℛ :=
  DirectSum.lof k ℤ (fun j => Module.Dual k (ℛ (-j))) i

private def pieceMul {d i : ℤ} (a : Rᵐᵒᵖ) (ha : a ∈ oppositeGrading ℛ d) :
    ℛ (-(d + i)) →ₗ[k] ℛ (-i) :=
  ((LinearMap.mulLeft k a.unop).comp (ℛ (-(d+i))).subtype).codRestrict _
    (fun x => by
      have ha' : a.unop ∈ ℛ d := by
        obtain ⟨b, hb, he⟩ := ha
        change op b = a at he
        rw [← he]
        exact hb
      have h := SetLike.mul_mem_graded (A := ℛ) ha' x.property
      change a.unop * (x : R) ∈ ℛ (-i)
      rwa [show d + -(d+i) = -i by omega] at h)

private theorem dualPiece_heq {i j : ℤ} (h : i = j)
    {f : Module.Dual k (ℛ (-i))} {g : Module.Dual k (ℛ (-j))}
    (he : ∀ (x : ℛ (-i)) (y : ℛ (-j)), (x : R) = (y : R) → f x = g y) :
    HEq f g := by
  subst j
  exact heq_of_eq (LinearMap.ext fun x => he x x rfl)

local instance restrictedDualGmodule [GradedAlgebra (oppositeGrading ℛ)] :
    DirectSum.Gmodule (fun i => oppositeGrading ℛ i) (fun i : ℤ => Module.Dual k (ℛ (-i))) where
  smul a f := f.comp (pieceMul ℛ a a.property)
  one_smul := by
    rintro ⟨i, f⟩
    refine Sigma.ext (zero_add i) (dualPiece_heq ℛ (zero_add i) ?_)
    intro x y h
    apply congrArg f
    apply Subtype.ext
    change 1 * (x : R) = (y : R)
    rw [one_mul, h]
  mul_smul := by
    rintro ⟨d, a⟩ ⟨e, b⟩ ⟨i, f⟩
    refine Sigma.ext (add_assoc d e i) (dualPiece_heq ℛ (add_assoc d e i) ?_)
    intro x y h
    apply congrArg f
    apply Subtype.ext
    change ((b : Rᵐᵒᵖ).unop * (a : Rᵐᵒᵖ).unop) * (x : R) =
      (b : Rᵐᵒᵖ).unop * ((a : Rᵐᵒᵖ).unop * (y : R))
    rw [mul_assoc, h]
  smul_add := by intros; rfl
  smul_zero := by intros; rfl
  add_smul a b f := by
    ext x
    change f ⟨((a : Rᵐᵒᵖ).unop + (b : Rᵐᵒᵖ).unop) * (x : R), _⟩ =
      f (pieceMul ℛ a a.property x) + f (pieceMul ℛ b b.property x)
    rw [← map_add]
    exact congrArg f (Subtype.ext (add_mul _ _ _))
  zero_smul f := by
    ext x
    change f ⟨(0 : R) * (x : R), _⟩ = 0
    rw [← f.map_zero]
    exact congrArg f (Subtype.ext (zero_mul _))

private instance restrictedDualRight : Module Rᵐᵒᵖ (RestrictedDual ℛ) := by
  letI := oppositeGraded ℛ
  exact Module.compHom (⨁ i : ℤ, Module.Dual k (ℛ (-i)))
    (DirectSum.decomposeRingEquiv (oppositeGrading ℛ)).toRingHom

private theorem restrictedDual_smul_of {d i : ℤ} (a : oppositeGrading ℛ d)
    (f : Module.Dual k (ℛ (-i))) :
    (a : Rᵐᵒᵖ) • dualOf ℛ i f =
      dualOf ℛ (d + i) (f.comp (pieceMul ℛ a a.property)) := by
  letI := oppositeGraded ℛ
  change DirectSum.decompose (oppositeGrading ℛ) (a : Rᵐᵒᵖ) • DirectSum.of (fun j => Module.Dual k (ℛ (-j))) i f = _
  rw [DirectSum.decompose_coe, DirectSum.Gmodule.of_smul_of]
  rfl

private instance restrictedDualTower : IsScalarTower k Rᵐᵒᵖ (RestrictedDual ℛ) := by
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  have h₀ : algebraMap k Rᵐᵒᵖ c ∈ oppositeGrading ℛ 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ ((oppositeGraded ℛ).one_mem)
  let L := smulAddHom Rᵐᵒᵖ (RestrictedDual ℛ) (algebraMap k Rᵐᵒᵖ c)
  let D := smulAddHom k (RestrictedDual ℛ) c
  have h : L = D := by
    apply DirectSum.addHom_ext
    intro i f
    simp only [L, D, smulAddHom_apply]
    change (algebraMap k Rᵐᵒᵖ c) • dualOf ℛ i f = c • dualOf ℛ i f
    rw [restrictedDual_smul_of ℛ ⟨_, h₀⟩, ← (dualOf ℛ i).map_smul]
    have hi : 0 + i = i := zero_add i
    -- The transport of a degree-zero action is just scalar multiplication.
    have hσ : (⟨0+i, f.comp (pieceMul ℛ (algebraMap k Rᵐᵒᵖ c) h₀)⟩ :
        Σ j : ℤ, Module.Dual k (ℛ (-j))) = ⟨i, c • f⟩ := by
      refine Sigma.ext hi (dualPiece_heq ℛ hi ?_)
      intro a b hab
      change f ⟨(algebraMap k R c) * (a : R), _⟩ = c • f b
      rw [← f.map_smul]
      apply congrArg f
      apply Subtype.ext
      change (algebraMap k R c) * (a : R) = c • (b : R)
      rw [hab, Algebra.smul_def]
    exact congrArg (fun y : Σ j : ℤ, Module.Dual k (ℛ (-j)) => dualOf ℛ y.1 y.2) hσ
  exact DFunLike.congr_fun h x

private def regularPairing (v : Completion ℛ (regular ℛ)) :
    Module.Dual k (RestrictedDual ℛ) :=
  DirectSum.toModule k ℤ k (fun i => Module.Dual.eval k (ℛ (-i)) (v (-i)))

private theorem regularPairing_of (v : Completion ℛ (regular ℛ)) (i : ℤ)
    (f : Module.Dual k (ℛ (-i))) :
    regularPairing ℛ v (dualOf ℛ i f) = f (v (-i)) :=
  DirectSum.toModule_lof k (φ := fun j => Module.Dual.eval k (ℛ (-j)) (v (-j))) i f

private def regularDualMap : Completion ℛ (regular ℛ) →ₗ[R] Module.Dual k (RestrictedDual ℛ) := by
  let F : Completion ℛ (regular ℛ) →+ Module.Dual k (RestrictedDual ℛ) :=
    { toFun := regularPairing ℛ
      map_zero' := by
        apply DirectSum.linearMap_ext
        intro i
        ext f
        change regularPairing ℛ 0 (dualOf ℛ i f) = 0
        rw [regularPairing_of]
        exact f.map_zero
      map_add' := by
        intro v w
        apply DirectSum.linearMap_ext
        intro i
        ext f
        change regularPairing ℛ (v + w) (dualOf ℛ i f) =
          regularPairing ℛ v (dualOf ℛ i f) + regularPairing ℛ w (dualOf ℛ i f)
        rw [regularPairing_of, regularPairing_of, regularPairing_of]
        exact f.map_add _ _ }
  refine linearOfHomogeneous ℛ F ?_
  intro d a v
  apply DirectSum.linearMap_ext
  intro i
  ext f
  change regularPairing ℛ ((a : R) • v) (dualOf ℛ i f) =
    ((a : R) • regularPairing ℛ v) (dualOf ℛ i f)
  have ha : op (a : R) ∈ oppositeGrading ℛ d := ⟨a, a.property, rfl⟩
  rw [regularPairing_of, dual_smul_apply,
    show op (a : R) • dualOf ℛ i f = _ from restrictedDual_smul_of ℛ ⟨_, ha⟩ f,
    regularPairing_of]
  change f (((a : R) • v) (-i)) = f (pieceMul ℛ (op (a : R)) ha (v (-(d+i))))
  apply congrArg f
  apply Subtype.ext
  rw [completion_smul_of, show -i - d = -(d + i) by omega]
  rfl

private def regularDualEquiv (h : ∀ i, Module.Finite k (ℛ i)) :
    Completion ℛ (regular ℛ) ≃ₗ[R] Module.Dual k (RestrictedDual ℛ) := by
  refine LinearEquiv.ofBijective (regularDualMap ℛ) ⟨?_, ?_⟩
  · intro v w hv
    have he (i : ℤ) : v (-i) = w (-i) := by
      letI := h (-i)
      apply (Module.evalEquiv k (ℛ (-i))).injective
      ext f
      exact (regularPairing_of ℛ v i f).symm.trans
        ((DFunLike.congr_fun hv (dualOf ℛ i f)).trans (regularPairing_of ℛ w i f))
    funext d
    have he' (i j : ℤ) (hij : -i = j) : v j = w j := by subst j; exact he i
    exact he' (-d) d (neg_neg d)
  · intro F
    letI (i : ℤ) := h i
    let v' (i : ℤ) : ℛ (-i) := (Module.evalEquiv k (ℛ (-i))).symm
      (F.comp (dualOf ℛ i))
    let v (j : ℤ) : ℛ j := (LinearEquiv.ofEq (ℛ (-(-j))) (ℛ j)
      (congrArg ℛ (neg_neg j))) (v' (-j))
    refine ⟨v, ?_⟩
    apply DirectSum.linearMap_ext
    intro i
    ext f
    change regularPairing ℛ v (dualOf ℛ i f) = F (dualOf ℛ i f)
    rw [regularPairing_of]
    have hv : v (-i) = v' i := Subtype.ext
      (congrArg (fun j => (v' j : R)) (neg_neg i))
    rw [hv]
    exact Module.apply_evalEquiv_symm_apply k (ℛ (-i)) f (F.comp (dualOf ℛ i))

end RestrictedDual

section EnvelopingPairing

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]

private def envPieceEquiv (n : ℤ) : envFiber 𝒜 n ≃ₗ[k] envelopingGrading 𝒜 n :=
  (LinearEquiv.ofInjective (envFiberInclusion 𝒜 n)
    ((envExternal 𝒜).symm.injective.comp (DirectSum.of_injective n))).trans
    (LinearEquiv.ofEq _ _ (envFiberInclusion_range 𝒜 n))

private theorem envPieceEquiv_of {n : ℤ} (ij : {ij : ℤ × ℤ // ij.1 + ij.2 = n})
    (a : 𝒜 ij.val.1) (b : 𝒜 ij.val.2) :
    (envPieceEquiv 𝒜 n (DirectSum.of (fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} =>
      envPair 𝒜 pq.val) ij (a ⊗ₜ[k] b)) : A ⊗[k] Aᵐᵒᵖ) =
    (a : A) ⊗ₜ[k] op (b : A) :=
  envFiberInclusion_tmul 𝒜 ij a b

private abbrev EnvProduct := ∀ p : ℤ × ℤ, envPair 𝒜 p

private def envProductLinear :
    (∀ n, envelopingGrading 𝒜 n) →ₗ[k] EnvProduct 𝒜 where
  toFun x p := (envPieceEquiv 𝒜 (p.1 + p.2)).symm (x (p.1 + p.2)) ⟨p, rfl⟩
  map_add' x y := by
    funext p
    change (envPieceEquiv 𝒜 _).symm (x _ + y _) ⟨p,rfl⟩ = _
    rw [map_add]
    rfl
  map_smul' c x := by
    funext p
    change (envPieceEquiv 𝒜 _).symm (c • x _) ⟨p,rfl⟩ = _
    rw [map_smul]
    rfl

private theorem envProductLinear_injective : Function.Injective (envProductLinear 𝒜) := by
  intro x y h
  funext n
  apply (envPieceEquiv 𝒜 n).symm.injective
  ext ij
  obtain ⟨p, rfl⟩ := ij
  exact congrFun h p

private def envProductInverse (n : ℤ) (x : EnvProduct 𝒜) : envFiber 𝒜 n := by
  classical
  let P := {p : ℤ × ℤ // p.1 + p.2 = n}
  let s : Finset P := (Finset.Icc 0 n).map
    ⟨fun i => (⟨(i,n-i), by omega⟩ : P), fun i j h => congrArg (fun p : P => p.val.1) h⟩
  · exact ∑ p ∈ s, DirectSum.of (fun q : P => envPair 𝒜 q.val) p (x p.val)

private theorem envProductInverse_apply (h : ∀ i < 0, 𝒜 i = ⊥)
    (n : ℤ) (x : EnvProduct 𝒜) (p : {ij : ℤ × ℤ // ij.1 + ij.2 = n}) :
    envProductInverse 𝒜 n x p = x p.val := by
  classical
  let P := {p : ℤ × ℤ // p.1 + p.2 = n}
  let s : Finset P := (Finset.Icc 0 n).map
    ⟨fun i => (⟨(i,n-i), by omega⟩ : P), fun i j h => congrArg (fun p : P => p.val.1) h⟩
  change (∑ q ∈ s, DirectSum.of (fun q : P => envPair 𝒜 q.val) q (x q.val)) p = _
  have he := p.property
  by_cases hp : p.1.1 < 0
  · haveI : Subsingleton (envPair 𝒜 p.val) := by
      change Subsingleton (𝒜 p.1.1 ⊗[k] 𝒜 p.1.2)
      rw [h _ hp]
      infer_instance
    exact Subsingleton.elim _ _
  by_cases hq : p.1.2 < 0
  · haveI : Subsingleton (envPair 𝒜 p.val) := by
      change Subsingleton (𝒜 p.1.1 ⊗[k] 𝒜 p.1.2)
      rw [h _ hq]
      infer_instance
    exact Subsingleton.elim _ _
  have hs : p ∈ s := by
    apply Finset.mem_map.mpr
    refine ⟨p.1.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact Subtype.ext (Prod.ext rfl (by change n - p.val.1 = p.val.2; omega))
  change DFinsupp.evalAddMonoidHom p (∑ q ∈ s, DirectSum.of
    (fun q : P => envPair 𝒜 q.val) q (x q.val)) = _
  rw [map_sum, Finset.sum_eq_single_of_mem p hs]
  · exact DFinsupp.single_eq_same
  · intro q hqs hqp
    exact DFinsupp.single_eq_of_ne hqp.symm

private def envProductEquiv (h : ∀ i < 0, 𝒜 i = ⊥) :
    (∀ n, envelopingGrading 𝒜 n) ≃ₗ[k] EnvProduct 𝒜 :=
  LinearEquiv.ofBijective (envProductLinear 𝒜) ⟨envProductLinear_injective 𝒜, fun x => by
    refine ⟨fun n => envPieceEquiv 𝒜 n (envProductInverse 𝒜 n x), ?_⟩
    funext p
    change (envPieceEquiv 𝒜 _).symm (envPieceEquiv 𝒜 _ (envProductInverse 𝒜 _ x)) ⟨p,rfl⟩ = _
    rw [LinearEquiv.symm_apply_apply, envProductInverse_apply 𝒜 h]⟩

private abbrev EnvDualPair (p : ℤ × ℤ) :=
  Module.Dual k (𝒜 (-p.1)) ⊗[k] Module.Dual k (oppositeGrading 𝒜 (-p.2))

private def envPairingFiber (p : ℤ × ℤ) :
    envPair 𝒜 (-p.1, -p.2) →ₗ[k] Module.Dual k (EnvDualPair 𝒜 p) :=
  ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k (𝒜 (-p.1))))
      ((oppositePieceEquiv 𝒜 (-p.2)).symm.dualMap)).symm.toLinearMap).dualMap.comp
    ((TensorProduct.dualDistrib k (𝒜 (-p.1)) (𝒜 (-p.2))).dualMap.comp
      (Module.Dual.eval k (envPair 𝒜 (-p.1,-p.2))))

private theorem envPairingFiber_apply (p : ℤ × ℤ) (w : envPair 𝒜 (-p.1,-p.2))
    (f : Module.Dual k (𝒜 (-p.1))) (g : Module.Dual k (oppositeGrading 𝒜 (-p.2))) :
    envPairingFiber 𝒜 p w (f ⊗ₜ[k] g) =
      TensorProduct.dualDistrib k _ _ (f ⊗ₜ[k] g.comp (oppositePieceEquiv 𝒜 (-p.2)).toLinearMap) w := by
  change TensorProduct.dualDistrib k _ _
    ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k (𝒜 (-p.1))))
      ((oppositePieceEquiv 𝒜 (-p.2)).symm.dualMap)).symm (f ⊗ₜ[k] g)) w = _
  rw [TensorProduct.congr_symm, TensorProduct.congr_tmul]
  rfl

private def envPairingFiberEquiv (h : ∀ i, Module.Finite k (𝒜 i)) (p : ℤ × ℤ) :
    envPair 𝒜 (-p.1,-p.2) ≃ₗ[k] Module.Dual k (EnvDualPair 𝒜 p) := by
  letI := h (-p.1)
  letI := h (-p.2)
  exact ((Module.evalEquiv k (envPair 𝒜 (-p.1,-p.2))).trans
    (TensorProduct.dualDistribEquiv k (𝒜 (-p.1)) (𝒜 (-p.2))).dualMap).trans
    ((TensorProduct.congr (LinearEquiv.refl k (Module.Dual k (𝒜 (-p.1))))
      ((oppositePieceEquiv 𝒜 (-p.2)).symm.dualMap)).symm).dualMap

private def envPairingDual (v : ∀ n, envelopingGrading 𝒜 n) :
    Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜)) :=
  (DirectSum.toModule k (ℤ × ℤ) k (fun p : ℤ × ℤ =>
      envPairingFiber 𝒜 p (envProductLinear 𝒜 v (-p.1,-p.2)))).comp
    (TensorProduct.directSum k k (fun i : ℤ => Module.Dual k (𝒜 (-i)))
      (fun j : ℤ => Module.Dual k (oppositeGrading 𝒜 (-j)))).toLinearMap

private theorem envPairingDual_apply (v : ∀ n, envelopingGrading 𝒜 n) (i j : ℤ)
    (f : Module.Dual k (𝒜 (-i))) (g : Module.Dual k (oppositeGrading 𝒜 (-j))) :
    envPairingDual 𝒜 v (dualOf 𝒜 i f ⊗ₜ[k] dualOf (oppositeGrading 𝒜) j g) =
    envPairingFiber 𝒜 (i,j) (envProductLinear 𝒜 v (-i,-j)) (f ⊗ₜ[k] g) := by
  change DirectSum.toModule k (ℤ × ℤ) k
    (fun p : ℤ × ℤ => envPairingFiber 𝒜 p (envProductLinear 𝒜 v (-p.1,-p.2)))
    ((TensorProduct.directSum k k (fun t : ℤ => Module.Dual k (𝒜 (-t)))
      (fun t : ℤ => Module.Dual k (oppositeGrading 𝒜 (-t))))
        (DirectSum.lof k ℤ _ i f ⊗ₜ[k] DirectSum.lof k ℤ _ j g)) = _
  rw [TensorProduct.directSum_lof_tmul_lof]
  exact DirectSum.toModule_lof k (φ := fun p : ℤ × ℤ =>
    envPairingFiber 𝒜 p (envProductLinear 𝒜 v (-p.1,-p.2))) (i,j) (f ⊗ₜ[k] g)

end EnvelopingPairing

section ExtendRestrictedDual

variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
  (ℛ : ℤ → Submodule k R) [GradedAlgebra ℛ]

private def gradeComponent (i : ℤ) : R →ₗ[k] ℛ i :=
  (DirectSum.component k ℤ (fun j => ℛ j) i).comp (DirectSum.decomposeLinearEquiv ℛ).toLinearMap

private theorem gradeComponent_smul {a : R} {d : ℤ} (ha : a ∈ ℛ d) (i : ℤ) (x : R) :
    (gradeComponent ℛ i (a * x) : R) = a * (gradeComponent ℛ (i - d) x : R) := by
  induction x using DirectSum.Decomposition.inductionOn ℛ with
  | zero =>
    simp only [mul_zero, map_zero, ZeroMemClass.coe_zero]
  | add x y hx hy =>
    simp only [mul_add, map_add, Submodule.coe_add, hx, hy]
  | homogeneous x =>
    rename_i j
    have hp : a * (x : R) ∈ ℛ (d + j) := SetLike.mul_mem_graded ha x.property
    change (DirectSum.decompose ℛ (a * x) i : R) =
      a * (DirectSum.decompose ℛ (x : R) (i - d) : R)
    by_cases h : i = d+j
    · subst i
      rw [DirectSum.decompose_of_mem_same ℛ hp, show d+j-d=j by omega,
        DirectSum.decompose_of_mem_same ℛ x.property]
    · rw [DirectSum.decompose_of_mem_ne ℛ hp (Ne.symm h),
        DirectSum.decompose_of_mem_ne ℛ x.property (show j ≠ i-d by omega)]
      exact (mul_zero _).symm

private def extendGrade (i : ℤ) (f : Module.Dual k (ℛ (-i))) : Module.Dual k R :=
  f.comp (gradeComponent ℛ (-i))

private theorem extendGrade_mul (d i : ℤ) (a : ℛ d) (x : R)
    (f : Module.Dual k (ℛ (-i))) :
    extendGrade ℛ i f (a * x) =
      extendGrade ℛ (d+i) (f.comp (pieceMul ℛ (op (a : R)) ⟨a,a.property,rfl⟩)) x := by
  change f (gradeComponent ℛ (-i) ((a : R) * x)) =
    f (pieceMul ℛ (op (a : R)) _ (gradeComponent ℛ (-(d+i)) x))
  apply congrArg f
  apply Subtype.ext
  rw [gradeComponent_smul ℛ a.property, show -i-d= -(d+i) by omega]
  rfl

end ExtendRestrictedDual

section EnvelopingAction

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  [GradedAlgebra (oppositeGrading 𝒜)]

private def envExtend (i j : ℤ) (f : Module.Dual k (𝒜 (-i)))
    (g : Module.Dual k (oppositeGrading 𝒜 (-j))) :
    Module.Dual k (A ⊗[k] Aᵐᵒᵖ) :=
  TensorProduct.dualDistrib k A Aᵐᵒᵖ
    (extendGrade 𝒜 i f ⊗ₜ[k] extendGrade (oppositeGrading 𝒜) j g)

private theorem envExtend_mul {d e i j : ℤ}
    (a : 𝒜 d) (b : oppositeGrading 𝒜 e) (z : A ⊗[k] Aᵐᵒᵖ)
    (f : Module.Dual k (𝒜 (-i))) (g : Module.Dual k (oppositeGrading 𝒜 (-j))) :
    envExtend 𝒜 i j f g (((a : A) ⊗ₜ[k] (b : Aᵐᵒᵖ)) * z) =
      envExtend 𝒜 (d+i) (e+j)
        (f.comp (pieceMul 𝒜 (op (a : A)) ⟨a,a.property,rfl⟩))
        (g.comp (pieceMul (oppositeGrading 𝒜) (op (b : Aᵐᵒᵖ)) ⟨b,b.property,rfl⟩)) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [mul_zero, map_zero]
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul x y =>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, envExtend, TensorProduct.dualDistrib_apply,
      extendGrade_mul]

private theorem envExtend_piece {i j : ℤ}
    (f : Module.Dual k (𝒜 (-i))) (g : Module.Dual k (oppositeGrading 𝒜 (-j)))
    (x : envelopingGrading 𝒜 (-i + -j)) :
    envExtend 𝒜 i j f g x =
      envPairingFiber 𝒜 (i,j) ((envPieceEquiv 𝒜 (-i + -j)).symm x
        ⟨(-i,-j),rfl⟩) (f ⊗ₜ[k] g) := by
  obtain ⟨t, rfl⟩ := (envPieceEquiv 𝒜 (-i + -j)).surjective x
  rw [LinearEquiv.symm_apply_apply, envPairingFiber_apply]
  let q : {p : ℤ × ℤ // p.1 + p.2 = -i + -j} := ⟨(-i, -j), rfl⟩
  let H : envFiber 𝒜 (-i + -j) →ₗ[k] k :=
    (envExtend 𝒜 i j f g).comp ((envelopingGrading 𝒜 (-i + -j)).subtype.comp
      (envPieceEquiv 𝒜 (-i + -j)).toLinearMap)
  let J : envFiber 𝒜 (-i + -j) →ₗ[k] k :=
    (TensorProduct.dualDistrib k _ _ (f ⊗ₜ[k] g.comp (oppositePieceEquiv 𝒜 (-j)).toLinearMap)).comp
      (DirectSum.component k _ _ q)
  have h : H = J := by
    apply DirectSum.linearMap_ext
    intro p
    apply TensorProduct.ext'
    intro a b
    change envExtend 𝒜 i j f g
      (envPieceEquiv 𝒜 (-i + -j) (DirectSum.of _ p (a ⊗ₜ[k] b))) =
      TensorProduct.dualDistrib k _ _ (f ⊗ₜ[k] g.comp (oppositePieceEquiv 𝒜 (-j)).toLinearMap)
        ((DirectSum.of (fun s : {s : ℤ × ℤ // s.1 + s.2 = -i + -j} => envPair 𝒜 s.val) p (a ⊗ₜ[k] b)) q)
    rw [envPieceEquiv_of]
    simp only [envExtend, TensorProduct.dualDistrib_apply]
    by_cases hp : p = q
    · subst p
      rw [show (DirectSum.of (fun p => envPair 𝒜 p.val) q (a ⊗ₜ[k] b)) q =
        a ⊗ₜ[k] b from DFinsupp.single_eq_same, TensorProduct.dualDistrib_apply]
      change f (gradeComponent 𝒜 (-i) a) * g (gradeComponent (oppositeGrading 𝒜) (-j) (op ↑b)) =
        f a * g (oppositePieceEquiv 𝒜 (-j) b)
      congr 1
      · exact congrArg f (Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 a.property))
      · exact congrArg g (Subtype.ext (DirectSum.decompose_of_mem_same (oppositeGrading 𝒜)
          (oppositePieceEquiv 𝒜 (-j) b).property))
    · rw [show (DirectSum.of (fun p => envPair 𝒜 p.val) p (a ⊗ₜ[k] b)) q =
        0 from DFinsupp.single_eq_of_ne (Ne.symm hp), map_zero]
      have hcoords : p.val.1 ≠ -i ∨ p.val.2 ≠ -j := by
        by_contra! h'
        exact hp (Subtype.ext (Prod.ext h'.1 h'.2))
      rcases hcoords with h₁ | h₂
      · have hz : gradeComponent 𝒜 (-i) a = 0 :=
          Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 a.property h₁)
        rw [extendGrade, LinearMap.comp_apply, hz, map_zero, zero_mul]
      · have hz : gradeComponent (oppositeGrading 𝒜) (-j) (op ↑b) = 0 :=
          Subtype.ext (DirectSum.decompose_of_mem_ne (oppositeGrading 𝒜)
            (oppositePieceEquiv 𝒜 p.val.2 b).property h₂)
        change _ * g (gradeComponent (oppositeGrading 𝒜) (-j) (op ↑b)) = 0
        rw [hz, map_zero, mul_zero]
  exact DFunLike.congr_fun h t

end EnvelopingAction

section EnvelopingResult

open CategoryTheory

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  [GradedAlgebra (oppositeGrading 𝒜)] [GradedAlgebra (envelopingGrading 𝒜)]

private theorem tensorDirectSum_dual_ext {k : Type u} [Field k]
    {D E : ℤ → Type u} [∀ i, AddCommGroup (D i)] [∀ i, Module k (D i)]
    [∀ j, AddCommGroup (E j)] [∀ j, Module k (E j)]
    {F G : Module.Dual k ((⨁ i, D i) ⊗[k] (⨁ j, E j))}
    (h : ∀ i j f g,
      F (DirectSum.lof k ℤ D i f ⊗ₜ[k] DirectSum.lof k ℤ E j g) =
      G (DirectSum.lof k ℤ D i f ⊗ₜ[k] DirectSum.lof k ℤ E j g)) : F = G := by
  let L := TensorProduct.directSum k k D E
  have he : F.comp L.symm.toLinearMap = G.comp L.symm.toLinearMap := by
    apply DirectSum.linearMap_ext
    intro ⟨i,j⟩
    apply TensorProduct.ext'
    intro f g
    let z := DirectSum.lof k ℤ D i f ⊗ₜ[k] DirectSum.lof k ℤ E j g
    have hz : L z = DirectSum.lof k (ℤ × ℤ) (fun p => D p.1 ⊗[k] E p.2) (i,j)
        (f ⊗ₜ[k] g) :=
      TensorProduct.directSum_lof_tmul_lof k k i f j g
    change F (L.symm (DirectSum.lof k (ℤ × ℤ) _ (i,j) (f ⊗ₜ[k] g))) =
      G (L.symm (DirectSum.lof k (ℤ × ℤ) _ (i,j) (f ⊗ₜ[k] g)))
    rw [← hz, L.symm_apply_apply]
    exact h i j f g
  apply LinearMap.ext
  intro z
  have hz := DFunLike.congr_fun he (L z)
  change F (L.symm (L z)) = G (L.symm (L z)) at hz
  rwa [L.symm_apply_apply] at hz

private theorem envDual_ext
    {F G : Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜))}
    (h : ∀ i j f g,
      F (dualOf 𝒜 i f ⊗ₜ[k] dualOf (oppositeGrading 𝒜) j g) =
      G (dualOf 𝒜 i f ⊗ₜ[k] dualOf (oppositeGrading 𝒜) j g)) : F = G :=
  tensorDirectSum_dual_ext (D := fun i => Module.Dual k (𝒜 (-i)))
    (E := fun j => Module.Dual k (oppositeGrading 𝒜 (-j))) h

private def productDualEquiv {k : Type u} [Field k] {J : Type} [DecidableEq J]
    (D : J → Type u) [∀ j, AddCommGroup (D j)] [∀ j, Module k (D j)] :
    (∀ j, Module.Dual k (D j)) ≃ₗ[k] Module.Dual k (⨁ j, D j) where
  toFun := DirectSum.toModule k J k
  invFun F j := F.comp (DirectSum.lof k J D j)
  left_inv F := by
    funext j
    apply LinearMap.ext
    exact DirectSum.toModule_lof k j
  right_inv F := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    exact DirectSum.toModule_lof k (φ := fun i => F.comp (DirectSum.lof k J D i)) j x
  map_add' F G := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    change DirectSum.toModule k J k (F + G) (DirectSum.lof k J D j x) =
      DirectSum.toModule k J k F (DirectSum.lof k J D j x) +
        DirectSum.toModule k J k G (DirectSum.lof k J D j x)
    simp only [DirectSum.toModule_lof, Pi.add_apply, LinearMap.add_apply]
  map_smul' c F := by
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    change DirectSum.toModule k J k (c • F) (DirectSum.lof k J D j x) =
      c • DirectSum.toModule k J k F (DirectSum.lof k J D j x)
    simp only [DirectSum.toModule_lof, Pi.smul_apply, LinearMap.smul_apply]

private def negIntEquiv : ℤ ≃ ℤ :=
  ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩

private theorem envPairing_bijective (h₀ : ∀ i < 0, 𝒜 i = ⊥)
    (h : ∀ i, Module.Finite k (𝒜 i)) : Function.Bijective (envPairingDual 𝒜) := by
  let shift := LinearEquiv.piCongrLeft' k (envPair 𝒜) (negIntEquiv.prodCongr negIntEquiv)
  let E := TensorProduct.directSum k k (fun i : ℤ => Module.Dual k (𝒜 (-i)))
    (fun j : ℤ => Module.Dual k (oppositeGrading 𝒜 (-j)))
  let L := (envProductEquiv 𝒜 h₀).trans
    (shift.trans ((LinearEquiv.piCongrRight (envPairingFiberEquiv 𝒜 h)).trans
      ((productDualEquiv (EnvDualPair 𝒜)).trans E.dualMap)))
  exact L.bijective

private def envPairingEquiv (h₀ : ∀ i < 0, 𝒜 i = ⊥) (h : ∀ i, Module.Finite k (𝒜 i))
    (F : Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜)) →ₗ[A ⊗[k] Aᵐᵒᵖ]
      Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜)))
    (hF : ∀ v, F v = envPairingDual 𝒜 v) :
    Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜)) ≃ₗ[A ⊗[k] Aᵐᵒᵖ]
      Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜)) :=
  LinearEquiv.ofBijective F (by
    rw [show (F : _ → _) = envPairingDual 𝒜 from funext hF]
    exact envPairing_bijective 𝒜 h₀ h)

private theorem solutionOfPairing
    (hconn : IsConnected 𝒜) (hres : HasBimoduleResolution 𝒜)
    (hA : HasFiniteGradedInjectiveDimension (fun i => (𝒜 i).toAddSubgroup)
      (fun i => (𝒜 i).toAddSubgroup))
    (hO : HasFiniteGradedInjectiveDimension (fun i => (oppositeGrading 𝒜 i).toAddSubgroup)
      (fun i => (oppositeGrading 𝒜 i).toAddSubgroup))
    (e : Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜)) ≃ₗ[A ⊗[k] Aᵐᵒᵖ]
      Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜))) :
    HasFiniteGradedInjectiveDimension (fun i => (envelopingGrading 𝒜 i).toAddSubgroup)
      (fun i => (envelopingGrading 𝒜 i).toAddSubgroup) := by
  have hfin := finitePieces 𝒜 hconn hres
  have hfinO (i : ℤ) : Module.Finite k (oppositeGrading 𝒜 i) := by
    letI := hfin i
    exact Module.Finite.of_surjective (oppositePieceEquiv 𝒜 i).toLinearMap
      (oppositePieceEquiv 𝒜 i).surjective
  obtain ⟨m,hm⟩ := finite_completion 𝒜 (M := regular 𝒜) hA
  obtain ⟨n,hn⟩ := finite_completion (oppositeGrading 𝒜) (M := regular (oppositeGrading 𝒜)) hO
  letI := hm
  letI := hn
  have hm' : HasInjectiveDimensionLE (ModuleCat.of A (Module.Dual k (RestrictedDual 𝒜))) m :=
    hasInjectiveDimensionLT_of_iso (regularDualEquiv 𝒜 hfin).toModuleIso (m+1)
  have hn' : HasInjectiveDimensionLE
      (ModuleCat.of Aᵐᵒᵖ (Module.Dual k (RestrictedDual (oppositeGrading 𝒜)))) n :=
    hasInjectiveDimensionLT_of_iso (regularDualEquiv (oppositeGrading 𝒜) hfinO).toModuleIso (n+1)
  letI hEnveloping : HasInjectiveDimensionLE
      (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ)
        (Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜)))) (n+m) :=
    tensorDual_bound (R := A) (S := Aᵐᵒᵖ) (X := RestrictedDual 𝒜)
      (Y := RestrictedDual (oppositeGrading 𝒜)) m n hm' hn'
  exact finite_graded_of_completion (envelopingGrading 𝒜) (n+m)
    (hasInjectiveDimensionLT_of_iso e.symm.toModuleIso (n+m+1))

end EnvelopingResult

section EnvelopingEquivariance

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]
  (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜]
  [GradedAlgebra (oppositeGrading 𝒜)] [GradedAlgebra (envelopingGrading 𝒜)]

private def envCompletionAct (x : A ⊗[k] Aᵐᵒᵖ)
    (v : Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜))) :
    Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜)) :=
  completionAction (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜)) x v

private theorem envCompletionAct_add (x y : A ⊗[k] Aᵐᵒᵖ)
    (v : Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜))) :
    envCompletionAct 𝒜 (x + y) v = envCompletionAct 𝒜 x v + envCompletionAct 𝒜 y v :=
  DFunLike.congr_fun ((completionAction (envelopingGrading 𝒜)
    (regular (envelopingGrading 𝒜))).map_add x y) v

private theorem envPairingDual_component (v : ∀ n, envelopingGrading 𝒜 n)
    (i j : ℤ) (f : Module.Dual k (𝒜 (-i))) (g : Module.Dual k (oppositeGrading 𝒜 (-j))) :
    envPairingDual 𝒜 v (dualOf 𝒜 i f ⊗ₜ[k] dualOf (oppositeGrading 𝒜) j g) =
      envExtend 𝒜 i j f g (v (-i + -j)) :=
  (envPairingDual_apply 𝒜 v i j f g).trans (envExtend_piece 𝒜 f g (v (-i + -j))).symm

private def envPairingAdd :
    Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜)) →+
      Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜)) where
  toFun := envPairingDual 𝒜
  map_zero' := by
    apply envDual_ext 𝒜
    intro i j f g
    rw [envPairingDual_apply]
    change envPairingFiber 𝒜 (i,j) (envProductLinear 𝒜 0 (-i,-j)) (f ⊗ₜ[k] g) = 0
    simp only [map_zero, Pi.zero_apply, LinearMap.zero_apply]
  map_add' v w := by
    apply envDual_ext 𝒜
    intro i j f g
    simp only [LinearMap.add_apply, envPairingDual_apply, map_add, Pi.add_apply]

private theorem envPairingAdd_tmul (d e : ℤ) (a : 𝒜 d) (b : oppositeGrading 𝒜 e)
    (v : Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜))) :
    envPairingAdd 𝒜 (envCompletionAct 𝒜 ((a : A) ⊗ₜ[k] (b : Aᵐᵒᵖ)) v) =
      ((a : A) ⊗ₜ[k] (b : Aᵐᵒᵖ)) • envPairingAdd 𝒜 v := by
  apply envDual_ext 𝒜
  intro i j f g
  have hb' : (b : Aᵐᵒᵖ).unop ∈ 𝒜 e := by
    obtain ⟨x, hx, he⟩ := b.property
    change op x = (b : Aᵐᵒᵖ) at he
    rw [← he]
    exact hx
  let r : envelopingGrading 𝒜 (d+e) := ⟨(a : A) ⊗ₜ[k] (b : Aᵐᵒᵖ),
    Submodule.subset_span ⟨d,e,a,(b : Aᵐᵒᵖ).unop,rfl,a.property,hb',rfl⟩⟩
  let E := envelopingGrading 𝒜
  change envPairingDual 𝒜 (envCompletionAct 𝒜 r v)
      (dualOf 𝒜 i f ⊗ₜ[k] dualOf (oppositeGrading 𝒜) j g) =
    ((r : A ⊗[k] Aᵐᵒᵖ) • envPairingDual 𝒜 v)
      (dualOf 𝒜 i f ⊗ₜ[k] dualOf (oppositeGrading 𝒜) j g)
  have ha : op (a : A) ∈ oppositeGrading 𝒜 d := ⟨a,a.property,rfl⟩
  have hb : op (b : Aᵐᵒᵖ) ∈ oppositeGrading (oppositeGrading 𝒜) e := ⟨b,b.property,rfl⟩
  rw [show (r : A ⊗[k] Aᵐᵒᵖ) = (a : A) ⊗ₜ[k] (b : Aᵐᵒᵖ) by rfl,
    tensorDual_smul_apply,
    restrictedDual_smul_of 𝒜 ⟨_,ha⟩ f,
    restrictedDual_smul_of (oppositeGrading 𝒜) ⟨_,hb⟩ g,
    envPairingDual_component, envPairingDual_component]
  have hcoord : (envCompletionAct 𝒜 r v (-i + -j) : A ⊗[k] Aᵐᵒᵖ) =
      (r : A ⊗[k] Aᵐᵒᵖ) * (v (-i + -j - (d+e)) : A ⊗[k] Aᵐᵒᵖ) :=
    completion_smul_of E (regular E) r v (-i + -j)
  rw [hcoord]
  change envExtend 𝒜 i j f g (((a : A) ⊗ₜ[k] (b : Aᵐᵒᵖ)) * ↑(v (-i + -j - (d+e)))) = _
  rw [show -i + -j - (d+e) = -(d+i) + -(e+j) by omega, envExtend_mul]

private def envPairingMap :
    Completion (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜)) →ₗ[A ⊗[k] Aᵐᵒᵖ]
      Module.Dual k (RestrictedDual 𝒜 ⊗[k] RestrictedDual (oppositeGrading 𝒜)) := by
  letI : Module (A ⊗[k] Aᵐᵒᵖ) (Completion (envelopingGrading 𝒜)
      (regular (envelopingGrading 𝒜))) :=
    completionModule (envelopingGrading 𝒜) (regular (envelopingGrading 𝒜))
  refine linearOfHomogeneous (envelopingGrading 𝒜) (envPairingAdd 𝒜) ?_
  intro n r v
  change envPairingAdd 𝒜 (envCompletionAct 𝒜 r v) =
    (r : A ⊗[k] Aᵐᵒᵖ) • envPairingAdd 𝒜 v
  have h (x : A ⊗[k] Aᵐᵒᵖ) (hx : x ∈ envelopingGrading 𝒜 n) :
      ∀ c : k, envPairingAdd 𝒜 (envCompletionAct 𝒜 (c • x) v) = (c • x) • envPairingAdd 𝒜 v := by
    change x ∈ Submodule.span k _ at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d,e,a,b,_,ha,hb,rfl⟩ := hx
      intro c
      rw [TensorProduct.smul_tmul']
      exact envPairingAdd_tmul 𝒜 d e ⟨c • a,Submodule.smul_mem _ _ ha⟩
        (oppositePieceEquiv 𝒜 e ⟨b,hb⟩) v
    | zero =>
      intro c
      have hzero : envCompletionAct 𝒜 0 v = 0 :=
        DFunLike.congr_fun ((completionAction (envelopingGrading 𝒜)
          (regular (envelopingGrading 𝒜))).map_zero) v
      rw [smul_zero, hzero]
      exact (envPairingAdd 𝒜).map_zero.trans
        (zero_smul (A ⊗[k] Aᵐᵒᵖ) (envPairingAdd 𝒜 v)).symm
    | add x y hx hy ihx ihy =>
      intro c
      rw [smul_add, envCompletionAct_add, add_smul, map_add, ihx c, ihy c]
    | smul a x hx ih =>
      intro c
      simpa only [mul_smul] using ih (c*a)
  simpa only [one_smul] using h r r.property 1

end EnvelopingEquivariance

end

end OMA263225

theorem OMA.solution : type_of% @OMA.S_mo_263225.main := by
  intro k A _ _ _ 𝒜 _ hconn hres hA hO
  letI := OMA263225.oppositeGraded 𝒜
  letI := OMA263225.envGraded 𝒜
  exact OMA263225.solutionOfPairing 𝒜 hconn hres hA hO
    (OMA263225.envPairingEquiv 𝒜 hconn.1 (OMA263225.finitePieces 𝒜 hconn hres)
      (OMA263225.envPairingMap 𝒜) (fun _ => rfl))
