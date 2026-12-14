import OMAStatements.S_mo_390001
import Mathlib

/-!
# Proof of MathOverflow 390001

We exhibit a Noetherian affine scheme `X = Spec R₄`, a closed immersion `i : Z = Spec R₃ ⟶ X`,
and an injective `𝒪_X`-module `I = 𝒪_X` whose pullback `(Scheme.Modules.pullback i).obj I ≅ 𝒪_Z`
is not injective in `Z.Modules`.

## Construction
* `R4 ≃ 𝔽₂[x, y] / (x², y²)` is a finite local Gorenstein (self-injective) ring of cardinality 16.
  Its Frobenius trace `a ↦ a.cxy` gives a nondegenerate `𝔽₂`-bilinear pairing `(a, b) ↦ (a * b).cxy`,
  so `R4` satisfies Baer's criterion (`Module.Injective R4 R4`).
* `R3 ≃ 𝔽₂[x, y] / (x², xy, y²)` is a finite local ring of cardinality 8 that is not self-injective:
  the `R3`-linear map `m₃ → R3` sending `x ↦ x, y ↦ 0` cannot extend to `R3 → R3`.
* The projection `π : R4 →+* R3` is surjective, so `i = Spec.map (CommRingCat.ofHom π)` is a
  closed immersion between 1-point Noetherian affine schemes (`Unique (Spec R4)` and
  `Unique (Spec R3)`).
* On any 1-point affine scheme `Spec R`, every open set is `⊥` or `⊤`, so `tilde.adjunction`
  upgrades to an equivalence `ModuleCat R ≌ (Spec R).Modules`.
* Under `tildeSelf`, `I = SheafOfModules.unit X.ringCatSheaf` corresponds to `R4`, hence is
  injective in `X.Modules`. By `SheafOfModules.pullbackObjUnitToUnit` (since `Opens.map i.base`
  is final), `(Scheme.Modules.pullback i).obj I ≅ SheafOfModules.unit Z.ringCatSheaf`, which
  corresponds to `R3` and is therefore not injective in `Z.Modules`.
-/

namespace OMA.P_mo_390001

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite

/-! ### Part 1: The finite local self-injective ring `R4 = 𝔽₂[x, y] / (x², y²)` -/

structure R4 where
  c0 : ZMod 2
  cx : ZMod 2
  cy : ZMod 2
  cxy : ZMod 2
  deriving DecidableEq

namespace R4

lemma ext {a b : R4} (h0 : a.c0 = b.c0) (hx : a.cx = b.cx) (hy : a.cy = b.cy)
    (hxy : a.cxy = b.cxy) : a = b := by
  cases a; cases b; congr

instance : Zero R4 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One R4 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add R4 := ⟨fun a b => ⟨a.c0 + b.c0, a.cx + b.cx, a.cy + b.cy, a.cxy + b.cxy⟩⟩
instance : Neg R4 := ⟨fun a => ⟨-a.c0, -a.cx, -a.cy, -a.cxy⟩⟩
instance : Sub R4 := ⟨fun a b => ⟨a.c0 - b.c0, a.cx - b.cx, a.cy - b.cy, a.cxy - b.cxy⟩⟩
instance : Mul R4 := ⟨fun a b =>
  ⟨a.c0 * b.c0,
   a.c0 * b.cx + a.cx * b.c0,
   a.c0 * b.cy + a.cy * b.c0,
   a.c0 * b.cxy + a.cx * b.cy + a.cy * b.cx + a.cxy * b.c0⟩⟩

@[simp] lemma zero_c0 : (0 : R4).c0 = 0 := rfl
@[simp] lemma zero_cx : (0 : R4).cx = 0 := rfl
@[simp] lemma zero_cy : (0 : R4).cy = 0 := rfl
@[simp] lemma zero_cxy : (0 : R4).cxy = 0 := rfl
@[simp] lemma one_c0 : (1 : R4).c0 = 1 := rfl
@[simp] lemma one_cx : (1 : R4).cx = 0 := rfl
@[simp] lemma one_cy : (1 : R4).cy = 0 := rfl
@[simp] lemma one_cxy : (1 : R4).cxy = 0 := rfl
@[simp] lemma add_c0 (a b : R4) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_cx (a b : R4) : (a + b).cx = a.cx + b.cx := rfl
@[simp] lemma add_cy (a b : R4) : (a + b).cy = a.cy + b.cy := rfl
@[simp] lemma add_cxy (a b : R4) : (a + b).cxy = a.cxy + b.cxy := rfl
@[simp] lemma neg_c0 (a : R4) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_cx (a : R4) : (-a).cx = -a.cx := rfl
@[simp] lemma neg_cy (a : R4) : (-a).cy = -a.cy := rfl
@[simp] lemma neg_cxy (a : R4) : (-a).cxy = -a.cxy := rfl
@[simp] lemma sub_c0 (a b : R4) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_cx (a b : R4) : (a - b).cx = a.cx - b.cx := rfl
@[simp] lemma sub_cy (a b : R4) : (a - b).cy = a.cy - b.cy := rfl
@[simp] lemma sub_cxy (a b : R4) : (a - b).cxy = a.cxy - b.cxy := rfl
@[simp] lemma mul_c0 (a b : R4) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_cx (a b : R4) : (a * b).cx = a.c0 * b.cx + a.cx * b.c0 := rfl
@[simp] lemma mul_cy (a b : R4) : (a * b).cy = a.c0 * b.cy + a.cy * b.c0 := rfl
@[simp] lemma mul_cxy (a b : R4) :
    (a * b).cxy = a.c0 * b.cxy + a.cx * b.cy + a.cy * b.cx + a.cxy * b.c0 := rfl

instance : CommRing R4 where
  add_assoc a b c := by apply ext <;> simp <;> ring
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp <;> ring
  neg_add_cancel a := by
    apply ext <;> simp only [add_c0, add_cx, add_cy, add_cxy, neg_c0, neg_cx, neg_cy, neg_cxy,
      zero_c0, zero_cx, zero_cy, zero_cxy, neg_add_cancel]
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  mul_comm a b := by apply ext <;> simp <;> ring

instance : Finite R4 := by
  refine Finite.of_equiv (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)
    { toFun := fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
      invFun := fun r => (r.c0, r.cx, r.cy, r.cxy)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance : IsNoetherianRing R4 := isNoetherian_of_finite R4 R4

instance : Algebra (ZMod 2) R4 where
  smul k a := ⟨k * a.c0, k * a.cx, k * a.cy, k * a.cxy⟩
  algebraMap :=
    { toFun := fun k => ⟨k, 0, 0, 0⟩
      map_one' := rfl
      map_mul' := fun x y => by apply ext <;> simp
      map_zero' := rfl
      map_add' := fun x y => by apply ext <;> simp }
  commutes' k a := by apply ext <;> simp <;> ring
  smul_def' k a := by
    apply ext
    · change k * a.c0 = k * a.c0; rfl
    · change k * a.cx = k * a.cx + 0 * a.c0; simp
    · change k * a.cy = k * a.cy + 0 * a.c0; simp
    · change k * a.cxy = k * a.cxy + 0 * a.cy + 0 * a.cx + 0 * a.c0; simp

@[simp] lemma smul_c0 (k : ZMod 2) (a : R4) : (k • a).c0 = k * a.c0 := rfl
@[simp] lemma smul_cx (k : ZMod 2) (a : R4) : (k • a).cx = k * a.cx := rfl
@[simp] lemma smul_cy (k : ZMod 2) (a : R4) : (k • a).cy = k * a.cy := rfl
@[simp] lemma smul_cxy (k : ZMod 2) (a : R4) : (k • a).cxy = k * a.cxy := rfl

lemma sq_eq_zero_of_c0_eq_zero {a : R4} (h : a.c0 = 0) : a * a = 0 := by
  apply ext <;> simp [h]
  have h2 : (2 : ZMod 2) = 0 := rfl
  calc a.cx * a.cy + a.cy * a.cx = (2 : ZMod 2) * (a.cx * a.cy) := by ring
    _ = 0 := by rw [h2, zero_mul]

lemma sq_eq_one_of_c0_eq_one {a : R4} (h : a.c0 = 1) : a * a = 1 := by
  apply ext <;> simp [h]
  · have h2 : (2 : ZMod 2) = 0 := rfl
    calc a.cx + a.cx = (2 : ZMod 2) * a.cx := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have h2 : (2 : ZMod 2) = 0 := rfl
    calc a.cy + a.cy = (2 : ZMod 2) * a.cy := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have h2 : (2 : ZMod 2) = 0 := rfl
    calc a.cxy + a.cx * a.cy + a.cy * a.cx + a.cxy
        = (2 : ZMod 2) * (a.cxy + a.cx * a.cy) := by ring
      _ = 0 := by rw [h2, zero_mul]

def proj0 : R4 →+* ZMod 2 where
  toFun a := a.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma primeSpectrum_eq (P Q : PrimeSpectrum R4) : P = Q := by
  have hP : ∀ R : PrimeSpectrum R4, R.asIdeal = RingHom.ker proj0 := by
    intro R
    ext a
    change a ∈ R.asIdeal ↔ a.c0 = 0
    constructor
    · intro ha
      by_contra h0
      have h1 : a.c0 = 1 := by
        have : a.c0 = 0 ∨ a.c0 = 1 := by
          generalize a.c0 = x
          fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact this.resolve_left h0
      have h1mem : (1 : R4) ∈ R.asIdeal := by
        rw [← sq_eq_one_of_c0_eq_one h1]
        exact R.asIdeal.mul_mem_right a ha
      exact R.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem R.asIdeal h1mem isUnit_one)
    · intro h0
      have hsq : a * a ∈ R.asIdeal := by
        rw [sq_eq_zero_of_c0_eq_zero h0]
        exact R.asIdeal.zero_mem
      exact R.isPrime.mem_or_mem hsq |>.elim id id
  exact PrimeSpectrum.ext ((hP P).trans (hP Q).symm)

lemma eq_zero_of_forall_mul_cxy {u : R4} (h : ∀ r : R4, (r * u).cxy = 0) : u = 0 := by
  have h0 := h ⟨0, 0, 0, 1⟩
  have hx := h ⟨0, 0, 1, 0⟩
  have hy := h ⟨0, 1, 0, 0⟩
  have hxy := h ⟨1, 0, 0, 0⟩
  simp only [mul_cxy, zero_mul, one_mul, zero_add, add_zero] at h0 hx hy hxy
  exact ext h0 hx hy hxy

lemma basis_decomp (r : R4) :
    r = r.c0 • (⟨1, 0, 0, 0⟩ : R4) + r.cx • ⟨0, 1, 0, 0⟩ +
      r.cy • ⟨0, 0, 1, 0⟩ + r.cxy • ⟨0, 0, 0, 1⟩ := by
  apply ext <;> simp

lemma module_injective : Module.Injective R4 R4 := by
  apply Module.Baer.injective
  intro J g
  let J2 : Submodule (ZMod 2) R4 := J.restrictScalars (ZMod 2)
  let g2 : J2 →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun a => (g ⟨a.1, a.2⟩).cxy
      map_add' := fun a b => by
        change (g (⟨a.1, a.2⟩ + ⟨b.1, b.2⟩)).cxy = (g ⟨a.1, a.2⟩).cxy + (g ⟨b.1, b.2⟩).cxy
        rw [map_add]; rfl
      map_smul' := fun k a => by
        have h1 : (⟨(k • a).1, (k • a).2⟩ : J) = (algebraMap (ZMod 2) R4 k) • (⟨a.1, a.2⟩ : J) := by
          ext
          change (k • a.1 : R4) = algebraMap (ZMod 2) R4 k * a.1
          exact Algebra.smul_def k a.1
        change (g ⟨(k • a).1, (k • a).2⟩).cxy = k * (g ⟨a.1, a.2⟩).cxy
        rw [h1, map_smul]
        change (algebraMap (ZMod 2) R4 k * g ⟨a.1, a.2⟩).cxy = k * (g ⟨a.1, a.2⟩).cxy
        rw [← Algebra.smul_def]
        rfl }
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend g2
  let c : R4 := ⟨φ ⟨0, 0, 0, 1⟩, φ ⟨0, 0, 1, 0⟩, φ ⟨0, 1, 0, 0⟩, φ ⟨1, 0, 0, 0⟩⟩
  have hφ_eq : ∀ r : R4, (r * c).cxy = φ r := by
    intro r
    conv_rhs => rw [basis_decomp r]
    simp only [map_add, map_smul, smul_eq_mul, mul_cxy, c]
  refine ⟨LinearMap.mulLeft R4 c, fun a ha => ?_⟩
  change c * a = g ⟨a, ha⟩
  rw [mul_comm]
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_mul_cxy
  intro r
  have h1 : (r * (a * c - g ⟨a, ha⟩)).cxy = ((r * a) * c).cxy - (r * g ⟨a, ha⟩).cxy := by
    rw [mul_sub, mul_assoc]; rfl
  rw [h1, hφ_eq (r * a)]
  have hra : r * a ∈ J := J.mul_mem_left r ha
  have h2 : r * g ⟨a, ha⟩ = g ⟨r * a, hra⟩ := by
    have : r • (⟨a, ha⟩ : J) = ⟨r * a, hra⟩ := rfl
    rw [← this, map_smul]; rfl
  rw [h2]
  have h3 : φ (r * a) = g2 ⟨r * a, hra⟩ := by
    have := LinearMap.congr_fun hφ ⟨r * a, hra⟩
    exact this
  rw [h3]
  exact sub_self _

end R4

/-! ### Part 2: The finite local non-self-injective ring `R3 = 𝔽₂[x, y] / (x², xy, y²)` -/

structure R3 where
  c0 : ZMod 2
  cx : ZMod 2
  cy : ZMod 2
  deriving DecidableEq

namespace R3

lemma ext {a b : R3} (h0 : a.c0 = b.c0) (hx : a.cx = b.cx) (hy : a.cy = b.cy) : a = b := by
  cases a; cases b; congr

instance : Zero R3 := ⟨⟨0, 0, 0⟩⟩
instance : One R3 := ⟨⟨1, 0, 0⟩⟩
instance : Add R3 := ⟨fun a b => ⟨a.c0 + b.c0, a.cx + b.cx, a.cy + b.cy⟩⟩
instance : Neg R3 := ⟨fun a => ⟨-a.c0, -a.cx, -a.cy⟩⟩
instance : Sub R3 := ⟨fun a b => ⟨a.c0 - b.c0, a.cx - b.cx, a.cy - b.cy⟩⟩
instance : Mul R3 := ⟨fun a b =>
  ⟨a.c0 * b.c0,
   a.c0 * b.cx + a.cx * b.c0,
   a.c0 * b.cy + a.cy * b.c0⟩⟩

@[simp] lemma zero_c0 : (0 : R3).c0 = 0 := rfl
@[simp] lemma zero_cx : (0 : R3).cx = 0 := rfl
@[simp] lemma zero_cy : (0 : R3).cy = 0 := rfl
@[simp] lemma one_c0 : (1 : R3).c0 = 1 := rfl
@[simp] lemma one_cx : (1 : R3).cx = 0 := rfl
@[simp] lemma one_cy : (1 : R3).cy = 0 := rfl
@[simp] lemma add_c0 (a b : R3) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma add_cx (a b : R3) : (a + b).cx = a.cx + b.cx := rfl
@[simp] lemma add_cy (a b : R3) : (a + b).cy = a.cy + b.cy := rfl
@[simp] lemma neg_c0 (a : R3) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_cx (a : R3) : (-a).cx = -a.cx := rfl
@[simp] lemma neg_cy (a : R3) : (-a).cy = -a.cy := rfl
@[simp] lemma sub_c0 (a b : R3) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_cx (a b : R3) : (a - b).cx = a.cx - b.cx := rfl
@[simp] lemma sub_cy (a b : R3) : (a - b).cy = a.cy - b.cy := rfl
@[simp] lemma mul_c0 (a b : R3) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_cx (a b : R3) : (a * b).cx = a.c0 * b.cx + a.cx * b.c0 := rfl
@[simp] lemma mul_cy (a b : R3) : (a * b).cy = a.c0 * b.cy + a.cy * b.c0 := rfl

instance : CommRing R3 where
  add_assoc a b c := by apply ext <;> simp <;> ring
  zero_add a := by apply ext <;> simp
  add_zero a := by apply ext <;> simp
  add_comm a b := by apply ext <;> simp <;> ring
  neg_add_cancel a := by
    apply ext <;> simp only [add_c0, add_cx, add_cy, neg_c0, neg_cx, neg_cy,
      zero_c0, zero_cx, zero_cy, neg_add_cancel]
  sub_eq_add_neg a b := by apply ext <;> simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc a b c := by apply ext <;> simp <;> ring
  one_mul a := by apply ext <;> simp
  mul_one a := by apply ext <;> simp
  left_distrib a b c := by apply ext <;> simp <;> ring
  right_distrib a b c := by apply ext <;> simp <;> ring
  zero_mul a := by apply ext <;> simp
  mul_zero a := by apply ext <;> simp
  mul_comm a b := by apply ext <;> simp <;> ring

lemma sq_eq_zero_of_c0_eq_zero {a : R3} (h : a.c0 = 0) : a * a = 0 := by
  apply ext <;> simp [h]

lemma sq_eq_one_of_c0_eq_one {a : R3} (h : a.c0 = 1) : a * a = 1 := by
  apply ext <;> simp [h]
  · have h2 : (2 : ZMod 2) = 0 := rfl
    calc a.cx + a.cx = (2 : ZMod 2) * a.cx := by ring
      _ = 0 := by rw [h2, zero_mul]
  · have h2 : (2 : ZMod 2) = 0 := rfl
    calc a.cy + a.cy = (2 : ZMod 2) * a.cy := by ring
      _ = 0 := by rw [h2, zero_mul]

def proj0 : R3 →+* ZMod 2 where
  toFun a := a.c0
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma primeSpectrum_eq (P Q : PrimeSpectrum R3) : P = Q := by
  have hP : ∀ R : PrimeSpectrum R3, R.asIdeal = RingHom.ker proj0 := by
    intro R
    ext a
    change a ∈ R.asIdeal ↔ a.c0 = 0
    constructor
    · intro ha
      by_contra h0
      have h1 : a.c0 = 1 := by
        have : a.c0 = 0 ∨ a.c0 = 1 := by
          generalize a.c0 = x
          fin_cases x
          · exact Or.inl rfl
          · exact Or.inr rfl
        exact this.resolve_left h0
      have h1mem : (1 : R3) ∈ R.asIdeal := by
        rw [← sq_eq_one_of_c0_eq_one h1]
        exact R.asIdeal.mul_mem_right a ha
      exact R.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem R.asIdeal h1mem isUnit_one)
    · intro h0
      have hsq : a * a ∈ R.asIdeal := by
        rw [sq_eq_zero_of_c0_eq_zero h0]
        exact R.asIdeal.zero_mem
      exact R.isPrime.mem_or_mem hsq |>.elim id id
  exact PrimeSpectrum.ext ((hP P).trans (hP Q).symm)

lemma not_module_injective : ¬ Module.Injective R3 R3 := by
  intro hinj
  have hbaer := Module.Baer.of_injective hinj
  let m3 : Ideal R3 := RingHom.ker proj0
  let f : m3 →ₗ[R3] R3 :=
    { toFun := fun a => ⟨0, a.1.cx, 0⟩
      map_add' := fun a b => by apply ext <;> simp
      map_smul' := fun r a => by
        have ha0 : a.1.c0 = 0 := a.2
        apply ext <;> simp [ha0] }
  obtain ⟨F, hF⟩ := hbaer m3 f
  let c : R3 := F 1
  have hFc : ∀ r : R3, F r = r * c := fun r => by
    have := F.map_smul r 1
    simpa [c, smul_eq_mul] using this
  have hx : F ⟨0, 1, 0⟩ = ⟨0, 1, 0⟩ := hF ⟨0, 1, 0⟩ rfl
  have hy : F ⟨0, 0, 1⟩ = ⟨0, 0, 0⟩ := hF ⟨0, 0, 1⟩ rfl
  rw [hFc] at hx hy
  have hc1 : c.c0 = 1 := by
    have := congrArg R3.cx hx
    simpa using this
  have hc0 : c.c0 = 0 := by
    have := congrArg R3.cy hy
    simpa using this
  rw [hc0] at hc1
  exact zero_ne_one hc1

end R3

def projHom : R4 →+* R3 where
  toFun r := ⟨r.c0, r.cx, r.cy⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma projHom_surjective : Function.Surjective projHom :=
  fun r => ⟨⟨r.c0, r.cx, r.cy, 0⟩, rfl⟩

/-! ### Part 3: Equivalence `ModuleCat R ≌ (Spec R).Modules` for 1-point `Spec R` -/

noncomputable def specModulesEquiv (R : CommRingCat.{0})
    (hSub : ∀ x y : PrimeSpectrum R, x = y) :
    ModuleCat.{0} R ≌ (Spec R).Modules := by
  have htop_or_bot : ∀ U : (Spec R).Opens, U = ⊥ ∨ U = ⊤ := by
    intro U
    by_cases hne : (U : Set (Spec R)).Nonempty
    · right
      ext x
      simp only [Opens.coe_top, Set.mem_univ, iff_true]
      rcases hne with ⟨y, hy⟩
      exact hSub x y ▸ hy
    · left
      ext x
      simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hne ⟨x, hx⟩
  have hcounit : ∀ M : (Spec R).Modules, IsIso ((tilde.adjunction (R := R)).counit.app M) := by
    intro M
    rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
    intro U
    rcases htop_or_bot U with rfl | rfl
    · -- At U = ⊥, both sections are terminal objects in AddCommGrpCat
      let s1 : TopCat.Sheaf AddCommGrpCat (Spec R) :=
        ⟨((tilde.functor R).obj (moduleSpecΓFunctor.obj M)).presheaf,
          ((tilde.functor R).obj (moduleSpecΓFunctor.obj M)).isSheaf⟩
      let s2 : TopCat.Sheaf AddCommGrpCat (Spec R) := ⟨M.presheaf, M.isSheaf⟩
      have ht1 : IsTerminal (s1.obj.obj (.op ⊥)) := s1.isTerminalOfEmpty
      have ht2 : IsTerminal (s2.obj.obj (.op ⊥)) := s2.isTerminalOfEmpty
      let e := ht1.uniqueUpToIso ht2
      have heq : ((tilde.adjunction (R := R)).counit.app M).app ⊥ = e.hom := ht2.hom_ext _ _
      rw [heq]
      infer_instance
    · -- At U = ⊤, right triangle identity gives IsIso
      have htri := (tilde.adjunction (R := R)).right_triangle_components M
      have hcomp_iso : IsIso ((tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M) ≫
          moduleSpecΓFunctor.map ((tilde.adjunction (R := R)).counit.app M)) := by
        rw [htri]; infer_instance
      have hiso_mod : IsIso (moduleSpecΓFunctor.map ((tilde.adjunction (R := R)).counit.app M)) :=
        IsIso.of_isIso_comp_left ((tilde.adjunction (R := R)).unit.app (moduleSpecΓFunctor.obj M)) _
      have hfg : (forget₂ (ModuleCat R) AddCommGrpCat).map
          (moduleSpecΓFunctor.map ((tilde.adjunction (R := R)).counit.app M)) =
          ((tilde.adjunction (R := R)).counit.app M).app ⊤ := rfl
      rw [← hfg]
      exact Functor.map_isIso _ _
  haveI : ∀ X, IsIso ((tilde.adjunction (R := R)).unit.app X) := fun _ => inferInstance
  haveI : ∀ Y, IsIso ((tilde.adjunction (R := R)).counit.app Y) := hcounit
  exact (tilde.adjunction (R := R)).toEquivalence

/-! ### Part 4: `Opens.map f.base` is final, so `pullback f` preserves `unit` -/

private lemma opensMap_final {X Y : Scheme.{0}} (f : X ⟶ Y) :
    Functor.Final (Opens.map f.base) := by
  constructor
  intro U
  let t : StructuredArrow U (Opens.map f.base) :=
    StructuredArrow.mk (Y := (⊤ : Y.Opens)) (homOfLE (by simp))
  have : Nonempty (StructuredArrow U (Opens.map f.base)) := ⟨t⟩
  refine zigzag_isConnected fun a b => ?_
  have ha : a ⟶ t := StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
  have hb : b ⟶ t := StructuredArrow.homMk (homOfLE le_top) (Subsingleton.elim _ _)
  exact Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Or.inl ⟨ha⟩))
    (Relation.ReflTransGen.single (Or.inr ⟨hb⟩))

private noncomputable def pullbackUnitIsoGen
    {C D : Type 0} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S : Sheaf J RingCat.{0}} {R : Sheaf K RingCat.{0}}
    [Functor.IsContinuous F J K] [F.Final]
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{0} J K).obj R)
    [(SheafOfModules.pushforward.{0} φ).IsRightAdjoint] :
    (SheafOfModules.pullback.{0} φ).obj (SheafOfModules.unit S) ≅ SheafOfModules.unit R :=
  asIso (SheafOfModules.pullbackObjUnitToUnit φ)

private noncomputable def pullbackUnitIso {Z X : Scheme.{0}} (f : Z ⟶ X) :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit X.ringCatSheaf) ≅
      SheafOfModules.unit Z.ringCatSheaf := by
  haveI : Functor.Final (TopologicalSpace.Opens.map f.base) := opensMap_final f
  haveI : (SheafOfModules.pushforward f.toRingCatSheafHom).IsRightAdjoint :=
    (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint
  exact pullbackUnitIsoGen f.toRingCatSheafHom

/-! ### Part 5: Final assembly proving `OMA.S_mo_390001.main` -/

theorem solve :
    ¬ ∀ (X Z : Scheme.{0}) [IsNoetherian X] (i : Z ⟶ X) [IsClosedImmersion i]
        (I : X.Modules) [Injective I],
      Injective ((Scheme.Modules.pullback i).obj I) := by
  intro hall
  let R4C : CommRingCat.{0} := CommRingCat.of R4
  let R3C : CommRingCat.{0} := CommRingCat.of R3
  let X : Scheme.{0} := Spec R4C
  let Z : Scheme.{0} := Spec R3C
  let φ : R4C ⟶ R3C := CommRingCat.ofHom projHom
  let i : Z ⟶ X := Spec.map φ
  have hNoeth : IsNoetherian X := inferInstance
  have hClosed : IsClosedImmersion i := IsClosedImmersion.spec_of_surjective φ projHom_surjective
  let eX : ModuleCat.{0} R4C ≌ X.Modules := specModulesEquiv R4C R4.primeSpectrum_eq
  let eZ : ModuleCat.{0} R3C ≌ Z.Modules := specModulesEquiv R3C R3.primeSpectrum_eq
  have hR4_obj : Injective (ModuleCat.of R4C R4C) :=
    @Module.injective_object_of_injective_module R4C R4C _ _ _ R4.module_injective
  let I : X.Modules := SheafOfModules.unit X.ringCatSheaf
  have hI_iso : eX.functor.obj (ModuleCat.of R4C R4C) ≅ I := tildeSelf (R := R4C)
  have htilde_inj : Injective (eX.functor.obj (ModuleCat.of R4C R4C)) :=
    eX.functor.injective_obj_of_injective hR4_obj
  have hI_inj : Injective I := Injective.of_iso hI_iso htilde_inj
  have hpull_inj : Injective ((Scheme.Modules.pullback i).obj I) :=
    @hall X Z hNoeth i hClosed I hI_inj
  have hZunit_inj : Injective (SheafOfModules.unit Z.ringCatSheaf) :=
    Injective.of_iso (pullbackUnitIso i) hpull_inj
  have hZtilde_inj : Injective (eZ.functor.obj (ModuleCat.of R3C R3C)) :=
    Injective.of_iso (tildeSelf (R := R3C)).symm hZunit_inj
  have hZinv_inj : Injective (eZ.inverse.obj (eZ.functor.obj (ModuleCat.of R3C R3C))) :=
    eZ.inverse.injective_obj_of_injective hZtilde_inj
  have hR3_obj_inj : Injective (ModuleCat.of R3C R3C) :=
    Injective.of_iso (eZ.unitIso.app (ModuleCat.of R3C R3C)).symm hZinv_inj
  have hR3_mod_inj : Module.Injective R3 R3 :=
    (Module.injective_iff_injective_object R3C R3C).mpr hR3_obj_inj
  exact R3.not_module_injective hR3_mod_inj

end OMA.P_mo_390001

theorem OMA.solution : type_of% @OMA.S_mo_390001.main :=
  OMA.P_mo_390001.solve
