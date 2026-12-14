import OMAStatements.S_mo_440090

open OMA.S_mo_440090
open scoped TensorProduct

namespace OMA.P_mo_440090

variable {K F A : Type*} [Field K] [Field F] [Ring A] [Algebra K F] [Algebra K A]

variable (K F A) in
abbrev C := ScalarExtension K F A

@[local simp] theorem base_e (f : A →ₗ[K] A) (x : A) :
    f.baseChange F ((embed K F A) x) = (embed K F A) (f x) := rfl

theorem ext_e {f g : (C K F A) →ₗ[F] (C K F A)} (h : ∀ x : A, f ((embed K F A) x) = g ((embed K F A) x)) : f = g := by
  apply LinearMap.ext
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    rw [TensorProduct.tmul_eq_smul_one_tmul a x, map_smul, map_smul]
    exact congrArg (a • ·) (h x)
  | add x y hx hy => simp only [map_add, hx, hy]

theorem left_base (x : A) :
    (LinearMap.mul K A x).baseChange F = LinearMap.mul F (C K F A) ((embed K F A) x) := by
  apply ext_e
  intro y
  simp

theorem right_base (x : A) :
    ((LinearMap.mul K A).flip x).baseChange F = (LinearMap.mul F (C K F A)).flip ((embed K F A) x) := by
  apply ext_e
  intro y
  simp

noncomputable def project (l : F →ₗ[K] K) : (C K F A) →ₗ[K] A :=
  TensorProduct.lift ((LinearMap.lsmul K A).comp l)

@[local simp] theorem project_tmul (l : F →ₗ[K] K) (a : F) (x : A) :
    project l (a ⊗ₜ[K] x) = l a • x := rfl

theorem project_base (l : F →ₗ[K] K) (f : A →ₗ[K] A) (z : (C K F A)) :
    project l (f.baseChange F z) = f (project l z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy]

@[local simp] theorem project_left (l : F →ₗ[K] K) (x : A) (z : (C K F A)) :
    project l ((embed K F A) x * z) = x * project l z := by
  simpa only [left_base, LinearMap.mul_apply'] using project_base l (LinearMap.mul K A x) z

@[local simp] theorem project_right (l : F →ₗ[K] K) (x : A) (z : (C K F A)) :
    project l (z * (embed K F A) x) = project l z * x := by
  simpa only [right_base, LinearMap.flip_apply, LinearMap.mul_apply'] using
    project_base l ((LinearMap.mul K A).flip x) z

theorem unit_of_embed (l : F →ₗ[K] K) (hl : l 1 = 1) {w : A}
    (h : IsUnit ((embed K F A) w : (C K F A))) : IsUnit w := by
  obtain ⟨v, hv⟩ := h
  refine ⟨⟨w, project l (↑v⁻¹ : (C K F A)), ?_, ?_⟩, rfl⟩
  · simpa only [hv, project_left, Units.mul_inv, Algebra.TensorProduct.one_def,
      project_tmul, hl, one_smul] using congrArg (project l) (Units.mul_inv v)
  · simpa only [hv, project_right, Units.inv_mul, Algebra.TensorProduct.one_def,
      project_tmul, hl, one_smul] using congrArg (project l) (Units.inv_mul v)

theorem base_anti (t : A →ₗ[K] A) (h : ∀ x y, t (x * y) = t y * t x)
    (x y : (C K F A)) : t.baseChange F (x * y) = t.baseChange F y * t.baseChange F x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x z hx hz => simp only [add_mul, mul_add, map_add, hx, hz]
  | tmul a x =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [mul_add, add_mul, map_add, hy, hz]
    | tmul b y => simp [h, mul_comm a b]

theorem base_invol (t : A →ₗ[K] A) (h : Function.Involutive t) :
    Function.Involutive (t.baseChange F) := by
  have he : (t.baseChange F).comp (t.baseChange F) = LinearMap.id := by
    apply ext_e
    intro x
    simp [h x]
  exact DFunLike.congr_fun he

@[local simp] theorem coord_e {ι : Type*} (b : Module.Basis ι K A) (x : A) (i : ι) :
    coord b ((embed K F A) x : (C K F A)) i = algebraMap K F (b.repr x i) := by
  simp [coord, embed, Algebra.smul_def]

theorem nonzero_coord {ι : Type*} (b : Module.Basis ι K A) {z : (C K F A)} (h : z ≠ 0) :
    ∃ i, coord b z i ≠ 0 := by
  by_contra! hn
  apply h
  apply (b.baseChange F).repr.injective
  ext i
  simpa [coord] using hn i

theorem project_coord {ι : Type*} (b : Module.Basis ι K A)
    (l : F →ₗ[K] K) (z : C K F A) (i : ι) :
    b.repr (project l z) i = l (coord b z i) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [coord]
  | tmul a x => simp [coord, mul_comm]
  | add x y hx hy => simp only [coord, map_add, Finsupp.add_apply] at hx hy ⊢; rw [hx, hy]

theorem twist_project (s t : A →ₗ[K] A) (ht : Unitary t)
    (u : (C K F A)ˣ) (hu : t.baseChange F (u : (C K F A)) = u)
    (H : ∀ x, s.baseChange F x * (u : (C K F A)) = u * t.baseChange F x)
    (l : F →ₗ[K] K) (hs : Unitary (s.baseChange F)) :
    ∃ c : F, (embed K F A) (project l (u : (C K F A))) = c • (u : (C K F A)) := by
  let w : (C K F A) := (embed K F A) (project l (u : (C K F A)))
  let d : (C K F A) := (↑u⁻¹ : (C K F A)) * w
  have huw : (u : (C K F A)) * d = w := by simp [d, ← mul_assoc]
  have htw : t.baseChange F w = w := by
    change (embed K F A) (t (project l (u : (C K F A)))) = w
    rw [← project_base, hu]
  have hw : ∀ x, s.baseChange F x * w = w * t.baseChange F x := by
    have he : (LinearMap.mul F (C K F A)).flip w ∘ₗ s.baseChange F =
        LinearMap.mul F (C K F A) w ∘ₗ t.baseChange F := by
      apply ext_e
      intro x
      have hp := congrArg (project l) (H ((embed K F A) x))
      simp only [base_e, project_left, project_right] at hp
      simpa only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.mul_apply',
        base_e, w, map_mul] using congrArg (embed K F A) hp
    exact DFunLike.congr_fun he
  have hc : ∀ x : (C K F A), d * x = x * d := by
    intro x
    obtain ⟨y, rfl⟩ := (base_invol t ht.2.2.1).surjective x
    apply u.isUnit.mul_left_cancel
    calc
      (u : (C K F A)) * (d * t.baseChange F y) = w * t.baseChange F y := by rw [← mul_assoc, huw]
      _ = s.baseChange F y * w := (hw y).symm
      _ = (u : (C K F A)) * (t.baseChange F y * d) := by rw [← huw, ← mul_assoc, H, mul_assoc]
  have htd : t.baseChange F d = d := by
    apply u.isUnit.mul_right_cancel
    have hh := base_anti t ht.2.1 (u : (C K F A)) d
    rw [huw, htw, hu] at hh
    exact hh.symm.trans (huw.symm.trans (hc (u : (C K F A))).symm)
  have hsd : s.baseChange F d = d := by
    apply u.isUnit.mul_right_cancel
    rw [H, htd, hc]
  obtain ⟨c, hc'⟩ := hs.2.2.2 d hc hsd
  refine ⟨c, ?_⟩
  change w = c • (u : C K F A)
  rw [← huw, ← hc', Algebra.smul_def, Algebra.commutes]

end OMA.P_mo_440090

open OMA.P_mo_440090

theorem OMA.solution : type_of% @OMA.S_mo_440090.main := by
  intro K F A _ _ _ _ _ ι _ _ b s hs
  classical
  let e := embed K F A
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : F) ≠ 0)
  have he : ∀ x : A, project l (e x) = x := fun x => by
    change l 1 • x = x
    rw [hl, one_smul]
  have ei : Function.Injective e := fun x y h => by simpa only [he] using congrArg (project l) h
  letI : Nontrivial (C K F A) := ei.nontrivial
  have descend (r : A →ₗ[K] A) (hr : r.baseChange F = s) : Descends s := by
    have h (x : A) : s (e x) = e (r x) := by rw [← hr]; rfl
    refine ⟨r, ⟨ei ?_, fun x y => ei ?_, fun x => ei ?_, ?_⟩, hr⟩
    · rw [← h, map_one, hs.1]
    · rw [← h, map_mul, hs.2.1, h, h, map_mul]
    · rw [← h, ← h, hs.2.2.1]
    · intro z hz hf
      have hcenter : (LinearMap.mul F (C K F A)).flip (e z) =
          LinearMap.mul F (C K F A) (e z) := by
        apply ext_e
        intro x
        simpa only [LinearMap.flip_apply, LinearMap.mul_apply', map_mul] using congrArg e (hz x).symm
      obtain ⟨c, hc⟩ := hs.2.2.2 (e z) (fun x => (DFunLike.congr_fun hcenter x).symm)
        (by rw [h, hf])
      refine ⟨l c, ?_⟩
      have hp := congrArg (project l) hc
      rw [he] at hp
      change l c • (1 : A) = z at hp
      simpa [Algebra.smul_def] using hp
  have lift_coords (z : C K F A) (hz : ∀ i, ∃ c : K, algebraMap K F c = coord b z i) :
      ∃ x : A, e x = z := by
    choose a ha using hz
    refine ⟨b.equivFun.symm a, ?_⟩
    apply (b.baseChange F).repr.injective
    ext i
    change coord b (embed K F A _) i = coord b z i
    rw [coord_e, ← ha i]
    congr 1
    exact congrFun (b.equivFun.apply_symm_apply a) i
  constructor
  · constructor
    · rintro ⟨r, _, hr⟩ i j
      exact ⟨b.repr (r (b j)) i, by rw [← hr, base_e, coord_e]⟩
    · intro h
      choose v hv using fun j => lift_coords (s (e (b j))) (fun i => h i j)
      apply descend (b.constr K v)
      apply (b.baseChange F).ext
      intro j
      rw [Module.Basis.baseChange_apply]
      simpa only [LinearMap.baseChange_tmul, Module.Basis.constr_basis, e, embed,
        Algebra.TensorProduct.includeRight_apply] using hv j
  · intro t ht u hu H
    have un : (u : C K F A) ≠ 0 := u.ne_zero
    obtain ⟨p, hp⟩ := nonzero_coord b un
    have aux : Descends s ↔ ∃ c : F, c ≠ 0 ∧ ∃ w : A, e w = c • (u : C K F A) := by
      constructor
      · rintro ⟨r, _, rfl⟩
        obtain ⟨m, hm⟩ := Module.Projective.exists_dual_eq_one K hp
        obtain ⟨c, hc⟩ := twist_project r t ht u hu H m hs
        refine ⟨c, ?_, project m (u : C K F A), hc⟩
        intro h0
        have hz := congrArg (coord b · p) hc
        rw [h0, zero_smul, coord_e] at hz
        rw [project_coord, hm, map_one] at hz
        exact (one_ne_zero : (1 : F) ≠ 0) (by simpa [coord] using hz)
      · rintro ⟨c, hc, w, hw⟩
        have huw : IsUnit (e w) := by
          rw [hw, Algebra.smul_def]
          exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap F (C K F A))).mul u.isUnit
        obtain ⟨v, hv⟩ := unit_of_embed l hl huw
        let r := (LinearMap.mul K A).flip (↑v⁻¹ : A) ∘ₗ LinearMap.mul K A (v : A) ∘ₗ t
        apply descend r
        apply ext_e
        intro x
        have hwu : s (e x) * e w = e w * t.baseChange F (e x) := by
          rw [hw, mul_smul_comm, smul_mul_assoc, H]
        have hh := congrArg (· * e (↑v⁻¹ : A)) hwu
        rw [← hv, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one, base_e] at hh
        simpa only [base_e, r, LinearMap.comp_apply, LinearMap.flip_apply,
          LinearMap.mul_apply', map_mul] using hh.symm
    constructor
    · rw [aux]
      constructor
      · rintro ⟨c, hc, w, hw⟩
        have huw : IsUnit (e w) := by
          rw [hw, Algebra.smul_def]
          exact ((isUnit_iff_ne_zero.mpr hc).map (algebraMap F (C K F A))).mul u.isUnit
        obtain ⟨v, rfl⟩ := unit_of_embed l hl huw
        exact ⟨v, Units.mk0 c hc, hw⟩
      · rintro ⟨v, c, hh⟩
        exact ⟨c, c.ne_zero, v, hh⟩
    · rw [aux]
      constructor
      · rintro ⟨c, hc, w, hw⟩
        refine ⟨p, hp, fun i => ⟨b.repr w i / b.repr w p, ?_⟩⟩
        have hcoord (j : ι) : algebraMap K F (b.repr w j) = c * coord b (u : C K F A) j := by
          have hh := congrArg (coord b · j) hw
          change coord b (embed K F A w) j = _ at hh
          rw [coord_e] at hh
          simpa [coord] using hh
        rw [map_div₀, hcoord, hcoord, mul_div_mul_left _ _ hc]
      · rintro ⟨q, hq, h⟩
        have hcoord (i : ι) : coord b ((coord b (u : C K F A) q)⁻¹ • (u : C K F A)) i =
            coord b (u : C K F A) i / coord b (u : C K F A) q := by
          simp [coord, div_eq_mul_inv, mul_comm]
        exact ⟨_, inv_ne_zero hq, lift_coords _ (fun i => by rw [hcoord]; exact h i)⟩
