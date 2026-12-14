import OMAStatements.S_mo_337937
import Mathlib
-- Credit: @pankajarm
open scoped TensorProduct

namespace OMA.X337937

open OMA.S_mo_337937

theorem congr_one' (n : ℕ) (t : TensorSquare n) :
    TensorProduct.congr (1 : Coordinates n ≃ₗ[ℝ] Coordinates n) 1 t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rfl
  | add a b ha hb => rw [map_add, ha, hb]

theorem congr_mul' (n : ℕ) (a b : Coordinates n ≃ₗ[ℝ] Coordinates n) (t : TensorSquare n) :
    TensorProduct.congr (a * b) (a * b) t = TensorProduct.congr a a (TensorProduct.congr b b t) := by
  rw [TensorProduct.congr_mul]; rfl

theorem congr_inv' (n : ℕ) (a : Coordinates n ≃ₗ[ℝ] Coordinates n) (t : TensorSquare n) :
    TensorProduct.congr a a (TensorProduct.congr a⁻¹ a⁻¹ t) = t := by
  rw [← congr_mul', mul_inv_cancel, congr_one']

/-- Compatible actions form a subgroup. -/
def compatSub {n : ℕ} {d : Fin 4 → ℕ} (e : Splitting n d) : Subgroup (Actions n d) where
  carrier := {q | Compatible e q}
  one_mem' := by
    refine ⟨rfl, fun t j => ?_⟩
    show e (TensorProduct.congr 1 1 t) j = e t j
    rw [congr_one']
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, fun t j => ?_⟩
    · show a.2 0 * b.2 0 = 1
      rw [ha.1, hb.1, mul_one]
    · show e (TensorProduct.congr (a.1 * b.1) (a.1 * b.1) t) j = a.2 j (b.2 j (e t j))
      rw [congr_mul', ha.2, hb.2]
  inv_mem' := by
    intro a ha
    refine ⟨?_, fun t j => ?_⟩
    · show (a.2 0)⁻¹ = 1
      rw [ha.1, inv_one]
    · show e (TensorProduct.congr a.1⁻¹ a.1⁻¹ t) j = (a.2 j)⁻¹ (e t j)
      apply (a.2 j).injective
      rw [← ha.2, congr_inv']
      show e t j = (a.2 j * (a.2 j)⁻¹) (e t j)
      rw [mul_inv_cancel]; rfl

/-- Intertwined actions form a subgroup. -/
def interSub {n : ℕ} {d : Fin 4 → ℕ} (u : Coordinates n ≃ₗ[ℝ] Coordinates (d 1)) :
    Subgroup (Actions n d) where
  carrier := {q | Intertwines u q}
  one_mem' := fun x => rfl
  mul_mem' := by
    intro a b ha hb x
    show u (a.1 (b.1 x)) = a.2 1 (b.2 1 (u x))
    rw [ha, hb]
  inv_mem' := by
    intro a ha x
    show u (a.1⁻¹ x) = (a.2 1)⁻¹ (u x)
    apply (a.2 1).injective
    rw [← ha]
    show u ((a.1 * a.1⁻¹) x) = (a.2 1 * (a.2 1)⁻¹) (u x)
    rw [mul_inv_cancel, mul_inv_cancel]; rfl

theorem exists_functional {M : Type} [AddCommGroup M] [Module ℝ M] (U : Submodule ℝ M)
    (hU : U ≠ ⊤) : ∃ ℓ : M →ₗ[ℝ] ℝ, ℓ ≠ 0 ∧ ∀ x ∈ U, ℓ x = 0 := by
  obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hU)
    inferInstance
  refine ⟨f, hf, fun x hx => ?_⟩
  have : f x ∈ U.map f := Submodule.mem_map_of_mem hx
  rw [hf'] at this
  exact (Submodule.mem_bot ℝ).1 this

theorem irr_of_orbit {ι M : Type} [AddCommGroup M] [Module ℝ M] (f : ι → M ≃ₗ[ℝ] M)
    (H : Type) (g : H → M ≃ₗ[ℝ] M) (hsub : ∀ i, ∃ h, g h = f i) (ho : OrbitTest f) :
    IrreducibleFamily g := by
  intro U hU
  by_contra hc
  push Not at hc
  obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc.1
  obtain ⟨ℓ, hℓ, hℓU⟩ := exists_functional U hc.2
  obtain ⟨i, hi⟩ := ho x hx0 ℓ hℓ
  obtain ⟨h, hh⟩ := hsub i
  rw [← hh] at hi
  exact hi (hℓU _ (hU h x hxU))

theorem MtoR (n : ℕ) (d : Fin 4 → ℕ) (self : Bool) : MatrixTest n d self → Realizes n d self := by
  rintro ⟨hn, hd0, hd, e, k, p, -, hpar, hcomp, horb, horbσ, hu⟩
  let H : Subgroup (Actions n d) := Subgroup.closure (Set.range p)
  have hHc : H ≤ compatSub e := (Subgroup.closure_le _).2 (by
    rintro _ ⟨i, rfl⟩; exact hcomp i)
  have hpH : ∀ i, p i ∈ H := fun i => Subgroup.subset_closure ⟨i, rfl⟩
  let ρ : H →* (Coordinates n ≃ₗ[ℝ] Coordinates n) := (MonoidHom.fst _ _).comp H.subtype
  let σ : (j : Fin 4) → H →* (Coordinates (d j) ≃ₗ[ℝ] Coordinates (d j)) := fun j =>
    ((Pi.evalMonoidHom _ j).comp (MonoidHom.snd _ _)).comp H.subtype
  refine ⟨H, inferInstance, ρ, hn, hd0, hd, σ, e, ?_, hpar, fun h => hHc h.2, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro h hh
    have hh1 : (h : Actions n d).1 = 1 := hh
    have hc : Compatible e (h : Actions n d) := hHc h.2
    apply Subtype.ext
    apply Prod.ext hh1
    funext j
    apply LinearEquiv.ext
    intro v
    obtain ⟨t, ht⟩ := e.surjective (Pi.single j v)
    have := hc.2 t j
    rw [hh1, congr_one', ht, Pi.single_eq_same] at this
    exact this.symm
  · exact irr_of_orbit _ H ρ (fun i => ⟨⟨p i, hpH i⟩, rfl⟩) horb
  · intro j
    exact irr_of_orbit _ H (σ j) (fun i => ⟨⟨p i, hpH i⟩, rfl⟩) (horbσ j)
  · intro hs
    obtain ⟨u, hu⟩ := hu hs
    refine ⟨u, fun h => ?_⟩
    have : H ≤ interSub u := (Subgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; exact hu i)
    exact this h.2

theorem orbit_of_irr {G M : Type} [Group G] [AddCommGroup M] [Module ℝ M]
    (f : G →* (M ≃ₗ[ℝ] M)) (hirr : IrreducibleFamily f) (x : M) (hx : x ≠ 0)
    (ℓ : M →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hall : ∀ g, ℓ (f g x) = 0) : False := by
  let U : Submodule ℝ M := ⨅ g : G, LinearMap.ker (ℓ.comp (f g).toLinearMap)
  have hmem : ∀ y, y ∈ U ↔ ∀ g, ℓ (f g y) = 0 := by
    intro y
    simp [U, Submodule.mem_iInf]
  have hinv : ∀ (h : G) y, y ∈ U → f h y ∈ U := by
    intro h y hy
    rw [hmem] at hy ⊢
    intro g
    rw [← LinearEquiv.mul_apply, ← map_mul]
    exact hy _
  rcases hirr U hinv with hU | hU
  · have : x ∈ U := (hmem x).2 hall
    rw [hU] at this
    exact hx ((Submodule.mem_bot ℝ).1 this)
  · apply hℓ
    ext y
    have : y ∈ U := by rw [hU]; trivial
    have := (hmem y).1 this 1
    simpa using this

theorem RtoM (n : ℕ) (d : Fin 4 → ℕ) (self : Bool) : Realizes n d self → MatrixTest n d self := by
  rintro ⟨G, _, ρ, hn, hd0, hd, σ, e, hinj, hpar, hcomp, hirr, hirrσ, hu⟩
  let φ : G → Endomorphisms n d := fun g => ((ρ g).toLinearMap, fun j => (σ j g).toLinearMap)
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent ℝ (Set.range φ)
  have hbfin : b.Finite := hbli.setFinite
  letI : Fintype b := hbfin.fintype
  let eqv : Fin (Fintype.card b) ≃ b := (Fintype.equivFin b).symm
  let gi : Fin (Fintype.card b) → G := fun i => (hbsub (eqv i).2).choose
  have hgi : ∀ i, φ (gi i) = eqv i := fun i => (hbsub (eqv i).2).choose_spec
  have hspan : ∀ Λ : Endomorphisms n d →ₗ[ℝ] ℝ, (∀ i, Λ (φ (gi i)) = 0) → ∀ g, Λ (φ g) = 0 := by
    intro Λ hΛ g
    have hb : b ⊆ (LinearMap.ker Λ : Set _) := by
      intro v hv
      have := hΛ (eqv.symm ⟨v, hv⟩)
      rw [hgi, Equiv.apply_symm_apply] at this
      exact this
    have h1 : Submodule.span ℝ b ≤ LinearMap.ker Λ := Submodule.span_le.2 hb
    rw [hbspan] at h1
    exact h1 (Submodule.subset_span ⟨g, rfl⟩)
  refine ⟨hn, hd0, hd, e, Fintype.card b, fun i => (ρ (gi i), fun j => σ j (gi i)),
    hbli.fintype_card_le_finrank, hpar, fun i => hcomp (gi i), ?_, ?_, ?_⟩
  · intro x hx ℓ hℓ
    by_contra hc
    push Not at hc
    let Λ : Endomorphisms n d →ₗ[ℝ] ℝ :=
      { toFun := fun P => ℓ (P.1 x)
        map_add' := by intro P Q; simp
        map_smul' := by intro c P; simp }
    exact orbit_of_irr ρ hirr x hx ℓ hℓ (fun g => hspan Λ hc g)
  · intro j x hx ℓ hℓ
    by_contra hc
    push Not at hc
    let Λ : Endomorphisms n d →ₗ[ℝ] ℝ :=
      { toFun := fun P => ℓ (P.2 j x)
        map_add' := by intro P Q; simp
        map_smul' := by intro c P; simp }
    exact orbit_of_irr (σ j) (hirrσ j) x hx ℓ hℓ (fun g => hspan Λ hc g)
  · intro hs
    obtain ⟨u, hu⟩ := hu hs
    exact ⟨u, fun i => hu (gi i)⟩

theorem partB (d : Fin 4 → ℕ) (self : Bool) : ¬ Realizes 1 d self := by
  rintro ⟨G, _, ρ, -, -, hd, σ, e, -⟩
  have h1 := e.finrank_eq
  have h2 : Module.finrank ℝ (Blocks d) = ∑ j, d j := by
    rw [Module.finrank_pi_fintype]
    simp
  have h3 : Module.finrank ℝ (TensorSquare 1) = 1 := by
    rw [Module.finrank_tensorProduct]
    simp
  rw [h2, h3, Fin.sum_univ_four] at h1
  have := hd 0
  have := hd 1
  have := hd 2
  have := hd 3
  omega

theorem partE (G : Type) [Group G] (n : ℕ) (d : Fin 4 → ℕ)
    (ρ : G →* Coordinates n ≃ₗ[ℝ] Coordinates n) (h : RealizesOn (d := d) ρ true)
    (z : G) (hz : ∀ g : G, z * g = g * z) (hzz : z * z = 1) : z = 1 := by
  obtain ⟨hn, -, -, σ, e, hinj, -, hcomp, hirr, -, hu⟩ := h
  obtain ⟨u, hu⟩ := hu rfl
  let U : Submodule ℝ (Coordinates n) := LinearMap.ker ((ρ z).toLinearMap - LinearMap.id)
  have hmem : ∀ x, x ∈ U ↔ ρ z x = x := by
    intro x
    simp [U, sub_eq_zero]
  have hzz' : ∀ x, ρ z (ρ z x) = x := by
    intro x
    rw [← LinearEquiv.mul_apply, ← map_mul, hzz, map_one]; rfl
  have hinv : ∀ g x, x ∈ U → ρ g x ∈ U := by
    intro g x hx
    rw [hmem] at hx ⊢
    rw [← LinearEquiv.mul_apply, ← map_mul, hz, map_mul, LinearEquiv.mul_apply, hx]
  rcases hirr U hinv with hU | hU
  · exfalso
    have hneg : ∀ x, ρ z x = -x := by
      intro x
      have hm : x + ρ z x ∈ U := by
        rw [hmem, map_add, hzz', add_comm]
      rw [hU] at hm
      have := (Submodule.mem_bot ℝ).1 hm
      exact eq_neg_of_add_eq_zero_right this
    have hcong : ∀ t, TensorProduct.congr (ρ z) (ρ z) t = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        rw [TensorProduct.congr_tmul, hneg, hneg, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
          neg_neg]
      | add a b ha hb => rw [map_add, ha, hb]
    have hσ : ∀ v, σ 1 z v = v := by
      intro v
      obtain ⟨t, ht⟩ := e.surjective (Pi.single 1 v)
      have := (hcomp z).2 t 1
      rw [hcong, ht, Pi.single_eq_same] at this
      exact this.symm
    let x : Coordinates n := Pi.single ⟨0, hn⟩ 1
    have h1 : u (ρ z x) = σ 1 z (u x) := hu z x
    rw [hσ, hneg, map_neg] at h1
    have h2 : u x = 0 := by
      have : (2 : ℝ) • u x = 0 := by rw [two_smul]; nth_rewrite 1 [← h1]; simp
      exact (smul_eq_zero.1 this).resolve_left (by norm_num)
    have h3 : x = 0 := u.injective (by rw [h2, map_zero])
    have := congrFun h3 ⟨0, hn⟩
    simp [x] at this
  · apply hinj
    rw [map_one]
    ext x : 1
    have : x ∈ U := by rw [hU]; trivial
    exact (hmem x).1 this

def sv : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem cyc_apply (w : Coordinates 3) (i : Fin 3) : tetraCycle w i = w (i + 1) := by
  fin_cases i <;> rfl

theorem cyc_inv_apply (w : Coordinates 3) (i : Fin 3) : tetraCycle⁻¹ w i = w (i + 2) := by
  fin_cases i <;> rfl

theorem flip_apply (w : Coordinates 3) (i : Fin 3) : tetraFlip w i = sv 1 i * w i := by
  fin_cases i <;> simp [tetraFlip, sv]

theorem flip_inv_apply (w : Coordinates 3) (i : Fin 3) : tetraFlip⁻¹ w i = sv 1 i * w i := by
  fin_cases i <;> simp [tetraFlip, sv]

theorem sv_shift1 (a : Fin 4) : ∃ a' : Fin 4, ∀ i : Fin 3, sv a (i + 1) = sv a' i := by
  fin_cases a
  · exact ⟨0, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨3, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨1, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨2, fun i => by fin_cases i <;> simp [sv]⟩

theorem sv_shift2 (a : Fin 4) : ∃ a' : Fin 4, ∀ i : Fin 3, sv a (i + 2) = sv a' i := by
  fin_cases a
  · exact ⟨0, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨2, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨3, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨1, fun i => by fin_cases i <;> simp [sv]⟩

theorem sv_flip (a : Fin 4) : ∃ a' : Fin 4, ∀ i : Fin 3, sv 1 i * sv a i = sv a' i := by
  fin_cases a
  · exact ⟨1, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨0, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨3, fun i => by fin_cases i <;> simp [sv]⟩
  · exact ⟨2, fun i => by fin_cases i <;> simp [sv]⟩

def IsMono (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) : Prop :=
  ∃ a : Fin 4, ∃ k : Fin 3, ∀ w i, g w i = sv a i * w (i + k)

theorem mono_cyc (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (hg : IsMono g) :
    IsMono (tetraCycle * g) := by
  obtain ⟨a, k, h⟩ := hg
  obtain ⟨a', ha'⟩ := sv_shift1 a
  refine ⟨a', k + 1, fun w i => ?_⟩
  rw [LinearEquiv.mul_apply, cyc_apply, h, ha']
  congr 2
  abel

theorem mono_cyc_inv (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (hg : IsMono g) :
    IsMono (tetraCycle⁻¹ * g) := by
  obtain ⟨a, k, h⟩ := hg
  obtain ⟨a', ha'⟩ := sv_shift2 a
  refine ⟨a', k + 2, fun w i => ?_⟩
  rw [LinearEquiv.mul_apply, cyc_inv_apply, h, ha']
  congr 2
  abel

theorem mono_flip (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (hg : IsMono g) :
    IsMono (tetraFlip * g) := by
  obtain ⟨a, k, h⟩ := hg
  obtain ⟨a', ha'⟩ := sv_flip a
  refine ⟨a', k, fun w i => ?_⟩
  rw [LinearEquiv.mul_apply, flip_apply, h, ← mul_assoc, ha']

theorem mono_flip_inv (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (hg : IsMono g) :
    IsMono (tetraFlip⁻¹ * g) := by
  obtain ⟨a, k, h⟩ := hg
  obtain ⟨a', ha'⟩ := sv_flip a
  refine ⟨a', k, fun w i => ?_⟩
  rw [LinearEquiv.mul_apply, flip_inv_apply, h, ← mul_assoc, ha']

theorem mono_of_mem (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (hg : g ∈ tetrahedralGroup) :
    IsMono g := by
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, fun w i => by simp [sv]; fin_cases i <;> simp⟩
  | mul_left x hx y hy ih =>
    rcases hx with rfl | rfl
    · exact mono_cyc _ ih
    · exact mono_flip _ ih
  | inv_mul_cancel x hx y hy ih =>
    rcases hx with rfl | rfl
    · exact mono_cyc_inv _ ih
    · exact mono_flip_inv _ ih

theorem partD : Nat.card tetrahedralGroup ≤ 12 := by
  classical
  have hm : ∀ g : tetrahedralGroup, IsMono g := fun g => mono_of_mem g g.2
  let f : tetrahedralGroup → Fin 4 × Fin 3 := fun g => ((hm g).choose, (hm g).choose_spec.choose)
  have hf : Function.Injective f := by
    intro g h hgh
    have h1 := (hm g).choose_spec.choose_spec
    have h2 := (hm h).choose_spec.choose_spec
    simp only [f, Prod.mk.injEq] at hgh
    obtain ⟨ha, hk⟩ := hgh
    apply Subtype.ext
    apply LinearEquiv.ext
    intro w
    funext i
    rw [h1, h2]
    exact congrArg₂ (fun a k => sv a i * w (i + k)) ha hk
  have := Nat.card_le_card_of_injective f hf
  simpa using this

theorem dims_le (j : Fin 4) : tetraDims j ≤ 3 := by fin_cases j <;> simp [tetraDims]

def bv (j : Fin 4) (i : Fin 3) (x y : Coordinates 3) : ℝ :=
  ![![x 0 * y 0 + x 1 * y 1 + x 2 * y 2, 0, 0],
    ![x 1 * y 2 + x 2 * y 1, x 2 * y 0 + x 0 * y 2, x 0 * y 1 + x 1 * y 0],
    ![x 0 * y 0 - x 1 * y 1, x 1 * y 1 - x 2 * y 2, 0],
    ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]] j i

def Bf (x y : Coordinates 3) : Blocks tetraDims :=
  fun j i => bv j (Fin.castLE (dims_le j) i) x y

theorem bv_add_left (j i) (x x' y : Coordinates 3) : bv j i (x + x') y = bv j i x y + bv j i x' y := by
  fin_cases j <;> fin_cases i <;> simp [bv] <;> ring
theorem bv_add_right (j i) (x y y' : Coordinates 3) : bv j i x (y + y') = bv j i x y + bv j i x y' := by
  fin_cases j <;> fin_cases i <;> simp [bv] <;> ring
theorem bv_smul_left (j i) (c : ℝ) (x y : Coordinates 3) : bv j i (c • x) y = c * bv j i x y := by
  fin_cases j <;> fin_cases i <;> simp [bv] <;> ring
theorem bv_smul_right (j i) (c : ℝ) (x y : Coordinates 3) : bv j i x (c • y) = c * bv j i x y := by
  fin_cases j <;> fin_cases i <;> simp [bv] <;> ring

def Bl : Coordinates 3 →ₗ[ℝ] Coordinates 3 →ₗ[ℝ] Blocks tetraDims :=
  LinearMap.mk₂ ℝ Bf
    (fun x x' y => by funext j i; simp [Bf, bv_add_left])
    (fun c x y => by funext j i; simp [Bf, bv_smul_left])
    (fun x y y' => by funext j i; simp [Bf, bv_add_right])
    (fun c x y => by funext j i; simp [Bf, bv_smul_right])

def ef : TensorSquare 3 →ₗ[ℝ] Blocks tetraDims := TensorProduct.lift Bl

theorem ef_tmul (x y : Coordinates 3) : ef (x ⊗ₜ y) = Bf x y := rfl

def E3 (a b : Fin 3) : TensorSquare 3 := (Pi.single a (1 : ℝ) : Coordinates 3) ⊗ₜ (Pi.single b (1 : ℝ) : Coordinates 3)

noncomputable def pre (X : Blocks tetraDims) : TensorSquare 3 :=
  (X 0 ⟨0, by decide⟩ / 3) • (E3 0 0 + E3 1 1 + E3 2 2)
  + (X 1 ⟨0, by decide⟩ / 2) • (E3 1 2 + E3 2 1) + (X 1 ⟨1, by decide⟩ / 2) • (E3 2 0 + E3 0 2)
  + (X 1 ⟨2, by decide⟩ / 2) • (E3 0 1 + E3 1 0)
  + ((2 * X 2 ⟨0, by decide⟩ + X 2 ⟨1, by decide⟩) / 3) • E3 0 0
  + ((X 2 ⟨1, by decide⟩ - X 2 ⟨0, by decide⟩) / 3) • E3 1 1
  + ((-X 2 ⟨0, by decide⟩ - 2 * X 2 ⟨1, by decide⟩) / 3) • E3 2 2
  + (X 3 ⟨0, by decide⟩ / 2) • (E3 1 2 - E3 2 1) + (X 3 ⟨1, by decide⟩ / 2) • (E3 2 0 - E3 0 2)
  + (X 3 ⟨2, by decide⟩ / 2) • (E3 0 1 - E3 1 0)

theorem ef_pre (X : Blocks tetraDims) : ef (pre X) = X := by
  funext j i
  fin_cases j <;> fin_cases i <;>
    simp only [pre, E3, map_add, map_sub, map_smul, ef_tmul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> simp [Bf, bv, Pi.single_apply] <;> ring

theorem fr_ts : Module.finrank ℝ (TensorSquare 3) = Module.finrank ℝ (Blocks tetraDims) := by
  have h2 : Module.finrank ℝ (Blocks tetraDims) = ∑ j, tetraDims j := by
    rw [Module.finrank_pi_fintype]
    simp
  have h3 : Module.finrank ℝ (TensorSquare 3) = 9 := by
    rw [Module.finrank_tensorProduct]
    simp
  rw [h2, h3, Fin.sum_univ_four]
  rfl

theorem ef_surj : Function.Surjective ef := fun X => ⟨pre X, ef_pre X⟩

noncomputable def eT : Splitting 3 tetraDims :=
  LinearEquiv.ofBijective ef
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank fr_ts).2 ef_surj, ef_surj⟩

theorem eT_apply (t : TensorSquare 3) : eT t = ef t := rfl

theorem parity : HasParity eT := by
  intro t j
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add, Pi.add_apply]
    split_ifs <;> abel
  | tmul x y =>
    rw [TensorProduct.comm_tmul, eT_apply, eT_apply, ef_tmul, ef_tmul]
    split_ifs with h
    · subst h
      funext i
      rw [Pi.neg_apply]
      fin_cases i <;> simp [Bf, bv] <;> ring
    · funext i
      fin_cases j <;> fin_cases i <;> simp_all [Bf, bv] <;> ring

def m0 : Module.End ℝ (Coordinates 1) := Matrix.mulVecLin !![(1 : ℝ)]

def m2C : Module.End ℝ (Coordinates 2) := Matrix.mulVecLin !![0, 1; -1, -1]

def m2F : Module.End ℝ (Coordinates 2) := Matrix.mulVecLin !![1, 0; 0, 1]

theorem eqvC0 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraCycle tetraCycle t) 0 = m0 (ef t 0) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 1 => bv 0 (Fin.castLE (by norm_num) i) (tetraCycle x) (tetraCycle y)) = m0 (fun i : Fin 1 => bv 0 (Fin.castLE (by norm_num) i) x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem eqvC1 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraCycle tetraCycle t) 1 = tetraCycle (ef t 1) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 3 => bv 1 i (tetraCycle x) (tetraCycle y)) = tetraCycle (fun i : Fin 3 => bv 1 i x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem eqvC2 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraCycle tetraCycle t) 2 = m2C (ef t 2) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 2 => bv 2 (Fin.castLE (by norm_num) i) (tetraCycle x) (tetraCycle y)) = m2C (fun i : Fin 2 => bv 2 (Fin.castLE (by norm_num) i) x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem eqvC3 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraCycle tetraCycle t) 3 = tetraCycle (ef t 3) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 3 => bv 3 i (tetraCycle x) (tetraCycle y)) = tetraCycle (fun i : Fin 3 => bv 3 i x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem eqvF0 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraFlip tetraFlip t) 0 = m0 (ef t 0) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 1 => bv 0 (Fin.castLE (by norm_num) i) (tetraFlip x) (tetraFlip y)) = m0 (fun i : Fin 1 => bv 0 (Fin.castLE (by norm_num) i) x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem eqvF1 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraFlip tetraFlip t) 1 = tetraFlip (ef t 1) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 3 => bv 1 i (tetraFlip x) (tetraFlip y)) = tetraFlip (fun i : Fin 3 => bv 1 i x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem eqvF2 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraFlip tetraFlip t) 2 = m2F (ef t 2) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 2 => bv 2 (Fin.castLE (by norm_num) i) (tetraFlip x) (tetraFlip y)) = m2F (fun i : Fin 2 => bv 2 (Fin.castLE (by norm_num) i) x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

theorem eqvF3 (t : TensorSquare 3) :
    ef (TensorProduct.congr tetraFlip tetraFlip t) 3 = tetraFlip (ef t 3) := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]; exact (map_zero _).symm
  | add a b ha hb =>
    rw [map_add, map_add, Pi.add_apply, ha, hb, map_add ef, Pi.add_apply]
    exact (map_add _ _ _).symm
  | tmul x y =>
    rw [TensorProduct.congr_tmul, ef_tmul, ef_tmul]
    show (fun i : Fin 3 => bv 3 i (tetraFlip x) (tetraFlip y)) = tetraFlip (fun i : Fin 3 => bv 3 i x y)
    funext i
    fin_cases i <;> simp [bv, tetraCycle, tetraFlip, m0, m2C, m2F, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

noncomputable def Phi (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) :
    Blocks tetraDims ≃ₗ[ℝ] Blocks tetraDims :=
  eT.symm.trans ((TensorProduct.congr g g).trans eT)

theorem Phi_apply (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (X : Blocks tetraDims) :
    Phi g X = eT (TensorProduct.congr g g (eT.symm X)) := rfl

theorem Phi_mul (g h : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (X : Blocks tetraDims) :
    Phi (g * h) X = Phi g (Phi h X) := by
  rw [Phi_apply, Phi_apply, Phi_apply, congr_mul', LinearEquiv.symm_apply_apply]

theorem Phi_one (X : Blocks tetraDims) : Phi 1 X = X := by
  rw [Phi_apply, congr_one', LinearEquiv.apply_symm_apply]

theorem Phi_val (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (j : Fin 4)
    (m : Module.End ℝ (Coordinates (tetraDims j)))
    (hm : ∀ t, ef (TensorProduct.congr g g t) j = m (ef t j)) (X : Blocks tetraDims) :
    Phi g X j = m (X j) := by
  rw [Phi_apply, eT_apply, hm, ← eT_apply, LinearEquiv.apply_symm_apply]

def BD (A : Blocks tetraDims → Blocks tetraDims) : Prop :=
  ∀ j, ∃ m : Module.End ℝ (Coordinates (tetraDims j)), ∀ X, A X j = m (X j)

theorem BD_mul (g h : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (hg : BD (Phi g)) (hh : BD (Phi h)) :
    BD (Phi (g * h)) := by
  intro j
  obtain ⟨m, hm⟩ := hg j
  obtain ⟨m', hm'⟩ := hh j
  exact ⟨m * m', fun X => by rw [Phi_mul, hm, hm']; rfl⟩

theorem BD_one : BD (Phi 1) := fun j => ⟨1, fun X => by rw [Phi_one]; rfl⟩

theorem BD_C : BD (Phi tetraCycle) := by
  intro j
  fin_cases j
  · exact ⟨_, Phi_val _ _ _ eqvC0⟩
  · exact ⟨_, Phi_val _ _ _ eqvC1⟩
  · exact ⟨_, Phi_val _ _ _ eqvC2⟩
  · exact ⟨_, Phi_val _ _ _ eqvC3⟩

theorem BD_F : BD (Phi tetraFlip) := by
  intro j
  fin_cases j
  · exact ⟨_, Phi_val _ _ _ eqvF0⟩
  · exact ⟨_, Phi_val _ _ _ eqvF1⟩
  · exact ⟨_, Phi_val _ _ _ eqvF2⟩
  · exact ⟨_, Phi_val _ _ _ eqvF3⟩

theorem cyc_inv_eq : tetraCycle⁻¹ = tetraCycle * tetraCycle := by
  rw [inv_eq_iff_mul_eq_one]
  apply LinearEquiv.ext
  intro x
  funext i
  fin_cases i <;> rfl

theorem flip_inv_eq : tetraFlip⁻¹ = tetraFlip := by
  rw [inv_eq_iff_mul_eq_one]
  apply LinearEquiv.ext
  intro x
  funext i
  fin_cases i <;> simp [tetraFlip]

def Ksub : Subgroup (Coordinates 3 ≃ₗ[ℝ] Coordinates 3) where
  carrier := {g | BD (Phi g) ∧ BD (Phi g⁻¹)}
  one_mem' := ⟨BD_one, by rw [inv_one]; exact BD_one⟩
  mul_mem' := fun ha hb => ⟨BD_mul _ _ ha.1 hb.1, by rw [mul_inv_rev]; exact BD_mul _ _ hb.2 ha.2⟩
  inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem T_le_K : tetrahedralGroup ≤ Ksub := by
  apply (Subgroup.closure_le _).2
  intro g hg
  rcases hg with rfl | rfl
  · exact ⟨BD_C, by rw [cyc_inv_eq]; exact BD_mul _ _ BD_C BD_C⟩
  · exact ⟨BD_F, by rw [flip_inv_eq]; exact BD_F⟩

theorem single_BD (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) (hg : BD (Phi g)) (j : Fin 4)
    (v : Coordinates (tetraDims j)) :
    Phi g (Pi.single j v) = Pi.single j (Phi g (Pi.single j v) j) := by
  funext k
  by_cases hk : k = j
  · subst hk
    rw [Pi.single_eq_same]
  · obtain ⟨m, hm⟩ := hg k
    rw [hm, Pi.single_eq_of_ne hk, Pi.single_eq_of_ne hk, map_zero]

noncomputable def sigK (j : Fin 4) (g : Ksub) :
    Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j) where
  toFun v := Phi g (Pi.single j v) j
  invFun v := Phi (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3)⁻¹ (Pi.single j v) j
  map_add' v w := by
    simp only [Pi.single_add, map_add, Pi.add_apply]
  map_smul' c v := by
    simp only [Pi.single_smul, map_smul, Pi.smul_apply, RingHom.id_apply]
  left_inv v := by
    simp only
    rw [← single_BD _ g.2.1, ← Phi_mul, inv_mul_cancel, Phi_one, Pi.single_eq_same]
  right_inv v := by
    simp only
    rw [← single_BD _ g.2.2, ← Phi_mul, mul_inv_cancel, Phi_one, Pi.single_eq_same]

theorem sigK_apply (j : Fin 4) (g : Ksub) (v : Coordinates (tetraDims j)) :
    sigK j g v = Phi g (Pi.single j v) j := rfl

noncomputable def sigH (j : Fin 4) :
    Ksub →* (Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j)) where
  toFun := sigK j
  map_one' := by
    apply LinearEquiv.ext
    intro v
    rw [sigK_apply]
    show Phi 1 (Pi.single j v) j = v
    rw [Phi_one, Pi.single_eq_same]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro v
    rw [LinearEquiv.mul_apply, sigK_apply, sigK_apply, sigK_apply]
    show Phi ((g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) * h) (Pi.single j v) j = _
    rw [Phi_mul, ← single_BD _ h.2.1]

noncomputable def sigT (j : Fin 4) :
    tetrahedralGroup →* (Coordinates (tetraDims j) ≃ₗ[ℝ] Coordinates (tetraDims j)) :=
  (sigH j).comp (Subgroup.inclusion T_le_K)

theorem sigT_apply (j : Fin 4) (g : tetrahedralGroup) (v : Coordinates (tetraDims j)) :
    sigT j g v = Phi g (Pi.single j v) j := rfl

theorem C_mem : tetraCycle ∈ tetrahedralGroup := Subgroup.subset_closure (Set.mem_insert _ _)
theorem F_mem : tetraFlip ∈ tetrahedralGroup :=
  Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)

theorem m0_apply (v : Coordinates 1) : m0 v = v := by
  funext i; fin_cases i; simp [m0, Matrix.mulVec, dotProduct]

theorem m2F_apply (v : Coordinates 2) : m2F v = v := by
  funext i; fin_cases i <;> simp [m2F, Matrix.mulVec, dotProduct]

theorem gen_dense : Subgroup.closure
    (((↑) : tetrahedralGroup → (Coordinates 3 ≃ₗ[ℝ] Coordinates 3)) ⁻¹'
      ({tetraCycle, tetraFlip} : Set _)) = ⊤ :=
  Subgroup.closure_closure_coe_preimage

theorem sigT0 : sigT 0 = 1 := by
  apply MonoidHom.eq_of_eqOn_dense gen_dense
  rintro ⟨g, hg⟩ hs
  rcases hs with h | h
  · simp only at h
    subst h
    apply LinearEquiv.ext
    intro v
    rw [sigT_apply, Phi_val _ _ _ eqvC0, Pi.single_eq_same]
    exact m0_apply v
  · simp only [Set.mem_singleton_iff] at h
    subst h
    apply LinearEquiv.ext
    intro v
    rw [sigT_apply, Phi_val _ _ _ eqvF0, Pi.single_eq_same]
    exact m0_apply v

theorem sigT1 (g : tetrahedralGroup) (v : Coordinates 3) :
    sigT 1 g v = (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) v := by
  have : sigT 1 = (tetrahedralGroup.subtype :
      tetrahedralGroup →* (Coordinates (tetraDims 1) ≃ₗ[ℝ] Coordinates (tetraDims 1))) := by
    apply MonoidHom.eq_of_eqOn_dense gen_dense
    rintro ⟨g, hg⟩ hs
    rcases hs with h | h
    · simp only at h
      subst h
      apply LinearEquiv.ext
      intro v
      rw [sigT_apply, Phi_val _ _ _ eqvC1, Pi.single_eq_same]
      rfl
    · simp only [Set.mem_singleton_iff] at h
      subst h
      apply LinearEquiv.ext
      intro v
      rw [sigT_apply, Phi_val _ _ _ eqvF1, Pi.single_eq_same]
      rfl
  rw [this]
  rfl

theorem sigT3 (g : tetrahedralGroup) (v : Coordinates 3) :
    sigT 3 g v = (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) v := by
  have : sigT 3 = (tetrahedralGroup.subtype :
      tetrahedralGroup →* (Coordinates (tetraDims 3) ≃ₗ[ℝ] Coordinates (tetraDims 3))) := by
    apply MonoidHom.eq_of_eqOn_dense gen_dense
    rintro ⟨g, hg⟩ hs
    rcases hs with h | h
    · simp only at h
      subst h
      apply LinearEquiv.ext
      intro v
      rw [sigT_apply, Phi_val _ _ _ eqvC3, Pi.single_eq_same]
      rfl
    · simp only [Set.mem_singleton_iff] at h
      subst h
      apply LinearEquiv.ext
      intro v
      rw [sigT_apply, Phi_val _ _ _ eqvF3, Pi.single_eq_same]
      rfl
  rw [this]
  rfl

theorem sigT2C (v : Coordinates (tetraDims 2)) : sigT 2 ⟨tetraCycle, C_mem⟩ v = m2C v := by
  rw [sigT_apply, Phi_val _ _ _ eqvC2, Pi.single_eq_same]
  rfl

theorem compat (g : tetrahedralGroup) :
    Compatible eT ((g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3), fun j => sigT j g) := by
  refine ⟨?_, fun t j => ?_⟩
  · show sigT 0 g = 1
    rw [sigT0]; rfl
  · show eT (TensorProduct.congr (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) g t) j = sigT j g (eT t j)
    have hK : BD (Phi g) := (T_le_K g.2).1
    obtain ⟨m, hm⟩ := hK j
    rw [sigT_apply, hm, Pi.single_eq_same, ← hm]
    rw [Phi_apply, LinearEquiv.symm_apply_apply]

theorem irr1 (U : Submodule ℝ (Coordinates 1)) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have h0 : x 0 ≠ 0 := by
      intro h0; apply hx0; funext i; fin_cases i; exact h0
    rw [Submodule.eq_top_iff']
    intro v
    have : v = (v 0 / x 0) • x := by
      funext i; fin_cases i; simp; field_simp
    rw [this]
    exact U.smul_mem _ hx

theorem irr2 (U : Submodule ℝ (Coordinates 2)) (hU : ∀ x ∈ U, m2C x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    have hy := hU x hx
    have hyv : m2C x = ![x 1, -x 0 - x 1] := by
      funext i; fin_cases i <;> simp [m2C, Matrix.mulVec, dotProduct] <;> ring
    rw [hyv] at hy
    have hdet : x 0 * x 0 + x 0 * x 1 + x 1 * x 1 ≠ 0 := by
      intro hd
      apply hx0
      have h1 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 + 2 * x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      have h2 : x 1 = 0 := by nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0), sq_nonneg (x 1)]
      funext i; fin_cases i
      · exact h1
      · exact h2
    rw [Submodule.eq_top_iff']
    intro v
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = x 0 * x 0 + x 0 * x 1 + x 1 * x 1 := ⟨_, rfl⟩
    rw [← hD] at hdet
    have : v = ((v 0 * (x 0 + x 1) + v 1 * x 1) / D) • x
        + ((x 1 * v 0 - x 0 * v 1) / D) • (![x 1, -x 0 - x 1] : Coordinates 2) := by
      funext i
      fin_cases i
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp
        field_simp
        rw [hD]; ring
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp
        field_simp
        rw [hD]; ring
    rw [this]
    exact U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hy)

theorem irr3 (U : Submodule ℝ (Coordinates 3)) (hC : ∀ x ∈ U, tetraCycle x ∈ U)
    (hF : ∀ x ∈ U, tetraFlip x ∈ U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  · right
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    let e0 : Coordinates 3 := Pi.single 0 1
    have key : ∀ y ∈ U, (y 0) • e0 ∈ U := by
      intro y hy
      have : (1 / 2 : ℝ) • (y + tetraFlip y) ∈ U := U.smul_mem _ (U.add_mem hy (hF y hy))
      convert this using 1
      funext i; fin_cases i <;> simp [tetraFlip, e0, Matrix.vecHead, Matrix.vecTail] <;> ring
    have e0U : e0 ∈ U := by
      have hi : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
        by_contra hc
        push Not at hc
        apply hx0
        funext i
        fin_cases i
        · exact hc.1
        · exact hc.2.1
        · exact hc.2.2
      have h0 := key x hx
      have h1 := key (tetraCycle x) (hC x hx)
      have h2 := key (tetraCycle (tetraCycle x)) (hC _ (hC x hx))
      have e1 : tetraCycle x 0 = x 1 := rfl
      have e2 : tetraCycle (tetraCycle x) 0 = x 2 := rfl
      rw [e1] at h1
      rw [e2] at h2
      rcases hi with hi | hi | hi
      · have := U.smul_mem (x 0)⁻¹ h0
        rwa [inv_smul_smul₀ hi] at this
      · have := U.smul_mem (x 1)⁻¹ h1
        rwa [inv_smul_smul₀ hi] at this
      · have := U.smul_mem (x 2)⁻¹ h2
        rwa [inv_smul_smul₀ hi] at this
    have e2U := hC _ e0U
    have e1U := hC _ e2U
    rw [Submodule.eq_top_iff']
    intro v
    have : v = v 0 • e0 + v 1 • tetraCycle (tetraCycle e0) + v 2 • tetraCycle e0 := by
      funext i; fin_cases i <;> simp [tetraCycle, e0, Matrix.vecHead, Matrix.vecTail]
    rw [this]
    exact U.add_mem (U.add_mem (U.smul_mem _ e0U) (U.smul_mem _ e1U)) (U.smul_mem _ e2U)

theorem irrS0 : IrreducibleFamily (sigT 0) := fun U _ => irr1 U

theorem irrS1 : IrreducibleFamily (sigT 1) := by
  intro U hU
  exact irr3 U (fun x hx => by have := hU ⟨tetraCycle, C_mem⟩ x hx; rwa [sigT1] at this)
    (fun x hx => by have := hU ⟨tetraFlip, F_mem⟩ x hx; rwa [sigT1] at this)

theorem irrS2 : IrreducibleFamily (sigT 2) := by
  intro U hU
  exact irr2 U (fun x hx => by
    have := hU ⟨tetraCycle, C_mem⟩ x hx
    rw [show m2C x = sigT 2 ⟨tetraCycle, C_mem⟩ x from (sigT2C x).symm]
    exact this)

theorem irrS3 : IrreducibleFamily (sigT 3) := by
  intro U hU
  exact irr3 U (fun x hx => by have := hU ⟨tetraCycle, C_mem⟩ x hx; rwa [sigT3] at this)
    (fun x hx => by have := hU ⟨tetraFlip, F_mem⟩ x hx; rwa [sigT3] at this)

theorem partC : RealizesOn (d := tetraDims) tetrahedralGroup.subtype true := by
  refine ⟨by norm_num, rfl, fun j => by fin_cases j <;> simp [tetraDims], sigT, eT,
    Subtype.val_injective, parity, compat, ?_, ?_, ?_⟩
  · intro U hU
    exact irr3 U (fun x hx => hU ⟨tetraCycle, C_mem⟩ x hx) (fun x hx => hU ⟨tetraFlip, F_mem⟩ x hx)
  · intro j
    fin_cases j
    · exact irrS0
    · exact irrS1
    · exact irrS2
    · exact irrS3
  · intro _
    refine ⟨LinearEquiv.refl ℝ (Coordinates 3), fun g x => ?_⟩
    show (g : Coordinates 3 ≃ₗ[ℝ] Coordinates 3) x = sigT 1 g x
    rw [sigT1]

theorem solution' : type_of% @OMA.S_mo_337937.main :=
  ⟨fun n d self => ⟨RtoM n d self, MtoR n d self⟩, partB, partC, partD,
    fun G _ n d ρ h z hz hzz => partE G n d ρ h z hz hzz⟩

end OMA.X337937

theorem OMA.solution : type_of% @OMA.S_mo_337937.main := OMA.X337937.solution'
