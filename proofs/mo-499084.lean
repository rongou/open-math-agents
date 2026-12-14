import OMAStatements.S_mo_499084
import Mathlib

-- Problem: mo-499084
-- Upstream: https://mathoverflow.net/questions/499084
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_499084
open OMA.S_mo_499084

theorem part1 (A : Type) [Ring A] (e : A) [he : Fact (e * e = e)]
    (L M N : Type) [AddCommGroup L] [Module A L] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (f : L →ₗ[A] M) (g : M →ₗ[A] N)
    (hf : Function.Injective f) (hfg : LinearMap.ker g = LinearMap.range f)
    (hg : Function.Surjective g) :
    Function.Injective (jStarMod.map (e := e) f) ∧
    LinearMap.ker (jStarMod.map (e := e) g) = LinearMap.range (jStarMod.map (e := e) f) ∧
    Function.Surjective (jStarMod.map (e := e) g) ∧
    (Subsingleton (jStarMod e M) ↔ Subsingleton (jStarMod e L) ∧ Subsingleton (jStarMod e N)) := by
  have hi : Function.Injective (jStarMod.map (e := e) f) := by
    intro a b h
    exact Subtype.ext (hf (congrArg Subtype.val h))
  have hs : Function.Surjective (jStarMod.map (e := e) g) := by
    intro n
    obtain ⟨m, hm⟩ := hg n.val
    refine ⟨⟨e • m, by rw [← mul_smul, he.out]⟩, Subtype.ext ?_⟩
    change g (e • m) = n.val
    rw [map_smul, hm, n.property]
  have hk : LinearMap.ker (jStarMod.map (e := e) g) =
      LinearMap.range (jStarMod.map (e := e) f) := by
    ext m
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hm
      have hm' : m.val ∈ LinearMap.ker g := congrArg Subtype.val hm
      rw [hfg, LinearMap.mem_range] at hm'
      obtain ⟨l, hl⟩ := hm'
      refine ⟨⟨e • l, by rw [← mul_smul, he.out]⟩, Subtype.ext ?_⟩
      change f (e • l) = m.val
      rw [map_smul, hl, m.property]
    · rintro ⟨l, rfl⟩
      apply Subtype.ext
      change g (f l.val) = 0
      have h : f l.val ∈ LinearMap.range f := ⟨_, rfl⟩
      rwa [← hfg, LinearMap.mem_ker] at h
  refine ⟨hi, hk, hs, ?_⟩
  constructor
  · intro h
    exact ⟨hi.subsingleton, hs.subsingleton⟩
  · rintro ⟨hL, hN⟩
    constructor
    intro a b
    have ha : a ∈ LinearMap.ker (jStarMod.map (e := e) g) :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    have hb : b ∈ LinearMap.ker (jStarMod.map (e := e) g) :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [hk, LinearMap.mem_range] at ha hb
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    rw [Subsingleton.elim a' b']

def tri (p : ℕ) (a b c : ZMod p) : T2 p := ⟨!![a, 0; b, c], rfl⟩

theorem tri00 (p : ℕ) (a b c : ZMod p) : (tri p a b c).val 0 0 = a := rfl
theorem tri01 (p : ℕ) (a b c : ZMod p) : (tri p a b c).val 0 1 = 0 := rfl
theorem tri10 (p : ℕ) (a b c : ZMod p) : (tri p a b c).val 1 0 = b := rfl
theorem tri11 (p : ℕ) (a b c : ZMod p) : (tri p a b c).val 1 1 = c := rfl

theorem idem (p : ℕ) : e1 p * e1 p = e1 p := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [e1, Matrix.mul_apply, Fin.sum_univ_two]

theorem corner (p : ℕ) [Fact (e1 p * e1 p = e1 p)] :
    Nonempty (CornerRing (T2 p) (e1 p) ≃+* ZMod p) := by
  have h10 (x : CornerRing (T2 p) (e1 p)) : x.val.val 1 0 = 0 := by
    have h := congrArg (fun a : T2 p => a.val 1 0) x.property.1
    change ((e1 p).val * x.val.val) 1 0 = _ at h
    simpa [e1, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  have h11 (x : CornerRing (T2 p) (e1 p)) : x.val.val 1 1 = 0 := by
    have h := congrArg (fun a : T2 p => a.val 1 1) x.property.1
    change ((e1 p).val * x.val.val) 1 1 = _ at h
    simpa [e1, Matrix.mul_apply, Fin.sum_univ_two] using h.symm
  let inv (a : ZMod p) : CornerRing (T2 p) (e1 p) :=
    ⟨tri p a 0 0, by
      constructor <;> apply Subtype.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [e1, tri, Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨{ toFun := fun x => x.val.val 0 0
            invFun := inv
            left_inv := ?_
            right_inv := fun _ => rfl
            map_mul' := ?_
            map_add' := fun _ _ => rfl }⟩
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact x.val.property.symm
    · exact (h10 x).symm
    · exact (h11 x).symm
  · intro x y
    change (x.val.val * y.val.val) 0 0 = _
    simp [Matrix.mul_apply, Fin.sum_univ_two, show x.val.val 0 1 = 0 from x.val.property]

theorem proj_surj (p : ℕ) : Function.Surjective (proj2 p) := fun a =>
  ⟨tri p 0 0 a, rfl⟩

theorem proj_ker (p : ℕ) (x : T2 p) :
    proj2 p x = 0 ↔ ∃ a b : T2 p, x = a * e1 p * b := by
  constructor
  · intro h
    refine ⟨x, 1, ?_⟩
    rw [mul_one]
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [e1, Matrix.mul_apply, Fin.sum_univ_two,
        show x.val 0 1 = 0 from x.property, show x.val 1 1 = 0 from h]
  · rintro ⟨a, b, rfl⟩
    rw [map_mul, map_mul]
    change proj2 p a * 0 * proj2 p b = 0
    simp

end OMA.Aux_mo_499084

namespace OMA.Aux_mo_499084
open OMA.S_mo_499084

def v (p : ℕ) (a b : ZMod p) : ModP1 p := ⟨![a,b]⟩

theorem v_eta (p : ℕ) (x : ModP1 p) : v p (x.vec 0) (x.vec 1) = x := by
  cases x with
  | mk f =>
    change ModP1.mk _ = ModP1.mk _
    congr 1
    funext i
    fin_cases i <;> rfl

theorem v0 (p : ℕ) (a b : ZMod p) : (v p a b).vec 0 = a := rfl
theorem v1 (p : ℕ) (a b : ZMod p) : (v p a b).vec 1 = b := rfl

theorem v_add (p : ℕ) (a b c d : ZMod p) :
    v p a b + v p c d = v p (a+c) (b+d) := by
  change ModP1.mk _ = ModP1.mk _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem v_smul (p : ℕ) (A : T2 p) (a b : ZMod p) :
    A • v p a b = v p (A.val 0 0 * a) (A.val 1 0 * a + A.val 1 1 * b) := by
  change ModP1.mk _ = ModP1.mk _
  congr 1
  funext i
  have h : A.val 0 1 = 0 := A.property
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h, v]

def axisP (p : ℕ) : Submodule (T2 p) (ModP1 p) where
  carrier := {x | x.vec 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.vec 0 + b.vec 0 = 0
    rw [show a.vec 0 = 0 from ha, show b.vec 0 = 0 from hb, add_zero]
  smul_mem' A x hx := by
    change (A.val.mulVec x.vec) 0 = 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      show A.val 0 1 = 0 from A.property, show x.vec 0 = 0 from hx]

theorem classP (p : ℕ) [Fact p.Prime] :
    ∃ U₀ : Submodule (T2 p) (ModP1 p),
        U₀ ≠ ⊥ ∧ U₀ ≠ ⊤ ∧
        ∀ U : Submodule (T2 p) (ModP1 p), U = ⊥ ∨ U = U₀ ∨ U = ⊤ := by
  classical
  refine ⟨axisP p, ?_, ?_, ?_⟩
  · intro h
    have hm : v p 0 1 ∈ axisP p := rfl
    rw [h, Submodule.mem_bot] at hm
    have hc := congrArg (fun x : ModP1 p => x.vec 1) hm
    exact one_ne_zero hc
  · intro h
    have hm : v p 1 0 ∈ axisP p := h ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : ZMod p) = 0 from hm)
  · intro U
    by_cases h : ∃ x ∈ U, x.vec 0 ≠ 0
    · right; right
      obtain ⟨x, hx, hn⟩ := h
      rw [Submodule.eq_top_iff']
      intro y
      have hz := U.smul_mem (tri p (y.vec 0 / x.vec 0) (y.vec 1 / x.vec 0) 0) hx
      rw [← v_eta p x, v_smul, tri00, tri10, tri11, zero_mul, add_zero,
        v0, div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn, v_eta] at hz
      exact hz
    · have hle : U ≤ axisP p := by
        intro x hx
        change x.vec 0 = 0
        by_contra hn
        exact h ⟨x, hx, hn⟩
      by_cases hbot : U = ⊥
      · exact Or.inl hbot
      · right; left
        apply le_antisymm hle
        have hex : ∃ x ∈ U, x ≠ 0 := by
          by_contra h'
          apply hbot
          rw [Submodule.eq_bot_iff]
          intro x hx
          by_contra hn
          exact h' ⟨x, hx, hn⟩
        obtain ⟨x, hx, hn⟩ := hex
        have hx0 : x.vec 0 = 0 := hle hx
        have hx1 : x.vec 1 ≠ 0 := by
          intro he
          apply hn
          rw [← v_eta p x, hx0, he]
          change ModP1.mk _ = ModP1.mk _
          congr 1
          funext i
          fin_cases i <;> rfl
        intro y hy
        have hy0 : y.vec 0 = 0 := hy
        have hz := U.smul_mem (tri p 0 0 (y.vec 1 / x.vec 1)) hx
        rw [← v_eta p x, v_smul, tri00, tri10, tri11, zero_mul, zero_add, v1,
          div_mul_cancel₀ _ hx1, ← hy0, v_eta] at hz
        exact hz

def w (p : ℕ) (a b : ZMod p) : ModS1 p × ModS2 p := (⟨a⟩, ⟨b⟩)

theorem w_eta (p : ℕ) (x : ModS1 p × ModS2 p) : w p x.1.val x.2.val = x := by
  cases x with
  | mk x y => cases x; cases y; rfl

theorem w0 (p : ℕ) (a b : ZMod p) : (w p a b).1.val = a := rfl
theorem w1 (p : ℕ) (a b : ZMod p) : (w p a b).2.val = b := rfl

theorem w_add (p : ℕ) (a b c d : ZMod p) :
    w p a b + w p c d = w p (a+c) (b+d) := rfl

theorem w_smul (p : ℕ) (A : T2 p) (a b : ZMod p) :
    A • w p a b = w p (A.val 0 0 * a) (A.val 1 1 * b) := rfl

def axisS1 (p : ℕ) : Submodule (T2 p) (ModS1 p × ModS2 p) where
  carrier := {x | x.2.val = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.2.val + b.2.val = 0
    rw [show a.2.val = 0 from ha, show b.2.val = 0 from hb, add_zero]
  smul_mem' A x hx := by
    change A.val 1 1 * x.2.val = 0
    rw [show x.2.val = 0 from hx, mul_zero]

def axisS2 (p : ℕ) : Submodule (T2 p) (ModS1 p × ModS2 p) where
  carrier := {x | x.1.val = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.1.val + b.1.val = 0
    rw [show a.1.val = 0 from ha, show b.1.val = 0 from hb, add_zero]
  smul_mem' A x hx := by
    change A.val 0 0 * x.1.val = 0
    rw [show x.1.val = 0 from hx, mul_zero]

theorem classS (p : ℕ) [Fact p.Prime] :
    ∃ U₁ U₂ : Submodule (T2 p) (ModS1 p × ModS2 p),
        U₁ ≠ U₂ ∧ U₁ ≠ ⊥ ∧ U₁ ≠ ⊤ ∧ U₂ ≠ ⊥ ∧ U₂ ≠ ⊤ ∧
        ∀ U : Submodule (T2 p) (ModS1 p × ModS2 p),
          U = ⊥ ∨ U = U₁ ∨ U = U₂ ∨ U = ⊤ := by
  classical
  refine ⟨axisS1 p, axisS2 p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have hm : w p 1 0 ∈ axisS1 p := rfl
    rw [h] at hm
    exact one_ne_zero (show (1 : ZMod p) = 0 from hm)
  · intro h
    have hm : w p 1 0 ∈ axisS1 p := rfl
    rw [h, Submodule.mem_bot] at hm
    exact one_ne_zero (congrArg (fun x : ModS1 p × ModS2 p => x.1.val) hm)
  · intro h
    have hm : w p 0 1 ∈ axisS1 p := h ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : ZMod p) = 0 from hm)
  · intro h
    have hm : w p 0 1 ∈ axisS2 p := rfl
    rw [h, Submodule.mem_bot] at hm
    exact one_ne_zero (congrArg (fun x : ModS1 p × ModS2 p => x.2.val) hm)
  · intro h
    have hm : w p 1 0 ∈ axisS2 p := h ▸ Submodule.mem_top
    exact one_ne_zero (show (1 : ZMod p) = 0 from hm)
  · intro U
    by_cases h1 : ∃ x ∈ U, x.1.val ≠ 0
    · obtain ⟨x, hx, hn⟩ := h1
      have hle1 : axisS1 p ≤ U := by
        intro y hy
        have hy0 : y.2.val = 0 := hy
        have hz := U.smul_mem (tri p (y.1.val / x.1.val) 0 0) hx
        rw [← w_eta p x, w_smul, tri00, tri11, zero_mul,
          w0, div_mul_cancel₀ _ hn, ← hy0, w_eta] at hz
        exact hz
      by_cases h2 : ∃ x ∈ U, x.2.val ≠ 0
      · right; right; right
        obtain ⟨z, hz, hzn⟩ := h2
        rw [Submodule.eq_top_iff']
        intro y
        have ha : w p y.1.val 0 ∈ U := hle1 rfl
        have hb := U.smul_mem (tri p 0 0 (y.2.val / z.2.val)) hz
        rw [← w_eta p z, w_smul, tri00, tri11, zero_mul, w1, div_mul_cancel₀ _ hzn] at hb
        have hs := U.add_mem ha hb
        rw [w_add, add_zero, zero_add, w_eta] at hs
        exact hs
      · right; left
        apply le_antisymm _ hle1
        intro y hy
        change y.2.val = 0
        by_contra hn'
        exact h2 ⟨y, hy, hn'⟩
    · have hle2 : U ≤ axisS2 p := by
        intro y hy
        change y.1.val = 0
        by_contra hn
        exact h1 ⟨y, hy, hn⟩
      by_cases h2 : ∃ x ∈ U, x.2.val ≠ 0
      · right; right; left
        obtain ⟨x, hx, hn⟩ := h2
        apply le_antisymm hle2
        intro y hy
        have hy0 : y.1.val = 0 := hy
        have hz := U.smul_mem (tri p 0 0 (y.2.val / x.2.val)) hx
        rw [← w_eta p x, w_smul, tri00, tri11, zero_mul,
          w1, div_mul_cancel₀ _ hn, ← hy0, w_eta] at hz
        exact hz
      · left
        rw [Submodule.eq_bot_iff]
        intro y hy
        have hy1 : y.1.val = 0 := hle2 hy
        have hy2 : y.2.val = 0 := by
          by_contra hn
          exact h2 ⟨y, hy, hn⟩
        rw [← w_eta p y, hy1, hy2]
        rfl

end OMA.Aux_mo_499084

namespace OMA.Aux_mo_499084
open OMA.S_mo_499084

theorem qsucc (p b : ℕ) : qInt p (b+1) = qInt p b + (p : ℚ)^b := by
  exact Finset.sum_range_succ _ _

theorem Ysingle (b c a : ℕ) (r : ℚ) :
    opY (Finsupp.single (b,c,a) r) = Finsupp.single (b+1,c,a) r := by
  simp [opY, Finsupp.lsum_single, LinearMap.smulRight_apply, Finsupp.smul_single]

theorem Zsingle (p b c a : ℕ) (r : ℚ) :
    opZ p (Finsupp.single (b,c,a) r) = Finsupp.single (b,c+1,a) (r * (p : ℚ)^b) := by
  simp [opZ, Finsupp.lsum_single, LinearMap.smulRight_apply, Finsupp.smul_single, smul_eq_mul]

theorem Xsingle (p b c a : ℕ) (r : ℚ) :
    opX p (Finsupp.single (b,c,a) r) =
      Finsupp.single (b,c,a+1) (r * (p : ℚ)^c) +
      Finsupp.single (b-1,c+1,a) (r * qInt p b) := by
  by_cases h : b = 0
  · subst b
    simp [opX, Finsupp.lsum_single, LinearMap.smulRight_apply, Finsupp.smul_single,
      smul_eq_mul, qInt]
  · simp [opX, Finsupp.lsum_single, LinearMap.smulRight_apply, Finsupp.smul_single,
      smul_eq_mul, smul_add, h]

theorem relXY (p : ℕ) : opX p * opY - opY * opX p = opZ p := by
  apply Finsupp.lhom_ext
  rintro ⟨b,c,a⟩ r
  rw [LinearMap.sub_apply]
  change opX p (opY (Finsupp.single (b,c,a) r)) -
    opY (opX p (Finsupp.single (b,c,a) r)) = _
  cases b with
  | zero =>
    rw [Ysingle, Xsingle, Xsingle, map_add, Ysingle, Ysingle, Zsingle]
    simp [qInt]
  | succ b =>
    rw [Ysingle, Xsingle, Xsingle, map_add, Ysingle, Ysingle, Zsingle, qsucc]
    simp only [Nat.succ_sub_one, mul_add, Finsupp.single_add]
    abel

theorem relXZ (p : ℕ) : opX p * opZ p = (p : ℚ) • (opZ p * opX p) := by
  apply Finsupp.lhom_ext
  rintro ⟨b,c,a⟩ r
  change opX p (opZ p (Finsupp.single (b,c,a) r)) =
    (p : ℚ) • opZ p (opX p (Finsupp.single (b,c,a) r))
  rw [Zsingle, Xsingle, Xsingle, map_add, Zsingle, Zsingle,
    smul_add, Finsupp.smul_single, Finsupp.smul_single]
  simp only [smul_eq_mul]
  congr 1
  · congr 1
    rw [pow_succ]
    ring
  · congr 1
    cases b with
    | zero => simp [qInt]
    | succ b =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring

theorem relZY (p : ℕ) : opZ p * opY = (p : ℚ) • (opY * opZ p) := by
  apply Finsupp.lhom_ext
  rintro ⟨b,c,a⟩ r
  change opZ p (opY (Finsupp.single (b,c,a) r)) =
    (p : ℚ) • opY (opZ p (Finsupp.single (b,c,a) r))
  rw [Ysingle, Zsingle, Zsingle, Ysingle, Finsupp.smul_single]
  congr 1
  simp only [smul_eq_mul, pow_succ]
  ring

theorem Znonzero (p : ℕ) : opZ p ≠ 0 := by
  intro h
  have he := congrArg (fun f : Module.End ℚ PBWSpace => f (Finsupp.single (0,0,0) 1) (0,1,0)) h
  simp [Zsingle] at he

noncomputable def hx (p : ℕ) : HallA2 p := ⟨opX p, Algebra.subset_adjoin (by simp)⟩
noncomputable def hy (p : ℕ) : HallA2 p := ⟨opY, Algebra.subset_adjoin (by simp)⟩
noncomputable def hz (p : ℕ) : HallA2 p := ⟨opZ p, Algebra.subset_adjoin (by simp)⟩

theorem hallRel (p : ℕ) :
    ∃ x y z : HallA2 p,
        x.1 = opX p ∧ y.1 = opY ∧ z.1 = opZ p ∧
        x * y - y * x = z ∧
        x * y ≠ y * x ∧
        x * z = (p : ℚ) • (z * x) ∧
        z * y = (p : ℚ) • (y * z) ∧
        x ^ 2 * y - ((p : ℚ) + 1) • (x * y * x) + (p : ℚ) • (y * x ^ 2) = 0 := by
  let x := hx p
  let y := hy p
  let z := hz p
  have hxy : x * y - y * x = z := Subtype.ext (relXY p)
  have hxz : x * z = (p : ℚ) • (z * x) := Subtype.ext (relXZ p)
  have hzy : z * y = (p : ℚ) • (y * z) := Subtype.ext (relZY p)
  refine ⟨x,y,z,rfl,rfl,rfl,hxy,?_,hxz,hzy,?_⟩
  · intro h
    have h' : opX p * opY = opY * opX p := congrArg Subtype.val h
    have h'' := relXY p
    rw [h', sub_self] at h''
    exact Znonzero p h''.symm
  · apply Subtype.ext
    change opX p ^ 2 * opY - ((p : ℚ) + 1) • (opX p * opY * opX p) +
      (p : ℚ) • (opY * opX p ^ 2) = 0
    have hr := relXZ p
    rw [← relXY p, mul_sub, sub_mul, smul_sub] at hr
    rw [add_smul, one_smul, pow_two]
    rw [← mul_assoc (opX p), ← mul_assoc (opX p), mul_assoc opY] at hr
    calc
      _ = (opX p * opX p * opY - opX p * opY * opX p) -
          ((p : ℚ) • (opX p * opY * opX p) - (p : ℚ) • (opY * (opX p * opX p))) := by abel
      _ = 0 := sub_eq_zero.mpr hr

theorem grass (p : ℕ) [Fact p.Prime] :
    Nat.card {U : Submodule (ZMod p) (Fin 2 → ZMod p) // Module.finrank (ZMod p) U = 1} = p+1 := by
  rw [← Nat.card_congr (Projectivization.equivSubmodule (ZMod p) (Fin 2 → ZMod p))]
  rw [Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod]

theorem basisMul (p : ℕ) :
    hallVecBasis p 1 * hallVecBasis p 1 = ((p : ℚ) + 1) • hallVecBasis p 2 := by
  have hp : (p : ℚ) + 1 ≠ 0 := by positivity
  simp [hallVecBasis, qFact, qInt, Finset.prod_range_succ, Finset.sum_range_succ,
    pow_two, add_comm]
  rw [← smul_mul_assoc, Polynomial.smul_C, smul_eq_mul, mul_inv_cancel₀ hp, Polynomial.C_1, one_mul]

end OMA.Aux_mo_499084

namespace OMA.Aux_mo_499084
open OMA.S_mo_499084

theorem Ypow (n : ℕ) : (opY ^ n) (Finsupp.single (0,0,0) 1) =
    Finsupp.single (n,0,0) 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, Ysingle]

theorem Zpow (p n : ℕ) : (opZ p ^ n) (Finsupp.single (0,0,0) 1) =
    Finsupp.single (0,n,0) 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, Zsingle]; simp

theorem Xpow (p n : ℕ) : (opX p ^ n) (Finsupp.single (0,0,0) 1) =
    Finsupp.single (0,0,n) 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, Xsingle]; simp [qInt]

theorem aeval_inj (T : Module.End ℚ PBWSpace) (idx : ℕ → ℕ × ℕ × ℕ)
    (hi : Function.Injective idx)
    (hT : ∀ n : ℕ, (T ^ n) (Finsupp.single (0,0,0) 1) = Finsupp.single (idx n) 1) :
    Function.Injective (Polynomial.aeval T : Polynomial ℚ →ₐ[ℚ] Module.End ℚ PBWSpace) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext n
  simp only [Polynomial.coeff_zero]
  by_cases hn : n ≤ P.natDegree
  · rw [Polynomial.aeval_eq_sum_range] at hP
    have hh := congrArg (fun f : Module.End ℚ PBWSpace => f (Finsupp.single (0,0,0) 1) (idx n)) hP
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hT, Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.finsetSum_apply, LinearMap.zero_apply, Finsupp.zero_apply] at hh
    rw [Finset.sum_eq_single n] at hh
    · simpa using hh
    · intro i _ hine
      rw [Finsupp.single_apply, if_neg (fun h => hine (hi h))]
    · intro h
      exact (h (Finset.mem_range.mpr (by omega))).elim
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

theorem embed (p : ℕ) (x : HallA2 p) (T : Module.End ℚ PBWSpace)
    (he : x.val = T) (hi : Function.Injective (Polynomial.aeval T :
      Polynomial ℚ →ₐ[ℚ] Module.End ℚ PBWSpace)) :
    ∃ ι : Polynomial ℚ →ₐ[ℚ] HallA2 p,
      Function.Injective ι ∧
      ∀ n : ℕ, (ι (hallVecBasis p n)).1 = (qFact p n)⁻¹ • T ^ n := by
  refine ⟨Polynomial.aeval x, ?_, ?_⟩
  · intro a b h
    apply hi
    have h' := congrArg (HallA2 p).val h
    rw [← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h'
    change Polynomial.aeval x.val a = Polynomial.aeval x.val b at h'
    rwa [he] at h'
  · intro n
    change (HallA2 p).val (Polynomial.aeval x (hallVecBasis p n)) = _
    rw [← Polynomial.aeval_algHom_apply]
    change Polynomial.aeval x.val (hallVecBasis p n) = _
    rw [he]
    rw [hallVecBasis, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem no_restrict (p : ℕ) :
    ¬ ∃ Ψ : HallA2 p →+* Polynomial ℚ,
        ∀ x y z : HallA2 p, x.1 = opX p → y.1 = opY → z.1 = opZ p →
          Ψ y = 1 ∧ Ψ x = Polynomial.X ∧ Ψ z = Polynomial.X := by
  rintro ⟨Ψ, hΨ⟩
  obtain ⟨x,y,z,hx',hy',hz',hr,_,_,_,_⟩ := hallRel p
  obtain ⟨hy,hx,hz⟩ := hΨ x y z hx' hy' hz'
  have h := congrArg Ψ hr
  change Ψ (x*y-y*x) = Ψ z at h
  rw [map_sub Ψ (x*y) (y*x), map_mul Ψ x y, map_mul Ψ y x, hy, hx, hz, mul_one, one_mul, sub_self] at h
  exact Polynomial.X_ne_zero h.symm

end OMA.Aux_mo_499084

open OMA.S_mo_499084 OMA.Aux_mo_499084 in
theorem OMA.solution : type_of% @OMA.S_mo_499084.main := by
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro p hp
    let : Fact (e1 p * e1 p = e1 p) := ⟨idem p⟩
    exact ⟨idem p, corner p, proj_surj p, proj_ker p, classP p, classS p⟩
  · intro p hp
    exact ⟨grass p, basisMul p, hallRel p⟩
  · intro p hp
    refine ⟨embed p (hy p) opY rfl (aeval_inj opY (fun n => (n,0,0)) ?_ Ypow),
      embed p (hz p) (opZ p) rfl (aeval_inj (opZ p) (fun n => (0,n,0)) ?_ (Zpow p)),
      embed p (hx p) (opX p) rfl (aeval_inj (opX p) (fun n => (0,0,n)) ?_ (Xpow p)),
      no_restrict p⟩
    · intro a b h
      exact congrArg Prod.fst h
    · intro a b h
      exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) h
    · intro a b h
      exact congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) h
