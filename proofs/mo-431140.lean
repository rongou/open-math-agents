import OMAStatements.S_mo_431140
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
import Mathlib.Algebra.Field.ZMod

open OMA.S_mo_431140
open Module LinearMap PiTensorProduct
open scoped TensorProduct

namespace OMA.P_mo_431140

variable (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]

noncomputable def oneEquiv : TensorPower R 1 M ≃ₗ[R] M :=
  PiTensorProduct.subsingletonEquiv (0 : Fin 1)

theorem powerProjective [Projective R M] (n : ℕ) :
    Projective R (TensorPower R n M) := by
  induction n with
  | zero => exact Projective.of_equiv' (TensorPower.algebraMap₀ (R := R) (M := M))
  | succ n ih =>
    letI := ih
    letI : Projective R (TensorPower R 1 M) := Projective.of_equiv' (oneEquiv R M).symm
    exact Projective.of_equiv' (TensorPower.mulEquiv (R := R) (M := M) (n := n) (m := 1))

noncomputable def powerMul (p q : ℕ) :
    TensorPower R q (TensorPower R p M) ≃ₗ[R] TensorPower R (p * q) M := by
  induction q with
  | zero =>
    exact (TensorPower.algebraMap₀ (R := R) (M := TensorPower R p M)).symm.trans
      ((TensorPower.algebraMap₀ (R := R) (M := M)).trans (TensorPower.cast R M (Nat.mul_zero p).symm))
  | succ q ih =>
    exact (TensorPower.mulEquiv (n := q) (m := 1)).symm.trans
      ((TensorProduct.congr ih (oneEquiv R (TensorPower R p M))).trans
        ((TensorPower.mulEquiv (n := p * q) (m := p)).trans
          (TensorPower.cast R M (Nat.mul_succ p q).symm)))

noncomputable def projectivePowerEquiv [Module.Finite R M] [Projective R M] (p : ℕ) :
    ReflexiveTensorPower R M p ≃ₗ[R] TensorPower R p M := by
  letI := powerProjective R M p
  exact (Module.evalEquiv R (TensorPower R p M)).symm

theorem projectiveCase [Module.Finite R M] [Projective R M] (p q : ℕ) :
    Nonempty (ReflexiveTensorPower R (ReflexiveTensorPower R M p) q ≃ₗ[R]
        ReflexiveTensorPower R M (p * q)) := by
  let e := PiTensorProduct.congr (ι := Fin q) (fun _ => projectivePowerEquiv R M p)
  exact ⟨e.dualMap.dualMap.trans (powerMul R M p q).dualMap.dualMap⟩

noncomputable def quotientPowerEquiv [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] (n : ℕ) :
    ReflexiveTensorPower R M n ≃ₗ[R] ReflexiveTensorPower R (M ⧸ Submodule.torsion R M) n := by
  classical
  let T := Submodule.torsion R M
  let Q := M ⧸ T
  let f : M →ₗ[R] Q := T.mkQ
  have hs := Module.projective_lifting_property f (LinearMap.id : Q →ₗ[R] Q)
    (Submodule.mkQ_surjective T)
  let g := Classical.choose hs
  have hg := Classical.choose_spec hs
  have hfg (x : Q) : f (g x) = x := DFunLike.congr_fun hg x
  let a : TensorPower R n M →ₗ[R] TensorPower R n Q := PiTensorProduct.map (fun _ => f)
  let b : TensorPower R n Q →ₗ[R] TensorPower R n M := PiTensorProduct.map (fun _ => g)
  have hab : a.comp b = LinearMap.id := by
    apply PiTensorProduct.ext
    ext x
    simp [a, b, hfg]
  have hrestore (φ : Dual R (TensorPower R n M)) : a.dualMap (b.dualMap φ) = φ := by
    apply PiTensorProduct.ext
    ext x
    let F := φ.compMultilinearMap (PiTensorProduct.tprod R : MultilinearMap R (fun _ : Fin n => M) (TensorPower R n M))
    have hz (i : Fin n) : x i - g (f (x i)) ∈ T := by
      change _ ∈ Submodule.torsion R M
      have he : f (x i - g (f (x i))) = 0 := by simp [hfg]
      exact (Submodule.Quotient.mk_eq_zero T).mp he
    choose c hc using fun i => (Submodule.mem_torsion_iff (R := R) _).mp (hz i)
    have hcoord (i : Fin n) : (c i : R) • x i = (c i : R) • g (f (x i)) := by
      have hi := hc i
      change (c i : R) • (x i - g (f (x i))) = 0 at hi
      rwa [smul_sub, sub_eq_zero] at hi
    have heq : F (fun i => (c i : R) • x i) = F (fun i => (c i : R) • g (f (x i))) :=
      congrArg F (funext hcoord)
    rw [F.map_smul_univ, F.map_smul_univ] at heq
    have hn : (∏ i : Fin n, (c i : R)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => nonZeroDivisors.coe_ne_zero (c i))
    have heq' : F x = F (fun i => g (f (x i))) := mul_left_cancel₀ hn heq
    simpa [a, b, F, LinearMap.dualMap_apply] using heq'.symm
  let e : Dual R (TensorPower R n Q) ≃ₗ[R] Dual R (TensorPower R n M) :=
    LinearEquiv.ofLinearMap a.dualMap b.dualMap
      (LinearMap.ext hrestore)
      (LinearMap.ext fun φ => by
        apply LinearMap.ext
        intro x
        change φ (a (b x)) = φ x
        rw [show a (b x) = x from DFunLike.congr_fun hab x])
  exact e.dualMap

theorem pidCase [IsDomain R] [IsPrincipalIdealRing R] [Module.Finite R M] (p q : ℕ) :
    Nonempty (ReflexiveTensorPower R (ReflexiveTensorPower R M p) q ≃ₗ[R]
        ReflexiveTensorPower R M (p * q)) := by
  let Q := M ⧸ Submodule.torsion R M
  let e := PiTensorProduct.congr (ι := Fin q) (fun _ => quotientPowerEquiv R M p)
  obtain ⟨h⟩ := projectiveCase R Q p q
  exact ⟨e.dualMap.dualMap.trans (h.trans (quotientPowerEquiv R M (p * q)).symm)⟩

theorem infiniteCase : part4_infinite_dim_counterexample := by
  intro ⟨e⟩
  let K := ZMod 2
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  letI : Field K := inferInstanceAs (Field (ZMod 2))
  let V := ℕ →₀ K
  let W := ReflexiveTensorPower K V 1
  let e₁ := (oneEquiv K V).dualMap.dualMap
  let e₂ := (oneEquiv K W).dualMap.dualMap
  have hv : Cardinal.aleph0 ≤ Module.rank K V := by
    change Cardinal.aleph0 ≤ Module.rank K (ℕ →₀ K)
    simp [rank_finsupp_self]
  have hv₁ := rank_lt_rank_dual (K := K) (V := V) hv
  have hv₂ := rank_lt_rank_dual (K := K) (V := Dual K V) (hv.trans hv₁.le)
  have hw : Cardinal.aleph0 ≤ Module.rank K W := by
    rw [e₁.rank_eq]
    exact hv.trans (hv₁.trans hv₂).le
  have hw₁ := rank_lt_rank_dual (K := K) (V := W) hw
  have hw₂ := rank_lt_rank_dual (K := K) (V := Dual K W) (hw.trans hw₁.le)
  have he : Module.rank K (Dual K (Dual K W)) = Module.rank K W :=
    (e₂.symm.trans e).rank_eq
  exact (hw₁.trans hw₂).ne he.symm

end OMA.P_mo_431140

open OMA.P_mo_431140

theorem OMA.solution : type_of% @OMA.S_mo_431140.main := by
  refine ⟨?_, ?_, ?_, infiniteCase⟩
  · intro R M _ _ _
    rfl
  · intro R M _ _ _ _ _ p q
    exact projectiveCase R M p q
  · intro R M _ _ _ _ _ _ p q
    exact pidCase R M p q
