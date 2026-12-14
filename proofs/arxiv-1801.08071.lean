import OMAStatements.S_arxiv_1801_08071

open OMA.S_arxiv_1801_08071

namespace OMA.P_arxiv_1801_08071

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

lemma mem_iff (A : ℤ → Submodule R V) (B : ℤ → Submodule R W) (p : ℤ) (f : V →ₗ[R] W) :
    f ∈ degreeHom A B p ↔ ∀ (i : ℤ) (x : V), x ∈ A i → f x ∈ B (i + p) := Iff.rfl

lemma mem (A : ℤ → Submodule R V) (B : ℤ → Submodule R W)
    (dV : degreeHom A A (-1)) (dW : degreeHom B B (-1)) (p : ℤ) (f : degreeHom A B p) :
    (f : V →ₗ[R] W).comp (dV : V →ₗ[R] V) -
      (p.negOnePow : ℤ) • (dW : W →ₗ[R] W).comp (f : V →ₗ[R] W) ∈ degreeHom A B (p - 1) := by
  rw [mem_iff]
  intro i x hx
  have hf := (mem_iff A B p _).1 f.2
  have hdV := (mem_iff A A (-1) _).1 dV.2
  have hdW := (mem_iff B B (-1) _).1 dW.2
  have h1 : (f : V →ₗ[R] W) ((dV : V →ₗ[R] V) x) ∈ B (i + (p - 1)) := by
    have := hf (i + -1) _ (hdV i x hx)
    rwa [show i + -1 + p = i + (p - 1) by ring] at this
  have h2 : (dW : W →ₗ[R] W) ((f : V →ₗ[R] W) x) ∈ B (i + (p - 1)) := by
    have := hdW (i + p) _ (hf i x hx)
    rwa [show i + p + -1 = i + (p - 1) by ring] at this
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact (B _).sub_mem h1 (zsmul_mem h2 _)

def delta (A : ℤ → Submodule R V) (B : ℤ → Submodule R W)
    (dV : degreeHom A A (-1)) (dW : degreeHom B B (-1)) (p : ℤ) :
    degreeHom A B p →ₗ[R] degreeHom A B (p - 1) where
  toFun f := ⟨_, mem A B dV dW p f⟩
  map_add' f g := by
    apply Subtype.ext
    ext x
    simp only [Submodule.coe_add, LinearMap.add_comp, LinearMap.comp_add, smul_add,
      LinearMap.sub_apply, LinearMap.add_apply]
    abel
  map_smul' r f := by
    apply Subtype.ext
    ext x
    simp only [Submodule.coe_smul, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, RingHom.id_apply, smul_sub]
    rw [smul_comm]

lemma delta_apply (A : ℤ → Submodule R V) (B : ℤ → Submodule R W)
    (dV : degreeHom A A (-1)) (dW : degreeHom B B (-1)) (p : ℤ) (f : degreeHom A B p) (x : V) :
    ((delta A B dV dW p f : degreeHom A B (p - 1)) : V →ₗ[R] W) x =
      (f : V →ₗ[R] W) ((dV : V →ₗ[R] V) x) -
        (p.negOnePow : ℤ) • (dW : W →ₗ[R] W) ((f : V →ₗ[R] W) x) := rfl

end OMA.P_arxiv_1801_08071

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_08071.main := by
  intro R V W _ _ _ _ _ A B _ _ _ _ dV dW hV hW
  refine ⟨OMA.P_arxiv_1801_08071.delta A B dV dW, fun p f => rfl, ?_⟩
  intro p
  have hs : (((p - 1).negOnePow : ℤˣ) : ℤ) = -((p.negOnePow : ℤˣ) : ℤ) := by
    have := Int.negOnePow_succ (p - 1)
    rw [sub_add_cancel] at this
    rw [this]
    simp
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have e1 := LinearMap.congr_fun hV x
  have e2 := LinearMap.congr_fun hW ((f : V →ₗ[R] W) x)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e1 e2
  rw [LinearMap.comp_apply, OMA.P_arxiv_1801_08071.delta_apply,
    OMA.P_arxiv_1801_08071.delta_apply, OMA.P_arxiv_1801_08071.delta_apply]
  simp only [map_sub, map_zsmul, e1, e2, LinearMap.zero_apply, Submodule.coe_zero, hs]
  simp
