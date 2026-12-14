import OMAStatements.S_mo_235621
import Mathlib

open OMA.S_mo_235621

namespace Tor235621
open Polynomial

def T : (ℕ → ℚ) →ₗ[ℚ] (ℕ → ℚ) where
  toFun f n := (n : ℚ) * f n
  map_add' f g := by ext n; simp [mul_add]
  map_smul' a f := by ext n; simp; ring

theorem aeval_T (p : ℚ[X]) (f : ℕ → ℚ) (n : ℕ) :
    (aeval T p) f n = p.eval (n : ℚ) * f n := by
  induction p using Polynomial.induction_on generalizing f with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial k a h =>
    have e : (C a * X ^ (k + 1) : ℚ[X]) = (C a * X ^ k) * X := by ring
    rw [e, map_mul, aeval_X, Module.End.mul_apply, h]
    simp [T]; ring

abbrev M := Module.AEval' T

theorem smul_apply (p : ℚ[X]) (f : ℕ → ℚ) (n : ℕ) :
    (Module.AEval'.of T).symm (p • Module.AEval'.of T f) n = p.eval (n : ℚ) * f n := by
  rw [← Module.AEval.of_aeval_smul]
  simp [aeval_T]

theorem smul_apply' (p : ℚ[X]) (v : M) (n : ℕ) :
    (Module.AEval'.of T).symm (p • v) n = p.eval (n : ℚ) * (Module.AEval'.of T).symm v n := by
  have := smul_apply p ((Module.AEval'.of T).symm v) n
  simpa using this

theorem not_direct : ¬ TorsionIsDirectFactor T := by
  rintro ⟨K, hK⟩
  set t := Submodule.torsion ℚ[X] M with ht
  set e := Module.AEval'.of T with he
  have hsup : ∀ v : M, ∃ s ∈ t, ∃ c ∈ K, s + c = v := by
    intro v
    have : v ∈ t ⊔ K := by rw [hK.sup_eq_top]; trivial
    exact Submodule.mem_sup.mp this
  have hdelta : ∀ m : ℕ, e (Pi.single m 1) ∈ t := by
    intro m
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨X - C (m : ℚ), mem_nonZeroDivisors_of_ne_zero (X_sub_C_ne_zero _)⟩, ?_⟩
    apply e.symm.injective
    ext n
    rw [Submonoid.mk_smul, smul_apply]
    by_cases hn : n = m
    · subst hn; simp
    · simp [Pi.single_apply, hn]
  obtain ⟨t0, ht0, c, hc, h1⟩ := hsup (e 1)
  have key : ∀ m : ℕ, e.symm c m = 0 := by
    intro m
    set gm : ℕ → ℚ := fun n => if n = m then 0 else 1 / ((n : ℚ) - m) with hgm
    have hg : (X - C (m : ℚ)) • e gm = e 1 - e (Pi.single m 1) := by
      apply e.symm.injective
      ext n
      rw [smul_apply]
      by_cases hn : n = m
      · subst hn; simp [gm]
      · have hne : (n : ℚ) - m ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
        simp [gm, hn, Pi.single_apply]
        field_simp
    obtain ⟨s, hs, c', hc', hsc⟩ := hsup (e gm)
    have ec' : c' = e gm - s := by rw [← hsc]; abel
    have ec : c = e 1 - t0 := by rw [← h1]; abel
    have hmemt : (X - C (m : ℚ)) • c' - c ∈ t := by
      have : (X - C (m : ℚ)) • c' - c = t0 - e (Pi.single m 1) - (X - C (m : ℚ)) • s := by
        rw [ec', ec, smul_sub, hg]; abel
      rw [this]
      exact t.sub_mem (t.sub_mem ht0 (hdelta m)) (t.smul_mem _ hs)
    have hmemK : (X - C (m : ℚ)) • c' - c ∈ K := K.sub_mem (K.smul_mem _ hc') hc
    have h0 : (X - C (m : ℚ)) • c' - c = 0 :=
      (Submodule.disjoint_def.mp hK.disjoint) _ hmemt hmemK
    rw [← sub_eq_zero.mp h0, smul_apply']
    simp
  have hc0 : c = 0 := e.symm.injective (by ext m; simp [key m])
  rw [hc0, add_zero] at h1
  rw [h1] at ht0
  rw [Submodule.mem_torsion_iff] at ht0
  obtain ⟨⟨a, ha⟩, hae⟩ := ht0
  have hroots : ∀ n : ℕ, a.eval (n : ℚ) = 0 := by
    intro n
    have := congrArg (fun v => e.symm v n) hae
    simp only [Submonoid.mk_smul] at this
    rw [smul_apply'] at this
    simpa [he] using this
  have ha0 : a = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_injective_forall_mem Nat.cast_injective
    intro n; exact hroots n
  exact nonZeroDivisors.coe_ne_zero ⟨a, ha⟩ ha0

end Tor235621

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_235621.main := by
  refine ⟨⟨ℚ, ℕ → ℚ, inferInstance, inferInstance, inferInstance, inferInstance, Tor235621.T,
    Tor235621.not_direct⟩, ?_⟩
  intro F V _ _ _ T hfree
  set t := Submodule.torsion F[X] (Module.AEval' T)
  have : Module.Projective F[X] (Module.AEval' T ⧸ t) := Module.Projective.of_free
  obtain ⟨h, hh⟩ := Module.projective_lifting_property t.mkQ LinearMap.id t.mkQ_surjective
  have hq : ∀ y, t.mkQ (h y) = y := fun y => LinearMap.congr_fun hh y
  refine ⟨LinearMap.range h, ⟨?_, ?_⟩⟩
  · rw [Submodule.disjoint_def]
    rintro x hx ⟨y, rfl⟩
    have : y = 0 := by
      rw [← hq y]
      exact (Submodule.Quotient.mk_eq_zero t).mpr hx
    rw [this, map_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro x
    refine Submodule.mem_sup.mpr ⟨x - h (t.mkQ x), ?_, h (t.mkQ x), ⟨_, rfl⟩, sub_add_cancel _ _⟩
    rw [← Submodule.Quotient.mk_eq_zero t]
    have := hq (t.mkQ x)
    simp only [Submodule.mkQ_apply] at this ⊢
    rw [Submodule.Quotient.mk_sub, this, sub_self]
