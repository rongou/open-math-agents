import OMAStatements.S_mo_281759
import Mathlib

open Polynomial TensorProduct

namespace OMA.S_mo_281759

lemma root_pow (p : ℕ) : (AdjoinRoot.root ((X : (ZMod p)[X]) ^ p - 1)) ^ p = 1 := by
  have := AdjoinRoot.eval₂_root ((X : (ZMod p)[X]) ^ p - 1)
  simp at this
  exact sub_eq_zero.mp this

end OMA.S_mo_281759

open OMA.S_mo_281759 in
noncomputable def invL (p : ℕ) : A p →ₐ[ZMod p] A p ⊗[ZMod p] A p :=
  AdjoinRoot.liftAlgHom ((X : (ZMod p)[X]) ^ p - 1) (Algebra.ofId (ZMod p) _)
    (AdjoinRoot.root _ ⊗ₜ (AdjoinRoot.root _ ^ (p - 1))) (by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_one, Algebra.TensorProduct.tmul_pow, root_pow]
      rw [← pow_mul, mul_comm, pow_mul, root_pow, one_pow, Algebra.TensorProduct.one_def,
        sub_self])

open OMA.S_mo_281759 in
noncomputable def inv (p : ℕ) : A p ⊗[ZMod p] A p →ₐ[ZMod p] A p ⊗[ZMod p] A p :=
  Algebra.TensorProduct.lift (invL p) Algebra.TensorProduct.includeRight
    (fun _ _ => Commute.all _ _)

open OMA.S_mo_281759 in
lemma graph_inv (p : ℕ) (hp : 0 < p) : (graph p).comp (inv p) = AlgHom.id _ _ := by
  apply Algebra.TensorProduct.ext
  · apply AdjoinRoot.algHom_ext
    simp [inv, invL, graph, act]
    rw [← pow_succ', Nat.sub_add_cancel hp, root_pow]
  · apply AdjoinRoot.algHom_ext
    simp [inv, invL, graph, act]

theorem OMA.solution : type_of% @OMA.S_mo_281759.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro y
    exact ⟨inv p y, by simpa using congrArg (fun f => f y) (graph_inv p hp.pos)⟩
  · intro h
    have hr : IsReduced (OMA.S_mo_281759.A p) :=
      Algebra.FormallyUnramified.isReduced_of_field (ZMod p) _
    have hdeg : ((X : (ZMod p)[X]) ^ p - 1).natDegree = p := by
      simpa using natDegree_X_pow_sub_C (n := p) (r := (1 : ZMod p))
    have : CharP (OMA.S_mo_281759.A p) p := charP_of_injective_algebraMap
      (AdjoinRoot.of.injective_of_degree_ne_zero (by
        rw [degree_eq_natDegree (by simpa using X_pow_sub_C_ne_zero hp.pos (1 : ZMod p)), hdeg]
        exact_mod_cast hp.ne_zero)) p
    set x := AdjoinRoot.root ((X : (ZMod p)[X]) ^ p - 1)
    have h1 : (x - 1) ^ p = 0 := by
      rw [sub_pow_char, OMA.S_mo_281759.root_pow, one_pow, sub_self]
    have h2 : x - 1 = 0 := hr.eq_zero _ ⟨p, h1⟩
    have h3 : ((X : (ZMod p)[X]) ^ p - 1) ∣ (X - 1) := by
      rw [← AdjoinRoot.mk_eq_zero]; simpa [x] using h2
    have hne : (X - 1 : (ZMod p)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod p)
    have := Polynomial.natDegree_le_of_dvd h3 hne
    rw [hdeg] at this
    have h4 : (X - 1 : (ZMod p)[X]).natDegree = 1 := by simpa using natDegree_X_sub_C (1 : ZMod p)
    rw [h4] at this
    exact absurd this (by have := hp.two_le; omega)
