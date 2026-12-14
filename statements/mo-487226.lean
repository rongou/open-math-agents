import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Explicit chain map for coproduct in cyclic homology (MO-487226)

For any field `k` and unital `k`-algebras `A, A'`, we define the normalized Hochschild
`(b, B)`-mixed complexes `B(A)`, `B(A')`, `B(A ⊗ A')`, the tensor-product mixed complex
`B(A) ⊗ B(A')`, their total complexes `Tot(B(·))`, and the classical Hochschild
Alexander-Whitney map `AW : C̄_n(A ⊗ A') → ⊕_{p+q=n} C̄_p(A) ⊗ C̄_q(A')`.

We state that there exists a chain map
`Φ : Tot(B(A ⊗ A')) → Tot(B(A) ⊗ B(A'))`
which is a quasi-isomorphism and extends the Hochschild Alexander-Whitney map on the
degree-0 `u`-component.
-/

open scoped TensorProduct

namespace OMA.S_mo_487226

universe u

section Hochschild

variable (k : Type u) [CommRing k] (A : Type u) [Ring A] [Algebra k A]

/-- The unnormalized Hochschild `n`-chains `A^{⊗(n+1)}` over `k`. -/
abbrev HochschildChain (n : ℕ) : Type u :=
  PiTensorProduct k (fun _ : Fin (n + 1) => A)

/-- Helper to cast along `m = n` in a graded `k`-module. -/
def gradedCast {obj : ℕ → Type u} [∀ n, AddCommGroup (obj n)] [∀ n, Module k (obj n)]
    {m n : ℕ} (h : m = n) : obj m →ₗ[k] obj n :=
  h ▸ LinearMap.id

/-- Helper to lift a coordinatewise-linear map on tuples to `PiTensorProduct`. -/
noncomputable def mkTprodLinear {m n : ℕ}
    (F : (Fin m → A) → (Fin n → A))
    (idx : Fin m → Fin n)
    (G : ∀ (_ : Fin m), (Fin m → A) → A →ₗ[k] A)
    (hupd : ∀ a i z, F (Function.update a i z) = Function.update (F a) (idx i) (G i a z)) :
    PiTensorProduct k (fun _ : Fin m => A) →ₗ[k] PiTensorProduct k (fun _ : Fin n => A) :=
  PiTensorProduct.lift
    { toFun := fun a => PiTensorProduct.tprod k (F a)
      map_update_add' := @fun inst a i x y => by
        have hinst : inst = instDecidableEqFin m := Subsingleton.elim _ _; subst hinst
        rw [hupd, map_add, MultilinearMap.map_update_add, ← hupd, ← hupd]
      map_update_smul' := @fun inst a i c x => by
        have hinst : inst = instDecidableEqFin m := Subsingleton.elim _ _; subst hinst
        rw [hupd, map_smul, MultilinearMap.map_update_smul, ← hupd] }

/-- The `i`-th Hochschild face map `d_i : C_{n+1}(A) → C_n(A)`. -/
noncomputable def hochschildFace (n : ℕ) (i : Fin (n + 2)) :
    HochschildChain k A (n + 1) →ₗ[k] HochschildChain k A n :=
  mkTprodLinear k A
    (F := fun a j =>
      if h : i.1 < n + 1 then
        if j.1 < i.1 then a ⟨j.1, by omega⟩
        else if j.1 = i.1 then a ⟨i.1, i.2⟩ * a ⟨i.1 + 1, by omega⟩
        else a ⟨j.1 + 1, by omega⟩
      else
        if j.1 = 0 then a ⟨n + 1, by omega⟩ * a ⟨0, by omega⟩
        else a ⟨j.1, by omega⟩)
    (idx := fun m =>
      if h : i.1 < n + 1 then
        if hm : m.1 ≤ i.1 then ⟨m.1, by omega⟩ else ⟨m.1 - 1, by omega⟩
      else
        if hm : m.1 = n + 1 then ⟨0, by omega⟩ else ⟨m.1, by omega⟩)
    (G := fun m a =>
      if h : i.1 < n + 1 then
        if m.1 = i.1 then LinearMap.mulRight k (a ⟨i.1 + 1, by omega⟩)
        else if m.1 = i.1 + 1 then LinearMap.mulLeft k (a ⟨i.1, i.2⟩)
        else LinearMap.id
      else
        if m.1 = 0 then LinearMap.mulLeft k (a ⟨n + 1, by omega⟩)
        else if m.1 = n + 1 then LinearMap.mulRight k (a ⟨0, by omega⟩)
        else LinearMap.id)
    (hupd := by
      intro a m z
      ext j
      by_cases hi : i.1 < n + 1
      · simp only [hi, dite_true]
        by_cases hj1 : j.1 < i.1
        · by_cases hm : m.1 ≤ i.1
          · simp only [hj1, ite_true, hm, dite_true]
            by_cases hjm : j.1 = m.1
            · have hjm' : j = ⟨m.1, by omega⟩ := Fin.ext hjm
              have h1 : m.1 ≠ i.1 := by omega
              have h2 : m.1 ≠ i.1 + 1 := by omega
              have hfin : (⟨j.1, by omega⟩ : Fin (n + 2)) = m := Fin.ext hjm
              rw [hfin, hjm', Function.update_self, Function.update_self]
              simp [h1, h2]
            · have hjm' : j ≠ ⟨m.1, by omega⟩ := fun h => hjm (congrArg Fin.val h)
              have hne : (⟨j.1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => hjm (congrArg Fin.val h)
              rw [Function.update_of_ne hjm', Function.update_of_ne hne]
              simp [hj1]
          · simp only [hj1, ite_true, hm, dite_false]
            have hjm' : j ≠ ⟨m.1 - 1, by omega⟩ := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            have hne : (⟨j.1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [Function.update_of_ne hjm', Function.update_of_ne hne]
            simp [hj1]
        · by_cases hj2 : j.1 = i.1
          · simp only [hj2, ite_true]
            by_cases hm1 : m.1 = i.1
            · have hle : m.1 ≤ i.1 := by omega
              have hjm' : j = ⟨m.1, by omega⟩ := Fin.ext (by dsimp; omega)
              have hmi : (⟨i.1, i.2⟩ : Fin (n + 2)) = m := Fin.ext hm1.symm
              have hne : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [dif_pos hle, if_neg (lt_irrefl _), hmi, Function.update_self,
                Function.update_of_ne hne, if_pos hm1, LinearMap.mulRight_apply]
              simp only [Function.update, hjm', dite_true, eqRec_eq_cast, cast_eq]
            · by_cases hm2 : m.1 = i.1 + 1
              · have hle : ¬ (m.1 ≤ i.1) := by omega
                have hjm' : j = ⟨m.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hmi : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) = m := Fin.ext hm2.symm
                have hne : (⟨i.1, i.2⟩ : Fin (n + 2)) ≠ m := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [dif_neg hle, if_neg (lt_irrefl _), hmi, Function.update_self,
                  Function.update_of_ne hne, if_neg hm1, if_pos hm2, LinearMap.mulLeft_apply]
                simp only [Function.update, hjm', dite_true, eqRec_eq_cast, cast_eq]
              · have hne1 : (⟨i.1, i.2⟩ : Fin (n + 2)) ≠ m := fun h =>
                  hm1 (congrArg Fin.val h).symm
                have hne2 : (⟨i.1 + 1, by omega⟩ : Fin (n + 2)) ≠ m := fun h =>
                  hm2 (congrArg Fin.val h).symm
                rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                by_cases hle : m.1 ≤ i.1
                · have hjm' : j ≠ ⟨m.1, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hle, Function.update_of_ne hjm', hj2]
                · have hjm' : j ≠ ⟨m.1 - 1, by omega⟩ := fun h => by
                    have := congrArg Fin.val h; dsimp at this; omega
                  simp [hle, Function.update_of_ne hjm', hj2]
          · simp only [hj1, hj2, ite_false]
            by_cases hle : m.1 ≤ i.1
            · have hjm' : j ≠ ⟨m.1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne : (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              simp [hle, Function.update_of_ne hjm', Function.update_of_ne hne, hj1, hj2]
            · simp only [hle, dite_false]
              by_cases hjm : j.1 = m.1 - 1
              · have hjm' : j = ⟨m.1 - 1, by omega⟩ := Fin.ext hjm
                have h1 : m.1 ≠ i.1 := by omega
                have h2 : m.1 ≠ i.1 + 1 := by omega
                have hfin : (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) = m := Fin.ext (by dsimp; omega)
                rw [hfin, hjm', Function.update_self, Function.update_self]
                simp [h1, h2]
              · have hjm' : j ≠ ⟨m.1 - 1, by omega⟩ := fun h => hjm (congrArg Fin.val h)
                have hne : (⟨j.1 + 1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => by
                  have := congrArg Fin.val h; dsimp at this; omega
                rw [Function.update_of_ne hjm', Function.update_of_ne hne]
                simp [hj1, hj2]
      · simp only [hi, dite_false]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, ite_true]
          by_cases hm0 : m.1 = 0
          · have hmn : ¬ (m.1 = n + 1) := by omega
            have hjm' : j = ⟨m.1, by omega⟩ := Fin.ext (by dsimp; omega)
            have hm0' : (⟨0, by omega⟩ : Fin (n + 2)) = m := Fin.ext hm0.symm
            have hne : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            rw [dif_neg hmn, hjm', Function.update_self, hm0', Function.update_self,
              Function.update_of_ne hne, if_pos hm0, LinearMap.mulLeft_apply]
          · by_cases hmn : m.1 = n + 1
            · have hjm' : j = ⟨0, by omega⟩ := Fin.ext hj0
              have hmn' : (⟨n + 1, by omega⟩ : Fin (n + 2)) = m := Fin.ext hmn.symm
              have hne : (⟨0, by omega⟩ : Fin (n + 2)) ≠ m := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rw [dif_pos hmn, hjm', Function.update_self, hmn', Function.update_self,
                Function.update_of_ne hne, if_neg hm0, if_pos hmn, LinearMap.mulRight_apply]
            · have hjm' : j ≠ ⟨m.1, by omega⟩ := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne1 : (⟨n + 1, by omega⟩ : Fin (n + 2)) ≠ m := fun h =>
                hmn (congrArg Fin.val h).symm
              have hne2 : (⟨0, by omega⟩ : Fin (n + 2)) ≠ m := fun h =>
                hm0 (congrArg Fin.val h).symm
              simp only [hmn, dite_false, Function.update_of_ne hjm', Function.update_of_ne hne1,
                Function.update_of_ne hne2, hj0, ite_true]
        · simp only [hj0, ite_false]
          by_cases hmn : m.1 = n + 1
          · have hjm' : j ≠ ⟨0, by omega⟩ := fun h => hj0 (congrArg Fin.val h)
            have hne : (⟨j.1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            simp only [hmn, dite_true, Function.update_of_ne hjm', Function.update_of_ne hne,
              hj0, ite_false]
          · simp only [hmn, dite_false]
            by_cases hjm : j.1 = m.1
            · have hjm' : j = ⟨m.1, by omega⟩ := Fin.ext hjm
              have hm0 : ¬ (m.1 = 0) := by omega
              have hfin : (⟨j.1, by omega⟩ : Fin (n + 2)) = m := Fin.ext hjm
              rw [hfin, hjm', Function.update_self, Function.update_self]
              simp [hm0]
            · have hjm' : j ≠ ⟨m.1, by omega⟩ := fun h => hjm (congrArg Fin.val h)
              have hne : (⟨j.1, by omega⟩ : Fin (n + 2)) ≠ m := fun h => hjm (congrArg Fin.val h)
              rw [Function.update_of_ne hjm', Function.update_of_ne hne]
              simp [hj0])

/-- The `i`-th Hochschild degeneracy map `s_i : C_n(A) → C_{n+1}(A)`, inserting `1` after `i`. -/
noncomputable def hochschildDegen (n : ℕ) (i : Fin (n + 1)) :
    HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
  mkTprodLinear k A
    (F := fun a j =>
      if hj : j.1 ≤ i.1 then a ⟨j.1, by omega⟩
      else if j.1 = i.1 + 1 then 1
      else a ⟨j.1 - 1, by omega⟩)
    (idx := fun m => if m.1 ≤ i.1 then ⟨m.1, by omega⟩ else ⟨m.1 + 1, by omega⟩)
    (G := fun _ _ => LinearMap.id)
    (hupd := by
      intro a m z
      ext j
      by_cases hm : m.1 ≤ i.1
      · simp only [hm, ite_true]
        by_cases hjm : j.1 = m.1
        · have hjm' : j = ⟨m.1, by omega⟩ := Fin.ext hjm
          have hfin : (⟨j.1, by omega⟩ : Fin (n + 1)) = m := Fin.ext hjm
          have hjle : j.1 ≤ i.1 := by omega
          rw [dif_pos hjle, hfin, hjm', Function.update_self, Function.update_self,
            LinearMap.id_apply]
        · have hjm' : j ≠ ⟨m.1, by omega⟩ := fun h => hjm (congrArg Fin.val h)
          rw [Function.update_of_ne hjm']
          by_cases h1 : j.1 ≤ i.1
          · simp only [h1, dite_true]
            have hne : (⟨j.1, by omega⟩ : Fin (n + 1)) ≠ m := fun h => hjm (congrArg Fin.val h)
            exact Function.update_of_ne hne z a
          · simp only [h1, dite_false]
            by_cases h2 : j.1 = i.1 + 1
            · simp [h2]
            · simp only [h2, ite_false]
              have hne : (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) ≠ m := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              exact Function.update_of_ne hne z a
      · simp only [hm, ite_false]
        by_cases hjm : j.1 = m.1 + 1
        · have hjm' : j = ⟨m.1 + 1, by omega⟩ := Fin.ext hjm
          have h1 : ¬ (j.1 ≤ i.1) := by omega
          have h2 : j.1 ≠ i.1 + 1 := by omega
          have hfin : (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) = m := Fin.ext (by dsimp; omega)
          rw [dif_neg h1, if_neg h2, hfin, hjm', Function.update_self, Function.update_self,
            LinearMap.id_apply]
        · have hjm' : j ≠ ⟨m.1 + 1, by omega⟩ := fun h => hjm (congrArg Fin.val h)
          rw [Function.update_of_ne hjm']
          by_cases h1 : j.1 ≤ i.1
          · simp only [h1, dite_true]
            have hne : (⟨j.1, by omega⟩ : Fin (n + 1)) ≠ m := fun h => by
              have := congrArg Fin.val h; dsimp at this; omega
            exact Function.update_of_ne hne z a
          · simp only [h1, dite_false]
            by_cases h2 : j.1 = i.1 + 1
            · simp [h2]
            · simp only [h2, ite_false]
              have hne : (⟨j.1 - 1, by omega⟩ : Fin (n + 1)) ≠ m := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              exact Function.update_of_ne hne z a)

/-- The submodule of degenerate Hochschild `n`-chains. -/
noncomputable def degenSubmodule : ∀ n : ℕ, Submodule k (HochschildChain k A n)
  | 0 => ⊥
  | n + 1 => ⨆ i : Fin (n + 1), LinearMap.range (hochschildDegen k A n i)

/-- The normalized Hochschild `n`-chain module `C̄_n(A) = C_n(A) / D_n(A)`. -/
abbrev NormHochschild (n : ℕ) : Type u :=
  HochschildChain k A n ⧸ degenSubmodule k A n

/-- The unnormalized Hochschild boundary `b : C_{n+1}(A) → C_n(A)`. -/
noncomputable def hochschildBoundaryRaw (n : ℕ) :
    HochschildChain k A (n + 1) →ₗ[k] HochschildChain k A n :=
  ∑ i : Fin (n + 2), ((-1 : k) ^ i.1) • hochschildFace k A n i

/-- The `i`-th cyclic shift term `(1, a_{n+1-i}, ..., a_n, a_0, ..., a_{n-i})` of Connes `B`. -/
noncomputable def connesTermRaw (n : ℕ) (i : Fin (n + 1)) :
    HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
  mkTprodLinear k A
    (F := fun a j =>
      if j.1 = 0 then 1
      else a ⟨(j.1 - 1 + (n + 1 - i.1)) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
    (idx := fun m => ⟨(m.1 + i.1) % (n + 1) + 1, by
      have h := Nat.mod_lt (m.1 + i.1) (Nat.succ_pos n); exact Nat.add_lt_add_right h 1⟩)
    (G := fun _ _ => LinearMap.id)
    (hupd := by
      intro a m z
      ext j
      let j0 : Fin (n + 2) := ⟨(m.1 + i.1) % (n + 1) + 1,
        Nat.add_lt_add_right (Nat.mod_lt (m.1 + i.1) (Nat.succ_pos n)) 1⟩
      by_cases hj : j = j0
      · subst hj
        have hmod : ((m.1 + i.1) % (n + 1) + (n + 1 - i.1)) % (n + 1) = m.1 := by
          rw [Nat.mod_add_mod]
          have h1 : m.1 + i.1 + (n + 1 - i.1) = m.1 + (n + 1) := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
        have hfin : (⟨((m.1 + i.1) % (n + 1) + 1 - 1 + (n + 1 - i.1)) % (n + 1),
            Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) = m := by
          ext; simpa only [Nat.add_sub_cancel] using hmod
        change (if (m.1 + i.1) % (n + 1) + 1 = 0 then 1
          else Function.update a m z
            ⟨((m.1 + i.1) % (n + 1) + 1 - 1 + (n + 1 - i.1)) % (n + 1),
              Nat.mod_lt _ (Nat.succ_pos n)⟩) = _
        rw [if_neg (Nat.succ_ne_zero _), hfin, Function.update_self, Function.update_self,
          LinearMap.id_apply]
      · rw [Function.update_of_ne hj]
        split_ifs with h0
        · rfl
        · apply Function.update_of_ne
          intro heq
          have hval : (j.1 - 1 + (n + 1 - i.1)) % (n + 1) = m.1 := congrArg Fin.val heq
          apply hj; ext
          have hmod : (m.1 + i.1) % (n + 1) = j.1 - 1 := by
            rw [← hval, Nat.mod_add_mod]
            have h1 : j.1 - 1 + (n + 1 - i.1) + i.1 = j.1 - 1 + (n + 1) := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          show j.1 = (m.1 + i.1) % (n + 1) + 1
          omega)

/-- The unnormalized Connes boundary operator `B : C_n(A) → C_{n+1}(A)`. -/
noncomputable def connesBoundaryRaw (n : ℕ) :
    HochschildChain k A n →ₗ[k] HochschildChain k A (n + 1) :=
  ∑ i : Fin (n + 1), ((-1 : k) ^ (n * i.1)) • connesTermRaw k A n i

/-- The normalized Hochschild boundary `b : C̄_{n+1}(A) → C̄_n(A)`. -/
noncomputable def normHochschild_b (n : ℕ) :
    NormHochschild k A (n + 1) →ₗ[k] NormHochschild k A n :=
  Submodule.mapQ (degenSubmodule k A (n + 1)) (degenSubmodule k A n)
    (hochschildBoundaryRaw k A n)
    (by
      have hfd0 : ∀ (i : Fin 2) (j : Fin 1),
          (hochschildFace k A 0 i).comp (hochschildDegen k A 0 j) = LinearMap.id := fun i j => by
          apply PiTensorProduct.ext; ext a
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
            hochschildFace, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod,
            MultilinearMap.coe_mk]
          congr 1; funext t
          by_cases hi : i.1 = 0
          · rw [dif_pos (by omega : i.1 < 1), if_neg (by omega : ¬ (t.1 < i.1)),
              if_pos (by omega : t.1 = i.1), dif_pos (by omega : i.1 ≤ j.1),
              dif_neg (by omega : ¬ (i.1 + 1 ≤ j.1)), if_pos (by omega : i.1 + 1 = j.1 + 1), mul_one]
            congr 1; ext; dsimp; omega
          · rw [dif_neg (by omega : ¬ (i.1 < 1)), if_pos (by omega : t.1 = 0),
              dif_neg (by omega : ¬ (1 ≤ j.1)), if_pos (by omega : (1 : ℕ) = j.1 + 1),
              dif_pos (by omega : (0 : ℕ) ≤ j.1), one_mul]
            congr 1; ext; dsimp; omega

      have hfds : ∀ (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 2)),
          (hochschildFace k A (m + 1) i).comp (hochschildDegen k A (m + 1) j) =
            if h1 : i.1 < j.1 then
              (hochschildDegen k A m ⟨j.1 - 1, by omega⟩).comp
                (hochschildFace k A m ⟨i.1, by omega⟩)
            else if h2 : i.1 = j.1 ∨ i.1 = j.1 + 1 then LinearMap.id
            else
              (hochschildDegen k A m ⟨j.1, by omega⟩).comp
                (hochschildFace k A m ⟨i.1 - 1, by omega⟩) := fun m i j => by
          apply PiTensorProduct.ext; ext a
          simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
            hochschildFace, hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod,
            MultilinearMap.coe_mk]
          by_cases h1 : i.1 < j.1
          · simp only [h1, dite_true, LinearMap.comp_apply, PiTensorProduct.lift.tprod,
              MultilinearMap.coe_mk]
            congr 1; funext t
            simp only [show i.1 < m + 2 by omega, show i.1 < m + 1 by omega, dite_true]
            by_cases ht1 : t.1 < i.1
            · rw [if_pos ht1, dif_pos (by omega : t.1 ≤ j.1), dif_pos (by omega : t.1 ≤ j.1 - 1),
                if_pos ht1]
            · by_cases ht2 : t.1 = i.1
              · rw [if_neg ht1, if_pos ht2, dif_pos (by omega : i.1 ≤ j.1),
                  dif_pos (by omega : i.1 + 1 ≤ j.1), dif_pos (by omega : t.1 ≤ j.1 - 1),
                  if_neg ht1, if_pos ht2]
              · by_cases ht3 : t.1 + 1 ≤ j.1
                · rw [if_neg ht1, if_neg ht2, dif_pos ht3, dif_pos (by omega : t.1 ≤ j.1 - 1),
                    if_neg ht1, if_neg ht2]
                · by_cases ht4 : t.1 = j.1
                  · rw [if_neg ht1, if_neg ht2, dif_neg ht3, if_pos (by omega : t.1 + 1 = j.1 + 1),
                      dif_neg (by omega : ¬ (t.1 ≤ j.1 - 1)), if_pos (by omega : t.1 = j.1 - 1 + 1)]
                  · rw [if_neg ht1, if_neg ht2, dif_neg ht3, if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1)),
                      dif_neg (by omega : ¬ (t.1 ≤ j.1 - 1)), if_neg (by omega : ¬ (t.1 = j.1 - 1 + 1)),
                      if_neg (by omega : ¬ (t.1 - 1 < i.1)), if_neg (by omega : ¬ (t.1 - 1 = i.1))]
                    congr 1; ext; dsimp; omega
          · simp only [h1, dite_false]
            by_cases h2 : i.1 = j.1 ∨ i.1 = j.1 + 1
            · simp only [h2, dite_true, LinearMap.id_apply]
              congr 1; funext t
              rcases h2 with h2 | h2
              · rw [dif_pos (by omega : i.1 < m + 2)]
                by_cases ht1 : t.1 < i.1
                · rw [if_pos ht1, dif_pos (by omega : t.1 ≤ j.1)]
                · by_cases ht2 : t.1 = i.1
                  · rw [if_neg ht1, if_pos ht2, dif_pos (by omega : i.1 ≤ j.1),
                      dif_neg (by omega : ¬ (i.1 + 1 ≤ j.1)),
                      if_pos (by omega : i.1 + 1 = j.1 + 1), mul_one]
                    congr 1; ext; dsimp; omega
                  · rw [if_neg ht1, if_neg ht2, dif_neg (by omega : ¬ (t.1 + 1 ≤ j.1)),
                      if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1))]
                    congr 1
              · by_cases hi_lt : i.1 < m + 2
                · rw [dif_pos hi_lt]
                  by_cases ht1 : t.1 < i.1
                  · rw [if_pos ht1, dif_pos (by omega : t.1 ≤ j.1)]
                  · by_cases ht2 : t.1 = i.1
                    · rw [if_neg ht1, if_pos ht2, dif_neg (by omega : ¬ (i.1 ≤ j.1)),
                        if_pos h2, dif_neg (by omega : ¬ (i.1 + 1 ≤ j.1)),
                        if_neg (by omega : ¬ (i.1 + 1 = j.1 + 1)), one_mul]
                      congr 1; ext; dsimp; omega
                    · rw [if_neg ht1, if_neg ht2, dif_neg (by omega : ¬ (t.1 + 1 ≤ j.1)),
                        if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1))]
                      congr 1
                · rw [dif_neg hi_lt]
                  by_cases ht0 : t.1 = 0
                  · rw [if_pos ht0, dif_neg (by omega : ¬ (m + 2 ≤ j.1)),
                      if_pos (by omega : m + 2 = j.1 + 1), dif_pos (by omega : (0 : ℕ) ≤ j.1), one_mul]
                    congr 1; ext; dsimp; omega
                  · rw [if_neg ht0, dif_pos (by omega : t.1 ≤ j.1)]
            · simp only [h2, dite_false, LinearMap.comp_apply, PiTensorProduct.lift.tprod,
                MultilinearMap.coe_mk]
              congr 1; funext t
              by_cases hi_lt : i.1 < m + 2
              · simp only [hi_lt, show i.1 - 1 < m + 1 by omega, dite_true]
                by_cases ht1 : t.1 ≤ j.1
                · rw [if_pos (by omega : t.1 < i.1), dif_pos ht1, dif_pos ht1,
                    if_pos (by omega : t.1 < i.1 - 1)]
                · by_cases ht2 : t.1 = j.1 + 1
                  · rw [if_pos (by omega : t.1 < i.1), dif_neg ht1, if_pos ht2, dif_neg ht1, if_pos ht2]
                  · by_cases ht3 : t.1 < i.1
                    · rw [if_pos ht3, dif_neg ht1, if_neg ht2, dif_neg ht1, if_neg ht2,
                        if_pos (by omega : t.1 - 1 < i.1 - 1)]
                    · by_cases ht4 : t.1 = i.1
                      · rw [if_neg ht3, if_pos ht4, dif_neg (by omega : ¬ (i.1 ≤ j.1)),
                          if_neg (by omega : ¬ (i.1 = j.1 + 1)),
                          dif_neg (by omega : ¬ (i.1 + 1 ≤ j.1)),
                          if_neg (by omega : ¬ (i.1 + 1 = j.1 + 1)),
                          dif_neg ht1, if_neg ht2,
                          if_neg (by omega : ¬ (t.1 - 1 < i.1 - 1)),
                          if_pos (by omega : t.1 - 1 = i.1 - 1)]
                        congr 1; congr 1; ext; dsimp; omega
                      · rw [if_neg ht3, if_neg ht4, dif_neg (by omega : ¬ (t.1 + 1 ≤ j.1)),
                          if_neg (by omega : ¬ (t.1 + 1 = j.1 + 1)),
                          dif_neg ht1, if_neg ht2,
                          if_neg (by omega : ¬ (t.1 - 1 < i.1 - 1)),
                          if_neg (by omega : ¬ (t.1 - 1 = i.1 - 1))]
                        congr 1; ext; dsimp; omega
              · simp only [hi_lt, show ¬ (i.1 - 1 < m + 1) by omega, dite_false]
                by_cases ht0 : t.1 = 0
                · rw [if_pos ht0, dif_neg (by omega : ¬ (m + 2 ≤ j.1)),
                    if_neg (by omega : ¬ (m + 2 = j.1 + 1)), dif_pos (by omega : (0 : ℕ) ≤ j.1),
                    dif_pos (by omega : t.1 ≤ j.1), if_pos ht0]
                  congr 1
                · by_cases ht1 : t.1 ≤ j.1
                  · rw [if_neg ht0, dif_pos ht1, dif_pos ht1, if_neg ht0]
                  · by_cases ht2 : t.1 = j.1 + 1
                    · rw [if_neg ht0, dif_neg ht1, if_pos ht2, dif_neg ht1, if_pos ht2]
                    · rw [if_neg ht0, dif_neg ht1, if_neg ht2, dif_neg ht1, if_neg ht2,
                        if_neg (by omega : ¬ (t.1 - 1 = 0))]

      have hmaps : Submodule.map (hochschildBoundaryRaw k A n) (degenSubmodule k A (n + 1)) ≤
          degenSubmodule k A n := by
        rw [degenSubmodule, Submodule.map_iSup]
        refine iSup_le fun j => ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        simp only [hochschildBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply]
        have hterm : ∀ i : Fin (n + 2),
            hochschildFace k A n i (hochschildDegen k A n j x) =
              ((hochschildFace k A n i).comp (hochschildDegen k A n j)) x := fun _ => rfl
        simp_rw [hterm]
        cases n with
        | zero =>
          simp_rw [hfd0]
          rw [Fin.sum_univ_two]
          simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
            LinearMap.id_apply, add_neg_cancel]
          exact Submodule.zero_mem _
        | succ m =>
          simp_rw [hfds]
          have hcancel :
              ((-1 : k) ^ j.1) • x + ((-1 : k) ^ (j.1 + 1)) • x = 0 := by
            rw [pow_succ, mul_smul, neg_one_smul, smul_neg, add_neg_cancel]
          have hsplit :
              (∑ i : Fin (m + 3), ((-1 : k) ^ i.1) •
                (if h1 : i.1 < j.1 then
                  (hochschildDegen k A m ⟨j.1 - 1, by omega⟩).comp
                    (hochschildFace k A m ⟨i.1, by omega⟩)
                else if h2 : i.1 = j.1 ∨ i.1 = j.1 + 1 then LinearMap.id
                else
                  (hochschildDegen k A m ⟨j.1, by omega⟩).comp
                    (hochschildFace k A m ⟨i.1 - 1, by omega⟩)) x) =
              (∑ i : Fin (m + 3),
                if i.1 = j.1 ∨ i.1 = j.1 + 1 then ((-1 : k) ^ i.1) • x else 0) +
              (∑ i : Fin (m + 3),
                if h1 : i.1 < j.1 then
                  ((-1 : k) ^ i.1) •
                    ((hochschildDegen k A m ⟨j.1 - 1, by omega⟩).comp
                      (hochschildFace k A m ⟨i.1, by omega⟩)) x
                else if h2 : i.1 = j.1 ∨ i.1 = j.1 + 1 then 0
                else
                  ((-1 : k) ^ i.1) •
                    ((hochschildDegen k A m ⟨j.1, by omega⟩).comp
                      (hochschildFace k A m ⟨i.1 - 1, by omega⟩)) x) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases h1 : i.1 < j.1
            · have h2 : ¬ (i.1 = j.1 ∨ i.1 = j.1 + 1) := by omega
              simp [h1, h2]
            · by_cases h2 : i.1 = j.1 ∨ i.1 = j.1 + 1
              · simp [h1, h2]
              · simp [h1, h2]
          rw [hsplit]
          have hzero :
              (∑ i : Fin (m + 3),
                if i.1 = j.1 ∨ i.1 = j.1 + 1 then ((-1 : k) ^ i.1) • x else 0) = 0 := by
            let j0 : Fin (m + 3) := ⟨j.1, by omega⟩
            let j1 : Fin (m + 3) := ⟨j.1 + 1, by omega⟩
            have hne : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; dsimp [j0, j1] at this; omega
            have hfilt : (Finset.univ.filter (fun i : Fin (m + 3) => i.1 = j.1 ∨ i.1 = j.1 + 1)) =
                {j0, j1} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton, Fin.ext_iff, j0, j1]
            rw [← Finset.sum_filter, hfilt, Finset.sum_pair hne]
            exact hcancel
          rw [hzero, zero_add]
          refine Submodule.sum_mem _ fun i _ => ?_
          by_cases h1 : i.1 < j.1
          · simp only [h1, dite_true]
            refine Submodule.smul_mem _ _ ?_
            refine Submodule.mem_iSup_of_mem ⟨j.1 - 1, by omega⟩ ?_
            exact ⟨hochschildFace k A m ⟨i.1, by omega⟩ x, rfl⟩
          · simp only [h1, dite_false]
            by_cases h2 : i.1 = j.1 ∨ i.1 = j.1 + 1
            · simp only [h2, dite_true]; exact Submodule.zero_mem _
            · simp only [h2, dite_false]
              refine Submodule.smul_mem _ _ ?_
              refine Submodule.mem_iSup_of_mem ⟨j.1, by omega⟩ ?_
              exact ⟨hochschildFace k A m ⟨i.1 - 1, by omega⟩ x, rfl⟩

      intro x hx
      exact hmaps ⟨x, hx, rfl⟩)

/-- The normalized Connes boundary `B : C̄_n(A) → C̄_{n+1}(A)`. -/
noncomputable def normHochschild_B (n : ℕ) :
    NormHochschild k A n →ₗ[k] NormHochschild k A (n + 1) :=
  Submodule.mapQ (degenSubmodule k A n) (degenSubmodule k A (n + 1))
    (connesBoundaryRaw k A n)
    (by
      have htprod : ∀ {n : ℕ} (a : Fin (n + 2) → A) (r : Fin (n + 1)),
          a ⟨r.1 + 1, by omega⟩ = 1 →
          PiTensorProduct.tprod k a ∈ degenSubmodule k A (n + 1) := fun {n} a r hr => by
          refine Submodule.mem_iSup_of_mem r ?_
          refine ⟨PiTensorProduct.tprod k fun j : Fin (n + 1) =>
            if j.1 ≤ r.1 then a ⟨j.1, by omega⟩ else a ⟨j.1 + 1, by omega⟩, ?_⟩
          simp only [hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          congr 1; funext j
          by_cases h1 : j.1 ≤ r.1
          · simp [h1]
          · by_cases h2 : j.1 = r.1 + 1
            · rw [dif_neg h1, if_pos h2]
              have hfin : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext h2.symm
              rw [← hfin, hr]
            · have h3 : ¬ (j.1 - 1 ≤ r.1) := by omega
              have h4 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp; omega)
              rw [dif_neg h1, if_neg h2, if_neg h3, h4]

      have hmaps : Submodule.map (connesBoundaryRaw k A n) (degenSubmodule k A n) ≤
          degenSubmodule k A (n + 1) := by
        cases n with
        | zero => simp [degenSubmodule]
        | succ m =>
          rw [degenSubmodule, Submodule.map_iSup]
          refine iSup_le fun r => ?_
          rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          simp only [connesBoundaryRaw, LinearMap.sum_apply, LinearMap.smul_apply]
          refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
          induction x using PiTensorProduct.induction_on with
          | smul_tprod c a =>
            simp only [map_smul]
            refine Submodule.smul_mem _ _ ?_
            simp only [hochschildDegen, connesTermRaw, mkTprodLinear, PiTensorProduct.lift.tprod,
              MultilinearMap.coe_mk]
            let pos : Fin (m + 2) := ⟨(r.1 + 1 + i.1) % (m + 2), Nat.mod_lt _ (Nat.succ_pos _)⟩
            refine htprod _ pos ?_
            simp only [pos]
            have hmod : ((r.1 + 1 + i.1) % (m + 2) + (m + 2 - i.1)) % (m + 2) = r.1 + 1 := by
              rw [Nat.mod_add_mod]
              have h1 : r.1 + 1 + i.1 + (m + 2 - i.1) = r.1 + 1 + (m + 2) := by omega
              rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false,
              Nat.add_sub_cancel, hmod]
            have hle : ¬ (r.1 + 1 ≤ r.1) := by omega
            simp [hle]
          | add x y hx hy =>
            rw [map_add, map_add]; exact Submodule.add_mem _ hx hy

      intro x hx
      exact hmaps ⟨x, hx, rfl⟩)

end Hochschild

section MixedAndTot

variable (k : Type u) [CommRing k]

/-- A non-negatively graded `k`-module equipped with degree `-1` and degree `+1` operators `(b, B)`. -/
structure PreMixedComplex where
  obj : ℕ → Type u
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module k (obj n)]
  b : ∀ n, obj (n + 1) →ₗ[k] obj n
  B : ∀ n, obj n →ₗ[k] obj (n + 1)

instance (M : PreMixedComplex k) (n : ℕ) : AddCommGroup (M.obj n) := M.addCommGroup n
instance (M : PreMixedComplex k) (n : ℕ) : Module k (M.obj n) := M.module n

/-- The normalized Hochschild `(b, B)`-mixed complex of a `k`-algebra `A`. -/
noncomputable def normHochschildMixed (A : Type u) [Ring A] [Algebra k A] :
    PreMixedComplex k where
  obj := NormHochschild k A
  b := normHochschild_b k A
  B := normHochschild_B k A

/-- Tensor product `M ⊗ N` of two `(b, B)`-mixed complexes. -/
noncomputable def tensorMixed (M N : PreMixedComplex k) : PreMixedComplex k where
  obj n := ∀ p : Fin (n + 1), M.obj p.1 ⊗[k] N.obj (n - p.1)
  b n :=
    { toFun := fun x p =>
        (TensorProduct.map (M.b p.1)
          (gradedCast k (obj := N.obj) (by omega : (n + 1) - (p.1 + 1) = n - p.1)))
          (x ⟨p.1 + 1, by omega⟩) +
        ((-1 : k) ^ p.1) •
          (TensorProduct.map LinearMap.id
            ((N.b (n - p.1)).comp
              (gradedCast k (obj := N.obj) (by omega : (n + 1) - p.1 = n - p.1 + 1))))
            (x ⟨p.1, by omega⟩)
      map_add' := fun x y => by ext p; simp [map_add, smul_add]; abel
      map_smul' := fun c x => by ext p; simp [map_smul, smul_add, smul_comm c] }
  B n :=
    { toFun := fun x p =>
        (if h : 0 < p.1 then
          (TensorProduct.map
            ((gradedCast k (obj := M.obj) (by omega : p.1 - 1 + 1 = p.1)).comp (M.B (p.1 - 1)))
            (gradedCast k (obj := N.obj) (by omega : n - (p.1 - 1) = (n + 1) - p.1)))
            (x ⟨p.1 - 1, by omega⟩)
        else 0) +
        (if h : p.1 < n + 1 then
          ((-1 : k) ^ p.1) •
            (TensorProduct.map LinearMap.id
              ((gradedCast k (obj := N.obj) (by omega : n - p.1 + 1 = (n + 1) - p.1)).comp
                (N.B (n - p.1))))
              (x ⟨p.1, by omega⟩)
        else 0)
      map_add' := fun x y => by
        funext p; simp only [Pi.add_apply]
        by_cases h1 : 0 < p.1 <;> by_cases h2 : p.1 < n + 1
        · simp only [h1, h2, dite_true, map_add, smul_add]; abel
        · simp [h1, h2, map_add]
        · simp [h1, h2, map_add, smul_add]
        · simp [h1, h2]
      map_smul' := fun c x => by
        funext p; simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp [map_smul, smul_add, smul_comm c] }

/-- A non-negatively graded chain complex data `(C_n, d_n : C_{n+1} → C_n)`. -/
structure ChainComplexData where
  obj : ℕ → Type u
  [addCommGroup : ∀ n, AddCommGroup (obj n)]
  [module : ∀ n, Module k (obj n)]
  d : ∀ n, obj (n + 1) →ₗ[k] obj n

instance (C : ChainComplexData k) (n : ℕ) : AddCommGroup (C.obj n) := C.addCommGroup n
instance (C : ChainComplexData k) (n : ℕ) : Module k (C.obj n) := C.module n

/-- The total complex `Tot(B(M))` of the `(b, B)`-bicomplex of `M`, with
`Tot(B(M))_n = ⊕_{r=0}^{⌊n/2⌋} M_{n - 2r}` and differential `b + B`. -/
noncomputable def totB (M : PreMixedComplex k) : ChainComplexData k where
  obj n := ∀ r : Fin (n / 2 + 1), M.obj (n - 2 * r.1)
  d n :=
    { toFun := fun x r =>
        M.b (n - 2 * r.1)
          (gradedCast k (obj := M.obj) (by omega : (n + 1) - 2 * r.1 = n - 2 * r.1 + 1)
            (x ⟨r.1, by omega⟩)) +
        if h : r.1 + 1 < (n + 1) / 2 + 1 then
          gradedCast k (obj := M.obj)
            (by omega : (n + 1) - 2 * (r.1 + 1) + 1 = n - 2 * r.1)
            (M.B ((n + 1) - 2 * (r.1 + 1)) (x ⟨r.1 + 1, h⟩))
        else 0
      map_add' := fun x y => by
        funext r; simp only [Pi.add_apply]
        split_ifs
        · simp [map_add]; abel
        · simp [map_add]
      map_smul' := fun c x => by
        funext r; simp only [Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp [map_smul, smul_add] }

/-- The inclusion of the `u^0`-component `M_n ↪ Tot(B(M))_n`. -/
def totBIncl0 (M : PreMixedComplex k) (n : ℕ) : M.obj n →ₗ[k] (totB k M).obj n where
  toFun x r := if h : r.1 = 0 then gradedCast k (obj := M.obj) (by omega) x else 0
  map_add' x y := by
    funext r
    show (if h : r.1 = 0 then gradedCast k (obj := M.obj) (by omega : n = n - 2 * r.1) (x + y) else 0) =
      (if h : r.1 = 0 then gradedCast k (obj := M.obj) (by omega : n = n - 2 * r.1) x else 0) +
      (if h : r.1 = 0 then gradedCast k (obj := M.obj) (by omega : n = n - 2 * r.1) y else 0)
    split_ifs <;> simp [map_add]
  map_smul' c x := by
    funext r
    show (if h : r.1 = 0 then gradedCast k (obj := M.obj) (by omega : n = n - 2 * r.1) (c • x) else 0) =
      c • (if h : r.1 = 0 then gradedCast k (obj := M.obj) (by omega : n = n - 2 * r.1) x else 0)
    split_ifs <;> simp [map_smul]

/-- A chain map between graded chain complexes. -/
structure ChainMap (C D : ChainComplexData k) where
  f : ∀ n, C.obj n →ₗ[k] D.obj n
  comm : ∀ n, (D.d n).comp (f (n + 1)) = (f n).comp (C.d n)

/-- Cycles `Z_n(C)`. -/
def cycles (C : ChainComplexData k) : ∀ n, Submodule k (C.obj n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.d n)

/-- Boundaries `B_n(C) ⊆ Z_n(C)`. -/
def boundaries (C : ChainComplexData k) (n : ℕ) : Submodule k (cycles k C n) :=
  (LinearMap.range (C.d n)).comap (cycles k C n).subtype

/-- The `n`-th homology module `H_n(C) = Z_n(C) / B_n(C)`. -/
abbrev Homology (C : ChainComplexData k) (n : ℕ) : Type u :=
  cycles k C n ⧸ boundaries k C n

/-- The induced map on `n`-th homology `H_n(f) : H_n(C) → H_n(D)`. -/
noncomputable def ChainMap.inducedHomology {C D : ChainComplexData k}
    (φ : ChainMap k C D) (n : ℕ) : Homology k C n →ₗ[k] Homology k D n :=
  Submodule.mapQ (boundaries k C n) (boundaries k D n)
    ((φ.f n).restrict (p := cycles k C n) (q := cycles k D n) (by
      cases n with
      | zero => intro _ _; trivial
      | succ m =>
        intro x hx
        change D.d m (φ.f (m + 1) x) = 0
        have h := LinearMap.congr_fun (φ.comm m) x
        simp only [LinearMap.comp_apply] at h
        rw [h, hx, map_zero]))
    (by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      refine ⟨φ.f (n + 1) y, ?_⟩
      change D.d n (φ.f (n + 1) y) = φ.f n x
      have h := LinearMap.congr_fun (φ.comm n) y
      simp only [LinearMap.comp_apply] at h
      rw [h, hy]
      rfl)

/-- A chain map is a quasi-isomorphism if it induces a bijection on homology in every degree. -/
def ChainMap.IsQuasiIso {C D : ChainComplexData k} (φ : ChainMap k C D) : Prop :=
  ∀ n : ℕ, Function.Bijective (φ.inducedHomology k n)

end MixedAndTot

section AlexanderWhitney

variable (k : Type u) [CommRing k]
variable (A : Type u) [Ring A] [Algebra k A]
variable (A' : Type u) [Ring A'] [Algebra k A']

/-- Prepending a tensor factor `M → (⨂_m M) → ⨂_{m+1} M`. -/
noncomputable def piTensorCons (M : Type u) [AddCommGroup M] [Module k M] (m : ℕ) :
    M →ₗ[k] PiTensorProduct k (fun _ : Fin m => M) →ₗ[k]
      PiTensorProduct k (fun _ : Fin (m + 1) => M) :=
  { toFun := fun x =>
      PiTensorProduct.lift
        { toFun := fun a => PiTensorProduct.tprod k (Fin.cons x a : Fin (m + 1) → M)
          map_update_add' := @fun inst a i y z => by
            have hinst : inst = instDecidableEqFin m := Subsingleton.elim _ _; subst hinst
            have h : ∀ w : M, (Fin.cons x (Function.update a i w) : Fin (m + 1) → M) =
                Function.update (Fin.cons x a : Fin (m + 1) → M) i.succ w := fun w => by
              ext j; refine Fin.cases ?_ ?_ j
              · simp [Function.update, (Fin.succ_ne_zero i).symm]
              · intro r; simp [Function.update, Fin.succ_inj]
            rw [h (y + z), MultilinearMap.map_update_add, ← h y, ← h z]
          map_update_smul' := @fun inst a i c y => by
            have hinst : inst = instDecidableEqFin m := Subsingleton.elim _ _; subst hinst
            have h : ∀ w : M, (Fin.cons x (Function.update a i w) : Fin (m + 1) → M) =
                Function.update (Fin.cons x a : Fin (m + 1) → M) i.succ w := fun w => by
              ext j; refine Fin.cases ?_ ?_ j
              · simp [Function.update, (Fin.succ_ne_zero i).symm]
              · intro r; simp [Function.update, Fin.succ_inj]
            rw [h (c • y), MultilinearMap.map_update_smul, ← h y] }
    map_add' := fun x y => by
      apply PiTensorProduct.ext; ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      have h : ∀ w : M, (Fin.cons w a : Fin (m + 1) → M) =
          Function.update (Fin.cons x a : Fin (m + 1) → M) 0 w := fun w => by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update]
        · intro r; simp [Function.update, Fin.succ_ne_zero]
      conv_lhs => rw [h (x + y)]
      rw [MultilinearMap.map_update_add, ← h x, ← h y]
    map_smul' := fun c x => by
      apply PiTensorProduct.ext; ext a
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, RingHom.id_apply,
        PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
      have h : ∀ w : M, (Fin.cons w a : Fin (m + 1) → M) =
          Function.update (Fin.cons x a : Fin (m + 1) → M) 0 w := fun w => by
        ext j; refine Fin.cases ?_ ?_ j
        · simp [Function.update]
        · intro r; simp [Function.update, Fin.succ_ne_zero]
      conv_lhs => rw [h (c • x)]
      rw [MultilinearMap.map_update_smul, ← h x] }

/-- Bilinear step combining `(a ⊗ a')` with `(x ⊗ y)` into `(cons a x) ⊗ (cons a' y)`. -/
noncomputable def piTensorSplitStep (m : ℕ) :
    (A ⊗[k] A') →ₗ[k]
      (PiTensorProduct k (fun _ : Fin m => A) ⊗[k] PiTensorProduct k (fun _ : Fin m => A')) →ₗ[k]
      (PiTensorProduct k (fun _ : Fin (m + 1) => A) ⊗[k]
        PiTensorProduct k (fun _ : Fin (m + 1) => A')) :=
  TensorProduct.lift
    { toFun := fun a =>
        { toFun := fun a' =>
            TensorProduct.map (piTensorCons k A m a) (piTensorCons k A' m a')
          map_add' := fun a1' a2' => by
            apply TensorProduct.ext'; intro x y
            simp [map_add, TensorProduct.tmul_add]
          map_smul' := fun c a' => by
            apply TensorProduct.ext'; intro x y
            simp [map_smul, TensorProduct.tmul_smul] }
      map_add' := fun a1 a2 => by
        apply LinearMap.ext; intro a'
        apply TensorProduct.ext'; intro x y
        simp [map_add, TensorProduct.add_tmul]
      map_smul' := fun c a => by
        apply LinearMap.ext; intro a'
        apply TensorProduct.ext'; intro x y
        simp [map_smul, TensorProduct.smul_tmul'] }

/-- Recursive multilinear map `(Fin m → A ⊗ A') → (⨂_m A) ⊗ (⨂_m A')`. -/
noncomputable def piTensorSplitMultilinear : ∀ m : ℕ,
    MultilinearMap k (fun _ : Fin m => A ⊗[k] A')
      (PiTensorProduct k (fun _ : Fin m => A) ⊗[k] PiTensorProduct k (fun _ : Fin m => A'))
  | 0 =>
    { toFun := fun _ =>
        PiTensorProduct.tprod k Fin.elim0 ⊗ₜ[k] PiTensorProduct.tprod k Fin.elim0
      map_update_add' := fun _ i => Fin.elim0 i
      map_update_smul' := fun _ i => Fin.elim0 i }
  | m + 1 =>
    { toFun := fun t =>
        piTensorSplitStep k A A' m (t 0) (piTensorSplitMultilinear m (t ∘ Fin.succ))
      map_update_add' := @fun inst t i x y => by
        have hinst : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _; subst hinst
        refine Fin.cases ?_ ?_ i
        · have htail : ∀ z, (Function.update t 0 z) ∘ Fin.succ = t ∘ Fin.succ := fun z => by
            ext j; simp [Function.update, Fin.succ_ne_zero]
          simp only [htail, Function.update_self, map_add, LinearMap.add_apply]
        · intro j
          have hhead : ∀ z, Function.update t j.succ z 0 = t 0 := fun z => by
            simp [Function.update, (Fin.succ_ne_zero j).symm]
          have htail : ∀ z, (Function.update t j.succ z) ∘ Fin.succ =
              Function.update (t ∘ Fin.succ) j z := fun z => by
            ext r; simp [Function.update, Fin.succ_inj]
          simp only [hhead, htail, MultilinearMap.map_update_add, map_add]
      map_update_smul' := @fun inst t i c x => by
        have hinst : inst = instDecidableEqFin (m + 1) := Subsingleton.elim _ _; subst hinst
        refine Fin.cases ?_ ?_ i
        · have htail : ∀ z, (Function.update t 0 z) ∘ Fin.succ = t ∘ Fin.succ := fun z => by
            ext j; simp [Function.update, Fin.succ_ne_zero]
          simp only [htail, Function.update_self, map_smul, LinearMap.smul_apply]
        · intro j
          have hhead : ∀ z, Function.update t j.succ z 0 = t 0 := fun z => by
            simp [Function.update, (Fin.succ_ne_zero j).symm]
          have htail : ∀ z, (Function.update t j.succ z) ∘ Fin.succ =
              Function.update (t ∘ Fin.succ) j z := fun z => by
            ext r; simp [Function.update, Fin.succ_inj]
          simp only [hhead, htail, MultilinearMap.map_update_smul, map_smul] }

/-- The canonical splitting `C_n(A ⊗ A') → C_n(A) ⊗ C_n(A')`. -/
noncomputable def hochschildSplit (n : ℕ) :
    HochschildChain k (A ⊗[k] A') n →ₗ[k] HochschildChain k A n ⊗[k] HochschildChain k A' n :=
  PiTensorProduct.lift (piTensorSplitMultilinear k A A' (n + 1))

/-- Iterated last-face map `d_{p+1} ∘ ... ∘ d_n : C_n(A) → C_p(A)`. -/
noncomputable def backFace : ∀ (n p : ℕ), p ≤ n →
    HochschildChain k A n →ₗ[k] HochschildChain k A p
  | 0, 0, _ => LinearMap.id
  | 0, _ + 1, h => absurd h (by omega)
  | m + 1, p, h =>
    if heq : p = m + 1 then
      gradedCast k (obj := HochschildChain k A) heq.symm
    else
      (backFace m p (by omega)).comp (hochschildFace k A m ⟨m + 1, by omega⟩)

/-- Iterated front-face map `d_0^p : C_n(A') → C_{n-p}(A')`. -/
noncomputable def frontFace : ∀ (n p : ℕ), p ≤ n →
    HochschildChain k A' n →ₗ[k] HochschildChain k A' (n - p)
  | n, 0, _ => LinearMap.id
  | 0, _ + 1, h => absurd h (by omega)
  | m + 1, p + 1, h =>
    (gradedCast k (obj := HochschildChain k A') (by omega : m - p = m + 1 - (p + 1))).comp
      ((frontFace m p (by omega)).comp (hochschildFace k A' m ⟨0, by omega⟩))

/-- Raw `(p, n-p)` component of the Alexander-Whitney map into `C̄_p(A) ⊗ C̄_{n-p}(A')`. -/
noncomputable def hochschildAWRaw (n : ℕ) (p : Fin (n + 1)) :
    HochschildChain k (A ⊗[k] A') n →ₗ[k]
      NormHochschild k A p.1 ⊗[k] NormHochschild k A' (n - p.1) :=
  (TensorProduct.map
      ((degenSubmodule k A p.1).mkQ.comp (backFace k A n p.1 (by omega)))
      ((degenSubmodule k A' (n - p.1)).mkQ.comp (frontFace k A' n p.1 (by omega)))).comp
    (hochschildSplit k A A' n)

/-- The classical normalized Hochschild Alexander-Whitney map
`AW : C̄_n(A ⊗ A') → ⊕_{p+q=n} C̄_p(A) ⊗ C̄_q(A')`. -/
noncomputable def hochschildAW (n : ℕ) :
    NormHochschild k (A ⊗[k] A') n →ₗ[k]
      (tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A')).obj n :=
  Submodule.liftQ (degenSubmodule k (A ⊗[k] A') n)
    { toFun := fun x p => hochschildAWRaw k A A' n p x
      map_add' := fun x y => by funext p; exact map_add _ x y
      map_smul' := fun c x => by funext p; exact map_smul _ c x }
    (by
      have htprodA : ∀ {n : ℕ} (a : Fin (n + 2) → A) (r : Fin (n + 1)),
          a ⟨r.1 + 1, by omega⟩ = 1 →
          PiTensorProduct.tprod k a ∈ degenSubmodule k A (n + 1) := fun {n} a r hr => by
          refine Submodule.mem_iSup_of_mem r ?_
          refine ⟨PiTensorProduct.tprod k fun j : Fin (n + 1) =>
            if j.1 ≤ r.1 then a ⟨j.1, by omega⟩ else a ⟨j.1 + 1, by omega⟩, ?_⟩
          simp only [hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          congr 1; funext j
          by_cases h1 : j.1 ≤ r.1
          · simp [h1]
          · by_cases h2 : j.1 = r.1 + 1
            · rw [dif_neg h1, if_pos h2]
              have hfin : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext h2.symm
              rw [← hfin, hr]
            · have h3 : ¬ (j.1 - 1 ≤ r.1) := by omega
              have h4 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp; omega)
              rw [dif_neg h1, if_neg h2, if_neg h3, h4]

      have htprodA' : ∀ {n : ℕ} (a : Fin (n + 2) → A') (r : Fin (n + 1)),
          a ⟨r.1 + 1, by omega⟩ = 1 →
          PiTensorProduct.tprod k a ∈ degenSubmodule k A' (n + 1) := fun {n} a r hr => by
          refine Submodule.mem_iSup_of_mem r ?_
          refine ⟨PiTensorProduct.tprod k fun j : Fin (n + 1) =>
            if j.1 ≤ r.1 then a ⟨j.1, by omega⟩ else a ⟨j.1 + 1, by omega⟩, ?_⟩
          simp only [hochschildDegen, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
          congr 1; funext j
          by_cases h1 : j.1 ≤ r.1
          · simp [h1]
          · by_cases h2 : j.1 = r.1 + 1
            · rw [dif_neg h1, if_pos h2]
              have hfin : (⟨r.1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext h2.symm
              rw [← hfin, hr]
            · have h3 : ¬ (j.1 - 1 ≤ r.1) := by omega
              have h4 : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n + 2)) = j := Fin.ext (by dsimp; omega)
              rw [dif_neg h1, if_neg h2, if_neg h3, h4]

      have hgcast : ∀ {m n : ℕ} (h : m = n) (x : HochschildChain k A' m),
          x ∈ degenSubmodule k A' m →
          gradedCast k (obj := HochschildChain k A') h x ∈ degenSubmodule k A' n := by
        rintro m n rfl x hx; exact hx
      have hback : ∀ (n p : ℕ) (hp : p ≤ n) (a : Fin (n + 1) → A) (r : Fin p),
          a ⟨r.1 + 1, by omega⟩ = 1 →
          backFace k A n p hp (PiTensorProduct.tprod k a) ∈ degenSubmodule k A p :=
        fun n p hp a r hr => by
          induction n with
          | zero => exact Fin.elim0 (r.cast (by omega))
          | succ m ih =>
            simp only [backFace]
            by_cases heq : p = m + 1
            · subst heq
              simp only [dite_true, gradedCast, LinearMap.id_apply]
              exact htprodA a r hr
            · simp only [heq, dite_false, LinearMap.comp_apply, hochschildFace, mkTprodLinear,
                PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
              refine ih (by omega) _ ?_
              have hlt : ¬ (m + 1 < m + 1) := lt_irrefl _
              simp only [hlt, dite_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
              exact hr

      have hfront : ∀ (n p : ℕ) (hp : p ≤ n) (b : Fin (n + 1) → A') (r : Fin (n - p)),
          b ⟨p + r.1 + 1, by omega⟩ = 1 →
          frontFace k A' n p hp (PiTensorProduct.tprod k b) ∈ degenSubmodule k A' (n - p) :=
        fun n p hp b r hr => by
          induction p generalizing n with
          | zero =>
            simp only [frontFace, LinearMap.id_apply, Nat.sub_zero]
            cases n with
            | zero => exact Fin.elim0 r
            | succ m =>
              exact htprodA' b r (by simpa using hr)
          | succ q ih =>
            cases n with
            | zero => omega
            | succ m =>
              simp only [frontFace, LinearMap.comp_apply]
              refine hgcast (by omega) _ ?_
              simp only [hochschildFace, mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
              refine ih m (by omega) _ ⟨r.1, by omega⟩ ?_
              have hlt : (0 : ℕ) < m + 1 := Nat.succ_pos m
              have h1 : ¬ (q + r.1 + 1 < 0) := Nat.not_lt_zero _
              have h2 : ¬ (q + r.1 + 1 = 0) := Nat.succ_ne_zero _
              simp only [hlt, dite_true, h1, h2, ite_false]
              have hfin : (⟨q + r.1 + 1 + 1, by omega⟩ : Fin (m + 2)) = ⟨q + 1 + r.1 + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hfin]
              exact hr

      have hawdeg : ∀ (m : ℕ) (r : Fin (m + 1)) (x : HochschildChain k (A ⊗[k] A') m)
          (p : Fin (m + 2)),
          hochschildAWRaw k A A' (m + 1) p (hochschildDegen k (A ⊗[k] A') m r x) = 0 :=
        fun m r x p => by
          induction x using PiTensorProduct.induction_on with
          | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
          | smul_tprod c t =>
            rw [map_smul, map_smul]
            suffices h : hochschildAWRaw k A A' (m + 1) p
                (hochschildDegen k (A ⊗[k] A') m r (PiTensorProduct.tprod k t)) = 0 by
              rw [h, smul_zero]
            have hsplit : ∀ (q : ℕ) (u : Fin q → A ⊗[k] A')
                (P : (PiTensorProduct k (fun _ : Fin q => A) ⊗[k]
                      PiTensorProduct k (fun _ : Fin q => A')) → Prop),
                P 0 →
                (∀ x y, P x → P y → P (x + y)) →
                (∀ (a : Fin q → A) (b : Fin q → A'),
                  (∀ j, u j = 1 → a j = 1 ∧ b j = 1) →
                  P (PiTensorProduct.tprod k a ⊗ₜ[k] PiTensorProduct.tprod k b)) →
                P (piTensorSplitMultilinear k A A' q u) := by
              intro q
              induction q with
              | zero =>
                intro u P _ _ hbase
                exact hbase Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j)
              | succ q ih =>
                intro u P hzero hadd hbase
                simp only [piTensorSplitMultilinear, MultilinearMap.coe_mk]
                by_cases h1 : u 0 = 1
                · rw [h1]
                  change P (piTensorSplitStep k A A' q (1 ⊗ₜ[k] 1)
                    (piTensorSplitMultilinear k A A' q (u ∘ Fin.succ)))
                  refine ih (u ∘ Fin.succ)
                    (fun w => P (piTensorSplitStep k A A' q (1 ⊗ₜ[k] 1) w))
                    (by rw [map_zero]; exact hzero)
                    (fun w1 w2 h1 h2 => by rw [map_add]; exact hadd _ _ h1 h2) ?_
                  intro a b hab
                  simp only [piTensorSplitStep, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
                    TensorProduct.map_tmul, piTensorCons, PiTensorProduct.lift.tprod,
                    MultilinearMap.coe_mk]
                  refine hbase (Fin.cons 1 a) (Fin.cons 1 b) ?_
                  intro j
                  refine Fin.cases (fun _ => ⟨rfl, rfl⟩) (fun j' hj => hab j' hj) j
                · refine TensorProduct.induction_on (u 0) ?_ ?_ ?_
                  · rw [(piTensorSplitStep k A A' q).map_zero, LinearMap.zero_apply]; exact hzero
                  · intro a0 b0
                    refine ih (u ∘ Fin.succ)
                      (fun w => P (piTensorSplitStep k A A' q (a0 ⊗ₜ[k] b0) w))
                      (by rw [map_zero]; exact hzero)
                      (fun w1 w2 h1 h2 => by rw [map_add]; exact hadd _ _ h1 h2) ?_
                    intro a b hab
                    simp only [piTensorSplitStep, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
                      TensorProduct.map_tmul, piTensorCons, PiTensorProduct.lift.tprod,
                      MultilinearMap.coe_mk]
                    refine hbase (Fin.cons a0 a) (Fin.cons b0 b) ?_
                    intro j
                    refine Fin.cases (fun h => absurd h h1) (fun j' hj => hab j' hj) j
                  · intro z1 z2 hz1 hz2
                    rw [map_add, LinearMap.add_apply]
                    exact hadd _ _ hz1 hz2
            simp only [hochschildAWRaw, LinearMap.comp_apply, hochschildSplit, hochschildDegen,
              mkTprodLinear, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
            refine hsplit (m + 2) _ (fun w =>
              TensorProduct.map
                ((degenSubmodule k A p.1).mkQ.comp (backFace k A (m + 1) p.1 (by omega)))
                ((degenSubmodule k A' (m + 1 - p.1)).mkQ.comp (frontFace k A' (m + 1) p.1 (by omega))) w = 0)
              (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy, add_zero]) ?_
            intro a b hab
            have h1 : a ⟨r.1 + 1, by omega⟩ = 1 ∧ b ⟨r.1 + 1, by omega⟩ = 1 := by
              refine hab ⟨r.1 + 1, by omega⟩ ?_
              have hle : ¬ (r.1 + 1 ≤ r.1) := by omega
              simp [hle]
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, Submodule.mkQ_apply]
            by_cases hrp : r.1 < p.1
            · have hmem := hback (m + 1) p.1 (by omega) a ⟨r.1, hrp⟩ h1.1
              rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, TensorProduct.zero_tmul]
            · have hmem := hfront (m + 1) p.1 (by omega) b ⟨r.1 - p.1, by omega⟩
                (by
                  have hfin : (⟨p.1 + (r.1 - p.1) + 1, by omega⟩ : Fin (m + 2)) = ⟨r.1 + 1, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hfin]; exact h1.2)
              rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, TensorProduct.tmul_zero]

      cases n with
      | zero => simp [degenSubmodule]
      | succ m =>
        rw [degenSubmodule]
        refine iSup_le fun r => ?_
        rintro _ ⟨x, rfl⟩
        change (fun p => hochschildAWRaw k A A' (m + 1) p (hochschildDegen k (A ⊗[k] A') m r x)) = 0
        funext p
        exact hawdeg m r x p)

end AlexanderWhitney

/-- **Main Theorem (MO-487226)**:
For any field `k` and unital `k`-algebras `A` and `A'`, there exists a chain map
`Φ : Tot(B(A ⊗ A')) → Tot(B(A) ⊗ B(A'))` on the total complexes of the normalized
`(b, B)`-bicomplexes which is a quasi-isomorphism and extends the classical Hochschild
Alexander-Whitney map `AW` on the degree-0 `u`-component. -/
theorem main :
    ∀ {k : Type u} [Field k]
      {A : Type u} [Ring A] [Algebra k A]
      {A' : Type u} [Ring A'] [Algebra k A'],
    ∃ Φ : ChainMap k
            (totB k (normHochschildMixed k (A ⊗[k] A')))
            (totB k (tensorMixed k (normHochschildMixed k A) (normHochschildMixed k A'))),
      Φ.IsQuasiIso k ∧
      ∀ (n : ℕ) (x : NormHochschild k (A ⊗[k] A') n),
        Φ.f n (totBIncl0 k (normHochschildMixed k (A ⊗[k] A')) n x) ⟨0, Nat.zero_lt_succ _⟩ =
          hochschildAW k A A' n x := by
  sorry

end OMA.S_mo_487226
