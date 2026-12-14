import OMAStatements.S_mo_195019
import Mathlib.Tactic
import Mathlib.Algebra.Group.Int.Units

open OMA.S_mo_195019

namespace OMA.P_mo_195019

theorem splitCompl {r : Nat} {Z : Fin r → Type} [∀ i, AddCommGroup (Z i)]
    (Γ : ProdSubgroup Z) (A : Fin r → Bool) (hA : IsSplitCut Γ A) :
    IsSplitCut Γ (fun i => !A i) := by
  intro x hx
  have h := Γ.add_mem hx (Γ.neg_mem (hA x hx))
  convert h using 1
  funext i
  cases hi : A i <;> simp [coordProj, hi]

theorem splitInter {r : Nat} {Z : Fin r → Type} [∀ i, AddCommGroup (Z i)]
    (Γ : ProdSubgroup Z) (A B : Fin r → Bool)
    (hA : IsSplitCut Γ A) (hB : IsSplitCut Γ B) :
    IsSplitCut Γ (fun i => A i && B i) := by
  intro x hx
  have h := hA _ (hB x hx)
  convert h using 1
  funext i
  cases hi : A i <;> cases hj : B i <;> simp [coordProj, hi, hj]

def signedId (r : Nat) (negate : Bool) : SignedPerm r :=
  ⟨id, id, fun _ => rfl, fun _ => rfl, fun _ => negate⟩

def oneGL : IntGL 1 where
  mat := fun _ _ => 1
  inv := fun _ _ => 1
  mul_inv := by decide
  inv_mul := by decide

def doubleGL : IntGL 2 where
  mat i j := if i = j then (if i = 0 then -12 else -2) else 5
  inv i j := if i = j then (if i = 0 then 2 else 12) else 5
  mul_inv := by decide
  inv_mul := by decide

theorem indecomposable (a : Nat) (ha : a % 5 ≠ 0) :
    ¬ IsDecomposable11 (diagKernel 5 a) := by
  rintro ⟨T, S, h⟩
  let b : Fin 5 := ⟨a % 5, Nat.mod_lt _ (by decide)⟩
  have hz := (h (fun _ => 0) (fun _ => 0)).mp (by simp [diagKernel])
  have hb := (h (fun _ => 1) (fun _ => b)).mp (by simp [diagKernel, b])
  have hf := (h (fun _ => 0) (fun _ => b)).mpr ⟨hz.1, hb.2⟩
  apply ha
  simpa [diagKernel, b] using hf

theorem noniso : ¬ CompactLieIso (m := 5) (by decide) (diagKernel 5 1) (diagKernel 5 2) := by
  rintro ⟨A, σ, h⟩
  have hmul := A.mul_inv 0 0
  change 0 + A.mat 0 0 * A.inv 0 0 = (if (0 : Fin 1) = 0 then 1 else 0) at hmul
  simp only [zero_add, if_pos rfl] at hmul
  have hp := (h (fun _ => 1) (fun _ => 1)).mp (by unfold diagKernel; decide)
  change (if σ.sign 0 then 4 else 1) =
    (2 * ((0 + A.mat 0 0 * 1) % 5).toNat) % 5 at hp
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with hA | hA <;>
    rw [hA] at hp <;> cases hs : σ.sign 0 <;> rw [hs] at hp <;> contradiction

def pairVec (x y : Fin 5) (i : Fin 2) : Fin 5 :=
  if i = 0 then x else y

theorem pairVec_eta (v : Fin 2 → Fin 5) : pairVec (v 0) (v 1) = v := by
  funext i
  fin_cases i <;> rfl

theorem doubleIso :
    CompactLieIso (m := 5) (by decide) (directProd11 (diagKernel 5 1) (diagKernel 5 1))
      (directProd11 (diagKernel 5 2) (diagKernel 5 2)) := by
  refine ⟨doubleGL, signedId 2 false, ?_⟩
  have h : ∀ x y s t : Fin 5,
      directProd11 (diagKernel 5 1) (diagKernel 5 1) (pairVec x y, pairVec s t) ↔
      directProd11 (diagKernel 5 2) (diagKernel 5 2)
        (matActMod (by decide) doubleGL.mat (pairVec x y),
          signedPermAct (by decide) (signedId 2 false) (pairVec s t)) := by
    simp only [directProd11, diagKernel]
    decide +kernel
  intro v w
  simpa only [pairVec_eta] using h (v 0) (v 1) (w 0) (w 1)

theorem smallUnit (m a b : Nat) (hm : 0 < m) (hs : m = 2 ∨ m = 3 ∨ m = 4)
    (h : (a * b) % m = 1) : a % m = 1 ∨ a % m = m - 1 := by
  have ha := Nat.mod_lt a hm
  have hb := Nat.mod_lt b hm
  rw [Nat.mul_mod] at h
  rcases hs with rfl | rfl | rfl <;>
    interval_cases (a % _) <;> interval_cases (b % _) <;> first | decide | omega

theorem smallIso (m a b : Nat) (hm : 0 < m) (hs : m = 2 ∨ m = 3 ∨ m = 4)
    (h : (a * b) % m = 1) : CompactLieIso hm (diagKernel m 1) (diagKernel m a) := by
  have hv (v : Fin 1 → Fin m) : (matActMod hm oneGL.mat v 0).val = (v 0).val := by
    change ((0 + 1 * ((v 0).val : Int)) % (m : Int)).toNat = (v 0).val
    have hlt : ((v 0).val : Int) < (m : Int) := by exact_mod_cast (v 0).isLt
    simp [Int.emod_eq_of_lt (by omega) hlt]
  rcases smallUnit m a b hm hs h with ha | ha
  · refine ⟨oneGL, signedId 1 false, ?_⟩
    intro v w
    change (w 0).val = (1 * (v 0).val) % m ↔
      (w 0).val = (a * (matActMod hm oneGL.mat v 0).val) % m
    rw [hv, ← Nat.mod_mul_mod a, ha]
  · refine ⟨oneGL, signedId 1 true, ?_⟩
    intro v w
    change (w 0).val = (1 * (v 0).val) % m ↔
      (m - (w 0).val) % m = (a * (matActMod hm oneGL.mat v 0).val) % m
    rw [hv, ← Nat.mod_mul_mod a, ha]
    have hvlt := (v 0).isLt
    have hwlt := (w 0).isLt
    rcases hs with rfl | rfl | rfl <;> omega

end OMA.P_mo_195019

open OMA.P_mo_195019

theorem OMA.solution : type_of% @OMA.S_mo_195019.main := by
  refine ⟨?_, ⟨indecomposable 1 (by decide), indecomposable 2 (by decide),
    noniso, doubleIso⟩, ?_⟩
  · intro r Z _ Γ
    refine ⟨?_, ?_, splitCompl Γ, splitInter Γ, ?_⟩
    · intro x hx
      exact Γ.zero_mem
    · intro x hx
      exact hx
    · intro A B hA hB
      have h := splitCompl Γ _ (splitInter Γ _ _ (splitCompl Γ A hA) (splitCompl Γ B hB))
      convert h using 1
      funext i
      cases hi : A i <;> cases hj : B i <;> rfl
  · intro m hm hs a b h
    exact smallIso m a b hm hs h
