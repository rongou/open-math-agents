import OMAStatements.S_mo_497333
import Mathlib

open scoped DirectSum

namespace OMA.W2688

open OMA.S_mo_497333 in
theorem idem_mul (n k : ℤ) :
    coordIdem n * coordIdem k = if k = n then coordIdem n else 0 := by
  funext j
  simp only [Pi.mul_apply, coordIdem]
  split_ifs <;> simp_all [coordIdem]

open OMA.S_mo_497333 in
theorem smul_hom (M : Type) [AddCommGroup M] [Module ProdInt M] (n k : ℤ) (m : M)
    (hm : m ∈ weightSummand M k) :
    coordIdem n • m = if k = n then m else 0 := by
  have hm' : coordIdem k • m = m := hm
  conv_lhs => rw [← hm', smul_smul, idem_mul]
  split_ifs with h
  · subst h; exact hm'
  · exact zero_smul _ _

open OMA.S_mo_497333 in
theorem sumMap_of (M : Type) [AddCommGroup M] [Module ProdInt M] (k : ℤ)
    (y : weightSummand M k) :
    sumMap M (DirectSum.of (fun n => weightSummand M n) k y) = (y : M) := by
  unfold sumMap
  rw [← DirectSum.lof_eq_of ProdInt, DirectSum.toModule_lof]
  rfl

open OMA.S_mo_497333 in
theorem projsum (M : Type) [AddCommGroup M] [Module ProdInt M]
    (x : ⨁ n : ℤ, weightSummand M n) (n : ℤ) :
    projMap M (sumMap M x) n = x n := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]; rfl
  | of k y =>
    rw [sumMap_of]
    apply Subtype.ext
    change coordIdem n • (y : M) = _
    rw [smul_hom M n k y y.2]
    split_ifs with h
    · subst h; rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
  | add x y hx hy =>
    rw [map_add, map_add, Pi.add_apply, hx, hy, DirectSum.add_apply]

open OMA.S_mo_497333 in
theorem inj (M : Type) [AddCommGroup M] [Module ProdInt M] :
    Function.Injective (sumMap M) := by
  intro x y hxy
  apply DFinsupp.ext
  intro n
  rw [← projsum M x n, ← projsum M y n, hxy]

open OMA.S_mo_497333 in
theorem range_fin (M : Type) [AddCommGroup M] [Module ProdInt M]
    (x : ⨁ n : ℤ, weightSummand M n) :
    ∃ s : Finset ℤ, sumMap M x = ∑ n ∈ s, coordIdem n • sumMap M x := by
  classical
  refine ⟨x.support, ?_⟩
  have e : ∀ n, coordIdem n • sumMap M x = (x n : M) := by
    intro n
    have := congrArg Subtype.val (projsum M x n)
    exact this
  simp_rw [e]
  conv_lhs => rw [← DirectSum.sum_support_of x]
  rw [map_sum]
  simp_rw [sumMap_of]

open OMA.S_mo_497333 in
theorem bij_iff (M : Type) [AddCommGroup M] [Module ProdInt M] :
    Function.Bijective (sumMap M) ↔
        ∀ m : M, ∃ s : Finset ℤ, m = ∑ n ∈ s, coordIdem n • m := by
  constructor
  · rintro ⟨_, hs⟩ m
    obtain ⟨x, rfl⟩ := hs m
    exact range_fin M x
  · intro h
    refine ⟨inj M, fun m => ?_⟩
    obtain ⟨s, hs⟩ := h m
    have hmem : ∀ n, coordIdem n • m ∈ weightSummand M n := by
      intro n
      change coordIdem n • (coordIdem n • m) = coordIdem n • m
      rw [smul_smul, idem_mul, if_pos rfl]
    refine ⟨∑ n ∈ s, DirectSum.of (fun n => weightSummand M n) n ⟨coordIdem n • m, hmem n⟩, ?_⟩
    rw [map_sum]
    simp_rw [sumMap_of]
    exact hs.symm

end OMA.W2688

theorem OMA.solution : type_of% @OMA.S_mo_497333.main := by
  refine ⟨fun M _ _ => ⟨OMA.W2688.inj M, OMA.W2688.projsum M, OMA.W2688.bij_iff M⟩, ?_⟩
  intro hs
  obtain ⟨x, hx⟩ := hs (1 : OMA.S_mo_497333.ProdInt)
  obtain ⟨s, hsx⟩ := OMA.W2688.range_fin OMA.S_mo_497333.ProdInt x
  rw [hx] at hsx
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset s
  have := congrFun hsx k
  rw [Finset.sum_apply] at this
  have h0 : ∀ n ∈ s, (OMA.S_mo_497333.coordIdem n • (1 : OMA.S_mo_497333.ProdInt)) k = 0 := by
    intro n hn
    have hne : k ≠ n := fun h => hk (h ▸ hn)
    simp [OMA.S_mo_497333.coordIdem, hne]
  rw [Finset.sum_eq_zero h0] at this
  simp at this
