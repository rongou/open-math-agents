import OMAStatements.S_mo_20419
import Mathlib

-- Problem: mo-20419
-- Upstream: https://mathoverflow.net/questions/20419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_20419

open OMA.S_mo_20419
open scoped BigOperators

theorem flag_coeff {K : Type} [Field K] {n : ℕ}
    (F : Fin (n + 1) → Submodule K (Fin n → K)) (hF : Monotone F)
    (v : Fin n → (Fin n → K))
    (hv : ∀ i, v i ∈ F i.succ) (hv' : ∀ i, v i ∉ F i.castSucc)
    (c : Fin n → K) (k : Fin (n + 1))
    (hc : ∑ i, c i • v i ∈ F k) :
    ∀ i : Fin n, k.val ≤ i.val → c i = 0 := by
  classical
  intro i hi
  by_contra hci
  let s := Finset.univ.filter (fun j : Fin n => c j ≠ 0)
  have his : i ∈ s := by simp [s, hci]
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image s id ⟨i, his⟩
  have hjk : k ≤ j.castSucc := by
    change k.val ≤ j.val
    exact hi.trans (show i.val ≤ j.val from hjmax i his)
  have hsj : c j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hrest : ∑ l ∈ Finset.univ.erase j, c l • v l ∈ F j.castSucc := by
    apply Submodule.sum_mem
    intro l hl
    by_cases hcl : c l = 0
    · simp [hcl]
    · have hls : l ∈ s := by simp [s, hcl]
      have hlj : l < j := lt_of_le_of_ne (hjmax l hls) (Finset.ne_of_mem_erase hl)
      exact (F j.castSucc).smul_mem _ (hF (show l.succ ≤ j.castSucc by
        change l.val + 1 ≤ j.val
        omega) (hv l))
  have hsum : (∑ l ∈ Finset.univ.erase j, c l • v l) + c j • v j ∈ F j.castSucc := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    exact hF hjk hc
  have hm := (F j.castSucc).sub_mem hsum hrest
  rw [add_sub_cancel_left] at hm
  exact hv' j ((F j.castSucc).smul_mem_iff hsj |>.mp hm)

theorem flag_trace {K A : Type} [Field K] [Ring A] [Algebra K A] {n : ℕ}
    (ρ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ : Fin n → (A →ₐ[K] K))
    (h : HasOneDimFiltration ρ χ) (a : A) :
    (ρ a).trace = ∑ i, χ i a := by
  classical
  obtain ⟨F, h0, _, hmono, hstrict, hact⟩ := h
  choose v hv hv' using hstrict
  have hm := Fin.monotone_iff_le_succ.mpr hmono
  have hli : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    apply flag_coeff F hm v hv hv' c 0
    · rw [hc]
      exact (F 0).zero_mem
    · exact Nat.zero_le _
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli
    (Module.finrank_fintype_fun_eq_card K).symm
  have hb : (b : Fin n → (Fin n → K)) = v :=
    coe_basisOfLinearIndependentOfCardEqFinrank' v hli _
  rw [← Matrix.trace_toLin'_eq, LinearMap.trace_eq_matrix_trace K b, Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Matrix.toLin'_apply]
  let w := (ρ a).mulVec (b i) - χ i a • b i
  have hw : w ∈ F i.castSucc := by
    dsimp [w]
    rw [hb]
    exact hact i a _ (hv i)
  have hsum : ∑ j, b.repr w j • v j ∈ F i.castSucc := by
    rw [← hb]
    simpa only [Module.Basis.sum_repr] using hw
  have hzero := flag_coeff F hm v hv hv' (fun j => b.repr w j) i.castSucc hsum i (by rfl)
  change b.repr ((ρ a).mulVec (b i) - χ i a • b i) i = 0 at hzero
  simp [map_sub, map_smul, Module.Basis.repr_self] at hzero
  exact sub_eq_zero.mp hzero

theorem multiset_char {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A]
    (s t : Multiset (A →ₐ[K] K)) :
    (∀ a : A, (s.map (fun f => f a)).sum = (t.map (fun f => f a)).sum) ↔ s = t := by
  classical
  refine ⟨?_, fun h a => by rw [h]⟩
  intro h
  let u := s.toFinset ∪ t.toFinset
  have hli : LinearIndependent K (fun f : A →ₐ[K] K => (f : A → K)) :=
    (linearIndependent_monoidHom A K).comp
      (fun f : A →ₐ[K] K => f.toRingHom.toMonoidHom)
      (fun f g e => AlgHom.ext (DFunLike.congr_fun e :))
  have extend_sum (m : Multiset (A →ₐ[K] K)) (hm : m.toFinset ⊆ u) (a : A) :
      (m.map (fun f => f a)).sum = ∑ f ∈ u, (m.count f : K) * f a := by
    rw [Finset.sum_multiset_map_count]
    simp only [nsmul_eq_mul]
    apply Finset.sum_subset hm
    intro f _ hf
    have hz : m.count f = 0 := Multiset.count_eq_zero_of_notMem (by simpa using hf)
    simp [hz]
  have hzero : ∑ f ∈ u, ((s.count f : K) - (t.count f : K)) • (f : A → K) = 0 := by
    funext a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib]
    rw [← extend_sum s Finset.subset_union_left, ← extend_sum t Finset.subset_union_right, h a, sub_self]
  apply Multiset.ext.mpr
  intro f
  by_cases hf : f ∈ u
  · have he := linearIndependent_iff'.mp hli u _ hzero f hf
    exact Nat.cast_injective (R := K) (sub_eq_zero.mp he)
  · have hs : f ∉ s := by
      intro hs
      exact hf (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr hs))
    have ht : f ∉ t := by
      intro ht
      exact hf (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ht))
    simp [Multiset.count_eq_zero_of_notMem hs, Multiset.count_eq_zero_of_notMem ht]

theorem trace_iff {K A : Type} [Field K] [CharZero K] [Ring A] [Algebra K A] {n : ℕ}
    (ρ₁ ρ₂ : A →ₐ[K] Matrix (Fin n) (Fin n) K) (χ₁ χ₂ : Fin n → (A →ₐ[K] K))
    (h₁ : HasOneDimFiltration ρ₁ χ₁) (h₂ : HasOneDimFiltration ρ₂ χ₂) :
    (∀ a : A, (ρ₁ a).trace = (ρ₂ a).trace) ↔
      Multiset.ofList (List.ofFn χ₁) = Multiset.ofList (List.ofFn χ₂) := by
  rw [← multiset_char]
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_ofFn, List.sum_ofFn]
  simp_rw [flag_trace ρ₁ χ₁ h₁, flag_trace ρ₂ χ₂ h₂]
  rfl

end OMA.Aux_mo_20419

namespace OMA.Aux_mo_20419

open OMA.S_mo_20419
open scoped BigOperators

def cut {K : Type} [Field K] (n k : ℕ) : Submodule K (Fin n → K) where
  carrier := {v | ∀ j : Fin n, k ≤ j.val → v j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j hj
    exact show v j + w j = 0 by rw [hv j hj, hw j hj, add_zero]
  smul_mem' := by
    intro a v hv j hj
    exact show a * v j = 0 by rw [hv j hj, mul_zero]

theorem cut_mono {K : Type} [Field K] (n : ℕ) :
    Monotone (cut (K := K) n) := by
  intro k l h v hv j hj
  exact hv j (h.trans hj)

theorem cut_zero {K : Type} [Field K] (n : ℕ) : cut (K := K) n 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro v hv
  rw [Submodule.mem_bot]
  funext j
  exact hv j (Nat.zero_le _)

theorem cut_top {K : Type} [Field K] (n : ℕ) : cut (K := K) n n = ⊤ := by
  apply le_antisymm le_top _
  intro v _ j hj
  exact False.elim (Nat.not_le_of_lt j.isLt hj)

theorem cut_witness {K : Type} [Field K] {n : ℕ} (i : Fin n) :
    ∃ v ∈ cut (K := K) n (i.val + 1), v ∉ cut (K := K) n i.val := by
  classical
  refine ⟨Pi.single i 1, ?_, ?_⟩
  · intro j hj
    apply Pi.single_eq_of_ne
    intro e
    subst j
    omega
  · intro h
    have := h i (le_refl _)
    simp at this

theorem jordan_decomp {K : Type} [Field K] (n : ℕ) (lam : K) :
    jordanBlock n lam = lam • (1 : Matrix (Fin n) (Fin n) K) + jordanBlock n 0 := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [jordanBlock]
  · simp [jordanBlock, h]

theorem shift_apply {K : Type} [Field K] {n : ℕ} (v : Fin n → K) (i : Fin n) :
    (jordanBlock n (0 : K)).mulVec v i =
      if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0 := by
  classical
  rw [Matrix.mulVec_apply, dotProduct]
  by_cases h : i.val + 1 < n
  · rw [dif_pos h]
    let j : Fin n := ⟨i.val + 1, h⟩
    rw [Finset.sum_eq_single j]
    · have hne : i ≠ j := by intro e; have := congrArg Fin.val e; simp [j] at this
      simp [Matrix.row, jordanBlock, hne, j]
    · intro l _ hl
      have hval : i.val + 1 ≠ l.val := by
        intro e
        exact hl (Fin.ext e.symm)
      by_cases e : i = l <;> simp [Matrix.row, jordanBlock, e, hval]
    · simp
  · rw [dif_neg h]
    apply Finset.sum_eq_zero
    intro j _
    have hval : i.val + 1 ≠ j.val := by
      intro e
      exact h (e ▸ j.isLt)
    by_cases e : i = j <;> simp [Matrix.row, jordanBlock, e, hval]

theorem shift_lower {K : Type} [Field K] {n k : ℕ} {v : Fin n → K}
    (hv : v ∈ cut n (k + 1)) :
    (jordanBlock n (0 : K)).mulVec v ∈ cut n k := by
  intro j hj
  rw [shift_apply]
  split
  · rename_i h
    exact hv ⟨j.val + 1, h⟩ (by change k + 1 ≤ j.val + 1; omega)
  · rfl

theorem jordan_delta {K : Type} [Field K] {n : ℕ} (lam : K) (v : Fin n → K) :
    (jordanBlock n lam).mulVec v - lam • v = (jordanBlock n (0 : K)).mulVec v := by
  rw [jordan_decomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, add_sub_cancel_left]

theorem jordan_stable {K : Type} [Field K] {n k : ℕ} (lam : K) {v : Fin n → K}
    (hv : v ∈ cut n k) : (jordanBlock n lam).mulVec v ∈ cut n k := by
  rw [jordan_decomp, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (cut n k).add_mem ((cut n k).smul_mem _ hv)
    (shift_lower (cut_mono n (show k ≤ k + 1 by omega) hv))

theorem poly_delta {K : Type} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (lam : K)
    (S T : Submodule K (Fin n → K))
    (hs : ∀ v ∈ S, M.mulVec v ∈ S)
    (ht : ∀ v ∈ T, M.mulVec v - lam • v ∈ S)
    (p : Polynomial K) :
    ∀ v ∈ T, (Polynomial.aeval M p).mulVec v - Polynomial.aeval lam p • v ∈ S := by
  classical
  induction p using Polynomial.induction_on with
  | C a =>
    intro v hv
    simp [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
  | add p q hp hq =>
    intro v hv
    simp only [map_add, Matrix.add_mulVec, add_smul]
    convert S.add_mem (hp v hv) (hq v hv) using 1
    abel
  | monomial k a ih =>
    intro v hv
    have he : Polynomial.C a * Polynomial.X ^ (k + 1) =
        Polynomial.X * (Polynomial.C a * Polynomial.X ^ k) := by ring
    rw [he]
    simp only [map_mul, Polynomial.aeval_X, ← Matrix.mulVec_mulVec]
    have h := S.add_mem
      (hs _ (ih v hv))
      (S.smul_mem (Polynomial.aeval lam (Polynomial.C a * Polynomial.X ^ k)) (ht v hv))
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, ← mul_smul] at h
    simp only [map_mul, ← Matrix.mulVec_mulVec] at h
    convert h using 1
    rw [mul_comm lam]
    abel

theorem matrix_filtration {K : Type} [Field K] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (lam : K)
    (hs : ∀ k v, v ∈ cut n k → M.mulVec v ∈ cut n k)
    (ht : ∀ k v, v ∈ cut n (k + 1) → M.mulVec v - lam • v ∈ cut n k) :
    HasOneDimFiltration (Polynomial.aeval M) (fun _ => Polynomial.aeval lam) := by
  refine ⟨fun i => cut n i.val, cut_zero n, cut_top n, ?_, ?_, ?_⟩
  · intro i
    exact cut_mono n (Nat.le_succ _)
  · intro i
    exact cut_witness i
  · intro i p v hv
    exact poly_delta M lam (cut n i.val) (cut n (i.val + 1)) (hs i.val) (ht i.val) p v hv

theorem jordan_filtration {K : Type} [Field K] (n : ℕ) (lam : K) :
    HasOneDimFiltration (Polynomial.aeval (jordanBlock n lam)) (fun _ => Polynomial.aeval lam) := by
  refine matrix_filtration _ lam (fun k v hv => jordan_stable lam hv) ?_
  intro k v hv
  rw [jordan_delta]
  exact shift_lower hv

theorem scalar_filtration {K : Type} [Field K] (n : ℕ) (lam : K) :
    HasOneDimFiltration (Polynomial.aeval (lam • (1 : Matrix (Fin n) (Fin n) K)))
      (fun _ => Polynomial.aeval lam) := by
  apply matrix_filtration _ lam
  · intro k v hv
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    exact (cut n k).smul_mem _ hv
  · intro k v hv
    simp [Matrix.smul_mulVec]

end OMA.Aux_mo_20419

namespace OMA.Aux_mo_20419

open OMA.S_mo_20419

theorem invariant_single {K : Type} [Field K] {n : ℕ} (hn : 0 < n) (lam : K)
    (U : Submodule K (Fin n → K))
    (hU : ∀ v ∈ U, (jordanBlock n lam).mulVec v ∈ U)
    (hU' : U ≠ ⊥) : Pi.single (⟨0, hn⟩ : Fin n) (1 : K) ∈ U := by
  classical
  let e : Fin n := ⟨0, hn⟩
  have hz (v : Fin n → K) (hv : v ∈ U) (hv' : v ≠ 0)
      (hs : (jordanBlock n (0 : K)).mulVec v = 0) : Pi.single e 1 ∈ U := by
    have hvan : ∀ j : Fin n, j ≠ e → v j = 0 := by
      intro j hj
      have hjpos : 0 < j.val := by
        by_contra h
        apply hj
        apply Fin.ext
        dsimp [e]
        omega
      let i : Fin n := ⟨j.val - 1, by omega⟩
      have heq : i.val + 1 = j.val := by dsimp [i]; omega
      have hh : i.val + 1 < n := heq ▸ j.isLt
      have h := congrFun hs i
      rw [shift_apply, dif_pos hh] at h
      have hji : (⟨i.val + 1, hh⟩ : Fin n) = j := Fin.ext heq
      simpa only [hji, Pi.zero_apply] using h
    have hve : v e ≠ 0 := by
      intro h
      apply hv'
      funext j
      by_cases he : j = e
      · simpa [he] using h
      · exact hvan j he
    have hs' : (v e)⁻¹ • v = Pi.single e 1 := by
      funext j
      by_cases hj : j = e
      · subst j
        simp [Pi.smul_apply, smul_eq_mul, hve]
      · simp [Pi.smul_apply, hvan j hj, Pi.single_eq_of_ne hj]
    rw [← hs']
    exact U.smul_mem _ hv
  have hshift (v : Fin n → K) (hv : v ∈ U) :
      (jordanBlock n (0 : K)).mulVec v ∈ U := by
    rw [← jordan_delta lam]
    exact U.sub_mem (hU v hv) (U.smul_mem lam hv)
  have haux : ∀ k, ∀ v ∈ U, v ∈ cut n k → v ≠ 0 → Pi.single e 1 ∈ U := by
    intro k
    induction k with
    | zero =>
      intro v hv hc hne
      rw [cut_zero, Submodule.mem_bot] at hc
      exact (hne hc).elim
    | succ k ih =>
      intro v hv hc hne
      by_cases h : (jordanBlock n (0 : K)).mulVec v = 0
      · exact hz v hv hne h
      · exact ih _ (hshift v hv) (shift_lower hc) h
  obtain ⟨v, hv, hv'⟩ : ∃ v ∈ U, v ≠ 0 := by
    by_contra h
    apply hU'
    apply le_antisymm _ bot_le
    intro v hv
    rw [Submodule.mem_bot]
    by_contra hnz
    exact h ⟨v, hv, hnz⟩
  apply haux n v hv _ hv'
  rw [cut_top]
  exact Submodule.mem_top

theorem jordan_indecomp {K : Type} [Field K] (n : ℕ) (hn : 2 ≤ n) (lam : K)
    (U W : Submodule K (Fin n → K))
    (hU : ∀ v ∈ U, (jordanBlock n lam).mulVec v ∈ U)
    (hW : ∀ v ∈ W, (jordanBlock n lam).mulVec v ∈ W)
    (_hsup : U ⊔ W = ⊤) (hinf : U ⊓ W = ⊥) : U = ⊥ ∨ W = ⊥ := by
  classical
  by_contra h
  have hu : U ≠ ⊥ := fun h' => h (Or.inl h')
  have hw : W ≠ ⊥ := fun h' => h (Or.inr h')
  let e : Fin n := ⟨0, by omega⟩
  have h1 : Pi.single e (1 : K) ∈ U := invariant_single (by omega) lam U hU hu
  have h2 : Pi.single e (1 : K) ∈ W := invariant_single (by omega) lam W hW hw
  have h3 : Pi.single e (1 : K) ∈ U ⊓ W := ⟨h1, h2⟩
  rw [hinf, Submodule.mem_bot] at h3
  have he := congrFun h3 e
  simp at he

theorem jordan_not_conj {K : Type} [Field K] (n : ℕ) (hn : 2 ≤ n) (lam : K) :
    ¬ ∃ P : Matrix (Fin n) (Fin n) K,
      IsUnit P ∧ P * jordanBlock n lam = (lam • (1 : Matrix (Fin n) (Fin n) K)) * P := by
  rintro ⟨P, hP, he⟩
  have h : P * jordanBlock n lam = P * (lam • (1 : Matrix (Fin n) (Fin n) K)) := by
    rw [he, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hh := hP.mul_left_cancel h
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hne : i ≠ j := by
    intro e
    have := congrArg Fin.val e
    simp [i, j] at this
  have hval : i.val + 1 = j.val := rfl
  have hij := congrArg (fun M : Matrix (Fin n) (Fin n) K => M i j) hh
  simp [jordanBlock, hne, hval] at hij

end OMA.Aux_mo_20419

theorem OMA.solution : type_of% @OMA.S_mo_20419.main := by
  open OMA.Aux_mo_20419 in
  refine ⟨?_, ?_, ?_⟩
  · intro K A _ _ _ n ρ χ h a
    exact flag_trace ρ χ h a
  · intro K A _ _ _ _ n ρ₁ ρ₂ χ₁ χ₂ h₁ h₂
    exact trace_iff ρ₁ ρ₂ χ₁ χ₂ h₁ h₂
  · intro K _ n hn lam
    refine ⟨jordan_filtration n lam, ?_, jordan_indecomp n hn lam, jordan_not_conj n hn lam⟩
    intro p
    rw [flag_trace _ _ (jordan_filtration n lam), flag_trace _ _ (scalar_filtration n lam)]
