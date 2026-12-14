import OMAStatements.S_mo_74632

open OMA.S_mo_74632

namespace OMA.P_mo_74632

open Submodule

lemma red_apply (k m : ℕ) (x : Fin m → ℤ) (i : Fin m) :
    reduceVector k m x i = ((x i : ℤ) : ZMod k) := rfl

lemma orth_iff (k m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (u : Fin n → ZMod k) :
    (∀ v ∈ span (ZMod k) (Set.range (fun i j => ((A i j : ℤ) : ZMod k) : Fin m → Fin n → ZMod k)),
      ∑ j, v j * u j = 0) ↔ ∀ i, ∑ j, ((A i j : ℤ) : ZMod k) * u j = 0 := by
  constructor
  · intro h i
    exact h _ (subset_span ⟨i, rfl⟩)
  · intro h v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact h i
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx, mul_zero]

lemma mem_L_iff (k m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (x : Fin n → ℤ) :
    x ∈ LinearMap.ker ((reduceVector k m).comp A.mulVecLin) ↔
      ∀ i, ∑ j, ((A i j : ℤ) : ZMod k) * ((x j : ℤ) : ZMod k) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i
    have := congrFun h i
    simpa [red_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Int.cast_sum,
      Int.cast_mul] using this
  · intro h
    funext i
    simpa [red_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Int.cast_sum,
      Int.cast_mul] using h i

end OMA.P_mo_74632

theorem OMA.solution : type_of% @OMA.S_mo_74632.main := by
  intro k m n A hk G M L
  haveI : NeZero k := ⟨hk.ne'⟩
  refine ⟨⟨_, ⟨(Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) L).2⟩⟩, ?_⟩
  intro r b u
  have hM : (∀ v ∈ M, ∑ j, v j * u j = 0) ↔ ∀ i, ∑ j, ((A i j : ℤ) : ZMod k) * u j = 0 :=
    OMA.P_mo_74632.orth_iff k m n A u
  rw [hM]
  clear hM
  constructor
  · intro h
    let x : Fin n → ℤ := fun j => ((u j).val : ℤ)
    have hxu : reduceVector k n x = u := by
      funext j
      simp [OMA.P_mo_74632.red_apply, x]
    have hxL : x ∈ L := by
      refine (OMA.P_mo_74632.mem_L_iff k m n A x).2 ?_
      intro i
      simpa [x] using h i
    have key : ∀ y : L, reduceVector k n y.val ∈
        Submodule.span (ZMod k) (Set.range fun i => reduceVector k n (b i).val) := by
      intro y
      have hy : y ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; trivial
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero =>
        rw [Submodule.coe_zero, map_zero]
        exact Submodule.zero_mem _
      | add y z _ _ hy hz =>
        rw [Submodule.coe_add, map_add]
        exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        rw [Submodule.coe_smul, map_smul]
        exact zsmul_mem hy c
    have := key ⟨x, hxL⟩
    rwa [hxu] at this
  · intro h i
    induction h using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨l, rfl⟩ := hw
      have := (OMA.P_mo_74632.mem_L_iff k m n A _).1 (b l).2 i
      simpa [OMA.P_mo_74632.red_apply] using this
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x _ hx =>
      have e : ∑ j, ((A i j : ℤ) : ZMod k) * (a * x j) = a * ∑ j, ((A i j : ℤ) : ZMod k) * x j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [e, hx, mul_zero]
