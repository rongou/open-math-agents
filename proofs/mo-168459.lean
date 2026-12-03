import OMAStatements.S_mo_168459

open scoped Matrix

namespace Task

abbrev Mat2 := Matrix (Fin 2) (Fin 2) (ZMod 2)
abbrev Mat4 := Matrix (Fin 4) (Fin 4) (ZMod 2)

abbrev redHom := Int.castRingHom (ZMod 2)

def blocks' (A B C D : Mat2) : Mat4 :=
  Matrix.reindex (finSumFinEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4) finSumFinEquiv
    (Matrix.fromBlocks A B C D)

def dMat : Fin 6 → Mat4 := ![
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
  !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 1, 1],
  !![1, 0, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 0, 1],
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0],
  !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 1],
  !![0, 1, 0, 0; 1, 1, 0, 0; 0, 0, 1, 1; 0, 0, 1, 0]]

def fMat : Fin 6 → Mat4 := ![
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
  !![1, 0, 0, 1; 0, 1, 1, 0; 0, 1, 0, 0; 1, 0, 0, 0],
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1],
  !![1, 0, 0, 1; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1],
  !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; 1, 0, 0, 1],
  !![0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 1, 0; 1, 0, 0, 1]]

def InH (M : Mat4) : Prop := ∃ p : Fin 6 × Fin 6, dMat p.1 * fMat p.2 = M

instance : DecidablePred InH := fun M => by
  unfold InH
  infer_instance

theorem d_closed : ∀ i j : Fin 6, ∃ k : Fin 6, dMat i * dMat j = dMat k := by decide

theorem f_closed : ∀ i j : Fin 6, ∃ k : Fin 6, fMat i * fMat j = fMat k := by decide

theorem df_comm : ∀ i j : Fin 6, dMat i * fMat j = fMat j * dMat i := by decide

theorem d_inv : ∀ i : Fin 6, ∃ k : Fin 6, dMat i * dMat k = 1 := by decide

theorem f_inv : ∀ j : Fin 6, ∃ k : Fin 6, fMat j * fMat k = 1 := by decide

theorem red_blocks (A B C D : Matrix (Fin 2) (Fin 2) ℤ) :
    (OMA.S_mo_168459.blocks A B C D).map (redHom) =
      blocks' (A.map (redHom)) (B.map (redHom))
        (C.map (redHom)) (D.map (redHom)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem Ered : OMA.S_mo_168459.E.map (redHom) =
    blocks' !![1, 0; 0, 0] !![0, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0] := by decide

theorem Dclass : ∀ X Y : Mat2, X * Y = 1 → Y * X = 1 →
    ∃ i : Fin 6, blocks' X 0 0 Yᵀ = dMat i := by decide

theorem Uclass : ∀ B : Mat2, B.IsSymm → (∀ i : Fin 2, B i i = 0) →
    B = 0 ∨ B = !![0, 1; 1, 0] := by decide

theorem one_memH : InH 1 := by decide

theorem mul_memH {M N : Mat4} (hM : InH M) (hN : InH N) : InH (M * N) := by
  obtain ⟨⟨i, j⟩, hi⟩ := hM
  obtain ⟨⟨k, l⟩, hk⟩ := hN
  obtain ⟨i', hi'⟩ := d_closed i k
  obtain ⟨j', hj'⟩ := f_closed j l
  have eqn : dMat i * fMat j * (dMat k * fMat l) = dMat i' * fMat j' := by
    rw [← hi', ← hj']
    calc
      dMat i * fMat j * (dMat k * fMat l) = dMat i * (fMat j * dMat k) * fMat l := by ac_rfl
      _ = dMat i * (dMat k * fMat j) * fMat l := by rw [← df_comm k j]
      _ = (dMat i * dMat k) * (fMat j * fMat l) := by ac_rfl
  refine ⟨⟨i', j'⟩, ?_⟩
  rw [← hi, ← hk]
  exact eqn.symm

theorem inv_memH {M : Mat4} (hM : InH M) : InH M⁻¹ := by
  obtain ⟨⟨i, j⟩, hi⟩ := hM
  obtain ⟨i', hi'⟩ := d_inv i
  obtain ⟨j', hj'⟩ := f_inv j
  have hprod : (dMat i * fMat j) * (dMat i' * fMat j') = 1 := by
    calc
      dMat i * fMat j * (dMat i' * fMat j') = dMat i * (fMat j * dMat i') * fMat j' := by ac_rfl
      _ = dMat i * (dMat i' * fMat j) * fMat j' := by rw [← df_comm i' j]
      _ = (dMat i * dMat i') * (fMat j * fMat j') := by ac_rfl
      _ = 1 := by rw [hi', hj', Matrix.one_mul]
  refine ⟨⟨i', j'⟩, ?_⟩
  rw [← hi, Matrix.inv_eq_right_inv hprod]

theorem U0_mem : InH (blocks' 1 0 0 1) := by decide

theorem Uoff_mem : InH (blocks' 1 !![0, 1; 1, 0] 0 1) := by decide

theorem d_mem : ∀ i : Fin 6, InH (dMat i) := by decide

theorem J_mem : InH (blocks' 0 1 (-1) 0) := by decide

theorem E_not : ¬ InH (blocks' !![1,0;0,0] !![0,0;0,1] !![0,0;0,-1] !![1,0;0,0]) := by decide

theorem gen_memH (M : Matrix.GeneralLinearGroup (Fin 4) ℤ)
    (hM : M ∈ OMA.S_mo_168459.generators) :
    InH ((Matrix.GeneralLinearGroup.map redHom M).val) := by
  have hmap : (Matrix.GeneralLinearGroup.map redHom M).val = M.val.map redHom := rfl
  obtain h | h | h := hM
  · have hv := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℤ => X.map redHom) h
    rw [red_blocks] at hv
    simp only [Matrix.map_zero redHom (map_zero redHom),
      Matrix.map_one redHom (map_zero redHom) (map_one redHom),
      Matrix.map_neg redHom (map_neg redHom)] at hv
    rw [hmap, hv]
    exact J_mem
  · obtain ⟨A, hA⟩ := h
    have hv := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℤ => X.map redHom) hA
    rw [red_blocks] at hv
    have hAinv : A.val * (A⁻¹).val = 1 := by
      exact A.mul_inv
    have hAinv' : (A⁻¹).val * A.val = 1 := by
      exact A.inv_mul
    have hXY : (A.val.map redHom) * ((A⁻¹).val.map redHom) = 1 := by
      have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X.map redHom) hAinv
      rw [Matrix.map_mul, Matrix.map_one redHom (map_zero redHom) (map_one redHom)] at this
      exact this
    have hYX : ((A⁻¹).val.map redHom) * (A.val.map redHom) = 1 := by
      have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ => X.map redHom) hAinv'
      rw [Matrix.map_mul, Matrix.map_one redHom (map_zero redHom) (map_one redHom)] at this
      exact this
    obtain ⟨i, hi⟩ := Dclass (A.val.map redHom) ((A⁻¹).val.map redHom) hXY hYX
    have ht : ((A⁻¹).val.transpose).map redHom = ((A⁻¹).val.map redHom).transpose := by
      ext p q
      rfl
    have hz : (0 : Matrix (Fin 2) (Fin 2) ℤ).map redHom = 0 :=
      Matrix.map_zero redHom (map_zero redHom)
    rw [hz, ht] at hv
    rw [hmap, hv, hi]
    exact d_mem i
  · obtain ⟨B, hBsymm, hBeven, hBval⟩ := h
    have hv := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℤ => X.map redHom) hBval
    rw [red_blocks] at hv
    have hBdiag : ∀ i : Fin 2, (B.map redHom) i i = 0 := by
      intro i
      rw [Matrix.map_apply]
      exact ZMod.intCast_eq_zero_iff_even.2 (hBeven i)
    have hBsymm' : (B.map redHom).IsSymm := by
      apply Matrix.IsSymm.ext
      intro i j
      rw [Matrix.map_apply, Matrix.map_apply]
      exact congrArg redHom (hBsymm.apply i j)
    have hone : (1 : Matrix (Fin 2) (Fin 2) ℤ).map redHom = 1 :=
      Matrix.map_one redHom (map_zero redHom) (map_one redHom)
    have hz : (0 : Matrix (Fin 2) (Fin 2) ℤ).map redHom = 0 :=
      Matrix.map_zero redHom (map_zero redHom)
    rw [hone, hz] at hv
    obtain hB0 | hBoff := Uclass (B.map redHom) hBsymm' hBdiag
    · rw [hB0] at hv
      rw [hmap, hv]
      exact U0_mem
    · rw [hBoff] at hv
      rw [hmap, hv]
      exact Uoff_mem

theorem claim_fails : ¬ OMA.S_mo_168459.Claim := by
  intro h
  obtain ⟨M, hM, hval⟩ := h
  have hP : InH ((Matrix.GeneralLinearGroup.map redHom M).val) := by
    refine Subgroup.closure_induction (p := fun X _ =>
      InH ((Matrix.GeneralLinearGroup.map redHom X).val)) ?_ ?_ ?_ ?_ hM
    · intro x hx
      exact gen_memH x hx
    · change InH ((Matrix.GeneralLinearGroup.map redHom 1).val)
      have : (Matrix.GeneralLinearGroup.map redHom 1).val = (1 : Mat4) := by
        ext i j
        simp
      rw [this]
      exact one_memH
    · intro x y hx hy hpx hpy
      change InH ((Matrix.GeneralLinearGroup.map redHom (x * y)).val)
      have : (Matrix.GeneralLinearGroup.map redHom (x * y)).val =
          (Matrix.GeneralLinearGroup.map redHom x).val *
            (Matrix.GeneralLinearGroup.map redHom y).val := by
        ext i j
        simp
      rw [this]
      exact mul_memH hpx hpy
    · intro x hx hpx
      change InH ((Matrix.GeneralLinearGroup.map redHom x⁻¹).val)
      have : (Matrix.GeneralLinearGroup.map redHom x⁻¹).val =
          ((Matrix.GeneralLinearGroup.map redHom x).val)⁻¹ := by
        have hvalinv : x.val * x⁻¹.val = 1 := x.mul_inv
        have hmapinv : (x.val.map redHom) * (x⁻¹.val.map redHom) = 1 := by
          have := congrArg (fun X : Matrix (Fin 4) (Fin 4) ℤ => X.map redHom) hvalinv
          rw [Matrix.map_mul, Matrix.map_one redHom (map_zero redHom) (map_one redHom)] at this
          exact this
        exact Matrix.inv_eq_right_inv hmapinv |>.symm
      rw [this]
      exact inv_memH hpx
  have hE : (Matrix.GeneralLinearGroup.map redHom M).val =
      blocks' !![1, 0; 0, 0] !![0, 0; 0, 1] !![0, 0; 0, -1] !![1, 0; 0, 0] := by
    have hmap : (Matrix.GeneralLinearGroup.map redHom M).val = M.val.map redHom := rfl
    rw [hmap, hval]
    exact Ered
  rw [hE] at hP
  exact E_not hP

end Task

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168459.main) := Task.claim_fails
