import OMAReductions.R_mo_347272_R1

/-!
# Cancelling a one-dimensional zero summand

Adding an isolated zero coordinate induces an injection of equivalence
classes. An intertwiner of the padded matrices has blocks `P,u,v,d`.
Either `P` is invertible, or replacing `d` by one preserves the determinant
and gives the invertible intertwiner `P-u*v` by a Schur complement.
-/

namespace Padding
open Matrix OMA.S_mo_347272

private abbrev Last (I : Type) := I ⊕ Unit
private def extend {I : Type} (A : Matrix I I ℂ) : Matrix (Last I) (Last I) ℂ :=
  fromBlocks A 0 0 0

private theorem change_corner {I : Type} [Fintype I] [DecidableEq I]
    (P : Matrix I I ℂ) (u : Matrix I Unit ℂ) (v : Matrix Unit I ℂ) (d : Matrix Unit Unit ℂ)
    (singular : P.det = 0) : (fromBlocks P u v d).det = (P-u*v).det := by
  let M := fromBlocks P u v (1 : Matrix Unit Unit ℂ)
  let last : Last I := Sum.inr ()
  let z : Last I → ℂ := Sum.elim (fun _ => 0) (fun _ => d () () - 1)
  have split : fromBlocks P u v d = M.updateCol last (M.col last + z) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [M,last,z,Matrix.col]
  have extra : M.updateCol last z = fromBlocks P 0 v (d-1) := by
    ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [M,last,z]
  have self : M.updateCol last (M.col last) = M := updateCol_eq_self M last
  rw [split,det_updateCol_add,self,extra,det_fromBlocks_zero₁₂,singular,zero_mul,add_zero]
  exact det_fromBlocks_one₂₂ P u v

/-- The upper-left block of an invertible intertwiner either works already,
or acquires nonzero determinant after its rank-one correction. -/
private theorem trim {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ)
    (U : (Matrix (Last I) (Last I) ℂ)ˣ) (hu : extend A * U.val = U.val * extend B) :
    ∃ V : (Matrix I I ℂ)ˣ, A = V.val * B * V⁻¹.val := by
  let P := U.val.toBlocks₁₁
  let u := U.val.toBlocks₁₂
  let v := U.val.toBlocks₂₁
  let d := U.val.toBlocks₂₂
  have rep : fromBlocks P u v d = U.val := fromBlocks_toBlocks _
  rw [← rep] at hu
  have blocks : A*P = P*B ∧ A*u = 0 ∧ 0 = v*B := by simpa [extend,fromBlocks_multiply] using hu
  have use (V : Matrix I I ℂ) (unit : IsUnit V) (inter : A*V=V*B) : ∃ W : (Matrix I I ℂ)ˣ, A=W.val*B*W⁻¹.val := by
    obtain ⟨W,rfl⟩ := unit
    exact ⟨W,by simpa [mul_assoc] using congrArg (· * W⁻¹.val) inter⟩
  by_cases inv : IsUnit P
  · exact use P inv blocks.1
  · have zero : P.det = 0 := by simpa [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] using inv
    have nz : (P-u*v).det ≠ 0 := by rw [← change_corner P u v d zero,rep]; exact (isUnits_det_units U).ne_zero
    apply use (P-u*v) ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr nz))
    rw [mul_sub,sub_mul,← Matrix.mul_assoc A u v,blocks.2.1,Matrix.zero_mul,Matrix.mul_assoc u v B,← blocks.2.2,Matrix.mul_zero,blocks.1]

private noncomputable def idx (n : ℕ) : Last (Fin n) ≃ Fin (n+1) :=
  Fintype.equivFinOfCardEq (by simp [Last])

private noncomputable def pad {n : ℕ} (A : ZeroOneMat n) : ZeroOneMat (n+1) :=
  ⟨Matrix.reindex (idx n) (idx n) (extend A.val),by
    intro i j
    change (extend A.val _ _ = 0 ∨ extend A.val _ _ = 1)
    cases (idx n).symm i with
    | inl a => cases (idx n).symm j with
      | inl b => exact A.prop a b
      | inr b => exact Or.inl rfl
    | inr a => cases (idx n).symm j <;> exact Or.inl rfl⟩

private theorem reflects {n : ℕ} {A B : ZeroOneMat n} (h : Similar (n+1) (pad A) (pad B)) : Similar n A B := by
  obtain ⟨P,hP⟩ := h
  let iso := Matrix.reindexAlgEquiv ℂ ℂ (idx n)
  let Q := Units.map iso.symm.toMonoidHom P
  apply trim A.val B.val Q
  have inter : (pad A).val * P.val = P.val * (pad B).val := by rw [hP]; simp [mul_assoc]
  change iso (extend A.val) * P.val = P.val * iso (extend B.val) at inter
  have := congrArg iso.symm inter
  change extend A.val * Q.val = Q.val * extend B.val
  rw [show Q.val = iso.symm P.val from rfl]
  simpa only [map_mul,AlgEquiv.symm_apply_apply] using this

private theorem from_class_eq {n : ℕ} {A B : ZeroOneMat n}
    (h : Quot.mk (Similar n) A = Quot.mk (Similar n) B) : Similar n A B := by
  have gen : Relation.EqvGen (Similar n) A B := Quot.eqvGen_exact h
  clear h
  induction gen with
  | rel a b h => exact h
  | refl a => exact ⟨1,by simp⟩
  | symm a b _ ih =>
    obtain ⟨P,e⟩ := ih
    exact ⟨P⁻¹,by rw [e]; simp [mul_assoc]⟩
  | trans a b c _ _ ab bc =>
    obtain ⟨P,e⟩ := ab
    obtain ⟨Q,h⟩ := bc
    exact ⟨P*Q,by rw [e,h]; simp [mul_assoc]⟩

private theorem finite_rep (n : ℕ) : Finite (ZeroOneMat n) := by
  classical
  apply Finite.of_injective (fun A : ZeroOneMat n => fun i j : Fin n => decide (A.val i j = 1))
  intro A B e
  apply Subtype.ext
  ext i j
  have same := congrFun (congrFun e i) j
  rcases A.prop i j with x|x <;> rcases B.prop i j with y|y <;> simp_all

theorem monotone (n : ℕ) : f n ≤ f (n+1) := by
  classical
  let _ : Finite (ZeroOneMat (n+1)) := finite_rep _
  let rep (x : Quot (Similar n)) : ZeroOneMat n := (Quot.mk_surjective x).choose
  have mk (x : Quot (Similar n)) : Quot.mk _ (rep x) = x := (Quot.mk_surjective x).choose_spec
  let promote (x : Quot (Similar n)) := Quot.mk (Similar (n+1)) (pad (rep x))
  apply Nat.card_le_card_of_injective promote
  intro x y e
  exact (mk x).symm.trans ((Quot.sound (reflects (from_class_eq e))).trans (mk y))

end Padding

theorem OMA.solution : OMA.R_mo_347272_R1.H3 := Padding.monotone
