import OMAStatements.S_mo_420754

namespace OMA.S_mo_420754
open Matrix Module Unitary

private theorem factors_exist {n p : ℕ} (A : Wide n p) (hA : A.rank=n) :
    ∃ f : Factors n p, f.valid A := by
  let G := A*A.conjTranspose
  have sem : G.PosSemidef := posSemidef_self_mul_conjTranspose A
  have top : LinearMap.range G.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    exact ((rank_self_mul_conjTranspose A).trans hA).trans (by simp)
  have pos := sem.posDef_iff_isUnit.mpr (Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp top))
  let U : Matrix (Fin n) (Fin n) ℝ := pos.1.eigenvectorUnitary
  let d (i : Fin n) := Real.sqrt (pos.1.eigenvalues i)
  let E := diagonal fun i => (d i)⁻¹
  have hd (i : Fin n) : 0 < d i := Real.sqrt_pos.mpr (pos.eigenvalues_pos i)
  have ust : U.transpose = star (pos.1.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) :=
    (conjTranspose_eq_transpose_of_trivial U).symm
  have hu : U.transpose * U = 1 := by rw [ust]; exact Unitary.coe_star_mul_self _
  have hu' : U * U.transpose = 1 := by rw [ust]; exact Unitary.coe_mul_star_self _
  have spec : U.transpose * (A*A.transpose) * U = diagonal pos.1.eigenvalues := by
    have h := pos.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_star_apply] at h
    simpa [U,G,conjTranspose_eq_transpose_of_trivial,Matrix.star_eq_conjTranspose] using h
  have cancel : diagonal d * E = 1 := by
    rw [show E=diagonal (fun i => (d i)⁻¹) by rfl,diagonal_mul_diagonal,diagonal_eq_one]
    funext i
    exact mul_inv_cancel₀ (hd i).ne'
  have scaled : E * diagonal pos.1.eigenvalues * E = 1 := by
    simp only [E,diagonal_mul_diagonal,diagonal_eq_one]
    funext i
    change (d i)⁻¹ * pos.1.eigenvalues i * (d i)⁻¹=1
    rw [← Real.sq_sqrt (pos.eigenvalues_pos i).le]
    change (d i)⁻¹*(d i)^2*(d i)⁻¹=1
    field_simp [(hd i).ne']
  refine ⟨⟨U,d,E * U.transpose * A⟩,hu,?_,hd,?_⟩
  · change (E*U.transpose*A)*(E*U.transpose*A).transpose=1
    calc
      _ = E*(U.transpose*(A*A.transpose)*U)*E := by
        simp [transpose_mul,E,Matrix.mul_assoc]
      _ = 1 := by rw [spec,scaled]
  · change U * diagonal d * (E*U.transpose*A) = A
    calc
      _ = (U*(diagonal d*E)*U.transpose)*A := by simp [Matrix.mul_assoc]
      _ = A := by rw [cancel,mul_one,hu',Matrix.one_mul]

private def rowProbe (n p : ℕ) : Strategy n p := fun t _ =>
  .inr (if h : t<n then Pi.single (⟨t,h⟩ : Fin n) 1 else 0)

private theorem probe_answers {n p : ℕ} (A : Wide n p) (t : ℕ) (ht : t≤n) (i : Fin t) :
    transcript A (rowProbe n p) t i = .inr (A ⟨i.val,by omega⟩) := by
  induction t with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [transcript,rowProbe,show t<n by omega,reply,Matrix.row]
    · simpa [transcript] using ih (by omega) j

private theorem upper (n p : ℕ) : solves n p n := by
  classical
  let recover (w : Fin n → Answer n p) : Wide n p := Matrix.of fun i =>
    Sum.elim (fun _ => 0) id (w i)
  let output (w : Fin n → Answer n p) : Factors n p :=
    if h : (recover w).rank=n then (factors_exist (recover w) h).choose else ⟨0,0,0⟩
  refine ⟨rowProbe n p,output,fun A hA => ?_⟩
  have recon : recover (transcript A (rowProbe n p) n) = A := by
    ext i j
    simp [recover,probe_answers A n le_rfl i]
  have hr' : (recover (transcript A (rowProbe n p) n)).rank=n := by rw [recon,hA]
  change (output _).valid A
  unfold output
  rw [dif_pos hr']
  exact (congrArg (fun M => (factors_exist _ hr').choose.valid M) recon).mp (factors_exist _ hr').choose_spec

private def padded {n : ℕ} (p : ℕ) (H : Matrix (Fin n) (Fin n) ℝ) : Wide n p :=
  fromCols H (0 : Matrix (Fin n) (Fin p) ℝ)

private theorem padded_rank {n p : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (hu : IsUnit H) :
    (padded p H).rank=n := by
  have sub : (padded p H).submatrix id Sum.inl = H := rfl
  have le := (padded p H).rank_submatrix_le id Sum.inl
  rw [sub,H.rank_of_isUnit hu,Fintype.card_fin] at le
  exact le_antisymm (by simpa using (padded p H).rank_le_card_height) le

private def direction {n p : ℕ} : Request n p → (Fin n → ℝ)
  | .inl x => x ∘ Sum.inl
  | .inr y => y

private theorem hidden_vector {n k : ℕ} (hk : k<n) (q : Fin k → Fin n → ℝ) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ i, v ⬝ᵥ q i=0 := by
  let Q : Matrix (Fin k) (Fin n) ℝ := Matrix.of q
  have ni : ¬Function.Injective Q.mulVecLin := by
    intro h
    have le := LinearMap.finrank_le_finrank_of_injective h
    simp at le
    omega
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt LinearMap.ker_eq_bot.mp ni)
  refine ⟨v,hne,fun i => ?_⟩
  rw [dotProduct_comm]
  exact congrFun (LinearMap.mem_ker.mp hv) i

private theorem same_reply {n p : ℕ} (q : Request n p) (v : Fin n → ℝ)
    (hv : v ⬝ᵥ direction q=0) :
    reply (padded p (1+vecMulVec v v)) q = reply (padded p 1) q := by
  cases q with
  | inl x =>
    change v ⬝ᵥ (x ∘ Sum.inl)=0 at hv
    simp [reply,padded,add_mulVec,vecMulVec_mulVec,hv]
  | inr y =>
    change v ⬝ᵥ y=0 at hv
    simp [reply,padded,transpose_fromCols,transpose_add,transpose_vecMulVec,add_mulVec,vecMulVec_mulVec,hv]

private theorem lower {n p k : ℕ} (hk : k<n) : ¬ solves n p k := by
  rintro ⟨s,out,success⟩
  let A : Wide n p := padded p 1
  let asked (t : ℕ) := s t (transcript A s t)
  obtain ⟨v,hv,orth⟩ := hidden_vector hk (fun i : Fin k => direction (asked i))
  let H : Matrix (Fin n) (Fin n) ℝ := 1 + vecMulVec v v
  let B : Wide n p := padded p H
  have hH : H.PosDef := Matrix.PosDef.one.add_posSemidef (by simpa using posSemidef_vecMulVec_self_star v)
  have equal (t : ℕ) (ht : t≤k) : transcript B s t = transcript A s t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have prev := ih (by omega)
      simp only [transcript,prev]
      rw [same_reply (asked t) v (orth ⟨t,by omega⟩)]
  have ea := (success A (padded_rank 1 isUnit_one)).2.2.2
  have eb := (success B (padded_rank _ hH.isUnit)).2.2.2
  rw [equal k le_rfl] at eb
  have eq := ea.symm.trans eb
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have e := congrFun (congrFun eq i) (Sum.inl i)
  change (1 : Matrix (Fin n) (Fin n) ℝ) i i = (1+vecMulVec v v) i i at e
  simp [vecMulVec_apply,hi] at e

end OMA.S_mo_420754

open OMA.S_mo_420754 in
theorem OMA.solution : type_of% @OMA.S_mo_420754.main := by
  exact fun n p => ⟨upper n p,fun _ h => lower h⟩
