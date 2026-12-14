import OMAStatements.S_mo_204074
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Ring.Abs

open OMA.S_mo_204074 Matrix Set

private theorem compactAdm (d : ℕ) (proper : Bool) :
    IsCompact {Q : Matrix (Fin d) (Fin d) ℝ | Admissible proper Q} := by
  classical
  let Mat := Matrix (Fin d) (Fin d) ℝ
  have hc : IsClosed {Q : Mat | Q * Qᵀ = 1} :=
    isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  have hd : IsClosed {Q : Mat | proper = true → Q.det = 1} := by
    by_cases h : proper = true
    · simpa [h] using (isClosed_eq (continuous_id.matrix_det : Continuous (fun Q : Mat => Q.det))
        (continuous_const : Continuous (fun _ : Mat => (1 : ℝ))))
    · simp [h]
  have he : IsClosed {Q : Mat | Admissible proper Q} := by
    simp only [Admissible, Matrix.mem_orthogonalGroup_iff]
    exact hc.inter hd
  apply ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix :
    IsCompact ((Icc (-1 : ℝ) 1).matrix : Set Mat)).of_isClosed_subset he
  intro Q hQ
  apply Set.mem_matrix.mpr
  intro i j
  have h := (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mp hQ.1
  have hs : ∑ k : Fin d, Q i k * Q i k = 1 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun h i) i
  have hb : Q i j * Q i j ≤ ∑ k : Fin d, Q i k * Q i k :=
    Finset.single_le_sum (fun k _ => mul_self_nonneg (Q i k)) (Finset.mem_univ j)
  rw [hs] at hb
  exact abs_le_of_sq_le_sq' (b := (1 : ℝ)) (by simpa [pow_two] using hb) zero_le_one

private theorem eqRefl {n d : ℕ} (p : Bool) (A : Config n d) : Equivalent p A A := by
  refine ⟨1, Equiv.refl _, ⟨?_, ?_⟩, ?_⟩
  · exact (Matrix.orthogonalGroup (Fin d) ℝ).one_mem
  · intro _
    exact Matrix.det_one
  · intro i
    simp

private theorem eqSymm {n d : ℕ} {p : Bool} {A B : Config n d}
    (h : Equivalent p A B) : Equivalent p B A := by
  obtain ⟨Q, e, hQ, hB⟩ := h
  have hL := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).mp hQ.1
  refine ⟨Qᵀ, e.symm, ⟨?_, ?_⟩, ?_⟩
  · exact (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).mpr (by simpa using hL)
  · intro hp
    rw [Matrix.det_transpose, hQ.2 hp]
  · intro i
    rw [hB (e.symm i), e.apply_symm_apply, Matrix.mulVec_mulVec, hL, Matrix.one_mulVec]

private theorem eqTrans {n d : ℕ} {p : Bool} {A B C : Config n d}
    (h : Equivalent p A B) (k : Equivalent p B C) : Equivalent p A C := by
  obtain ⟨Q, e, hQ, hB⟩ := h
  obtain ⟨P, f, hP, hC⟩ := k
  refine ⟨P * Q, f.trans e, ⟨?_, ?_⟩, ?_⟩
  · exact (Matrix.orthogonalGroup (Fin d) ℝ).mul_mem hP.1 hQ.1
  · intro hp
    rw [Matrix.det_mul, hP.2 hp, hQ.2 hp, mul_one]
  · intro i
    rw [hC i, hB (f i), Matrix.mulVec_mulVec]
    rfl

private theorem compactOrbit {n d : ℕ} (p : Bool) (A : Config n d) :
    IsCompact {B | Equivalent p A B} := by
  classical
  let s := {Q : Matrix (Fin d) (Fin d) ℝ | Admissible p Q}
  let F (e : Equiv.Perm (Fin n)) (Q : Matrix (Fin d) (Fin d) ℝ) : Config n d :=
    fun i => Q *ᵥ A (e i)
  have he : {B | Equivalent p A B} = ⋃ e : Equiv.Perm (Fin n), F e '' s := by
    ext B
    constructor
    · rintro ⟨Q, e, hQ, hB⟩
      exact mem_iUnion.mpr ⟨e, Q, hQ, (funext hB).symm⟩
    · intro h
      obtain ⟨e, Q, hQ, rfl⟩ := mem_iUnion.mp h
      exact ⟨Q, e, hQ, fun i => rfl⟩
  rw [he]
  exact isCompact_iUnion fun e => (compactAdm d p).image
    (continuous_pi fun i => continuous_id.matrix_mulVec continuous_const)

private theorem compactLexMin {X : Type*} [TopologicalSpace X]
    (m : ℕ) (s : Set X) (hs : IsCompact s) (hne : s.Nonempty)
    (f : Fin m → X → ℝ) (hf : ∀ i, Continuous (f i)) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ Pi.Lex (· < ·) (· < ·) (fun i => f i y) (fun i => f i x) := by
  induction m generalizing s with
  | zero =>
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hx, fun y hy h => Fin.elim0 h.choose⟩
  | succ m ih =>
    obtain ⟨a, ha, ham⟩ := hs.exists_isMinOn hne (hf 0).continuousOn
    let t := s ∩ {x | f 0 x = f 0 a}
    have ht : IsCompact t := hs.inter_right (isClosed_eq (hf 0) continuous_const)
    have hta : a ∈ t := ⟨ha, rfl⟩
    obtain ⟨b, hb, hmin⟩ := ih t ht ⟨a, hta⟩ (fun i => f i.succ) (fun i => hf i.succ)
    have hb0 : f 0 b = f 0 a := hb.2
    refine ⟨b, hb.1, ?_⟩
    intro y hy h
    obtain ⟨i, he, hl⟩ := h
    revert he hl
    refine Fin.cases ?_ (fun j he hl => ?_) i
    · intro _ hl
      change f 0 y < f 0 b at hl
      rw [hb0] at hl
      exact (not_lt_of_ge (show f 0 a ≤ f 0 y from ham hy)) hl
    · have hy0 : f 0 y = f 0 b := he 0 (Fin.succ_pos j)
      refine hmin y ⟨hy, hy0.trans hb0⟩ ⟨j, ?_, hl⟩
      intro k hk
      exact he k.succ (Fin.succ_lt_succ_iff.mpr hk)

private theorem coordInj {n d : ℕ} : Function.Injective (@coordinates n d) := by
  intro A B h
  funext i j
  have he := congrFun h (finProdFinEquiv (i, j))
  simpa [coordinates] using he

theorem OMA.solution : type_of% @OMA.S_mo_204074.main := by
  classical
  intro n d p
  have hx (A : Config n d) : ∃ B, Equivalent p A B ∧
      ∀ C, Equivalent p A C → ¬ Earlier C B := by
    exact compactLexMin (n*d) {B | Equivalent p A B} (compactOrbit p A)
      ⟨A, eqRefl p A⟩ (fun i B => coordinates B i)
      (fun i => (continuous_apply _).comp (continuous_apply _))
  choose N hN hmin using hx
  have hinv (A B : Config n d) : N A = N B ↔ Equivalent p A B := by
    constructor
    · intro h
      exact eqTrans (hN A) (eqSymm (h ▸ hN B))
    · intro h
      have h₁ := hmin B (N A) (eqTrans (eqSymm h) (hN A))
      have h₂ := hmin A (N B) (eqTrans h (hN B))
      apply coordInj
      apply toLex_inj.mp
      change ¬ toLex (coordinates (N A)) < toLex (coordinates (N B)) at h₁
      change ¬ toLex (coordinates (N B)) < toLex (coordinates (N A)) at h₂
      exact le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
  exact ⟨N, hN, hmin, hinv, fun A => ((hinv A (N A)).mpr (hN A)).symm⟩
