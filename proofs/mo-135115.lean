import OMAStatements.S_mo_135115

open OMA.S_mo_135115

namespace OMA.P_mo_135115

theorem key {ι : Type} [Fintype ι] [DecidableEq ι] {K : Type} [Field K] {W : ι → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] {U : Type} [AddCommGroup U] [Module K U]
    (f : MultilinearMap K W U) (J : ∀ i, Submodule K (W i)) (L : Submodule K U)
    (hf : ∀ (v : ∀ i, W i) i, v i ∈ J i → f v ∈ L)
    (v v' : ∀ i, W i) (h : ∀ i, v i - v' i ∈ J i) : f v - f v' ∈ L := by
  have hT : ∀ T : Finset ι, f v - f (fun i => if i ∈ T then v' i else v i) ∈ L := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert j T hj ih =>
      have e : (fun i => if i ∈ insert j T then v' i else v i)
          = Function.update (fun i => if i ∈ T then v' i else v i) j (v' j) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · rw [Function.update_of_ne hij]; simp [hij]
      have e2 : (fun i => if i ∈ T then v' i else v i)
          = Function.update (fun i => if i ∈ T then v' i else v i) j (v j) := by
        rw [eq_comm, Function.update_eq_self_iff]; simp [hj]
      have h3 : f (Function.update (fun i => if i ∈ T then v' i else v i) j (v j - v' j)) ∈ L :=
        hf _ j (by simpa using h j)
      rw [f.map_update_sub, ← e2] at h3
      rw [e]
      have := L.add_mem ih h3
      convert this using 1
      abel
  simpa using hT Finset.univ

end OMA.P_mo_135115

theorem OMA.solution : type_of% @OMA.S_mo_135115.main := by
  intro D S K n src dst iK V iA iM b I hI
  let L : ∀ d, V d ⧸ I d → V d := fun d => Function.surjInv (I d).mkQ_surjective
  have hL : ∀ d w, (I d).mkQ (L d w) = w := fun d w => Function.surjInv_eq _ w
  have cong : ∀ s (v v' : (i : Fin (n s)) → V (src s i)),
      (∀ i, (I _).mkQ (v i) = (I _).mkQ (v' i)) → (I (dst s)).mkQ (b s v) = (I _).mkQ (b s v') := by
    intro s v v' h
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    apply OMA.P_mo_135115.key (b s) (fun i => I (src s i)) (I (dst s)) (fun v i h => hI s v i h)
    intro i
    have := h i
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at this
    exact this
  let q : Ops K (fun d => V d ⧸ I d) n src dst := fun s =>
    { toFun := fun w => (I (dst s)).mkQ (b s (fun i => L _ (w i)))
      map_update_add' := by
        intro inst w j a c
        have e : ∀ (u : V (src s j)) (z : V (src s j) ⧸ I (src s j)), (I _).mkQ u = z →
            (I (dst s)).mkQ (b s (fun i => L _ (Function.update w j z i)))
              = (I _).mkQ (b s (Function.update (fun i => L _ (w i)) j u)) := by
          intro u z hz
          apply cong
          intro i
          by_cases hij : i = j
          · subst hij; simp [hL, hz]
          · simp [Function.update_of_ne hij, hL]
        rw [e (L _ a) a (hL _ a), e (L _ c) c (hL _ c),
          e (L _ a + L _ c) (a + c) (by rw [map_add, hL, hL]), MultilinearMap.map_update_add, map_add]
      map_update_smul' := by
        intro inst w j k a
        have e : ∀ (u : V (src s j)) (z : V (src s j) ⧸ I (src s j)), (I _).mkQ u = z →
            (I (dst s)).mkQ (b s (fun i => L _ (Function.update w j z i)))
              = (I _).mkQ (b s (Function.update (fun i => L _ (w i)) j u)) := by
          intro u z hz
          apply cong
          intro i
          by_cases hij : i = j
          · subst hij; simp [hL, hz]
          · simp [Function.update_of_ne hij, hL]
        rw [e (k • L _ a) (k • a) (by rw [map_smul, hL]), e (L _ a) a (hL _ a),
          MultilinearMap.map_update_smul, map_smul] }
  have first : ∀ s (v : (i : Fin (n s)) → V (src s i)),
      q s (fun i => (I _).mkQ (v i)) = (I _).mkQ (b s v) := by
    intro s v
    show (I _).mkQ (b s (fun i => L _ ((I _).mkQ (v i)))) = _
    apply cong
    intro i
    exact hL _ _
  refine ⟨q, first, ?_⟩
  have hev : ∀ (y : (d : D) → ℕ → V d ⧸ I d) d (e : Expr n src dst K d),
      eval q y e = (I d).mkQ (eval b (fun d i => L d (y d i)) e) := by
    intro y d e
    induction e with
    | var d i => simp [eval, hL]
    | zero d => simp [eval]
    | add a c iha ihc => simp [eval, iha, ihc]
    | scale k a ih => simp [eval, ih]
    | op s f ih =>
      simp only [eval]
      rw [show (fun i => eval q y (f i)) = fun i => (I _).mkQ (eval b _ (f i)) from funext ih]
      exact first s _
  intro d a c h y
  rw [hev, hev, h]
