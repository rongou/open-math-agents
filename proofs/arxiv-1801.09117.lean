import OMAStatements.S_arxiv_1801_09117

namespace OMA.P_arxiv_1801_09117

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups LinearAlgebra.Projectivization commutatorElement

private abbrev q0 := Matrix.SpecialLinearGroup (Fin 3) (ZMod 2)
private abbrev q1 := Matrix.ProjectiveSpecialLinearGroup (Fin 3) (ZMod 2)

private lemma q2 (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma q3 {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (ha rfl).elim
  · rfl

private lemma q4 {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h1 := congr_arg (a + ·) h
  simpa [← add_assoc, q2] using h1.symm

private lemma q5 (x : Fin 3 → ZMod 2) : x + x = 0 := by
  funext i
  exact q2 (x i)

private lemma q6 {x y : Fin 3 → ZMod 2} (h : x + y = 0) : x = y := by
  funext i
  exact q4 (congr_fun h i)

/-! ### Part 1: Transvection generation, perfection, center, and simplicity of `PSL(3, ZMod 2)` -/

private lemma q7 (P : q0 → Prop)
    (htransvec : ∀ (i j : Fin 3) (hij : i ≠ j) (a : ZMod 2), P (SpecialLinearGroup.transvection hij a))
    (hmul : ∀ A B, P A → P B → P (A * B)) (A : q0) : P A := by
  refine SpecialLinearGroup.diagonal_transvection_induction' P A
    (fun i j hij c hc => ?_) htransvec hmul
  have hc1 : c = 1 := q3 hc
  have hdiag1 : diag2n hij c hc = SpecialLinearGroup.transvection hij 0 := by
    subst hc1
    ext r s
    simp [diag2n_coe, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hdiag1]
  exact htransvec i j hij 0

private lemma q8 (i j : Fin 3) (hij : i ≠ j) (a : ZMod 2) :
    SpecialLinearGroup.transvection hij a ∈ commutator q0 := by
  by_cases ha : a = 0
  · subst ha
    rw [SpecialLinearGroup.transvection_coeff_zero]
    exact one_mem _
  · have ha1 : a = 1 := q3 ha
    subst ha1
    have hstep : ∀ {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j),
        (SpecialLinearGroup.transvection hik (1 : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2)) *
          SpecialLinearGroup.transvection hkj (1 : ZMod 2) *
          SpecialLinearGroup.transvection hik (-1 : ZMod 2) *
          SpecialLinearGroup.transvection hkj (-1 : ZMod 2) =
          SpecialLinearGroup.transvection hij (1 : ZMod 2) →
        SpecialLinearGroup.transvection hij (1 : ZMod 2) ∈ commutator q0 := by
      intro i j k hij hik hkj heq
      have hcomm : ⁅SpecialLinearGroup.transvection hik (1 : ZMod 2),
          SpecialLinearGroup.transvection hkj (1 : ZMod 2)⁆ =
          SpecialLinearGroup.transvection hij (1 : ZMod 2) := by
        rw [commutatorElement_def, SpecialLinearGroup.transvection_inv,
          SpecialLinearGroup.transvection_inv]
        exact Subtype.ext heq
      rw [← hcomm]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    match i, j, hij with
    | 0, 1, _ =>
      exact hstep (k := 2) (by decide) (by decide) (by decide)
        (Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> decide)
    | 0, 2, _ =>
      exact hstep (k := 1) (by decide) (by decide) (by decide)
        (Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> decide)
    | 1, 0, _ =>
      exact hstep (k := 2) (by decide) (by decide) (by decide)
        (Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> decide)
    | 1, 2, _ =>
      exact hstep (k := 0) (by decide) (by decide) (by decide)
        (Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> decide)
    | 2, 0, _ =>
      exact hstep (k := 1) (by decide) (by decide) (by decide)
        (Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> decide)
    | 2, 1, _ =>
      exact hstep (k := 0) (by decide) (by decide) (by decide)
        (Matrix.ext fun r s => by fin_cases r <;> fin_cases s <;> decide)
    | 0, 0, h | 1, 1, h | 2, 2, h => exact (h rfl).elim

private lemma q9 : commutator q0 = ⊤ :=
  le_antisymm le_top fun A _ =>
    q7 (fun X => X ∈ commutator q0)
      q8 (fun _ _ => mul_mem) A

private lemma q10 : commutator q1 = ⊤ := by
  have : Group.IsPerfect q0 := ⟨q9⟩
  have : Group.IsPerfect q1 := inferInstance
  exact Group.IsPerfect.commutator_eq_top

private lemma q11 :
    (⨆ p : ℙ (ZMod 2) (Fin 3 → ZMod 2), lineStab p.submodule) = (⊤ : Subgroup q0) := by
  refine le_antisymm le_top fun M _ =>
    q7
      (fun X => X ∈ ⨆ p : ℙ (ZMod 2) (Fin 3 → ZMod 2), lineStab p.submodule)
      (fun i j hij a => ?_) (fun _ _ => mul_mem) M
  have hmem : SpecialLinearGroup.transvection hij a ∈
      lineStab (Submodule.span (ZMod 2) {(Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2)}) :=
    SL2Gen.transvection_mem_lineStab hij a
  let p : ℙ (ZMod 2) (Fin 3 → ZMod 2) :=
    Projectivization.mk (ZMod 2) (Pi.single i (1 : ZMod 2)) (Pi.single_ne_zero_iff.2 one_ne_zero)
  have hp : p.submodule = Submodule.span (ZMod 2) {(Pi.single i (1 : ZMod 2) : Fin 3 → ZMod 2)} :=
    Projectivization.submodule_mk (K := ZMod 2) _ _
  rw [← hp] at hmem
  exact Subgroup.mem_iSup_of_mem p hmem

private lemma q12 :
    iSup (PSL.iwasawaT (F := ZMod 2) (ι := Fin 3)) = ⊤ := by
  have step1 : iSup (PSL.iwasawaT (F := ZMod 2) (ι := Fin 3)) =
      Subgroup.map (QuotientGroup.mk' (Subgroup.center q0))
        (⨆ p : ℙ (ZMod 2) (Fin 3 → ZMod 2), lineStab p.submodule) := by
    rw [Subgroup.map_iSup]
  rw [step1, q11]
  exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

private noncomputable def q13 :
    MulAction.IwasawaStructure q1 (ℙ (ZMod 2) (Fin 3 → ZMod 2)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (lineStab (F := ZMod 2) (ι := Fin 3) p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨g_SL, rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule, Matrix.SpecialLinearGroup.lineStab_smul,
      PSL.iwasawaT_map_conj]
  is_generator := q12

private lemma q14 : IsSimpleGroup q1 :=
  MulAction.IwasawaStructure.isSimpleGroup q10 q13 inferInstance

private lemma q15 : Subgroup.center q0 = ⊥ := by
  ext A
  simp only [Subgroup.mem_bot]
  constructor
  · intro hA
    obtain ⟨r, hr, hrA⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hA
    have hr1 : r = 1 := by
      fin_cases r
      · exfalso
        revert hr
        decide
      · rfl
    subst hr1
    exact Subtype.ext (by simpa [Matrix.scalar_apply] using hrA.symm)
  · rintro rfl
    exact one_mem _

private noncomputable def q16 : q0 ≃* q1 :=
  MulEquiv.ofBijective (QuotientGroup.mk' (Subgroup.center q0))
    ⟨(MonoidHom.ker_eq_bot_iff _).mp (by rw [QuotientGroup.ker_mk', q15]),
      QuotientGroup.mk'_surjective _⟩

private lemma q17 : IsSimpleGroup q0 := by
  have : IsSimpleGroup q1 := q14
  exact q16.isSimpleGroup

private lemma q18 : ¬ Group.IsSolvable q0 := by
  have : IsSimpleGroup q0 := q17
  have : Group.IsPerfect q0 := ⟨q9⟩
  exact Group.IsPerfect.not_isSolvable q0

/-! ### Part 2: Involution centralizers in `SL(3, ZMod 2)` have order 8 -/

private def q19 : q0 :=
  SpecialLinearGroup.transvection (show (0 : Fin 3) ≠ 2 by decide) (1 : ZMod 2)

private lemma q20 : q19 ^ 2 = 1 := by
  rw [pow_two]
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> decide

private lemma q21 : q19 ≠ 1 := by
  intro h
  have h02 : (q19 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 2 =
      ((1 : q0) : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 2 :=
    congr_fun (congr_fun (congr_arg Subtype.val h) 0) 2
  revert h02
  decide

private lemma q22 : orderOf q19 = 2 :=
  orderOf_eq_prime q20 q21

private def q23 (a b c : ZMod 2) : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  !![1, a, b; 0, 1, c; 0, 0, 1]

private lemma q24 (a b c : ZMod 2) : (q23 a b c).det = 1 := by
  simp [q23, Matrix.det_fin_three]

private def q25 (a b c : ZMod 2) : q0 :=
  ⟨q23 a b c, q24 a b c⟩

private lemma q26 (a b c : ZMod 2) :
    q25 a b c ∈ OMA.S_arxiv_1801_09117.involutionCentralizer q19 := by
  rw [OMA.S_arxiv_1801_09117.involutionCentralizer, Subgroup.mem_centralizer_iff]
  intro z hz
  rw [Set.mem_singleton_iff] at hz
  subst hz
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma q27 {A : q0}
    (hA : A ∈ OMA.S_arxiv_1801_09117.involutionCentralizer q19) :
    A = q25 (A.1 0 1) (A.1 0 2) (A.1 1 2) := by
  rw [OMA.S_arxiv_1801_09117.involutionCentralizer, Subgroup.mem_centralizer_iff] at hA
  have hcomm : q19 * A = A * q19 := hA q19 (Set.mem_singleton q19)
  have hmat : (q19.1 * A.1) = (A.1 * q19.1) := congr_arg Subtype.val hcomm
  have h00 : A.1 0 0 + A.1 2 0 = A.1 0 0 := by
    have := congr_fun (congr_fun hmat 0) 0
    simpa [q19, SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_three] using this
  have h20 : A.1 2 0 = 0 := by
    have := congr_arg (A.1 0 0 + ·) h00
    simpa [← add_assoc, q2] using this
  have h01 : A.1 0 1 + A.1 2 1 = A.1 0 1 := by
    have := congr_fun (congr_fun hmat 0) 1
    simpa [q19, SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_three] using this
  have h21 : A.1 2 1 = 0 := by
    have := congr_arg (A.1 0 1 + ·) h01
    simpa [← add_assoc, q2] using this
  have h12 : A.1 1 2 = A.1 1 0 + A.1 1 2 := by
    have := congr_fun (congr_fun hmat 1) 2
    simpa [q19, SpecialLinearGroup.transvection_coe, Matrix.transvection, Matrix.mul_apply,
      Fin.sum_univ_three] using this
  have h10 : A.1 1 0 = 0 := by
    have := congr_arg (· + A.1 1 2) h12.symm
    simpa [add_assoc, q2] using this
  have hdet := A.2
  rw [Matrix.det_fin_three, h20, h21, h10] at hdet
  simp only [mul_zero, zero_mul, sub_zero, add_zero] at hdet
  have ha00 : A.1 0 0 = 1 := by
    apply q3
    intro h0
    rw [h0, zero_mul, zero_mul] at hdet
    exact zero_ne_one hdet
  have ha11 : A.1 1 1 = 1 := by
    apply q3
    intro h0
    rw [h0, mul_zero, zero_mul] at hdet
    exact zero_ne_one hdet
  have ha22 : A.1 2 2 = 1 := by
    rw [ha00, ha11, one_mul, one_mul] at hdet
    exact hdet
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [q25, q23, ha00, ha11, ha22, h10, h20, h21]

private def q28 :
    (ZMod 2 × ZMod 2 × ZMod 2) ≃ OMA.S_arxiv_1801_09117.involutionCentralizer q19 where
  toFun p := ⟨q25 p.1 p.2.1 p.2.2, q26 p.1 p.2.1 p.2.2⟩
  invFun A := (A.1.1 0 1, A.1.1 0 2, A.1.1 1 2)
  left_inv p := by
    rcases p with ⟨a, b, c⟩
    rfl
  right_inv A := by
    ext1
    exact (q27 A.2).symm

private lemma q29 :
    Nat.card (OMA.S_arxiv_1801_09117.involutionCentralizer q19) = 8 := by
  rw [← Nat.card_congr q28]
  simp

private lemma q30 (y : q0) (hy : orderOf y = 2) :
    ∃ P : q0, y * P = P * q19 := by
  have hy2 : y * y = 1 := by
    have h := pow_orderOf_eq_one y
    rwa [hy, pow_two] at h
  have hy1 : y ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hy
    exact absurd hy (by decide)
  set Y : Matrix (Fin 3) (Fin 3) (ZMod 2) := y.1
  have hY2 : Y * Y = 1 := congr_arg Subtype.val hy2
  have hY1 : Y ≠ 1 := fun h => hy1 (Subtype.ext h)
  have hYmulVec2 : ∀ z : Fin 3 → ZMod 2, Y.mulVec (Y.mulVec z) = z := by
    intro z
    rw [Matrix.mulVec_mulVec, hY2, Matrix.one_mulVec]
  let d : (Fin 3 → ZMod 2) → (Fin 3 → ZMod 2) := fun z => Y.mulVec z + z
  have hd_add : ∀ a b, d (a + b) = d a + d b := by
    intro a b
    simp only [d, Matrix.mulVec_add]
    abel
  have hd_smul : ∀ (s : ZMod 2) a, d (s • a) = s • d a := by
    intro s a
    simp only [d, Matrix.mulVec_smul, smul_add]
  have hYd : ∀ z, Y.mulVec (d z) = d z := by
    intro z
    simp only [d, Matrix.mulVec_add, hYmulVec2, add_comm]
  have hdd : ∀ z, d (d z) = 0 := by
    intro z
    simp only [d, hYd, q5]
  have hex_i : ∃ i : Fin 3, d (Pi.single i (1 : ZMod 2)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hY1
    ext r c
    have hc := congr_fun (q6 (hall c)) r
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hc
  obtain ⟨i, hi⟩ := hex_i
  set v : Fin 3 → ZMod 2 := Pi.single i (1 : ZMod 2)
  set u : Fin 3 → ZMod 2 := d v
  have hu_ne : u ≠ 0 := hi
  have hYu : Y.mulVec u = u := hYd v
  have hYv : Y.mulVec v = v + u := by
    have : Y.mulVec v + (v + u) = 0 := by
      calc Y.mulVec v + (v + (Y.mulVec v + v))
          = (Y.mulVec v + Y.mulVec v) + (v + v) := by abel
        _ = 0 + 0 := by rw [q5, q5]
        _ = 0 := add_zero 0
    exact q6 this
  -- Pick a vector `w` fixed by `Y` with `w ≠ 0` and `w ≠ u`.
  have hex_w : ∃ w : Fin 3 → ZMod 2, Y.mulVec w = w ∧ w ≠ 0 ∧ w ≠ u := by
    let j1 : Fin 3 := i + 1
    let j2 : Fin 3 := i + 2
    have hj1i : j1 ≠ i := by fin_cases i <;> decide
    have hj2i : j2 ≠ i := by fin_cases i <;> decide
    have hj12 : j1 ≠ j2 := by fin_cases i <;> decide
    let e1 : Fin 3 → ZMod 2 := Pi.single j1 (1 : ZMod 2)
    let e2 : Fin 3 → ZMod 2 := Pi.single j2 (1 : ZMod 2)
    by_cases h1 : d e1 ≠ 0 ∧ d e1 ≠ u
    · exact ⟨d e1, hYd e1, h1.1, h1.2⟩
    · by_cases h2 : d e2 ≠ 0 ∧ d e2 ≠ u
      · exact ⟨d e2, hYd e2, h2.1, h2.2⟩
      · have h1' : d e1 = 0 ∨ d e1 = u := by
          by_contra h
          exact h1 ⟨fun h0 => h (Or.inl h0), fun hu => h (Or.inr hu)⟩
        have h2' : d e2 = 0 ∨ d e2 = u := by
          by_contra h
          exact h2 ⟨fun h0 => h (Or.inl h0), fun hu => h (Or.inr hu)⟩
        let f1 : Fin 3 → ZMod 2 := if d e1 = 0 then e1 else e1 + v
        let f2 : Fin 3 → ZMod 2 := if d e2 = 0 then e2 else e2 + v
        have hYf : ∀ (e : Fin 3 → ZMod 2), (d e = 0 ∨ d e = u) →
            Y.mulVec (if d e = 0 then e else e + v) = (if d e = 0 then e else e + v) := by
          intro e he
          split_ifs with h0
          · exact q6 h0
          · have heu : d e = u := he.resolve_left h0
            have hYe : Y.mulVec e = e + u := by
              have : Y.mulVec e + (e + u) = 0 := by
                rw [← heu]
                calc Y.mulVec e + (e + (Y.mulVec e + e))
                    = (Y.mulVec e + Y.mulVec e) + (e + e) := by abel
                  _ = 0 + 0 := by rw [q5, q5]
                  _ = 0 := add_zero 0
              exact q6 this
            rw [Matrix.mulVec_add, hYe, hYv]
            calc (e + u) + (v + u) = (e + v) + (u + u) := by abel
              _ = (e + v) + 0 := by rw [q5]
              _ = e + v := add_zero _
        have hf1_j1 : f1 j1 = 1 := by
          dsimp only [f1]
          split_ifs <;> simp [e1, v, hj1i]
        have hf2_j2 : f2 j2 = 1 := by
          dsimp only [f2]
          split_ifs <;> simp [e2, v, hj2i]
        have hf2_j1 : f2 j1 = 0 := by
          dsimp only [f2]
          split_ifs <;> simp [e2, v, hj1i, hj12]
        have hf1_ne0 : f1 ≠ 0 := fun h => by
          have := congr_fun h j1
          rw [hf1_j1] at this
          exact one_ne_zero this
        have hf2_ne0 : f2 ≠ 0 := fun h => by
          have := congr_fun h j2
          rw [hf2_j2] at this
          exact one_ne_zero this
        have hf12 : f1 ≠ f2 := fun h => by
          have := congr_fun h j1
          rw [hf1_j1, hf2_j1] at this
          exact one_ne_zero this
        by_cases hf1u : f1 = u
        · exact ⟨f2, hYf e2 h2', hf2_ne0, fun h => hf12 (hf1u.trans h.symm)⟩
        · exact ⟨f1, hYf e1 h1', hf1_ne0, hf1u⟩
  obtain ⟨w, hYw, hw_ne, hwu⟩ := hex_w
  let M : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    Matrix.of fun r c => match c with
      | 0 => u r
      | 1 => w r
      | 2 => v r
  have hM_mulVec : ∀ c : Fin 3 → ZMod 2,
      M.mulVec c = c 0 • u + c 1 • w + c 2 • v := by
    intro c
    funext r
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
  have hM_ker : ∀ c : Fin 3 → ZMod 2, M.mulVec c = 0 → c = 0 := by
    intro c hc
    rw [hM_mulVec] at hc
    have hdu : d u = 0 := hdd v
    have hdw : d w = 0 := by simp [d, hYw, q5]
    have hdc : d (c 0 • u + c 1 • w + c 2 • v) = 0 := by
      rw [hc]
      simp [d]
    rw [hd_add, hd_add, hd_smul, hd_smul, hd_smul, hdu, hdw, smul_zero, smul_zero,
      zero_add, zero_add] at hdc
    have hc2 : c 2 = 0 := by
      by_contra h
      have h1 := q3 h
      rw [h1, one_smul] at hdc
      exact hu_ne hdc
    rw [hc2, zero_smul, add_zero] at hc
    have hc01 : c 0 = 0 ∧ c 1 = 0 := by
      by_cases h0 : c 0 = 0
      · by_cases h1 : c 1 = 0
        · exact ⟨h0, h1⟩
        · have h1' := q3 h1
          rw [h0, h1', zero_smul, one_smul, zero_add] at hc
          exact (hw_ne hc).elim
      · have h0' := q3 h0
        by_cases h1 : c 1 = 0
        · rw [h0', h1, one_smul, zero_smul, add_zero] at hc
          exact (hu_ne hc).elim
        · have h1' := q3 h1
          rw [h0', h1', one_smul, one_smul] at hc
          exact (hwu (q6 hc).symm).elim
    funext k
    fin_cases k
    · exact hc01.1
    · exact hc01.2
    · exact hc2
  have hM_det_ne : M.det ≠ 0 := by
    intro hdet0
    obtain ⟨c, hc_ne, hc_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    exact hc_ne (hM_ker c hc_eq)
  have hM_det : M.det = 1 := q3 hM_det_ne
  let P : q0 := ⟨M, hM_det⟩
  refine ⟨P, Subtype.ext (Matrix.ext fun r c => ?_)⟩
  have hYM_col : ∀ k : Fin 3, (Y * M) r k = (Y.mulVec (fun j => M j k)) r := by
    intro k
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  change (Y * M) r c = (M * q19.1) r c
  match c with
  | 0 =>
    rw [hYM_col 0]
    have : (fun j => M j 0) = u := rfl
    rw [this, hYu]
    simp [M, q19, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_three]
  | 1 =>
    rw [hYM_col 1]
    have : (fun j => M j 1) = w := rfl
    rw [this, hYw]
    simp [M, q19, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_three]
  | 2 =>
    rw [hYM_col 2]
    have : (fun j => M j 2) = v := rfl
    rw [this, hYv]
    simp [M, q19, SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_three,
      add_comm]

private lemma q31 (y : q0) (hy : orderOf y = 2) :
    Nat.card (OMA.S_arxiv_1801_09117.involutionCentralizer y) = 8 := by
  obtain ⟨P, hP⟩ := q30 y hy
  have hyP : P * q19 * P⁻¹ = y := by
    rw [← hP, mul_inv_cancel_right]
  have hmap : (OMA.S_arxiv_1801_09117.involutionCentralizer q19).map (MulAut.conj P).toMonoidHom =
      OMA.S_arxiv_1801_09117.involutionCentralizer y := by
    ext g
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      OMA.S_arxiv_1801_09117.involutionCentralizer, Subgroup.mem_centralizer_iff,
      Set.mem_singleton_iff, forall_eq]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [← hyP]
      calc P * q19 * P⁻¹ * (P * a * P⁻¹) = P * (q19 * a) * P⁻¹ := by group
        _ = P * (a * q19) * P⁻¹ := by rw [ha]
        _ = P * a * P⁻¹ * (P * q19 * P⁻¹) := by group
    · intro hg
      refine ⟨P⁻¹ * g * P, ?_, by group⟩
      calc q19 * (P⁻¹ * g * P) = P⁻¹ * (P * q19 * P⁻¹ * g) * P := by group
        _ = P⁻¹ * (y * g) * P := by rw [hyP]
        _ = P⁻¹ * (g * y) * P := by rw [hg]
        _ = P⁻¹ * (g * (P * q19 * P⁻¹)) * P := by rw [hyP]
        _ = P⁻¹ * g * P * q19 := by group
  have heq : OMA.S_arxiv_1801_09117.involutionCentralizer q19 ≃*
      OMA.S_arxiv_1801_09117.involutionCentralizer y :=
    ((MulAut.conj P).subgroupMap (OMA.S_arxiv_1801_09117.involutionCentralizer q19)).trans
      (MulEquiv.subgroupCongr hmap)
  rw [← Nat.card_congr heq.toEquiv, q29]

private lemma q32 (y : q0) (hy : orderOf y = 2) :
    Group.IsSolvable (OMA.S_arxiv_1801_09117.involutionCentralizer y) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcard : Nat.card (OMA.S_arxiv_1801_09117.involutionCentralizer y) = 2 ^ 3 := by
    rw [q31 y hy]
    rfl
  have hp : IsPGroup 2 (OMA.S_arxiv_1801_09117.involutionCentralizer y) :=
    IsPGroup.of_card hcard
  have : Group.IsNilpotent (OMA.S_arxiv_1801_09117.involutionCentralizer y) :=
    hp.isNilpotent
  exact IsNilpotent.to_isSolvable

private lemma q33 (y : q0) (hy : orderOf y = 2) :
    OMA.S_arxiv_1801_09117.HasNormalTwoComplement
      (OMA.S_arxiv_1801_09117.involutionCentralizer y) := by
  refine ⟨⊥, inferInstance, ?_, 3, ?_⟩
  · simp
  · rw [Subgroup.index_bot, q31 y hy]
    rfl

private lemma q34 :
    ∃ (P : Sylow 2 q0) (x : q0),
      orderOf x = 2 ∧ (P : Subgroup q0) ≤ OMA.S_arxiv_1801_09117.involutionCentralizer x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzpow : IsPGroup 2 (Subgroup.zpowers q19) := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, q22, pow_one]
  obtain ⟨P, hP⟩ := hzpow.exists_le_sylow
  have hx0P : q19 ∈ (P : Subgroup q0) := hP (Subgroup.mem_zpowers q19)
  have : Nontrivial (P : Subgroup q0) :=
    ⟨⟨⟨q19, hx0P⟩, 1, fun h => q21 (congr_arg Subtype.val h)⟩⟩
  have hP2 : IsPGroup 2 (P : Subgroup q0) := P.2
  have : Nontrivial (Subgroup.center (P : Subgroup q0)) := hP2.center_nontrivial
  have hZ2 : IsPGroup 2 (Subgroup.center (P : Subgroup q0)) :=
    hP2.to_subgroup (Subgroup.center (P : Subgroup q0))
  have h2dvd : 2 ∣ Nat.card (Subgroup.center (P : Subgroup q0)) := by
    obtain ⟨k, hk⟩ := hZ2.exists_card_eq
    have hgt1 : 1 < Nat.card (Subgroup.center (P : Subgroup q0)) :=
      Finite.one_lt_card
    have hk0 : k ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hk
      omega
    rw [hk]
    exact dvd_pow_self 2 hk0
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 h2dvd
  refine ⟨P, z.1.1, ?_, ?_⟩
  · exact (Subgroup.orderOf_coe z.1).trans ((Subgroup.orderOf_coe z).trans hz)
  · intro g hg
    rw [OMA.S_arxiv_1801_09117.involutionCentralizer, Subgroup.mem_centralizer_iff]
    intro w hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    have hcomm : (⟨g, hg⟩ : (P : Subgroup q0)) * z.1 = z.1 * ⟨g, hg⟩ :=
      Subgroup.mem_center_iff.mp z.2 ⟨g, hg⟩
    exact (congr_arg Subtype.val hcomm).symm

private lemma q35 :
    OMA.S_arxiv_1801_09117.IsSolvableRadical (⊥ : Subgroup q0) := by
  have : IsSimpleGroup q0 := q17
  refine ⟨inferInstance, inferInstance, fun N hN hS => ?_⟩
  rcases hN.eq_bot_or_eq_top with rfl | rfl
  · exact le_rfl
  · exfalso
    have : Group.IsSolvable (⊤ : Subgroup q0) := hS
    have hG : Group.IsSolvable q0 :=
      Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := q0)).toMonoidHom)
        (Subgroup.topEquiv (G := q0)).surjective
    exact q18 hG

private lemma q36 : IsSimpleGroup (q0 ⧸ (⊥ : Subgroup q0)) := by
  have : IsSimpleGroup q0 := q17
  exact (QuotientGroup.quotientBot (G := q0)).isSimpleGroup

private lemma q37 :
    OMA.S_arxiv_1801_09117.ExceptionalQuotient (q0 ⧸ (⊥ : Subgroup q0)) := by
  refine Or.inr (Or.inl ⟨1, ZMod 2, inferInstance, inferInstance, Nat.one_pos, ?_, ?_⟩)
  · simp
  · exact ⟨(QuotientGroup.quotientBot (G := q0)).trans q16⟩

end OMA.P_arxiv_1801_09117

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1801_09117.main) := by
  intro hmain
  obtain ⟨P, x, hx_ord, hPx⟩ := OMA.P_arxiv_1801_09117.q34
  have hiff := hmain
    OMA.P_arxiv_1801_09117.q0
    (⊥ : Subgroup OMA.P_arxiv_1801_09117.q0)
    OMA.P_arxiv_1801_09117.q18
    OMA.P_arxiv_1801_09117.q32
    OMA.P_arxiv_1801_09117.q35
    (by simp)
    OMA.P_arxiv_1801_09117.q36
    P x hx_ord hPx
  exact (hiff.mpr OMA.P_arxiv_1801_09117.q37)
    (OMA.P_arxiv_1801_09117.q33 x hx_ord)
