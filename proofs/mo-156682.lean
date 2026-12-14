import OMAStatements.S_mo_156682

open Matrix Matrix.SpecialLinearGroup MulAction
open scoped Pointwise commutatorElement

namespace OMA.Fusion8

abbrev F := ZMod 17
abbrev I := Fin 5
abbrev S := Matrix.SpecialLinearGroup I F
instance : Fact (Nat.Prime 17) := ⟨by decide⟩
abbrev P := Projectivization F (I → F)

lemma center : Subgroup.center S = ⊥ := by
  apply le_antisymm _ bot_le
  intro a ha
  obtain ⟨r, hr, he⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp ha
  simp only [Fintype.card_fin] at hr
  have hs : ∀ r : F, r ^ 5 = 1 → r = 1 := by decide
  rw [hs _ hr] at he
  exact Subgroup.mem_bot.mpr (Subtype.ext (by simpa using he.symm))

lemma faithful : FaithfulSMul S P := by
  constructor
  intro a b hab
  have hm : MulAction.toPermHom S P a = MulAction.toPermHom S P b := Equiv.ext hab
  apply ((MonoidHom.ker_eq_bot_iff _).mp _ : Function.Injective (MulAction.toPermHom S P)) hm
  rw [Projectivization.SL_mulAction_ker, center]

abbrev T (p : P) : Subgroup S := lineStab p.submodule
abbrev tr {i j : I} (h : i ≠ j) (c : F) : S := Matrix.SpecialLinearGroup.transvection h c

lemma entry (A : Matrix I I F) (i j a b : I) (c : F) :
    (A * Matrix.transvection i j c) a b = A a b + if b = j then c * A a i else 0 := by
  by_cases h : b = j
  · subst b
    simp
  · rw [mul_transvection_apply_of_ne _ _ _ _ h, if_neg h, add_zero]

set_option maxHeartbeats 2000000 in
lemma diagProd {i j : I} (h : i ≠ j) {c : F} (hc : c ≠ 0) :
    diag2n h c hc = tr h (c - 1) * tr h.symm 1 * tr h (c⁻¹ - 1) * tr h.symm (-c) := by
  apply Subtype.ext
  change (↑(diag2n h c hc) : Matrix I I F) = ↑(tr h (c - 1) * tr h.symm 1 * tr h (c⁻¹ - 1) * tr h.symm (-c) : S)
  simp only [diag2n_coe, Matrix.SpecialLinearGroup.coe_mul]
  change _ = Matrix.transvection i j (c - 1) * Matrix.transvection j i 1 * Matrix.transvection i j (c⁻¹ - 1) * Matrix.transvection j i (-c)
  rw [← one_mul (Matrix.transvection i j (c - 1))]
  ext a b
  simp only [entry, Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hbi : b = i <;> by_cases hbj : b = j <;> by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hab : a = b
  all_goals simp_all [eq_comm]
  all_goals (field_simp; ring)

lemma elementary (H : Subgroup S) (ht : ∀ i j (h : i ≠ j) (c : F), tr h c ∈ H) : H = ⊤ := by
  apply le_antisymm le_top
  intro A _
  apply diagonal_transvection_induction' (fun a => a ∈ H) A
  · intro i j hij a ha
    rw [diagProd hij ha]
    exact H.mul_mem (H.mul_mem (H.mul_mem (ht ..) (ht ..)) (ht ..)) (ht ..)
  · exact ht
  · intro _ _; exact H.mul_mem

lemma gen : iSup T = (⊤ : Subgroup S) := by
  apply elementary
  intro i j hij c
  let p : P := Projectivization.mk F (Pi.single i 1) (Pi.single_ne_zero_iff.2 one_ne_zero)
  apply le_iSup T p
  change tr hij c ∈ lineStab p.submodule
  rw [Projectivization.submodule_mk]
  exact SL2Gen.transvection_mem_lineStab hij c

abbrev iwa : IwasawaStructure S P where
  T := T
  is_comm p := by
    change IsMulCommutative ↥(lineStab p.submodule)
    rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
    exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
  is_conj g p := by
    change lineStab (g • p).submodule = MulAut.conj g • lineStab p.submodule
    rw [PSL.smul_submodule, lineStab_smul]
  is_generator := gen

lemma third : ∀ i j : I, ∃ k : I, i ≠ k ∧ k ≠ j := by decide

lemma transComm {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (c : F) :
    ⁅tr hik c, tr hkj 1⁆ = tr hij c := by
  have hh : tr hik c * tr hkj 1 = tr hij c * (tr hkj 1 * tr hik c) := by
    apply Subtype.ext
    change ((tr hik c * tr hkj 1 : S) : Matrix I I F) = ((tr hij c * (tr hkj 1 * tr hik c) : S) : Matrix I I F)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.transvection_coe,
      add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.symm, Matrix.single_mul_single_of_ne _ _ _ _ hkj.symm,
      add_zero]
    abel
  rw [commutatorElement_def, hh]
  simp [mul_assoc]

lemma perfect : commutator S = ⊤ := by
  apply elementary
  intro i j hij c
  obtain ⟨k, hik, hkj⟩ := third i j
  rw [← transComm hij hik hkj c]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

def d : I → F := ![2, 8, 4, 4, 1]

def x : S := ⟨diagonal d, by rw [det_diagonal, Fin.prod_univ_succ]; simp [Fin.prod_univ_succ, d]; decide⟩

lemma xp (n : ℕ) : ((x ^ n : S) : Matrix I I F) = diagonal (fun i => d i ^ n) := by
  rw [Matrix.SpecialLinearGroup.coe_pow]
  exact diagonal_pow d n

lemma x8 : x ^ (8 : ℕ) = 1 := by
  apply Subtype.ext
  change ((x ^ (8 : ℕ) : S) : Matrix I I F) = (1 : Matrix I I F)
  rw [xp, ← Matrix.diagonal_one]
  congr 1
  funext i
  fin_cases i <;> decide

lemma x4 : x ^ (4 : ℕ) ≠ 1 := by
  intro he
  have h0 := congrArg (fun g : S => (g : Matrix I I F) 0 0) he
  simp only [xp, diagonal_apply_eq, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq] at h0
  exact (by decide : ¬ d 0 ^ 4 = 1) h0

lemma xOrder : orderOf x = 8 := by
  have h : orderOf x ∣ 8 := orderOf_dvd_of_pow_eq_one x8
  have h4 : ¬ orderOf x ∣ 4 := fun hn => x4 (orderOf_dvd_iff_pow_eq_one.mp hn)
  have hle := Nat.le_of_dvd (by decide : 0 < 8) h
  interval_cases (orderOf x) <;> simp_all

lemma simpleSL : IsSimpleGroup S := by
  have : Nontrivial S := ⟨⟨x ^ (4 : ℕ), 1, x4⟩⟩
  exact IwasawaStructure.isSimpleGroup perfect iwa faithful

lemma trace_conj (a b : S) (h : IsConj a b) : trace (a : Matrix I I F) = trace (b : Matrix I I F) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  rw [← hc]
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, one_mul]

lemma notOdd (n : ℕ) (hn : n = 3 ∨ n = 5 ∨ n = 7) : ¬ IsConj x (x ^ n) := by
  intro h
  have he := trace_conj x _ h
  rw [xp] at he
  change trace (diagonal d) = _ at he
  simp only [Matrix.trace_diagonal, Fin.sum_univ_succ] at he
  rcases hn with rfl | rfl | rfl <;> exact (by decide : ¬ _ = _) he

def g : S := tr (by decide : (0 : I) ≠ 1) 1 * tr (by decide : (1 : I) ≠ 0) (-1) * tr (by decide : (0 : I) ≠ 1) 1

set_option maxHeartbeats 1000000 in
lemma gx : g * x ^ (2 : ℕ) = x ^ (6 : ℕ) * g := by
  apply Subtype.ext
  change ((g * x ^ (2 : ℕ) : S) : Matrix I I F) = ((x ^ (6 : ℕ) * g : S) : Matrix I I F)
  simp only [Matrix.SpecialLinearGroup.coe_mul, xp]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;> decide

lemma square_conj : IsConj (x ^ (2 : ℕ)) ((x ^ (2 : ℕ))⁻¹) := by
  have hz : (x ^ (2 : ℕ))⁻¹ = x ^ (6 : ℕ) := by
    calc
      (x ^ (2 : ℕ))⁻¹ = (x ^ (2 : ℕ))⁻¹ * x ^ (8 : ℕ) := by rw [x8, mul_one]
      _ = x ^ (6 : ℕ) := by
        rw [show (8 : ℕ) = 2 + 6 by decide, pow_add, inv_mul_cancel_left]
  rw [hz, isConj_iff]
  exact ⟨g, by rw [gx, mul_inv_cancel_right]⟩

end OMA.Fusion8

open OMA.Fusion8 in
theorem OMA.solution : type_of% @OMA.S_mo_156682.main := by
  exact ⟨S, inferInstance, inferInstance, simpleSL, x, xOrder, square_conj,
    notOdd 3 (Or.inl rfl), notOdd 5 (Or.inr (Or.inl rfl)), notOdd 7 (Or.inr (Or.inr rfl))⟩