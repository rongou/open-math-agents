import OMAStatements.S_mo_65897
import Mathlib

-- Problem: mo-65897
-- Upstream: https://mathoverflow.net/questions/65897
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_65897

open Cardinal Module

abbrev C := AddCircle (1 : ℝ)

theorem rank_real_pi (k : ℕ) (hk : 0 < k) :
    Module.rank ℚ (Fin k → ℝ) = continuum := by
  rw [rank_fun, Fintype.card_fin, Real.rank_rat_real]
  apply Cardinal.mul_eq_right aleph0_le_continuum
  · exact natCast_lt_aleph0.le.trans aleph0_le_continuum
  · exact_mod_cast hk.ne'

theorem rank_real_prod (k : ℕ) :
    Module.rank ℚ (ℝ × (Fin k → ℝ)) = Module.rank ℚ ℝ := by
  rw [rank_prod', Real.rank_rat_real]
  cases k with
  | zero => simp
  | succ k =>
    rw [rank_real_pi _ (Nat.succ_pos _)]
    exact Cardinal.add_eq_left aleph0_le_continuum le_rfl

theorem real_pi_iso (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Nonempty ((Fin m → ℝ) ≃+ (Fin n → ℝ)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_of_rank_eq
    ((rank_real_pi m hm).trans (rank_real_pi n hn).symm)
  exact ⟨e.toAddEquiv⟩

theorem marked_equiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [Module ℚ A] [Module ℚ B] (x : A) (y : B) (hx : x ≠ 0) (hy : y ≠ 0)
    (hr : Module.rank ℚ A = Module.rank ℚ B) :
    ∃ e : A ≃ₗ[ℚ] B, e x = y := by
  classical
  have hA : LinearIndepOn ℚ id ({x} : Set A) := LinearIndepOn.singleton hx
  have hB : LinearIndepOn ℚ id ({y} : Set B) := LinearIndepOn.singleton hy
  let b := Basis.extend hA
  let b' := Basis.extend hB
  let i : ↥(hA.extend (Set.subset_univ _)) := ⟨x, Basis.subset_extend hA (by simp)⟩
  let j : ↥(hB.extend (Set.subset_univ _)) := ⟨y, Basis.subset_extend hB (by simp)⟩
  obtain ⟨e⟩ := Cardinal.eq.mp (b.mk_eq_rank''.trans (hr.trans b'.mk_eq_rank''.symm))
  let e' := e.trans (Equiv.swap (e i) j)
  have hbi : b i = x := Basis.extend_apply_self hA i
  have hbj : b' j = y := Basis.extend_apply_self hB j
  refine ⟨b.equiv b' e', ?_⟩
  calc
    (b.equiv b' e') x = (b.equiv b' e') (b i) := congrArg (b.equiv b' e') hbi.symm
    _ = b' (e' i) := b.equiv_apply i b' e'
    _ = b' j := congrArg b' (by simp [e'])
    _ = y := hbj

theorem circle_absorb (k : ℕ) : Nonempty (C ≃+ C × (Fin k → ℝ)) := by
  obtain ⟨e, he⟩ := marked_equiv (1 : ℝ) (1, (0 : Fin k → ℝ))
    (by norm_num) (by simp) (rank_real_prod k).symm
  let A := AddSubgroup.zmultiples (1 : ℝ)
  let B : AddSubgroup (Fin k → ℝ) := ⊥
  have hm : A.map e.toAddEquiv.toAddMonoidHom = A.prod B := by
    rw [AddMonoidHom.map_zmultiples]
    change AddSubgroup.zmultiples (e 1) = A.prod B
    rw [he]
    ext p
    rcases p with ⟨p, q⟩
    simp only [AddSubgroup.mem_zmultiples_iff, AddSubgroup.mem_prod, A, B,
      AddSubgroup.mem_bot, Prod.smul_mk, smul_zero, Prod.mk.injEq]
    aesop
  exact ⟨(QuotientAddGroup.congr A (A.prod B) e.toAddEquiv hm).trans
    ((QuotientAddGroup.prodAddEquiv A B).trans
      (AddEquiv.prodCongr (AddEquiv.refl C) QuotientAddGroup.quotientBot))⟩

def fin_split (G : Type) [Add G] (n : ℕ) :
    (Fin (n + 1) → G) ≃+ G × (Fin n → G) where
  toEquiv := (Fin.consEquiv (fun _ : Fin (n + 1) => G)).symm
  map_add' _ _ := rfl

theorem torus_absorb (n k : ℕ) (hn : 0 < n) :
    Nonempty ((Fin n → C) ≃+ OMA.S_mo_65897.AbelianLieGroup n k) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨e⟩ := circle_absorb k
    let s : (Fin (n + 1) → C) ≃+ (Fin n → C) × C :=
      (fin_split C n).trans AddEquiv.prodComm
    exact ⟨s.trans ((AddEquiv.prodCongr (AddEquiv.refl _) e).trans
      (AddEquiv.prodAssoc.symm.trans (AddEquiv.prodCongr s.symm
        (AddEquiv.refl _))))⟩

theorem card_circle_two : Nat.card {x : C // x + x = 0} = 2 := by
  classical
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hhalf : (↑((1 : ℝ) / 2) : C) ≠ 0 := by
    intro h
    have ho : addOrderOf (↑((1 : ℝ) / 2) : C) = 2 := by
      simpa using (AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (n := 2) (by decide))
    rw [h, addOrderOf_zero] at ho
    omega
  let f : Fin 2 → {x : C // x + x = 0} := fun i =>
    ⟨↑((i.val : ℝ) / (2 : ℝ) * 1), by
      rw [← two_nsmul]
      exact (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mpr
        ⟨i.val, i.isLt, rfl⟩⟩
  have f0 : (f 0).val = 0 := by norm_num [f]
  have f1 : (f 1).val = (↑((1 : ℝ) / 2) : C) := by norm_num [f]
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      have h' := congrArg Subtype.val h
      fin_cases i <;> fin_cases j
      · rfl
      · change (f 0).val = (f 1).val at h'
        rw [f0, f1] at h'
        exact (hhalf h'.symm).elim
      · change (f 1).val = (f 0).val at h'
        rw [f0, f1] at h'
        exact (hhalf h').elim
      · rfl
    · intro x
      have h : (2 : ℕ) • x.val = 0 := by simpa [two_nsmul] using x.prop
      obtain ⟨m, hm, he⟩ := (AddCircle.nsmul_eq_zero_iff (by decide : 0 < 2)).mp h
      exact ⟨⟨m, hm⟩, Subtype.ext he⟩
  rw [Nat.card_congr (Equiv.ofBijective f hf).symm, Nat.card_fin]

theorem card_real_two : Nat.card {x : ℝ // x + x = 0} = 1 := by
  apply Nat.card_eq_one_iff_unique.mpr
  constructor
  · constructor
    intro a b
    apply Subtype.ext
    have ha := a.prop
    have hb := b.prop
    linarith
  · exact ⟨⟨0, by simp⟩⟩

theorem card_pi_two (G : Type) [AddMonoid G] (n : ℕ) :
    Nat.card {x : Fin n → G // x + x = 0} =
      (Nat.card {x : G // x + x = 0}) ^ n := by
  classical
  let e := Equiv.subtypeEquivProp
    (show (fun x : Fin n → G => x + x = 0) =
      (fun x : Fin n → G => ∀ i, x i + x i = 0) by
      funext x
      exact propext ⟨fun h i => congrFun h i, fun h => funext h⟩)
  rw [Nat.card_congr (e.trans (Equiv.subtypePiEquivPi (p := fun _ (x : G) => x + x = 0))), Nat.card_pi]
  simp

theorem card_prod_two (G H : Type) [AddMonoid G] [AddMonoid H] :
    Nat.card {x : G × H // x + x = 0} =
      Nat.card {x : G // x + x = 0} * Nat.card {x : H // x + x = 0} := by
  let e := Equiv.subtypeEquivProp
    (show (fun x : G × H => x + x = 0) =
      (fun x : G × H => x.1 + x.1 = 0 ∧ x.2 + x.2 = 0) by
      funext x
      exact propext Prod.ext_iff)
  exact (Nat.card_congr (e.trans (Equiv.subtypeProdEquivProd (p := fun x : G => x + x = 0) (q := fun x : H => x + x = 0)))).trans (Nat.card_prod _ _)

theorem card_group_two (n k : ℕ) :
    Nat.card {x : OMA.S_mo_65897.AbelianLieGroup n k // x + x = 0} = 2 ^ n := by
  change Nat.card {x : (Fin n → C) × (Fin k → ℝ) // x + x = 0} = _
  rw [card_prod_two, card_pi_two, card_pi_two, card_circle_two, card_real_two, one_pow, mul_one]

theorem not_homeo (n k : ℕ) (hk : 0 < k) :
    IsEmpty ((Fin n → C) ≃ₜ OMA.S_mo_65897.AbelianLieGroup n k) := by
  let : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  constructor
  intro e
  let : CompactSpace (OMA.S_mo_65897.AbelianLieGroup n k) := e.compactSpace
  let i : Fin k := ⟨0, hk⟩
  have hs : Function.Surjective
      (fun x : OMA.S_mo_65897.AbelianLieGroup n k => x.2 i) :=
    fun r => ⟨(0, fun _ => r), rfl⟩
  have hc : CompactSpace ℝ := hs.compactSpace ((continuous_apply i).comp continuous_snd)
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℝ)) hc

theorem classification (n₁ k₁ n₂ k₂ : ℕ) (h₁ : 1 ≤ n₁ + k₁) (h₂ : 1 ≤ n₂ + k₂) :
    (Nonempty (OMA.S_mo_65897.AbelianLieGroup n₁ k₁ ≃+
      OMA.S_mo_65897.AbelianLieGroup n₂ k₂) ↔ n₁ = n₂) := by
  constructor
  · rintro ⟨e⟩
    let e' := Equiv.subtypeEquiv
      (p := fun x : OMA.S_mo_65897.AbelianLieGroup n₁ k₁ => x + x = 0)
      (q := fun x : OMA.S_mo_65897.AbelianLieGroup n₂ k₂ => x + x = 0) e.toEquiv
      (fun x => show x + x = 0 ↔ e x + e x = 0 by
        rw [← map_add, AddEquiv.map_eq_zero_iff])
    have h := Nat.card_congr e'
    change Nat.card {x : OMA.S_mo_65897.AbelianLieGroup n₁ k₁ // x + x = 0} =
      Nat.card {x : OMA.S_mo_65897.AbelianLieGroup n₂ k₂ // x + x = 0} at h
    rw [card_group_two, card_group_two] at h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h
  · rintro rfl
    cases n₁ with
    | zero =>
      obtain ⟨e⟩ := real_pi_iso k₁ k₂ (by omega) (by omega)
      let a : OMA.S_mo_65897.AbelianLieGroup 0 k₁ ≃+ (Fin k₁ → ℝ) := AddEquiv.uniqueProd
      let b : OMA.S_mo_65897.AbelianLieGroup 0 k₂ ≃+ (Fin k₂ → ℝ) := AddEquiv.uniqueProd
      exact ⟨a.trans (e.trans b.symm)⟩
    | succ n =>
      obtain ⟨e⟩ := torus_absorb (n + 1) k₁ (Nat.succ_pos _)
      obtain ⟨f⟩ := torus_absorb (n + 1) k₂ (Nat.succ_pos _)
      exact ⟨e.symm.trans f⟩

end OMA.Aux_mo_65897

theorem OMA.solution : type_of% @OMA.S_mo_65897.main := by
  open OMA.Aux_mo_65897 in
  exact ⟨real_pi_iso, card_group_two, fun n k hn hk => ⟨torus_absorb n k hn, not_homeo n k hk⟩,
    classification⟩
