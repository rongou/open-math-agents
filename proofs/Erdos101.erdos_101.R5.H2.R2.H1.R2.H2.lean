import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R2

/-! Singular interpolation samples counted by successive kernel restrictions. -/

open MvPolynomial EuclideanGeometry Module
open scoped Classical

private lemma triangle_count (d : ℕ) : (∑ i : Fin (d+1), (i.val + 1)) ≤ (d+2).choose 2 := by
  induction d with
  | zero => decide
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ (n+2) 1]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.choose_one_right, show Nat.succ 1 = 2 from rfl]
    omega

private lemma plane_dimension (d : ℕ) :
    finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) ≤ (d + 2).choose 2 := by
  classical
  let I := {a : Fin 2 →₀ ℕ // a.sum (fun _ e => e) ≤ d}
  let code (a : I) : (i : Fin (d + 1)) × Fin (i.val + 1) :=
    have h := a.property
    have hs : a.val 0 + a.val 1 ≤ d := by
      simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using h
    ⟨⟨a.val 0 + a.val 1, by omega⟩, ⟨a.val 0, by dsimp; omega⟩⟩
  have hi : Function.Injective code := by
    intro a b he
    have h₁ := congrArg (fun p : (i : Fin (d+1)) × Fin (i.val+1) => p.1.val) he
    have h₂ := congrArg (fun p : (i : Fin (d+1)) × Fin (i.val+1) => p.2.val) he
    dsimp [code] at h₁ h₂
    apply Subtype.ext
    ext i
    fin_cases i <;> dsimp at * <;> omega
  let inst : Fintype I := Fintype.ofInjective code hi
  let instSet : Fintype (↥({a : Fin 2 →₀ ℕ | a.sum (fun _ e => e) ≤ d} : Set _)) := inst
  have hd := Module.finrank_eq_card_basis (basisRestrictSupport ℝ
    {a : Fin 2 →₀ ℕ | a.sum (fun _ e => e) ≤ d})
  change finrank ℝ (restrictTotalDegree (Fin 2) ℝ d) = Fintype.card I at hd
  rw [hd]
  refine (Fintype.card_le_of_injective code hi).trans ?_
  simp only [Fintype.card_sigma, Fintype.card_fin]
  exact triangle_count d

private lemma sample_bound {α V : Type*} [Fintype α] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (e : α → V →ₗ[ℝ] ℝ) (z : ℕ)
    (hz : ∀ v : V, v ≠ 0 → (Finset.univ.filter (fun a => e a v = 0)).card ≤ z)
    (k : ℕ) (U : Submodule ℝ V) (hd : finrank ℝ U ≤ k) :
    (∑ x : Fin k → α, if ∃ v ∈ U, v ≠ 0 ∧ ∀ i, e (x i) v = 0 then 1 else 0) *
      Fintype.card α ≤ k * z * Fintype.card α ^ k := by
  classical
  let n := Fintype.card α
  induction k generalizing U with
  | zero =>
    have hu := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    simp [hu]
  | succ k ih =>
    by_cases hu : U = ⊥
    · simp [hu]
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
    let P (a : α) (y : Fin k → α) := ∃ w ∈ U ⊓ LinearMap.ker (e a),
      w ≠ 0 ∧ ∀ i, e (y i) w = 0
    have hstep (a : α) :
        (∑ y : Fin k → α, if P a y then 1 else 0) * n ≤
          k*z*n^k + (if e a v = 0 then n^(k+1) else 0) := by
      split_ifs with ha
      · have hb : (∑ y : Fin k → α, if P a y then 1 else 0) ≤ n^k := by
          calc
            _ ≤ ∑ _y : Fin k → α, 1 := Finset.sum_le_sum fun _ _ => by split <;> decide
            _ = _ := by simp [n]
        grw [hb, ← pow_succ]
        omega
      · have hlt : U ⊓ LinearMap.ker (e a) < U :=
          lt_of_le_of_ne inf_le_left (fun he => ha (show v ∈ LinearMap.ker (e a) from
            (show v ∈ U ⊓ LinearMap.ker (e a) from he.symm ▸ hv).2))
        have hr := Submodule.finrank_lt_finrank_of_lt hlt
        simpa [P, n] using ih _ (by omega : finrank ℝ ↥(U ⊓ LinearMap.ker (e a)) ≤ k)
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => α)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Fin.forall_fin_succ]
    change (∑ a : α, ∑ y : Fin k → α, if ∃ w ∈ U, w ≠ 0 ∧ e a w = 0 ∧
      ∀ i, e (y i) w = 0 then 1 else 0) * n ≤ _
    have he (a : α) (y : Fin k → α) : (∃ w ∈ U, w ≠ 0 ∧ e a w = 0 ∧
        ∀ i, e (y i) w = 0) ↔ P a y := by
      simp only [P, Submodule.mem_inf, LinearMap.mem_ker]
      grind
    simp_rw [he]
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (fun a _ => hstep a)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    grw [hz v hv0]
    change n * (k*z*n^k) + z*n^(k+1) ≤ (k+1)*z*n^(k+1)
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R2.H2 := by
  classical
  intro d β hβ S hS m hbad
  let V := restrictTotalDegree (Fin 2) ℝ d
  let e (a : S) : V →ₗ[ℝ] ℝ := (aeval (fun j => a.val j)).toLinearMap.comp V.subtype
  let zeros (v : V) := (S.filter (fun p => eval (fun j => p j) v.val = 0)).card
  let counts := (Finset.range (S.card+1)).filter (fun t => ∃ v : V, v ≠ 0 ∧ zeros v = t)
  have hmem (v : V) (hv : v ≠ 0) : zeros v ∈ counts :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le ..)),
      v, hv, rfl⟩
  let oneV : V := ⟨1, (mem_restrictTotalDegree _ _ _).mpr (by simp)⟩
  have hn : counts.Nonempty := ⟨_, hmem oneV (fun h => one_ne_zero (congrArg Subtype.val h))⟩
  let z := counts.max' hn
  obtain ⟨v, hv, hvz⟩ := (Finset.mem_filter.mp (counts.max'_mem hn)).2
  have hz (w : V) (hw : w ≠ 0) :
      (Finset.univ.filter (fun a : S => e a w = 0)).card ≤ z := by
    change (Finset.univ.filter (fun a : S => eval (fun j => a.val j) w.val = 0)).card ≤ z
    rw [Finset.univ_eq_attach, Finset.filter_attach (fun p : ℝ² => eval (fun j => p j) w.val = 0), Finset.card_map, Finset.card_attach]
    exact counts.le_max' _ (hmem w hw)
  have hb := sample_bound e z hz m ⊤ (by simpa [V, m] using plane_dimension d)
  have he (x : Fin m → S) :
      (∃ w ∈ (⊤ : Submodule ℝ V), w ≠ 0 ∧ ∀ i, e (x i) w = 0) ↔
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        ∀ i, eval (fun j => (x i).val j) F = 0 := by
    constructor
    · rintro ⟨w, _, hw, hx⟩
      exact ⟨w, fun h => hw (Subtype.ext h), (mem_restrictTotalDegree _ _ _).mp w.property, hx⟩
    · rintro ⟨F, hF, hD, hx⟩
      exact ⟨⟨F, (mem_restrictTotalDegree _ _ _).mpr hD⟩, trivial,
        fun h => hF (congrArg Subtype.val h), hx⟩
  simp_rw [he] at hb
  rw [← Finset.sum_filter] at hb
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Fintype.card_coe] at hb
  have hreal := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at hreal
  have hs : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hm : (0 : ℝ) < m := by exact_mod_cast (Nat.choose_pos (by omega) : 0 < (d+2).choose 2)
  refine ⟨v, fun h => hv (Subtype.ext h), (mem_restrictTotalDegree _ _ _).mp v.property, ?_⟩
  change β / m * S.card ≤ (zeros v : ℝ)
  rw [hvz, div_mul_eq_mul_div, div_le_iff₀ hm]
  apply le_of_mul_le_mul_right _ (pow_pos hs m)
  calc
    _ = (β * (S.card : ℝ)^m) * S.card := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hbad hs.le).trans hreal
    _ = _ := by ring
