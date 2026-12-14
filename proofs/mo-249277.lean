import OMAStatements.S_mo_249277

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_249277_Proof

open Matrix

abbrev G := SpecialLinearGroup (Fin 2) ℚ

def E12 (q : ℚ) : G :=
  ⟨!![1, q; 0, 1], by simp [Matrix.det_fin_two]⟩

def E21 (q : ℚ) : G :=
  ⟨!![1, 0; q, 1], by simp [Matrix.det_fin_two]⟩

def negOne : G :=
  ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

@[simp] lemma val_mul' (A B : G) : (A * B).1 = A.1 * B.1 := rfl
@[simp] lemma val_one' : (1 : G).1 = 1 := rfl
@[simp] lemma val_E12 (q : ℚ) : (E12 q).1 = !![1, q; 0, 1] := rfl
@[simp] lemma val_E21 (q : ℚ) : (E21 q).1 = !![1, 0; q, 1] := rfl
@[simp] lemma val_negOne : negOne.1 = !![-1, 0; 0, -1] := rfl

lemma E12_zero : E12 0 = 1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma E21_zero : E21 0 = 1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma E12_add (p q : ℚ) : E12 (p + q) = E12 p * E12 q := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma E21_add (p q : ℚ) : E21 (p + q) = E21 p * E21 q := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma E12_neg (q : ℚ) : E12 (-q) = (E12 q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← E12_add, neg_add_cancel, E12_zero]

lemma E21_neg (q : ℚ) : E21 (-q) = (E21 q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← E21_add, neg_add_cancel, E21_zero]

lemma E12_nsmul (n : ℕ) (q : ℚ) : E12 ((n : ℚ) * q) = (E12 q) ^ n := by
  induction n with
  | zero => simp [E12_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, E12_add, ih, pow_succ]

lemma E21_nsmul (n : ℕ) (q : ℚ) : E21 ((n : ℚ) * q) = (E21 q) ^ n := by
  induction n with
  | zero => simp [E21_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, E21_add, ih, pow_succ]

lemma mem_of_a_ne_zero (H : Subgroup G) (h12 : ∀ q, E12 q ∈ H) (h21 : ∀ q, E21 q ∈ H)
    (A : G) (ha : A.1 0 0 ≠ 0) : A ∈ H := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have h := A.2
    rw [Matrix.det_fin_two] at h
    exact h
  have hEq : A = E21 (A.1 1 0 / A.1 0 0) *
      (E12 (A.1 0 0) * E21 (-1 / A.1 0 0) * E12 (A.1 0 0) *
        (E12 (-1) * E21 1 * E12 (-1))) * E12 (A.1 0 1 / A.1 0 0) := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha]
    · field_simp [ha]; ring
    · field_simp [ha]; ring
    · field_simp [ha]; ring
    · field_simp [ha]; nlinarith [hdet]
  rw [hEq]
  exact H.mul_mem
    (H.mul_mem (h21 _)
      (H.mul_mem (H.mul_mem (H.mul_mem (h12 _) (h21 _)) (h12 _))
        (H.mul_mem (H.mul_mem (h12 _) (h21 _)) (h12 _))))
    (h12 _)

lemma mem_of_E12_E21 (H : Subgroup G) (h12 : ∀ q, E12 q ∈ H) (h21 : ∀ q, E21 q ∈ H)
    (A : G) : A ∈ H := by
  by_cases ha : A.1 0 0 = 0
  · let W : G := E12 1 * E21 (-1) * E12 1
    have hW : W ∈ H := H.mul_mem (H.mul_mem (h12 _) (h21 _)) (h12 _)
    have hWA00 : (W * A).1 0 0 = A.1 1 0 := by
      simp [W, Matrix.mul_apply, Fin.sum_univ_two]
    have hc : A.1 1 0 ≠ 0 := by
      intro hc0
      have hdet := A.2
      rw [Matrix.det_fin_two, ha, hc0] at hdet
      norm_num at hdet
    have hWA : W * A ∈ H := mem_of_a_ne_zero H h12 h21 (W * A) (by rwa [hWA00])
    have hA : A = W⁻¹ * (W * A) := by group
    rw [hA]
    exact H.mul_mem (H.inv_mem hW) hWA
  · exact mem_of_a_ne_zero H h12 h21 A ha

lemma eq_top_of_finiteIndex (H : Subgroup G) [H.FiniteIndex] (A : G) : A ∈ H := by
  have : Fintype (Equiv.Perm (G ⧸ H)) := Fintype.ofFinite _
  let φ : G →* Equiv.Perm (G ⧸ H) := MulAction.toPermHom G (G ⧸ H)
  let m : ℕ := Fintype.card (Equiv.Perm (G ⧸ H))
  have hm_pos : 0 < m := Fintype.card_pos
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm_pos)
  have hpow : ∀ g : G, g ^ m ∈ H := by
    intro g
    have h1 : φ (g ^ m) = 1 := by
      rw [map_pow]
      exact pow_card_eq_one
    have h2 : (g ^ m) • (QuotientGroup.mk (1 : G) : G ⧸ H) = QuotientGroup.mk 1 := by
      change φ (g ^ m) (QuotientGroup.mk 1) = QuotientGroup.mk 1
      rw [h1]
      rfl
    have h3 : (QuotientGroup.mk (g ^ m) : G ⧸ H) = QuotientGroup.mk 1 := by
      simpa using h2
    simpa using QuotientGroup.eq.mp h3.symm
  apply mem_of_E12_E21 H
  · intro q
    have hq : E12 q = (E12 (q / m)) ^ m := by
      rw [← E12_nsmul, mul_div_cancel₀ _ hm_ne]
    rw [hq]
    exact hpow _
  · intro q
    have hq : E21 q = (E21 (q / m)) ^ m := by
      rw [← E21_nsmul, mul_div_cancel₀ _ hm_ne]
    rw [hq]
    exact hpow _

lemma eq_one_or_negOne_of_finite_conj (A : G)
    (hfin : (ConjClasses.mk A).carrier.Finite) : A = 1 ∨ A = negOne := by
  have noinj (f : ℚ → G)
      (hf : ∀ q, f q ∈ (ConjClasses.mk A).carrier) : ¬ Function.Injective f :=
    fun hi => Set.infinite_range_of_injective hi
      (hfin.subset (by rintro _ ⟨q, rfl⟩; exact hf q))
  have mem (g : G) : g * A * g⁻¹ ∈ (ConjClasses.mk A).carrier := by
    rw [ConjClasses.mem_carrier_iff_mk_eq]
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g⁻¹, by group⟩)
  have e12 := noinj (fun q => E12 q * A * E12 (-q))
    (fun q => by simpa only [E12_neg] using mem (E12 q))
  have e21 := noinj (fun q => E21 q * A * E21 (-q))
    (fun q => by simpa only [E21_neg] using mem (E21 q))
  have hc : A.1 1 0 = 0 := by
    by_contra hc
    apply e12
    intro p q h
    have h00 := congr_arg (fun M : G => M.1 0 0) h
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00
    exact h00.resolve_right hc
  have hda : A.1 1 1 = A.1 0 0 := by
    by_contra hda
    apply e12
    intro p q h
    have h01 := congr_arg (fun M : G => M.1 0 1) h
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc] at h01
    have hs : (p - q) * (A.1 1 1 - A.1 0 0) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr hda))
  have hb : A.1 0 1 = 0 := by
    by_contra hb
    apply e21
    intro p q h
    have h00 := congr_arg (fun M : G => M.1 0 0) h
    simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h00
    exact h00.resolve_right hb
  have hdet := A.2
  rw [Matrix.det_fin_two, hc, hda] at hdet
  have ha2 : A.1 0 0 * A.1 0 0 = 1 := by linarith
  have ha : A.1 0 0 = 1 ∨ A.1 0 0 = -1 := by
    have : (A.1 0 0 - 1) * (A.1 0 0 + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h2
    · left; linarith
    · right; linarith
  rcases ha with ha | ha
  · left
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hda]
  · right
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hda]

lemma finite_finite_conjClasses : {c : ConjClasses G | c.carrier.Finite}.Finite := by
  have hsub : {c : ConjClasses G | c.carrier.Finite} ⊆
      ({ConjClasses.mk 1, ConjClasses.mk negOne} : Set (ConjClasses G)) := by
    intro c hc
    obtain ⟨A, rfl⟩ := ConjClasses.exists_rep c
    rcases eq_one_or_negOne_of_finite_conj A hc with rfl | rfl
    · simp
    · simp
  exact (Set.toFinite _).subset hsub

lemma negOne_comm (g : G) : g * negOne = negOne * g := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

end OMA.S_mo_249277_Proof

open OMA.S_mo_249277_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_249277.main := by
  intro h
  obtain ⟨H, hfin, hconj⟩ := h G finite_finite_conjClasses
  have : H.FiniteIndex := hfin
  let x : H := ⟨negOne, eq_top_of_finiteIndex H negOne⟩
  have hx_fin : (ConjClasses.mk x).carrier.Finite := by
    have hsub : (ConjClasses.mk x).carrier ⊆ {x} := by
      intro y hy
      rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hy
      obtain ⟨k, hk⟩ := isConj_iff.mp hy.symm
      have hcomm : k * x = x * k := Subtype.ext (negOne_comm k.1)
      have hyx : y = x := by
        rw [← hk, hcomm, mul_inv_cancel_right]
      exact hyx
    exact (Set.finite_singleton x).subset hsub
  have hx1 : ConjClasses.mk x = 1 := hconj (ConjClasses.mk x) hx_fin
  have h1 : ConjClasses.mk x = ConjClasses.mk (1 : H) := hx1
  have hisc : IsConj (1 : H) x := ConjClasses.mk_eq_mk_iff_isConj.mp h1.symm
  obtain ⟨k, hk⟩ := isConj_iff.mp hisc
  have hx_eq_one : x = 1 := by
    simpa using hk.symm
  have h00 : (x.1.1) 0 0 = ((1 : G).1) 0 0 := by
    rw [hx_eq_one]
    rfl
  simp [x] at h00
  norm_num at h00
