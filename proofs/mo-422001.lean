import OMAStatements.S_mo_422001

namespace OMA.P_mo_422001

open OMA.S_mo_422001

private lemma fin2_univ : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  decide

private lemma sum_fin2 {M : Type*} [AddCommMonoid M] (f : Fin 2 → M) :
    ∑ i : Fin 2, f i = f 0 + f 1 := by
  rw [fin2_univ, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]

private lemma mat2_ext {K : Type*} {A B : Matrix (Fin 2) (Fin 2) K}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  match i, j with
  | 0, 0 => exact h00
  | 0, 1 => exact h01
  | 1, 0 => exact h10
  | 1, 1 => exact h11

private lemma matrix_eq_mat2 {K : Type*} (M : Matrix (Fin 2) (Fin 2) K) :
    M = mat2 (M 0 0) (M 0 1) (M 1 0) (M 1 1) :=
  mat2_ext rfl rfl rfl rfl

private lemma mat2_mul {K : Type*} [Ring K] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : K) :
    mat2 a₁ b₁ c₁ d₁ * mat2 a₂ b₂ c₂ d₂ =
      mat2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  apply mat2_ext <;> simp [Matrix.mul_apply, sum_fin2, mat2]

private lemma mat2_neg {K : Type*} [Ring K] (a b c d : K) :
    -mat2 a b c d = mat2 (-a) (-b) (-c) (-d) := by
  apply mat2_ext <;> rfl

private lemma mat2_one {K : Type*} [Ring K] :
    (1 : Matrix (Fin 2) (Fin 2) K) = mat2 1 0 0 1 := by
  apply mat2_ext <;> simp [mat2]

private lemma mat2_det2 {K : Type*} [Ring K] (a b c d : K) :
    det2 (mat2 a b c d) = a * d - b * c := rfl

private lemma mat2_tr2 {K : Type*} [Add K] (a b c d : K) :
    tr2 (mat2 a b c d) = a + d := rfl

private lemma mat2_inv2 {K : Type*} [Ring K] (a b c d : K) :
    inv2 (mat2 a b c d) = mat2 d (-b) (-c) a := rfl

private lemma sub_inv_ne_zero {K : Type*} [Field K] {Λ : K}
    (hΛ : Λ ≠ 0) (hΛ2 : Λ ^ 2 ≠ 1) : Λ - Λ⁻¹ ≠ 0 := by
  intro h
  apply hΛ2
  have h1 : Λ * (Λ - Λ⁻¹) = 0 := by rw [h, mul_zero]
  have h2 : Λ ^ 2 - 1 = 0 := by
    calc Λ ^ 2 - 1 = Λ * (Λ - Λ⁻¹) := by field_simp
    _ = 0 := h1
  exact sub_eq_zero.mp h2

private lemma part1 {K : Type*} [Field K] (t u a z : K)
    (ht : t ≠ 0) (hu : u ≠ 0) (ha : a ≠ 0) (hz : z ≠ 0)
    (hu2 : u ^ 2 = 1 + t ^ 2) :
    det2 (fgEdge t) = 1 ∧
    fgEdge t * fgEdge t = -1 ∧
    det2 (fgRight : Matrix (Fin 2) (Fin 2) K) = 1 ∧
    det2 (fgLeft : Matrix (Fin 2) (Fin 2) K) = 1 ∧
    (fgLeft : Matrix (Fin 2) (Fin 2) K) * fgRight = 1 ∧
    (fgRight : Matrix (Fin 2) (Fin 2) K) * fgLeft = 1 ∧
    (fgRight : Matrix (Fin 2) (Fin 2) K) * fgRight * fgRight = -1 ∧
    (fgLeft : Matrix (Fin 2) (Fin 2) K) * fgLeft * fgLeft = -1 ∧
    fgStepLeft t = mat2 t t 0 t⁻¹ ∧
    fgStepRight t = mat2 t 0 t⁻¹ t⁻¹ ∧
    fgDiag u⁻¹ * fgRight * fgEdge t⁻¹ * fgRight * fgDiag (t / u) = -fgRight ∧
    fgDiag (u / t) * fgLeft * fgEdge t⁻¹ * fgLeft * fgDiag u = fgLeft ∧
    fgEdge (a * z) = fgDiag z * fgEdge a ∧
    fgEdge (a * z) = fgEdge a * fgDiag z⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [fgEdge, mat2_det2]
    field_simp; ring
  · simp only [fgEdge, mat2_mul, mat2_one, mat2_neg]
    apply mat2_ext <;> dsimp [mat2] <;> field_simp <;> ring
  · simp only [fgRight, mat2_det2]; ring
  · simp only [fgLeft, mat2_det2]; ring
  · simp only [fgLeft, fgRight, mat2_mul, mat2_one]
    apply mat2_ext <;> dsimp [mat2] <;> ring
  · simp only [fgLeft, fgRight, mat2_mul, mat2_one]
    apply mat2_ext <;> dsimp [mat2] <;> ring
  · simp only [fgRight, mat2_mul, mat2_one, mat2_neg]
    apply mat2_ext <;> dsimp [mat2] <;> ring
  · simp only [fgLeft, mat2_mul, mat2_one, mat2_neg]
    apply mat2_ext <;> dsimp [mat2] <;> ring
  · simp only [fgStepLeft, fgEdge, fgLeft, mat2_mul]
    apply mat2_ext <;> dsimp [mat2] <;> ring
  · simp only [fgStepRight, fgEdge, fgRight, mat2_mul, mat2_neg]
    apply mat2_ext <;> dsimp [mat2] <;> ring
  · simp only [fgDiag, fgRight, fgEdge, mat2_mul, mat2_neg]
    apply mat2_ext <;> dsimp [mat2]
    · field_simp; rw [hu2]; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
  · simp only [fgDiag, fgLeft, fgEdge, mat2_mul]
    apply mat2_ext <;> dsimp [mat2]
    · field_simp; ring
    · field_simp; ring
    · field_simp; ring
    · field_simp; rw [hu2]; ring
  · simp only [fgEdge, fgDiag, mat2_mul]
    apply mat2_ext <;> dsimp [mat2] <;> field_simp <;> ring
  · simp only [fgEdge, fgDiag, mat2_mul]
    apply mat2_ext <;> dsimp [mat2] <;> field_simp <;> ring

private lemma cuffMonodromy_pos_aux {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ∀ ts : List K, ts ≠ [] → (∀ t ∈ ts, 0 < t) →
      let M := cuffMonodromy ts
      let Λ := ts.prod
      0 < Λ ∧ M 0 0 = Λ ∧ M 1 1 = Λ⁻¹ ∧ M 1 0 = 0 ∧ 0 < M 0 1
  | [], hne, _ => absurd rfl hne
  | [t], _, hpos => by
    have ht : 0 < t := hpos t (List.mem_cons_self ..)
    have hstep : cuffMonodromy [t] = mat2 t t 0 t⁻¹ := by
      simp only [cuffMonodromy, mul_one, fgStepLeft, fgEdge, fgLeft, mat2_mul]
      apply mat2_ext <;> dsimp [mat2] <;> ring
    simp only [hstep, List.prod_cons, List.prod_nil, mul_one]
    exact ⟨ht, rfl, rfl, rfl, ht⟩
  | t :: t' :: rest, _, hpos => by
    have ht : 0 < t := hpos t (List.mem_cons_self ..)
    have hpos' : ∀ x ∈ t' :: rest, 0 < x := fun x hx =>
      hpos x (List.mem_cons_of_mem t hx)
    obtain ⟨hΛ', h00', h11', h10', h01'⟩ :=
      cuffMonodromy_pos_aux (t' :: rest) (List.cons_ne_nil t' rest) hpos'
    set M' := cuffMonodromy (t' :: rest)
    set Λ' := (t' :: rest).prod
    have hM' : M' = mat2 Λ' (M' 0 1) 0 Λ'⁻¹ := mat2_ext h00' rfl h10' h11'
    have hstep : fgStepLeft t = mat2 t t 0 t⁻¹ := by
      simp only [fgStepLeft, fgEdge, fgLeft, mat2_mul]
      apply mat2_ext <;> dsimp [mat2] <;> ring
    have hM : cuffMonodromy (t :: t' :: rest) =
        mat2 (t * Λ') (t * M' 0 1 + t * Λ'⁻¹) 0 (t⁻¹ * Λ'⁻¹) := by
      show fgStepLeft t * M' = _
      rw [hstep, hM', mat2_mul]
      apply mat2_ext <;> dsimp [mat2] <;> ring
    have hΛ : (t :: t' :: rest).prod = t * Λ' := rfl
    rw [hM, hΛ]
    refine ⟨mul_pos ht hΛ', rfl, ?_, rfl, ?_⟩
    · dsimp [mat2]
      rw [mul_inv_rev, mul_comm]
    · dsimp [mat2]
      exact add_pos (mul_pos ht h01') (mul_pos ht (inv_pos.mpr hΛ'))

private lemma part2 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (ts : List K) (hne : ts ≠ []) (hpos : ∀ t ∈ ts, 0 < t) :
    let M := cuffMonodromy ts
    let Λ := ts.prod
    det2 M = 1 ∧
    M 0 0 = Λ ∧
    M 1 1 = Λ⁻¹ ∧
    M 1 0 = 0 ∧
    0 < M 0 1 ∧
    tr2 M = Λ + Λ⁻¹ ∧
    (Λ ≠ 1 → 2 < tr2 M) := by
  obtain ⟨hΛ, h00, h11, h10, h01⟩ := cuffMonodromy_pos_aux ts hne hpos
  have hΛ0 : ts.prod ≠ 0 := ne_of_gt hΛ
  have htr : tr2 (cuffMonodromy ts) = ts.prod + ts.prod⁻¹ := by
    simp only [tr2, h00, h11]
  refine ⟨?_, h00, h11, h10, h01, htr, ?_⟩
  · simp only [det2, h00, h11, h10]
    field_simp; ring
  · intro hne1
    rw [htr]
    have hsq : 0 < (ts.prod - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne1)
    have hdiv : 0 < (ts.prod - 1) ^ 2 / ts.prod := div_pos hsq hΛ
    have heq : ts.prod + ts.prod⁻¹ - 2 = (ts.prod - 1) ^ 2 / ts.prod := by
      field_simp; ring
    exact sub_pos.mp (heq.symm ▸ hdiv)

private lemma part3 {K : Type*} [Field K] (Λ : K) (hΛ : Λ ≠ 0) (hΛ2 : Λ ^ 2 ≠ 1) :
    (∀ C : Matrix (Fin 2) (Fin 2) K,
      (det2 C = 1 ∧ C * fgDiag Λ = fgDiag Λ * C) ↔
      ∃ s : K, s ≠ 0 ∧ C = fgDiag s) ∧
    (∀ u₁ u₂ s s₁ s₂ : K, s ≠ 0 → s₁ ≠ 0 → s₂ ≠ 0 →
      let M₁ := mat2 Λ u₁ 0 Λ⁻¹
      let M₂ := mat2 Λ u₂ 0 Λ⁻¹
      let U₁ := cuffDiag Λ u₁
      let G := cuffGlue Λ u₁ u₂ s
      det2 U₁ = 1 ∧
      inv2 U₁ * M₁ * U₁ = fgDiag Λ ∧
      det2 G = 1 ∧
      inv2 G * M₁ * G = M₂ ∧
      cuffGlue Λ u₁ u₂ (s₁ * s₂) =
        (U₁ * fgDiag s₁ * inv2 U₁) * cuffGlue Λ u₁ u₂ s₂) := by
  have hΔ : Λ - Λ⁻¹ ≠ 0 := sub_inv_ne_zero hΛ hΛ2
  have hΛ2_sub : Λ ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hΛ2
  have hΛ2_neg : -1 + Λ ^ 2 ≠ 0 := by
    intro h
    apply hΛ2_sub
    calc Λ ^ 2 - 1 = -1 + Λ ^ 2 := by ring
    _ = 0 := h
  constructor
  · intro C
    constructor
    · rintro ⟨hdet, hcomm⟩
      set a := C 0 0
      set b := C 0 1
      set c := C 1 0
      set d := C 1 1
      have hC : C = mat2 a b c d := matrix_eq_mat2 C
      rw [hC] at hdet hcomm
      simp only [fgDiag, mat2_mul] at hcomm
      have h01 : b * Λ⁻¹ = Λ * b := by
        have := congr_fun (congr_fun hcomm 0) 1
        simpa [mat2] using this
      have h10 : c * Λ = Λ⁻¹ * c := by
        have := congr_fun (congr_fun hcomm 1) 0
        simpa [mat2] using this
      have hb : b = 0 := by
        have : b * (Λ - Λ⁻¹) = 0 := by
          calc b * (Λ - Λ⁻¹) = Λ * b - b * Λ⁻¹ := by ring
          _ = 0 := sub_eq_zero.mpr h01.symm
        exact (mul_eq_zero.mp this).resolve_right hΔ
      have hc : c = 0 := by
        have : c * (Λ - Λ⁻¹) = 0 := by
          calc c * (Λ - Λ⁻¹) = c * Λ - Λ⁻¹ * c := by ring
          _ = 0 := sub_eq_zero.mpr h10
        exact (mul_eq_zero.mp this).resolve_right hΔ
      have had : a * d = 1 := by
        simp only [mat2_det2, hb, hc, mul_zero, sub_zero] at hdet
        exact hdet
      have ha : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_mul] at had
        exact zero_ne_one had
      have hd : d = a⁻¹ := by
        calc d = a⁻¹ * (a * d) := by field_simp
        _ = a⁻¹ * 1 := by rw [had]
        _ = a⁻¹ := mul_one _
      exact ⟨a, ha, by rw [hC, hb, hc, hd]; rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨?_, ?_⟩
      · simp only [fgDiag, mat2_det2]; field_simp; ring
      · simp only [fgDiag, mat2_mul]
        apply mat2_ext <;> dsimp [mat2] <;> ring
  · intro u₁ u₂ s s₁ s₂ hs hs₁ hs₂
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [cuffDiag, mat2_det2]; ring
    · simp only [cuffDiag, fgDiag, mat2_inv2, mat2_mul]
      apply mat2_ext <;> dsimp [mat2] <;> field_simp <;> ring
    · simp only [cuffGlue, cuffDiag, fgDiag, mat2_inv2, mat2_mul, mat2_det2]
      field_simp; ring
    · simp only [cuffGlue, cuffDiag, fgDiag, mat2_inv2, mat2_mul]
      apply mat2_ext <;> dsimp [mat2] <;> field_simp <;> ring
    · simp only [cuffGlue, cuffDiag, fgDiag, mat2_inv2, mat2_mul]
      apply mat2_ext <;> dsimp [mat2] <;> field_simp <;> ring

private lemma fgTorusA_eq {K : Type*} [Field K] (a b : K) :
    fgTorusA a b = mat2 (a * b⁻¹ + a⁻¹ * b⁻¹) (-(a * b)) (-(a * b⁻¹)) (a * b) := by
  simp only [fgTorusA, fgRight, fgLeft, fgEdge, mat2_mul, mat2_neg]
  apply mat2_ext <;> dsimp [mat2] <;> ring

private lemma fgTorusB_eq {K : Type*} [Field K] (b c : K) :
    fgTorusB b c = mat2 (c⁻¹ * b⁻¹) (-(c⁻¹ * b)) (-(c⁻¹ * b⁻¹)) (c * b + c⁻¹ * b) := by
  simp only [fgTorusB, fgRight, fgLeft, fgEdge, mat2_mul, mat2_neg]
  apply mat2_ext <;> dsimp [mat2] <;> ring

private lemma diag_comm_tr2 {K : Type*} [Field K] (Λ p q r : K) (hΛ : Λ ≠ 0) :
    tr2 (fgDiag Λ * mat2 p q q r * inv2 (fgDiag Λ) * inv2 (mat2 p q q r)) =
      2 * (p * r) - q ^ 2 * (Λ ^ 2 + Λ⁻¹ ^ 2) := by
  simp only [fgDiag, mat2_inv2, mat2_mul, mat2_tr2]
  field_simp; ring

private lemma part4 {K : Type*} [Field K] (a b c : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    let A := fgTorusA a b
    let B := fgTorusB b c
    let C := A * inv2 B
    let Kcomm := A * B * inv2 A * inv2 B
    det2 A = 1 ∧
    det2 B = 1 ∧
    tr2 A = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ ∧
    tr2 B = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ ∧
    tr2 C = a * c + c * a⁻¹ + c⁻¹ * a⁻¹ ∧
    tr2 Kcomm = -((a * b * c) ^ 2 + ((a * b * c) ^ 2)⁻¹) ∧
    tr2 A ^ 2 + tr2 B ^ 2 + tr2 C ^ 2 - tr2 A * tr2 B * tr2 C = 2 + tr2 Kcomm ∧
    (∀ Λ Lb κ s : K, Λ ≠ 0 → Λ ^ 2 ≠ 1 → Lb ≠ 0 → s ≠ 0 →
      κ ^ 2 = (Λ - Λ⁻¹) ^ 2 + (Lb + Lb⁻¹) ^ 2 →
      let Afn := fgDiag Λ
      let Bfn := fnTorusB Λ Lb κ s
      let Kfn := Afn * Bfn * inv2 Afn * inv2 Bfn
      det2 Afn = 1 ∧
      det2 Bfn = 1 ∧
      tr2 Afn = Λ + Λ⁻¹ ∧
      tr2 Bfn = κ / (Λ - Λ⁻¹) * (s + s⁻¹) ∧
      tr2 Kfn = -(Lb ^ 2 + (Lb ^ 2)⁻¹) ∧
      (Lb = a * b * c →
        Λ + Λ⁻¹ = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ →
        κ / (Λ - Λ⁻¹) * (s + s⁻¹) = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ →
        tr2 Afn = tr2 A ∧ tr2 Bfn = tr2 B ∧ tr2 Kfn = tr2 Kcomm)) := by
  have hA : fgTorusA a b = mat2 (a * b⁻¹ + a⁻¹ * b⁻¹) (-(a * b)) (-(a * b⁻¹)) (a * b) :=
    fgTorusA_eq a b
  have hB : fgTorusB b c =
      mat2 (c⁻¹ * b⁻¹) (-(c⁻¹ * b)) (-(c⁻¹ * b⁻¹)) (c * b + c⁻¹ * b) :=
    fgTorusB_eq b c
  have hdetA : det2 (fgTorusA a b) = 1 := by
    rw [hA, mat2_det2]; field_simp; ring
  have hdetB : det2 (fgTorusB b c) = 1 := by
    rw [hB, mat2_det2]; field_simp; ring
  have htrA : tr2 (fgTorusA a b) = a * b + a * b⁻¹ + a⁻¹ * b⁻¹ := by
    rw [hA, mat2_tr2]; ring
  have htrB : tr2 (fgTorusB b c) = b * c + b * c⁻¹ + b⁻¹ * c⁻¹ := by
    rw [hB, mat2_tr2]; ring
  have htrC : tr2 (fgTorusA a b * inv2 (fgTorusB b c)) = a * c + c * a⁻¹ + c⁻¹ * a⁻¹ := by
    rw [hA, hB, mat2_inv2, mat2_mul, mat2_tr2]; field_simp; ring
  have htrK : tr2 (fgTorusA a b * fgTorusB b c * inv2 (fgTorusA a b) * inv2 (fgTorusB b c)) =
      -((a * b * c) ^ 2 + ((a * b * c) ^ 2)⁻¹) := by
    rw [hA, hB]
    simp only [mat2_inv2, mat2_mul, mat2_tr2]
    field_simp; ring
  have hfricke :
      tr2 (fgTorusA a b) ^ 2 + tr2 (fgTorusB b c) ^ 2 +
        tr2 (fgTorusA a b * inv2 (fgTorusB b c)) ^ 2 -
        tr2 (fgTorusA a b) * tr2 (fgTorusB b c) * tr2 (fgTorusA a b * inv2 (fgTorusB b c)) =
      2 + tr2 (fgTorusA a b * fgTorusB b c * inv2 (fgTorusA a b) * inv2 (fgTorusB b c)) := by
    rw [htrA, htrB, htrC, htrK]
    field_simp; ring
  refine ⟨hdetA, hdetB, htrA, htrB, htrC, htrK, hfricke, ?_⟩
  intro Λ Lb κ s hΛ hΛ2 hLb hs hκ2
  have hΔ : Λ - Λ⁻¹ ≠ 0 := sub_inv_ne_zero hΛ hΛ2
  have hdetAfn : det2 (fgDiag Λ) = 1 := by
    simp only [fgDiag, mat2_det2]; field_simp; ring
  set p := κ * s / (Λ - Λ⁻¹)
  set q := (Lb + Lb⁻¹) / (Λ - Λ⁻¹)
  set r := κ / (s * (Λ - Λ⁻¹))
  have hpr : p * r = 1 + q ^ 2 := by
    have h1 : p * r = κ ^ 2 / (Λ - Λ⁻¹) ^ 2 := by
      simp only [p, r]; field_simp
    have h2 : q ^ 2 = (Lb + Lb⁻¹) ^ 2 / (Λ - Λ⁻¹) ^ 2 := by
      simp only [q]; field_simp
    rw [h1, h2, hκ2, add_div, div_self (pow_ne_zero 2 hΔ)]
  have hdetBfn : det2 (fnTorusB Λ Lb κ s) = 1 := by
    show p * r - q * q = 1
    rw [hpr]; ring
  have htrAfn : tr2 (fgDiag Λ) = Λ + Λ⁻¹ := rfl
  have htrBfn : tr2 (fnTorusB Λ Lb κ s) = κ / (Λ - Λ⁻¹) * (s + s⁻¹) := by
    show p + r = κ / (Λ - Λ⁻¹) * (s + s⁻¹)
    simp only [p, r]; field_simp
  have htrKfn :
      tr2 (fgDiag Λ * fnTorusB Λ Lb κ s * inv2 (fgDiag Λ) * inv2 (fnTorusB Λ Lb κ s)) =
      -(Lb ^ 2 + (Lb ^ 2)⁻¹) := by
    have htr1 :
        tr2 (fgDiag Λ * mat2 p q q r * inv2 (fgDiag Λ) * inv2 (mat2 p q q r)) =
          2 * (p * r) - q ^ 2 * (Λ ^ 2 + Λ⁻¹ ^ 2) :=
      diag_comm_tr2 Λ p q r hΛ
    change tr2 (fgDiag Λ * mat2 p q q r * inv2 (fgDiag Λ) * inv2 (mat2 p q q r)) = _
    rw [htr1, hpr]
    have hqΔ : q ^ 2 * (Λ - Λ⁻¹) ^ 2 = (Lb + Lb⁻¹) ^ 2 := by
      simp only [q, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hΔ)]
    calc 2 * (1 + q ^ 2) - q ^ 2 * (Λ ^ 2 + Λ⁻¹ ^ 2)
        = 2 - q ^ 2 * (Λ - Λ⁻¹) ^ 2 := by field_simp; ring
      _ = 2 - (Lb + Lb⁻¹) ^ 2 := by rw [hqΔ]
      _ = -(Lb ^ 2 + (Lb ^ 2)⁻¹) := by field_simp; ring
  refine ⟨hdetAfn, hdetBfn, htrAfn, htrBfn, htrKfn, ?_⟩
  intro hLmatch hAmatch hBmatch
  refine ⟨?_, ?_, ?_⟩
  · rw [htrAfn, htrA, hAmatch]
  · rw [htrBfn, htrB, hBmatch]
  · rw [htrKfn, htrK, hLmatch]

end OMA.P_mo_422001

theorem OMA.solution : type_of% @OMA.S_mo_422001.main :=
  ⟨fun t u a z ht hu ha hz hu2 => OMA.P_mo_422001.part1 t u a z ht hu ha hz hu2,
   fun ts hne hpos => OMA.P_mo_422001.part2 ts hne hpos,
   fun Λ hΛ hΛ2 => OMA.P_mo_422001.part3 Λ hΛ hΛ2,
   fun a b c ha hb hc => OMA.P_mo_422001.part4 a b c ha hb hc⟩
