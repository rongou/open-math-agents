import OMAStatements.S_mo_337224
open OMA.S_mo_337224
open Matrix

lemma bar_mul337 (A B : M) : bar (A * B) = bar A * bar B := by
  exact Matrix.map_mul

lemma bar_bar337 (A : M) : bar (bar A) = A := by
  ext i j
  simp [bar]

lemma inv_val337 (g : SU) : (g⁻¹ : SU).val = (bar g.val)ᵀ := by
  ext i j
  rfl

lemma bar_su337 (g : SU) : bar g.val ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hd : g.val.det = 1 := g.property.2
  change bar g.val ∈ Matrix.unitaryGroup (Fin 3) ℂ ∧ (bar g.val).det = 1
  constructor
  · rw [Matrix.mem_unitaryGroup_iff]
    have hg : g.val * (g⁻¹ : SU).val = (1 : M) :=
      congrArg Subtype.val (mul_inv_cancel g)
    have ht : bar ((g⁻¹ : SU).val) = star (bar g.val) := by
      rw [inv_val337]
      rfl
    rw [← ht, ← bar_mul337, hg]
    exact map_one ((starRingEnd ℂ).mapMatrix : M →+* M)
  · change ((starRingEnd ℂ).mapMatrix g.val).det = 1
    rw [← RingHom.map_det, hd, map_one]

def conj337 : SU ≃* SU where
  toFun g := ⟨bar g.val, bar_su337 g⟩
  invFun g := ⟨bar g.val, bar_su337 g⟩
  left_inv g := Subtype.ext (bar_bar337 g.val)
  right_inv g := Subtype.ext (bar_bar337 g.val)
  map_mul' g h := Subtype.ext (bar_mul337 g.val h.val)

def a337 : H ≃* H :=
  (MulEquiv.refl SU).prodCongr (conj337.prodCongr conj337)

lemma tr337 (X : sl) : X.valᵀ.trace = 0 := by
  rw [Matrix.trace_transpose]
  exact X.property

def tau337 : sl ≃ₗ[ℂ] sl where
  toFun X := ⟨X.valᵀ, tr337 X⟩
  invFun X := ⟨X.valᵀ, tr337 X⟩
  left_inv _X := Subtype.ext (Matrix.transpose_transpose _)
  right_inv _X := Subtype.ext (Matrix.transpose_transpose _)
  map_add' _X _Y := Subtype.ext rfl
  map_smul' _c _X := Subtype.ext rfl

def tauW337 : W ≃ₗ[ℂ] W :=
  (LinearEquiv.refl ℂ sl).prodCongr
    (tau337.prodCongr (tau337.prodCongr (LinearEquiv.refl ℂ (T × T))))

lemma tau_adj337 (g : SU) (X : sl) : tau337 (adj (conj337 g) X) = adj g (tau337 X) := by
  apply Subtype.ext
  change (bar g.val * X.val * ((conj337 g)⁻¹ : SU).val)ᵀ =
    g.val * X.valᵀ * (g⁻¹ : SU).val
  have hh : ((conj337 g)⁻¹ : SU).val = g.valᵀ := by
    rw [inv_val337]
    change (bar (bar g.val))ᵀ = g.valᵀ
    rw [bar_bar337]
  rw [hh, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, inv_val337, ← mul_assoc]

lemma branch337 (g : H) (w : W) :
    tauW337 (branching false (a337 g) w) = branching true g (tauW337 w) := by
  change
    (adj g.1 w.1, tau337 (adj (conj337 g.2.1) w.2.1),
      tau337 (adj (conj337 g.2.2) w.2.2.1),
      ten g.1.val (bar g.2.1.val) (bar g.2.2.val) w.2.2.2.1,
      ten (bar g.1.val) (bar (bar g.2.1.val)) (bar (bar g.2.2.val)) w.2.2.2.2) =
    (adj g.1 w.1, adj g.2.1 (tau337 w.2.1), adj g.2.2 (tau337 w.2.2.1),
      ten g.1.val (bar g.2.1.val) (bar g.2.2.val) w.2.2.2.1,
      ten (bar g.1.val) g.2.1.val g.2.2.val w.2.2.2.2)
  rw [tau_adj337, tau_adj337, bar_bar337, bar_bar337]

theorem OMA.solution : type_of% @OMA.S_mo_337224.main := by
  refine ⟨a337, ?_, ?_, ?_⟩
  · intro g
    exact ⟨rfl, rfl, rfl⟩
  · intro G _ i
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨a337 x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := a337.surjective x
      exact ⟨z, rfl⟩
  · intro G V _ _ _ i ρ
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans tauW337, ?_⟩
      intro g v
      change tauW337 (e (ρ (i (a337 g)) v)) = branching true g (tauW337 (e v))
      rw [he, branch337]
    · rintro ⟨e, he⟩
      refine ⟨e.trans tauW337.symm, ?_⟩
      intro g v
      obtain ⟨h, rfl⟩ := a337.surjective g
      apply tauW337.injective
      change tauW337 (tauW337.symm (e (ρ (i (a337 h)) v))) =
        tauW337 (branching false (a337 h) (tauW337.symm (e v)))
      simpa only [LinearEquiv.apply_symm_apply, branch337] using he h v
