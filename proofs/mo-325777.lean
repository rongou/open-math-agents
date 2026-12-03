import OMAStatements.S_mo_325777

open scoped TensorProduct

namespace TrigC

def T : Type := Fin 2 → ℝ

noncomputable instance : AddCommGroup T := inferInstanceAs (AddCommGroup (Fin 2 → ℝ))
noncomputable instance : Module ℝ T := inferInstanceAs (Module ℝ (Fin 2 → ℝ))

noncomputable def bas : Module.Basis (Fin 2) ℝ T := Pi.basisFun ℝ (Fin 2)

noncomputable def cc : T := bas 0
noncomputable def ss : T := bas 1

noncomputable def pr (i : Fin 2) : T →ₗ[ℝ] ℝ := bas.coord i

noncomputable def X : T ⊗[ℝ] T := cc ⊗ₜ cc - ss ⊗ₜ ss
noncomputable def Y : T ⊗[ℝ] T := ss ⊗ₜ cc + cc ⊗ₜ ss

noncomputable def cm : T →ₗ[ℝ] T ⊗[ℝ] T := (pr 0).smulRight X + (pr 1).smulRight Y

lemma pr_cc : pr 0 cc = 1 ∧ pr 1 cc = 0 := by simp [pr, cc]
lemma pr_ss : pr 0 ss = 0 ∧ pr 1 ss = 1 := by simp [pr, ss]

lemma cm_cc : cm cc = X := by simp [cm, pr_cc]
lemma cm_ss : cm ss = Y := by simp [cm, pr_ss]

noncomputable instance : Coalgebra ℝ T where
  comul := cm
  counit := pr 0
  coassoc := by
    apply bas.ext
    intro i
    fin_cases i
    · change TensorProduct.assoc ℝ T T T (cm.rTensor T (cm cc)) = cm.lTensor T (cm cc)
      simp [cm_cc, cm_ss, X, Y, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
        TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
    · change TensorProduct.assoc ℝ T T T (cm.rTensor T (cm ss)) = cm.lTensor T (cm ss)
      simp [cm_cc, cm_ss, X, Y, TensorProduct.tmul_sub, TensorProduct.sub_tmul,
        TensorProduct.tmul_add, TensorProduct.add_tmul]
      abel
  rTensor_counit_comp_comul := by
    apply bas.ext
    intro i
    fin_cases i
    · change (pr 0).rTensor T (cm cc) = _
      simp [cm_cc, X, pr_cc, pr_ss, TensorProduct.sub_tmul]
      rfl
    · change (pr 0).rTensor T (cm ss) = _
      simp [cm_ss, Y, pr_cc, pr_ss, TensorProduct.add_tmul]
      rfl
  lTensor_counit_comp_comul := by
    apply bas.ext
    intro i
    fin_cases i
    · change (pr 0).lTensor T (cm cc) = _
      simp [cm_cc, X, pr_cc, pr_ss, TensorProduct.tmul_sub]
      rfl
    · change (pr 0).lTensor T (cm ss) = _
      simp [cm_ss, Y, pr_cc, pr_ss, TensorProduct.tmul_add]
      rfl


open OMA.S_mo_325777

lemma comul_eq (x : T) : Coalgebra.comul (R := ℝ) x = cm x := rfl

lemma decomp (x : T) : x = pr 0 x • cc + pr 1 x • ss := by
  have := bas.sum_repr x
  rw [Fin.sum_univ_two] at this
  simpa [pr, cc, ss] using this.symm

lemma key (D : Submodule ℝ T) (hD : IsSubcoalgebra ℝ T D) (x : T) (hx : x ∈ D)
    (φ : T →ₗ[ℝ] ℝ) : TensorProduct.rid ℝ T (φ.lTensor T (Coalgebra.comul (R := ℝ) x)) ∈ D := by
  obtain ⟨t, ht⟩ := hD x hx
  rw [← ht]
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa using D.smul_mem (φ b) a.2
  | add a b ha hb => simpa [map_add] using D.add_mem ha hb

lemma simpleT : IsSimpleCoalgebra ℝ T := by
  refine ⟨inferInstanceAs (Nontrivial (Fin 2 → ℝ)), fun D hD => ?_⟩
  by_cases hb : D = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff D).1 hb
  have h1 := key D hD x hx (pr 0)
  have h2 := key D hD x hx (pr 1)
  rw [comul_eq] at h1 h2
  simp [cm, X, Y, pr_cc, pr_ss] at h1 h2
  have hdx := decomp x
  generalize pr 0 x = a at h1 h2 hdx
  generalize pr 1 x = b at h1 h2 hdx
  have hab : a * a + b * b ≠ 0 := by
    intro h
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    apply hx0
    rw [hdx, ha, hb]
    simp
  have hc : cc ∈ D := by
    have := D.add_mem (D.smul_mem a h1) (D.smul_mem b h2)
    have e : a • (a • cc + b • ss) + b • (-(a • ss) + b • cc) = (a * a + b * b) • cc := by
      module
    rw [e] at this
    simpa [hab] using D.smul_mem (a * a + b * b)⁻¹ this
  have hs : ss ∈ D := by
    have := D.add_mem (D.smul_mem b h1) (D.smul_mem (-a) h2)
    have e : b • (a • cc + b • ss) + (-a) • (-(a • ss) + b • cc) = (a * a + b * b) • ss := by
      module
    rw [e] at this
    simpa [hab] using D.smul_mem (a * a + b * b)⁻¹ this
  rw [Submodule.eq_top_iff']
  intro v
  rw [decomp v]
  exact D.add_mem (D.smul_mem _ hc) (D.smul_mem _ hs)

noncomputable def g : ℂ ⊗[ℝ] T := (1 : ℂ) ⊗ₜ cc + Complex.I ⊗ₜ ss

lemma tm (a : ℂ) (t : T) : a ⊗ₜ[ℝ] t = a • ((1 : ℂ) ⊗ₜ[ℝ] t) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma comul_g : Coalgebra.comul (R := ℂ) g = g ⊗ₜ[ℂ] g := by
  simp only [g, map_add, TensorProduct.comul_tmul, comul_eq, cm_cc, cm_ss, X, Y,
    CommSemiring.comul_apply, TensorProduct.tmul_sub, TensorProduct.tmul_add, map_sub,
    TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul]
  rw [tm Complex.I ss, tm Complex.I cc]
  generalize (1 : ℂ) ⊗ₜ[ℝ] cc = u
  generalize (1 : ℂ) ⊗ₜ[ℝ] ss = v
  simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  match_scalars <;> ring_nf <;> simp [Complex.I_sq]


noncomputable def L (i : Fin 2) : ℂ ⊗[ℝ] T →ₗ[ℂ] ℂ :=
  (TensorProduct.AlgebraTensorModule.rid ℝ ℂ ℂ).toLinearMap ∘ₗ (pr i).baseChange ℂ

lemma L_tmul (i : Fin 2) (a : ℂ) (t : T) : L i (a ⊗ₜ t) = (pr i t : ℂ) * a := by
  simp [L, Algebra.smul_def]

lemma Lg0 : L 0 g = 1 := by simp [g, L_tmul, pr_cc, pr_ss]
lemma Lg1 : L 1 g = Complex.I := by simp [g, L_tmul, pr_cc, pr_ss]

lemma not_simple : ¬ IsSimpleCoalgebra ℂ (ℂ ⊗[ℝ] T) := by
  rintro ⟨_, h⟩
  have hsub : IsSubcoalgebra ℂ (ℂ ⊗[ℝ] T) (Submodule.span ℂ {g}) := by
    intro x hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have hg : g ∈ Submodule.span ℂ {g} := Submodule.mem_span_singleton_self g
    refine ⟨r • ((⟨g, hg⟩ : Submodule.span ℂ {g}) ⊗ₜ[ℂ] (⟨g, hg⟩ : Submodule.span ℂ {g})), ?_⟩
    rw [map_smul, map_smul, comul_g]
    rfl
  rcases h _ hsub with h0 | h1
  · have : g ∈ (⊥ : Submodule ℂ (ℂ ⊗[ℝ] T)) := h0 ▸ Submodule.mem_span_singleton_self g
    rw [Submodule.mem_bot] at this
    have := Lg0
    simp_all
  · have : (1 : ℂ) ⊗ₜ[ℝ] cc ∈ Submodule.span ℂ {g} := h1 ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 this
    have e0 := congrArg (L 0) hr
    have e1 := congrArg (L 1) hr
    rw [map_smul, Lg0, L_tmul] at e0
    rw [map_smul, Lg1, L_tmul] at e1
    simp [pr_cc] at e0 e1
    simp_all

end TrigC

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325777.main) := by
  intro h
  exact TrigC.not_simple (h ℝ ℂ TrigC.T TrigC.simpleT)
