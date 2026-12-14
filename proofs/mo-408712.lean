import OMAStatements.S_mo_408712

open OMA.S_mo_408712

open scoped Manifold ContDiff

namespace OMA.P_mo_408712

def D : Set ℂ := {z | (0 ≤ z.re ∧ ‖z‖ < 1) ∨ z.re ≤ -1}

noncomputable def h (z : ℂ) : Bool := decide (1 ≤ ‖z‖)

lemma h_cont : Continuous (fun d : D => h d.1) := by
  rw [continuous_discrete_rng]
  intro b
  cases b
  · have e : (fun d : D => h d.1) ⁻¹' {false} = Subtype.val ⁻¹' {z : ℂ | -1 < z.re} := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, h, decide_eq_false_iff_not, not_le,
        Set.mem_ofPred_eq]
      rcases hz with ⟨h0, h1⟩ | h2
      · constructor
        · intro _; linarith
        · intro _; exact h1
      · have h5 := Complex.abs_re_le_norm z
        have h3 : 1 ≤ |z.re| := by rw [abs_of_nonpos (by linarith)]; linarith
        constructor
        · intro h4; linarith
        · intro h4; linarith
    rw [e]
    exact (isOpen_lt continuous_const Complex.continuous_re).preimage continuous_subtype_val
  · have e : (fun d : D => h d.1) ⁻¹' {true} = Subtype.val ⁻¹' {z : ℂ | z.re < 0} := by
      ext ⟨z, hz⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, h, decide_eq_true_eq,
        Set.mem_ofPred_eq]
      rcases hz with ⟨h0, h1⟩ | h2
      · constructor
        · intro h4; linarith
        · intro h4; linarith
      · have h5 := Complex.abs_re_le_norm z
        have h3 : 1 ≤ |z.re| := by rw [abs_of_nonpos (by linarith)]; linarith
        constructor
        · intro _; linarith
        · intro _; linarith
    rw [e]
    exact (isOpen_lt Complex.continuous_re continuous_const).preimage continuous_subtype_val

lemma meets (x : ℂ) : ∃ g : Circle, g • x ∈ D := by
  have e := Complex.norm_mul_exp_arg_mul_I x
  by_cases hx : ‖x‖ < 1
  · refine ⟨Circle.exp (-Complex.arg x), ?_⟩
    have key : (Circle.exp (-Complex.arg x)) • x = ((‖x‖ : ℝ) : ℂ) := by
      rw [Circle.smul_def, Circle.coe_exp, smul_eq_mul]
      have e2 : ((-Complex.arg x : ℝ) : ℂ) * Complex.I + (Complex.arg x : ℂ) * Complex.I = 0 := by
        push_cast; ring
      calc Complex.exp (((-Complex.arg x : ℝ) : ℂ) * Complex.I) * x
          = Complex.exp (((-Complex.arg x : ℝ) : ℂ) * Complex.I)
              * ((‖x‖ : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I)) := by rw [e]
        _ = (‖x‖ : ℂ) * (Complex.exp (((-Complex.arg x : ℝ) : ℂ) * Complex.I)
              * Complex.exp ((Complex.arg x : ℂ) * Complex.I)) := by ring
        _ = (‖x‖ : ℂ) := by rw [← Complex.exp_add, e2, Complex.exp_zero, mul_one]
    rw [key]
    left
    refine ⟨?_, ?_⟩
    · rw [Complex.ofReal_re]; exact norm_nonneg x
    · rw [Complex.norm_real, norm_norm]; exact hx
  · refine ⟨Circle.exp (Real.pi - Complex.arg x), ?_⟩
    have key : (Circle.exp (Real.pi - Complex.arg x)) • x = -((‖x‖ : ℝ) : ℂ) := by
      rw [Circle.smul_def, Circle.coe_exp, smul_eq_mul]
      have e2 : ((Real.pi - Complex.arg x : ℝ) : ℂ) * Complex.I + (Complex.arg x : ℂ) * Complex.I
          = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      calc Complex.exp (((Real.pi - Complex.arg x : ℝ) : ℂ) * Complex.I) * x
          = Complex.exp (((Real.pi - Complex.arg x : ℝ) : ℂ) * Complex.I)
              * ((‖x‖ : ℂ) * Complex.exp ((Complex.arg x : ℂ) * Complex.I)) := by rw [e]
        _ = (‖x‖ : ℂ) * (Complex.exp (((Real.pi - Complex.arg x : ℝ) : ℂ) * Complex.I)
              * Complex.exp ((Complex.arg x : ℂ) * Complex.I)) := by ring
        _ = -(‖x‖ : ℂ) := by rw [← Complex.exp_add, e2, Complex.exp_pi_mul_I]; ring
    rw [key]
    right
    show (-((‖x‖ : ℝ) : ℂ)).re ≤ -1
    rw [Complex.neg_re, Complex.ofReal_re]
    linarith [not_lt.mp hx]

lemma proper : ProperSMul Circle ℂ := by
  refine ⟨?_⟩
  rw [isProperMap_iff_isCompact_preimage]
  have hc : Continuous (fun gx : Circle × ℂ => (gx.1 • gx.2, gx.2)) :=
    continuous_smul.prodMk continuous_snd
  refine ⟨hc, fun K hK => ?_⟩
  refine IsCompact.of_isClosed_subset (isCompact_univ.prod (hK.image continuous_snd))
    (hK.isClosed.preimage hc) ?_
  rintro ⟨g, x⟩ hgx
  exact ⟨Set.mem_univ _, ⟨_, hgx, rfl⟩⟩

lemma faithful : FaithfulSMul Circle ℂ :=
  ⟨fun {g g'} hgg => Circle.ext (by simpa [Circle.smul_def] using hgg 1)⟩

lemma smooth : ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
    (fun p : Circle × ℂ => p.1 • p.2) := by
  have := finrank_real_complex_fact'
  let c : Circle → ℂ := (↑)
  have h1 : ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) 𝓘(ℝ, ℂ) ∞ c :=
    contMDiff_coe_sphere
  have h2 : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun z : ℂ × ℂ => z.fst * z.snd := by
    rw [contMDiff_iff]
    exact ⟨continuous_mul, fun x y => contDiff_mul.contDiffOn⟩
  exact h2.comp (h1.prodMap contMDiff_id)

lemma h_inv (a b : ℂ) (hab : a ∈ MulAction.orbit Circle b) : h a = h b := by
  obtain ⟨c, hc⟩ := hab
  rw [← hc]
  simp only [h, Circle.norm_smul]

lemma h_zero : h 0 = false := by simp [h]

lemma h_two : h 2 = true := by simp [h]

lemma h_neg_one : h (-1) = true := by simp [h]

lemma mem_zero : (0 : ℂ) ∈ D := by
  left
  exact ⟨by simp, by simp⟩

lemma mem_neg_one : (-1 : ℂ) ∈ D := by
  right
  simp

end OMA.P_mo_408712

theorem OMA.solution : type_of% @OMA.S_mo_408712.main := by
  have : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ Circle := inferInstance
  refine ⟨EuclideanSpace ℝ (Fin 1), ℂ, Circle, ℂ, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, OMA.P_mo_408712.faithful,
    OMA.P_mo_408712.proper, OMA.P_mo_408712.smooth, OMA.P_mo_408712.D,
    OMA.P_mo_408712.meets, ?_, ?_⟩
  · intro hq
    have hs : ∀ a b : ℂ, (MulAction.orbitRel Circle ℂ) a b →
        OMA.P_mo_408712.h a = OMA.P_mo_408712.h b :=
      fun a b hab => OMA.P_mo_408712.h_inv a b hab
    have hg : Continuous (Quotient.lift OMA.P_mo_408712.h hs) := by
      rw [hq.continuous_iff]
      exact OMA.P_mo_408712.h_cont
    have hc : OMA.P_mo_408712.h 0 = OMA.P_mo_408712.h 2 :=
      PreconnectedSpace.constant inferInstance hg
        (x := Quotient.mk (MulAction.orbitRel Circle ℂ) (0 : ℂ))
        (y := Quotient.mk (MulAction.orbitRel Circle ℂ) (2 : ℂ))
    rw [OMA.P_mo_408712.h_zero, OMA.P_mo_408712.h_two] at hc
    exact Bool.false_ne_true hc
  · rintro ⟨e⟩
    have : ConnectedSpace (Quotient (Setoid.comap (Subtype.val : OMA.P_mo_408712.D → ℂ)
        (MulAction.orbitRel Circle ℂ))) :=
      e.symm.surjective.connectedSpace e.symm.continuous
    have hk := OMA.P_mo_408712.h_cont.quotient_lift
      (s := Setoid.comap (Subtype.val : OMA.P_mo_408712.D → ℂ) (MulAction.orbitRel Circle ℂ))
      (fun a b hab => OMA.P_mo_408712.h_inv a.1 b.1 hab)
    have hc : OMA.P_mo_408712.h 0 = OMA.P_mo_408712.h (-1) :=
      PreconnectedSpace.constant inferInstance hk
        (x := Quotient.mk _ ⟨(0 : ℂ), OMA.P_mo_408712.mem_zero⟩)
        (y := Quotient.mk _ ⟨(-1 : ℂ), OMA.P_mo_408712.mem_neg_one⟩)
    rw [OMA.P_mo_408712.h_zero, OMA.P_mo_408712.h_neg_one] at hc
    exact Bool.false_ne_true hc
