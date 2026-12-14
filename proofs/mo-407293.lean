import OMAStatements.S_mo_407293
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_407293

lemma r2sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma r2ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  intro h; have := r2sq; rw [h] at this; norm_num at this

lemma r2inv : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = ((Real.sqrt 2 : ℝ) : ℂ) / 2 := by
  field_simp [r2ne]; rw [sq, r2sq]

lemma p1a (α : ℂ × ℂ) (ω η : Spinor4) :
    hermInner (wedgeOp α ω) η = hermInner ω (contractOp α η) := by
  simp [hermInner, wedgeOp, contractOp]; ring

lemma p1b (u v : Fin 4 → ℝ) (ω : Spinor4) :
    cliffordOp u (cliffordOp v ω) + cliffordOp v (cliffordOp u ω) =
          ((-2 * euclidInner u v : ℝ) : ℂ) • ω := by
  obtain ⟨a, ⟨b, c⟩, d⟩ := ω
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by rw [sq, r2sq]
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]; norm_num
  have h3 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 3 = 2 * ((Real.sqrt 2 : ℝ) : ℂ) := by
    rw [pow_succ, h2]
  simp only [cliffordOp, wedgeOp, contractOp, pi01, euclidInner]
  simp [Prod.ext_iff, map_add, map_mul, Complex.conj_ofReal]
  simp only [r2inv]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> (ring_nf; simp only [h4, Complex.I_sq]; ring_nf)


lemma p1c (v : Fin 4 → ℝ) (ω η : Spinor4) :
    hermInner (cliffordOp v ω) η = -hermInner ω (cliffordOp v η) := by
  simp [hermInner, cliffordOp, wedgeOp, contractOp, pi01, map_add, map_mul, map_sub,
    Complex.conj_ofReal]
  ring

lemma p1d (v : Fin 4 → ℝ) (ω : Spinor4) :
    ω.2.1 = (0, 0) → (cliffordOp v ω).1 = 0 ∧ (cliffordOp v ω).2.2 = 0 := by
  obtain ⟨a, ⟨b, c⟩, d⟩ := ω
  intro h; simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
  simp [cliffordOp, wedgeOp, contractOp]

lemma p1e (v : Fin 4 → ℝ) (ω : Spinor4) :
    ω.1 = 0 ∧ ω.2.2 = 0 → (cliffordOp v ω).2.1 = (0, 0) := by
  obtain ⟨a, ⟨b, c⟩, d⟩ := ω
  rintro ⟨h1, h2⟩; simp only at h1 h2; subst h1 h2
  simp [cliffordOp, wedgeOp, contractOp]; rfl

lemma diracEq {M : Type*} [AddCommGroup M] [Module ℂ M] (d : Fin 4 → TwistedSpinor4 M) :
    diracJet d = ((Real.sqrt 2 : ℝ) : ℂ) • (delbarJet d + delbarAdjJet d) := by
  simp only [diracJet, delbarJet, delbarAdjJet, cliffordOp, wedgeOp, contractOp, pi01,
    antiHolDeriv, holDeriv, barTheta, stdBasis]
  simp [Prod.ext_iff, map_add, map_mul, Complex.conj_ofReal]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> match_scalars <;> simp [r2ne] <;> ring


lemma p2a {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (ds : Fin 4 → Spinor4) (t : M) (dt : Fin 4 → M) :
    diracJet (coupledJet s ds t dt) = pureTensor (diracJet ds) t + couplingRemainder s dt := by
  simp only [diracJet, coupledJet, couplingRemainder, pureTensor, cliffordOp, wedgeOp,
    contractOp, pi01, stdBasis]
  simp [Prod.ext_iff, map_mul, Complex.conj_ofReal]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> match_scalars <;> simp <;> ring

lemma p2b {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (dt : Fin 4 → M) :
    couplingRemainder s dt =
        ((Real.sqrt 2 : ℝ) : ℂ) • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
              pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1) -
              pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) -
              pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1)) := by
  simp only [couplingRemainder, pureTensor, cliffordOp, wedgeOp,
    contractOp, pi01, stdBasis, barTheta, antiHolDeriv, holDeriv]
  simp [Prod.ext_iff, map_mul, Complex.conj_ofReal]
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> match_scalars <;> field_simp <;> simp <;> ring

lemma p2c {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (dt : Fin 4 → M) : s.2.1 = (0, 0) → s.2.2 = 0 →
        couplingRemainder s dt =
          ((Real.sqrt 2 : ℝ) : ℂ) • (pureTensor (wedgeOp (barTheta 0) s) (antiHolDeriv dt 0) +
                pureTensor (wedgeOp (barTheta 1) s) (antiHolDeriv dt 1)) := by
  obtain ⟨a, ⟨b, c⟩, d⟩ := s
  intro h1 h2; simp only [Prod.mk.injEq] at h1 h2; obtain ⟨rfl, rfl⟩ := h1; subst h2
  rw [p2b]; congr 1
  simp [pureTensor, contractOp]

lemma p2d {M : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Spinor4) (dt : Fin 4 → M) : s.1 = 0 → s.2.1 = (0, 0) →
        couplingRemainder s dt =
          -(((Real.sqrt 2 : ℝ) : ℂ) • (pureTensor (contractOp (barTheta 0) s) (holDeriv dt 0) +
                  pureTensor (contractOp (barTheta 1) s) (holDeriv dt 1))) := by
  obtain ⟨a, ⟨b, c⟩, d⟩ := s
  intro h1 h2; simp only [Prod.mk.injEq] at h1 h2; obtain ⟨rfl, rfl⟩ := h2; subst h1
  rw [p2b]
  have e0 : pureTensor (wedgeOp (barTheta 0) ((0 : ℂ), ((0 : ℂ), (0 : ℂ)), d)) (antiHolDeriv dt 0)
      = 0 := by simp [pureTensor, wedgeOp, barTheta]
  have e1 : pureTensor (wedgeOp (barTheta 1) ((0 : ℂ), ((0 : ℂ), (0 : ℂ)), d)) (antiHolDeriv dt 1)
      = 0 := by simp [pureTensor, wedgeOp, barTheta]
  rw [e0, e1, zero_add, zero_sub, sub_eq_add_neg, ← neg_add, smul_neg]

def wedgeL {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℂ × ℂ) :
    TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M where
  toFun := wedgeOp a
  map_add' x y := by
    simp only [wedgeOp, Prod.fst_add, Prod.snd_add, Prod.ext_iff]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> first | module | simp
  map_smul' c x := by
    simp only [wedgeOp, Prod.smul_fst, Prod.smul_snd, Prod.ext_iff, RingHom.id_apply]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> first | module | simp

def contractL {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℂ × ℂ) :
    TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M where
  toFun := contractOp a
  map_add' x y := by
    simp only [contractOp, Prod.fst_add, Prod.snd_add, Prod.ext_iff]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> first | module | simp
  map_smul' c x := by
    simp only [contractOp, Prod.smul_fst, Prod.smul_snd, Prod.ext_iff, RingHom.id_apply]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> first | module | simp

@[simp] lemma wedgeL_apply {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℂ × ℂ)
    (x : TwistedSpinor4 M) : wedgeL a x = wedgeOp a x := rfl

@[simp] lemma contractL_apply {M : Type*} [AddCommGroup M] [Module ℂ M] (a : ℂ × ℂ)
    (x : TwistedSpinor4 M) : contractL a x = contractOp a x := rfl

lemma antiHol_lin {N : Type*} [AddCommGroup N] [Module ℂ N] (L : N →ₗ[ℂ] N)
    (d : Fin 4 → N) (a : Fin 2) : antiHolDeriv (fun j => L (d j)) a = L (antiHolDeriv d a) := by
  unfold antiHolDeriv; split_ifs <;> simp [map_add, map_smul]

lemma hol_lin {N : Type*} [AddCommGroup N] [Module ℂ N] (L : N →ₗ[ℂ] N)
    (d : Fin 4 → N) (a : Fin 2) : holDeriv (fun j => L (d j)) a = L (holDeriv d a) := by
  unfold holDeriv; split_ifs <;> simp [map_sub, map_smul]

lemma antiHol_add {N : Type*} [AddCommGroup N] [Module ℂ N]
    (d e : Fin 4 → N) (a : Fin 2) :
    antiHolDeriv (fun j => d j + e j) a = antiHolDeriv d a + antiHolDeriv e a := by
  unfold antiHolDeriv; split_ifs <;> module

lemma hol_add {N : Type*} [AddCommGroup N] [Module ℂ N]
    (d e : Fin 4 → N) (a : Fin 2) :
    holDeriv (fun j => d j + e j) a = holDeriv d a + holDeriv e a := by
  unfold holDeriv; split_ifs <;> module

lemma hol_neg {N : Type*} [AddCommGroup N] [Module ℂ N]
    (d : Fin 4 → N) (a : Fin 2) :
    holDeriv (fun j => -(d j)) a = -holDeriv d a := by
  unfold holDeriv; split_ifs <;> module

lemma antiHol_smul {N : Type*} [AddCommGroup N] [Module ℂ N]
    (c : ℂ) (d : Fin 4 → N) (a : Fin 2) :
    antiHolDeriv (fun j => c • d j) a = c • antiHolDeriv d a := by
  unfold antiHolDeriv; split_ifs <;> module

lemma hol_smul {N : Type*} [AddCommGroup N] [Module ℂ N]
    (c : ℂ) (d : Fin 4 → N) (a : Fin 2) :
    holDeriv (fun j => c • d j) a = c • holDeriv d a := by
  unfold holDeriv; split_ifs <;> module

lemma wedge_anti {M : Type*} [AddCommGroup M] [Module ℂ M] (x y z : TwistedSpinor4 M) :
    wedgeOp (barTheta 0) (wedgeOp (barTheta 0) x + wedgeOp (barTheta 1) y) +
      wedgeOp (barTheta 1) (wedgeOp (barTheta 0) y + wedgeOp (barTheta 1) z) = 0 := by
  simp [wedgeOp, barTheta, Prod.ext_iff]

lemma contract_anti {M : Type*} [AddCommGroup M] [Module ℂ M] (x y z : TwistedSpinor4 M) :
    -(contractOp (barTheta 0) (-(contractOp (barTheta 0) x + contractOp (barTheta 1) y)) +
      contractOp (barTheta 1) (-(contractOp (barTheta 0) y + contractOp (barTheta 1) z))) = 0 := by
  simp [contractOp, barTheta, Prod.ext_iff]


lemma dd {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (hc : ∀ (j : Fin 4) (a : Fin 2) (ω : TwistedSpinor4 M),
          nab j (wedgeOp (barTheta a) ω) = wedgeOp (barTheta a) (nab j ω) ∧
          nab j (contractOp (barTheta a) ω) = contractOp (barTheta a) (nab j ω))
    (h2 : ∀ ω : TwistedSpinor4 M,
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 1)) 0 =
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 0)) 1)
    (ω : TwistedSpinor4 M) :
    delbarOp (fun j ω => nab j ω) (delbarOp (fun j ω => nab j ω) ω) = 0 := by
  simp only [delbarOp, delbarJet]
  have e : ∀ j, nab j (wedgeOp (barTheta 0) (antiHolDeriv (fun k => nab k ω) 0) +
      wedgeOp (barTheta 1) (antiHolDeriv (fun k => nab k ω) 1)) =
      wedgeL (barTheta 0) (nab j (antiHolDeriv (fun k => nab k ω) 0)) +
      wedgeL (barTheta 1) (nab j (antiHolDeriv (fun k => nab k ω) 1)) := by
    intro j; rw [map_add, (hc j 0 _).1, (hc j 1 _).1]; rfl
  simp only [e, antiHol_add]
  simp only [antiHol_lin]
  simp only [wedgeL_apply]
  rw [h2 ω]
  exact wedge_anti _ _ _

lemma aa {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (hc : ∀ (j : Fin 4) (a : Fin 2) (ω : TwistedSpinor4 M),
          nab j (wedgeOp (barTheta a) ω) = wedgeOp (barTheta a) (nab j ω) ∧
          nab j (contractOp (barTheta a) ω) = contractOp (barTheta a) (nab j ω))
    (h3 : ∀ ω : TwistedSpinor4 M,
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 1)) 0 =
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 0)) 1)
    (ω : TwistedSpinor4 M) :
    delbarAdjOp (fun j ω => nab j ω) (delbarAdjOp (fun j ω => nab j ω) ω) = 0 := by
  simp only [delbarAdjOp, delbarAdjJet]
  have e : ∀ j, nab j (-(contractOp (barTheta 0) (holDeriv (fun k => nab k ω) 0) +
      contractOp (barTheta 1) (holDeriv (fun k => nab k ω) 1))) =
      -(contractL (barTheta 0) (nab j (holDeriv (fun k => nab k ω) 0)) +
      contractL (barTheta 1) (nab j (holDeriv (fun k => nab k ω) 1))) := by
    intro j; rw [map_neg, map_add, (hc j 0 _).2, (hc j 1 _).2]; rfl
  simp only [e, hol_neg, hol_add]
  simp only [hol_lin]
  simp only [contractL_apply]
  rw [h3 ω]
  exact contract_anti _ _ _

lemma delbar_add {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M) (x y : TwistedSpinor4 M) :
    delbarOp (fun j ω => nab j ω) (x + y) =
      delbarOp (fun j ω => nab j ω) x + delbarOp (fun j ω => nab j ω) y := by
  simp only [delbarOp, delbarJet, map_add, antiHol_add]
  rw [← wedgeL_apply, ← wedgeL_apply (barTheta 1), map_add, map_add]
  simp only [wedgeL_apply]; abel

lemma adj_add {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M) (x y : TwistedSpinor4 M) :
    delbarAdjOp (fun j ω => nab j ω) (x + y) =
      delbarAdjOp (fun j ω => nab j ω) x + delbarAdjOp (fun j ω => nab j ω) y := by
  simp only [delbarAdjOp, delbarAdjJet, map_add, hol_add]
  rw [← contractL_apply, ← contractL_apply (barTheta 1), map_add, map_add]
  simp only [contractL_apply]; abel

lemma delbar_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M) (c : ℂ) (x : TwistedSpinor4 M) :
    delbarOp (fun j ω => nab j ω) (c • x) = c • delbarOp (fun j ω => nab j ω) x := by
  simp only [delbarOp, delbarJet, map_smul, antiHol_smul]
  rw [← wedgeL_apply, ← wedgeL_apply (barTheta 1), map_smul, map_smul]
  simp only [wedgeL_apply, smul_add]

lemma adj_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M) (c : ℂ) (x : TwistedSpinor4 M) :
    delbarAdjOp (fun j ω => nab j ω) (c • x) = c • delbarAdjOp (fun j ω => nab j ω) x := by
  simp only [delbarAdjOp, delbarAdjJet, map_smul, hol_smul]
  rw [← contractL_apply, ← contractL_apply (barTheta 1), map_smul, map_smul]
  simp only [contractL_apply, smul_add, smul_neg]

lemma diracOpEq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M) (x : TwistedSpinor4 M) :
    diracOp (fun j ω => nab j ω) x = ((Real.sqrt 2 : ℝ) : ℂ) •
      (delbarOp (fun j ω => nab j ω) x + delbarAdjOp (fun j ω => nab j ω) x) :=
  diracEq _

lemma dsq {M : Type*} [AddCommGroup M] [Module ℂ M]
    (nab : Fin 4 → TwistedSpinor4 M →ₗ[ℂ] TwistedSpinor4 M)
    (hc : ∀ (j : Fin 4) (a : Fin 2) (ω : TwistedSpinor4 M),
          nab j (wedgeOp (barTheta a) ω) = wedgeOp (barTheta a) (nab j ω) ∧
          nab j (contractOp (barTheta a) ω) = contractOp (barTheta a) (nab j ω))
    (h2 : ∀ ω : TwistedSpinor4 M,
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 1)) 0 =
          antiHolDeriv (fun j => nab j (antiHolDeriv (fun k => nab k ω) 0)) 1)
    (h3 : ∀ ω : TwistedSpinor4 M,
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 1)) 0 =
          holDeriv (fun j => nab j (holDeriv (fun k => nab k ω) 0)) 1)
    (ω : TwistedSpinor4 M) :
    diracOp (fun j ω => nab j ω) (diracOp (fun j ω => nab j ω) ω) =
      (2 : ℂ) • (delbarOp (fun j ω => nab j ω) (delbarAdjOp (fun j ω => nab j ω) ω) +
        delbarAdjOp (fun j ω => nab j ω) (delbarOp (fun j ω => nab j ω) ω)) := by
  rw [diracOpEq nab (diracOp _ ω), diracOpEq nab ω, delbar_smul, adj_smul, delbar_add,
    adj_add, dd nab hc h2, aa nab hc h3, zero_add, add_zero, ← smul_add, smul_smul, r2sq]

end OMA.S_mo_407293

open OMA.S_mo_407293 in
theorem OMA.solution : type_of% @OMA.S_mo_407293.main := by
  refine ⟨⟨p1a, p1b, p1c, p1d, p1e⟩, ?_, ?_, ?_⟩
  · intro M _ _ s ds t dt
    exact ⟨p2a s ds t dt, p2b s dt, p2c s dt, p2d s dt, diracEq _⟩
  · intro M _ _ nab
    exact ⟨fun ω => diracOpEq nab ω, fun hc h2 h3 ω => ⟨dd nab hc h2 ω, aa nab hc h3 ω,
      dsq nab hc h2 h3 ω⟩⟩
  · intro αK α α0
    constructor
    · intro h j; linear_combination -h j
    · intro h j; linear_combination -h j

