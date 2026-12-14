import OMAStatements.S_mo_462984

/-!
# Proof for MathOverflow mo-462984: Parallel transport of global sections and Riemannian curvature
-/

namespace OMA.P_mo_462984

open OMA.S_mo_462984

private theorem eq_rec_trans {M : Type} {E : M → Type} {a b c : M}
    (h1 : a = b) (h2 : b = c) (h3 : a = c) (v : E a) :
    h2 ▸ (h1 ▸ v) = h3 ▸ v := by
  subst h1
  subst h2
  rfl

private theorem eq_rec_map {M : Type} {E : M → Type} (g : M → M)
    (f : ∀ x, E x → E (g x)) {a b : M} (h : a = b) (v : E a) :
    f b (h ▸ v) = (congrArg g h) ▸ f a v := by
  subst h
  rfl

private theorem part1_sectionTransport
    {M : Type} {E : M → Type}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    (θ : ℝ → M → M)
    (hθ0 : ∀ p, θ 0 p = p)
    (hθadd : ∀ s t p, θ (s + t) p = θ s (θ t p))
    (hθinv : ∀ t q, θ t (θ (-t) q) = q)
    (P : ∀ t : ℝ, ∀ p : M, E p →ₗ[ℝ] E (θ t p))
    (hP0 : ∀ p v, P 0 p v = (hθ0 p).symm ▸ v)
    (hPadd : ∀ s t p v, P (s + t) p v = (hθadd s t p).symm ▸ P s (θ t p) (P t p v)) :
    (∀ t p σ, sectionTransport θ hθinv P t σ (θ t p) = P t p (σ p)) ∧
    (∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
      sectionTransport θ hθinv P (s + t)) ∧
    (sectionTransport θ hθinv P 0 = LinearMap.id) ∧
    (∀ t, (sectionTransport θ hθinv P (-t)).comp (sectionTransport θ hθinv P t) = LinearMap.id ∧
          (sectionTransport θ hθinv P t).comp (sectionTransport θ hθinv P (-t)) = LinearMap.id) ∧
    (∀ t p σ, sectionTransport θ hθinv P (-t) σ p =
      (hθinv (-t) p) ▸ P (-t) (θ (-(-t)) p) (σ (θ (-(-t)) p))) := by
  have h_eval : ∀ t p σ, sectionTransport θ hθinv P t σ (θ t p) = P t p (σ p) := by
    intro t p σ
    dsimp only [sectionTransport, LinearMap.coe_mk, AddHom.coe_mk]
    have h_back : θ (-t) (θ t p) = p := by
      rw [← hθadd, neg_add_cancel, hθ0]
    have hgen : ∀ (p' : M) (hp : p' = p) (h : θ t p' = θ t p),
        h ▸ P t p' (σ p') = P t p (σ p) := by
      intro p' hp h
      subst hp
      rfl
    exact hgen (θ (-t) (θ t p)) h_back (hθinv t (θ t p))
  have h_comp : ∀ s t, (sectionTransport θ hθinv P s).comp (sectionTransport θ hθinv P t) =
      sectionTransport θ hθinv P (s + t) := by
    intro s t
    ext σ q
    dsimp only [LinearMap.comp_apply, sectionTransport, LinearMap.coe_mk, AddHom.coe_mk]
    have h_neg_add : -(s + t) = -t + -s := by ring
    have h_flow : θ (-(s + t)) q = θ (-t) (θ (-s) q) := by
      rw [h_neg_add, hθadd]
    have hgen : ∀ (r : M) (hr : r = θ (-t) (θ (-s) q)) (hr_inv : θ (s + t) r = q),
        (hθinv s q) ▸ P s (θ (-s) q)
          ((hθinv t (θ (-s) q)) ▸ P t (θ (-t) (θ (-s) q)) (σ (θ (-t) (θ (-s) q)))) =
        hr_inv ▸ P (s + t) r (σ r) := by
      intro r hr hr_inv
      subst hr
      rw [hPadd s t (θ (-t) (θ (-s) q)) (σ (θ (-t) (θ (-s) q)))]
      rw [eq_rec_map (θ s) (fun x v => P s x v) (hθinv t (θ (-s) q))]
      rw [eq_rec_trans (congrArg (θ s) (hθinv t (θ (-s) q))) (hθinv s q)
        ((hθadd s t (θ (-t) (θ (-s) q))).symm.trans hr_inv)]
      exact (eq_rec_trans (hθadd s t (θ (-t) (θ (-s) q))).symm hr_inv
        ((hθadd s t (θ (-t) (θ (-s) q))).symm.trans hr_inv) _).symm
    exact hgen (θ (-(s + t)) q) h_flow (hθinv (s + t) q)
  have h_zero : sectionTransport θ hθinv P 0 = LinearMap.id := by
    ext σ q
    dsimp only [sectionTransport, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
    have h_neg0 : θ (-0) q = θ 0 q := by rw [neg_zero]
    have hgen : ∀ (p : M) (hp1 : p = θ 0 q) (hp2 : θ 0 p = q),
        hp2 ▸ P 0 p (σ p) = σ q := by
      intro p hp1 hp2
      subst hp1
      rw [hP0 (θ 0 q) (σ (θ 0 q))]
      have h0 := hθ0 q
      revert hp2
      generalize θ 0 q = r at h0 ⊢
      intro hp2
      subst h0
      exact eq_rec_trans (hθ0 r).symm hp2 rfl (σ r)
    exact hgen (θ (-0) q) h_neg0 (hθinv 0 q)
  refine ⟨h_eval, h_comp, h_zero, ?_, ?_⟩
  · intro t
    constructor
    · rw [h_comp, neg_add_cancel, h_zero]
    · rw [h_comp, add_neg_cancel, h_zero]
  · intro t p σ
    rfl

private theorem part2_inv_deriv
    {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (P P_inv : ℝ → 𝔸) (nablaX dP0 : 𝔸)
    (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
    (hinv : ∀ t, P_inv t * P t = 1)
    (hdPi : HasDerivAt P_inv nablaX 0)
    (hdP : HasDerivAt P dP0 0) :
    dP0 = -nablaX := by
  have hprod : HasDerivAt (fun t => P_inv t * P t) (nablaX * P 0 + P_inv 0 * dP0) 0 :=
    hdPi.mul hdP
  rw [hP0, hPi0, mul_one, one_mul] at hprod
  have hconst : (fun t => P_inv t * P t) = fun _ => (1 : 𝔸) := funext hinv
  rw [hconst] at hprod
  have heq : nablaX + dP0 = 0 := hprod.unique (hasDerivAt_const 0 (1 : 𝔸))
  calc dP0 = -nablaX + (nablaX + dP0) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -nablaX := by rw [heq, add_zero]

private theorem part3_comm_deriv
    {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (P P_inv Q Q_inv : ℝ → 𝔸) (nablaX nablaY : 𝔸)
    (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
    (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
    (hinvP : ∀ t, P_inv t * P t = 1)
    (hdPi : HasDerivAt P_inv nablaX 0)
    (hdP : HasDerivAt P (-nablaX) 0)
    (hdQi : HasDerivAt Q_inv nablaY 0)
    (hdQ : HasDerivAt Q (-nablaY) 0) :
    ∃ d_s : ℝ → 𝔸,
      (∀ t : ℝ, HasDerivAt (fun s => commFlow P P_inv Q Q_inv t s) (d_s t) 0) ∧
      HasDerivAt d_s (nablaX * nablaY - nablaY * nablaX) 0 := by
  refine ⟨fun t => P_inv t * nablaY * P t - nablaY, ?_, ?_⟩
  · intro t
    have h1 : HasDerivAt (fun s => P_inv t * Q_inv s * P t) (P_inv t * nablaY * P t) 0 :=
      (hdQi.const_mul (P_inv t)).mul_const (P t)
    have h2 : HasDerivAt (fun s => (P_inv t * Q_inv s * P t) * Q s)
        ((P_inv t * nablaY * P t) * Q 0 + (P_inv t * Q_inv 0 * P t) * (-nablaY)) 0 :=
      h1.mul hdQ
    rw [hQ0, hQi0, mul_one, mul_one, hinvP t, one_mul, ← sub_eq_add_neg] at h2
    exact h2
  · have hd1 : HasDerivAt (fun t => P_inv t * nablaY * P t)
        ((nablaX * nablaY) * P 0 + (P_inv 0 * nablaY) * (-nablaX)) 0 :=
      (hdPi.mul_const nablaY).mul hdP
    rw [hP0, hPi0, mul_one, one_mul, mul_neg, ← sub_eq_add_neg] at hd1
    have hd2 := hd1.hasFDerivAt.sub (hasDerivAt_const 0 nablaY).hasFDerivAt
    have hmap : ContinuousLinearMap.toSpanSingleton ℝ (nablaX * nablaY - nablaY * nablaX) -
        ContinuousLinearMap.toSpanSingleton ℝ (0 : 𝔸) =
        ContinuousLinearMap.toSpanSingleton ℝ (nablaX * nablaY - nablaY * nablaX) := by
      apply ContinuousLinearMap.ext
      intro x
      simp [ContinuousLinearMap.toSpanSingleton_apply]
    rw [hmap] at hd2
    exact hd2

private theorem part4_curvature_deriv
    {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    (P P_inv Q Q_inv R : ℝ → 𝔸) (nablaX nablaY nablaXY : 𝔸)
    (hP0 : P 0 = 1) (hPi0 : P_inv 0 = 1)
    (hQ0 : Q 0 = 1) (hQi0 : Q_inv 0 = 1)
    (hR0 : R 0 = 1)
    (hinvP : ∀ t, P_inv t * P t = 1)
    (hdPi : HasDerivAt P_inv nablaX 0)
    (hdP : HasDerivAt P (-nablaX) 0)
    (hdQi : HasDerivAt Q_inv nablaY 0)
    (hdQ : HasDerivAt Q (-nablaY) 0)
    (hdR : HasDerivAt R (-nablaXY) 0) :
    ∃ d_s_corr : ℝ → 𝔸,
      (∀ t : ℝ, HasDerivAt (fun s => R (t * s) * commFlow P P_inv Q Q_inv t s) (d_s_corr t) 0) ∧
      HasDerivAt d_s_corr (nablaX * nablaY - nablaY * nablaX - nablaXY) 0 := by
  obtain ⟨d_s, hd_s, hdd_s⟩ :=
    part3_comm_deriv P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ
  refine ⟨fun t => t • (-nablaXY) + d_s t, ?_, ?_⟩
  · intro t
    have hs_mul : HasDerivAt (fun s => t * s) t 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).const_mul t
      rw [mul_one] at h
      exact h
    have hR0' : HasDerivAt R (-nablaXY) (t * 0) := by
      rw [mul_zero]
      exact hdR
    have hR_comp : HasDerivAt (fun s => R (t * s)) (t • (-nablaXY)) 0 := by
      have hc := hR0'.hasFDerivAt.comp (0 : ℝ) hs_mul.hasFDerivAt
      have hmap : (ContinuousLinearMap.toSpanSingleton ℝ (-nablaXY)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ t) =
          ContinuousLinearMap.toSpanSingleton ℝ (t • (-nablaXY)) := by
        apply ContinuousLinearMap.ext
        intro x
        simp [ContinuousLinearMap.toSpanSingleton_apply, smul_smul, mul_comm]
      rw [hmap] at hc
      exact hc
    have hprod := hR_comp.mul (hd_s t)
    have hcomm0 : commFlow P P_inv Q Q_inv t 0 = 1 := by
      dsimp only [commFlow]
      rw [hQ0, hQi0, mul_one, mul_one, hinvP t]
    rw [hcomm0, mul_one, mul_zero, hR0, one_mul] at hprod
    exact hprod
  · have hlin : HasDerivAt (fun t : ℝ => t • (-nablaXY)) (-nablaXY) 0 := by
      have h := (hasDerivAt_id (0 : ℝ)).smul_const (-nablaXY)
      rw [one_smul] at h
      exact h
    have hsum := hlin.hasFDerivAt.add hdd_s.hasFDerivAt
    have hmap : ContinuousLinearMap.toSpanSingleton ℝ (-nablaXY) +
        ContinuousLinearMap.toSpanSingleton ℝ (nablaX * nablaY - nablaY * nablaX) =
        ContinuousLinearMap.toSpanSingleton ℝ (nablaX * nablaY - nablaY * nablaX - nablaXY) := by
      apply ContinuousLinearMap.ext
      intro x
      simp [ContinuousLinearMap.toSpanSingleton_apply, sub_eq_add_neg, add_comm]
    rw [hmap] at hsum
    exact hsum

private theorem main_proved : type_of% @OMA.S_mo_462984.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M E _ _ θ hθ0 hθadd hθinv P hP0 hPadd
    exact part1_sectionTransport θ hθ0 hθadd hθinv P hP0 hPadd
  · intro 𝔸 _ _ P P_inv nablaX dP0 hP0 hPi0 hinv hdPi hdP
    exact part2_inv_deriv P P_inv nablaX dP0 hP0 hPi0 hinv hdPi hdP
  · intro 𝔸 _ _ P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ
    exact part3_comm_deriv P P_inv Q Q_inv nablaX nablaY hP0 hPi0 hQ0 hQi0 hinvP hdPi hdP hdQi hdQ
  · intro 𝔸 _ _ P P_inv Q Q_inv R nablaX nablaY nablaXY hP0 hPi0 hQ0 hQi0 hR0 hinvP
      hdPi hdP hdQi hdQ hdR
    exact part4_curvature_deriv P P_inv Q Q_inv R nablaX nablaY nablaXY
      hP0 hPi0 hQ0 hQi0 hR0 hinvP hdPi hdP hdQi hdQ hdR

end OMA.P_mo_462984

theorem OMA.solution : type_of% @OMA.S_mo_462984.main :=
  OMA.P_mo_462984.main_proved
