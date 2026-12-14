import OMAStatements.S_mo_316116

namespace OMA.S_mo_316116.Aux
open OMA.S_mo_316116 Polynomial

lemma z2 (x : K) : x + x = 0 := by
  fin_cases x <;> rfl

lemma act_apply (r : Cell) : act r = (r.2, r.1) := rfl

lemma decomp (r : Cell) : r = r.1 • gen + r.2 • act gen := by
  ext <;> simp [gen, act_apply]

lemma inv_lin {B : Type} [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B)
    (h : ∀ r, f (act r) = f r) (r : Cell) : f r = aug r • f gen := by
  calc f r = f (r.1 • gen + r.2 • act gen) := by rw [← decomp r]
    _ = (r.1 + r.2) • f gen := by rw [map_add, map_smul, map_smul, h, add_smul]
    _ = aug r • f gen := by simp [aug]

lemma bd_zero {B : Type} [CommRing B] [Algebra K B] (f : Cell →ₗ[K] B)
    (h : ∀ r, f (act r) = f r) (r : Cell) : f (boundary r) = 0 := by
  simp only [boundary, LinearMap.add_apply, LinearMap.id_apply, map_add, h]
  rw [← two_smul K (f r)]
  have : (2 : K) = 0 := rfl
  rw [this, zero_smul]

lemma propSq_eq {B : Type} [CommRing B] (p : Polynomial B) (q k : ℕ) :
    proposedSq p q k = (if k = q then coefficientSq p q k else 0) := by
  unfold proposedSq coefficientSq restrictPoint
  by_cases hk : k ≤ q
  · by_cases hkq : k = q
    · subst hkq; simp
    · have : q - k ≠ 0 := by omega
      simp [hk, hkq, Polynomial.eval_monomial, this]
  · have : k ≠ q := by omega
    simp [hk, this]

lemma antipode_ne (b : SphereInf) : antipode b ≠ b := by
  intro h
  have hv : ∀ i, b.val i = 0 := by
    intro i
    have := congrFun (congrArg Subtype.val h) i
    simp only [antipode] at this
    linarith
  have h1 := b.property.2
  simp [hv] at h1

end OMA.S_mo_316116.Aux

open OMA.S_mo_316116 OMA.S_mo_316116.Aux in
/-- Finite linear algebra over ZMod 2 on the cell, coefficient bookkeeping for the polynomial
expansion, and the antipode-swap test with the indicator of b, which theta fails. -/
theorem OMA.solution : type_of% @OMA.S_mo_316116.main := by
  refine ⟨⟨?_, decomp, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r; exact ⟨(r, 0), by simp [aug]⟩
  · intro r
    refine ⟨by simp [act_apply], ?_, by simp [aug, act_apply, add_comm]⟩
    simp only [boundary, LinearMap.add_apply, LinearMap.id_apply, map_add]
  · ext r
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      simp only [boundary, LinearMap.add_apply, LinearMap.id_apply, map_add, aug,
        LinearMap.fst_apply, LinearMap.snd_apply, act_apply]
      rw [add_add_add_comm, add_comm y.2 y.1, z2]
    · intro h
      refine ⟨(r.1, 0), ?_⟩
      simp only [aug, LinearMap.add_apply, LinearMap.fst_apply, LinearMap.snd_apply] at h
      have h2 : r.2 = r.1 := by linear_combination h - z2 r.1
      ext <;> simp [boundary, act_apply, h2]
  · ext r
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨y, rfl⟩
      simp only [boundary, LinearMap.add_apply, LinearMap.id_apply, map_add]
      rw [show act (act y) = y by simp [act_apply], add_comm (act y) y]
      ext <;> simp [z2]
    · intro h
      refine ⟨(r.1, 0), ?_⟩
      have h' := congrArg Prod.fst h
      simp [boundary, act_apply] at h'
      have h2 : r.2 = r.1 := by linear_combination h' - z2 r.1
      ext <;> simp [boundary, act_apply, h2]
  · intro B _ _ f
    constructor
    · intro h; exact ⟨inv_lin f h, bd_zero f h⟩
    · rintro ⟨h1, -⟩ r
      rw [h1, h1 r]
      congr 1
      simp [aug, act_apply, add_comm]
  · intro B _ p q k
    refine ⟨fun ρ hC hX => ?_, ?_, fun hq x hx => ?_, propSq_eq p q k, ?_⟩
    · have : ρ = Polynomial.evalRingHom 0 :=
        Polynomial.ringHom_ext (fun a => by simp [hC]) (by simp [hX])
      rw [this]; rfl
    · simp [restrictPoint, Polynomial.coeff_zero_eq_eval_zero]
    · rw [propSq_eq]; simp [hq.ne]; exact fun h => hx h.symm
    · rw [propSq_eq]
      by_cases hk : k = q
      · simp [hk]
      · simp [hk, eq_comm]
  · intro A B _ _ _ _ F hF x q k
    have hinv : ∀ i r, contract F x i (act r) = contract F x i r := by
      intro i r; exact hF i r x x
    have hgen : ∀ i : ℕ, contract F x i gen = mayD F x i := by
      intro i; simp [contract, mayD]
    have hc : ∀ i r, contract F x i r = aug r • mayD F x i := by
      intro i r; rw [inv_lin _ (hinv i) r, hgen]
    have hag : aug (act gen) = 1 := by simp [aug, act_apply, gen]
    have hcoef : ∀ j, (expansion F x q).coeff j =
        if j < 2 * q + 1 then mayD F x j else 0 := by
      intro j
      simp only [expansion, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      simp [hc, hag]
    have hcs : coefficientSq (expansion F x q) q k = maySq F x q k := by
      unfold coefficientSq maySq
      by_cases hk : k ≤ q
      · rw [if_pos hk, hcoef, if_pos (by omega)]
        congr 1
        push_cast [hk]
        ring
      · rw [if_neg hk]
        simp [mayD]
        omega
    refine ⟨fun i r => ⟨hc i r, bd_zero _ (hinv i) r⟩, hcs, ?_, ?_⟩
    · rw [restrictPoint, ← Polynomial.coeff_zero_eq_eval_zero, hcoef, if_pos (by omega)]
      simp [maySq]
    · intro hk hne h
      apply hne
      rw [← h, propSq_eq, if_neg hk.ne]
  · refine ⟨⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩⟩
    · apply (Set.finite_singleton 0).subset
      intro i hi
      by_contra h
      simp_all [Function.mem_support]
    · have : (fun i : ℕ => (if i = 0 then (1:ℝ) else 0) ^ 2) = fun i => if i = 0 then 1 else 0 := by
        funext i; split_ifs <;> simp
      simp only [this, tsum_ite_eq]
  · intro x; apply Subtype.ext; funext i; simp [antipode]
  · intro X _ _ q b
    have hneg : ¬ ∀ (w : W) (a c : Co X q), theta b (w ∘ antipode) c a = theta b w a c := by
      intro h
      classical
      let w : W := fun z => if z = b then 1 else 0
      let s0 : C(Δ (q+q), X) := ContinuousMap.const _ (Classical.arbitrary X)
      have e := congrFun (h w (fun _ => 1) (fun _ => 1)) s0
      change w (antipode b) * 1 * 1 = w b * 1 * 1 at e
      simp [w, antipode_ne b] at e
    refine ⟨fun w a c s => rfl, fun F => ?_, hneg, ?_⟩
    · constructor
      · intro h
        refine ⟨(relations X q).liftQ F ?_, fun z => rfl⟩
        rw [relations, Submodule.span_le]
        rintro z ⟨w, a, c, rfl⟩
        simp [h w c a]
      · rintro ⟨T, hT⟩ w a c
        rw [← hT, ← hT]
        congr 1
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        exact Submodule.subset_span ⟨w, c, a, rfl⟩
    · rintro ⟨T, hT⟩
      apply hneg
      intro w a c
      rw [← hT, ← hT]
      congr 1
      simp only [balancedInput]
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      exact Submodule.subset_span ⟨w, c, a, rfl⟩
