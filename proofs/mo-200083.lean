import OMAStatements.S_mo_200083

/-
Crux.
∀ (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
  [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]],
  let T := PreTilt 𝓞_ℂ_[p] p
  let W := WittVector p T
  let S := Localization.Away (p : W)
  let I := RingHom.ker (fontaineThetaInvertP 𝓞_ℂ_[p] p)
  ∃ (ε : T) (ξ : S), ε ≠ 1 ∧ PreTilt.untilt ε = 1 ∧
    ξ ≠ 0 ∧ I = Ideal.span {ξ} ∧
    1 - algebraMap W S (WittVector.teichmuller p ε) ∈ I ∧
    1 - algebraMap W S (WittVector.teichmuller p ε) ∉ I ^ 2.
-/

open OMA.S_mo_200083 Ideal WittVector
open scoped Topology
open scoped BigOperators
noncomputable section

private abbrev O (p : ℕ) [Fact p.Prime] := 𝓞_ℂ_[p]
private abbrev P (p : ℕ) [Fact p.Prime] := Ideal.span {(p : O p)}
private abbrev v (p : ℕ) [Fact p.Prime] := (PadicComplex.valued p).v
private abbrev integerMap (p : ℕ) [Fact p.Prime] := algebraMap (O p) ℂ_[p]
private abbrev vo (p : ℕ) [Fact p.Prime] (x : O p) := v p (integerMap p x)

private theorem vp_lt_one (p : ℕ) [Fact p.Prime] : v p (p : ℂ_[p]) < 1 := by
  rw [PadicComplex.valuation_p]
  have hp : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa using one_div_lt_one_div_of_lt zero_lt_one hp

private theorem v_norm (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) :
    ‖x‖ = (v p x : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]

private theorem p_mem_pow {p : ℕ} [Fact p.Prime] (n : ℕ) (x : O p) :
    x ∈ P p ^ n ↔ vo p x ≤ v p (p : ℂ_[p]) ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton,
    ← (PadicComplexInt.integers p).le_iff_dvd, map_pow, map_natCast, Valuation.map_pow]

private theorem cp_complete (p : ℕ) [Fact p.Prime] : IsAdicComplete (P p) (O p) := by
  let a : ℝ := v p (p : ℂ_[p])
  have ha : a < 1 := by exact_mod_cast vp_lt_one p
  have hlim : Filter.Tendsto (fun n : ℕ => a ^ n) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ha
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · apply (PadicComplexInt.integers p).hom_inj
    rw [map_zero, ← norm_eq_zero]
    apply le_antisymm ?_ (norm_nonneg _)
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro n
    have h := hx n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top, p_mem_pow] at h
    rw [v_norm]
    exact_mod_cast h
  · let g (n : ℕ) := integerMap p (f n)
    have hg (m n : ℕ) (hmn : m ≤ n) : dist (g m) (g n) ≤ a ^ m := by
      have h := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, p_mem_pow] at h
      simp only [vo, map_sub] at h
      rw [dist_eq_norm, v_norm]
      exact_mod_cast h
    have hc : CauchySeq g := by
      rw [Metric.cauchySeq_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hδ))
      refine ⟨N, fun m hm n hn => ?_⟩
      rcases le_total m n with h | h
      · exact (hg m n h).trans_lt (hN m hm)
      · rw [dist_comm]
        exact (hg n m h).trans_lt (hN n hn)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hLnorm : ‖L‖ ≤ 1 := by
      apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hL)
      filter_upwards with n
      change ‖g n‖ ≤ 1
      rw [v_norm]
      exact_mod_cast (PadicComplexInt.integers p).map_le_one (f n)
    obtain ⟨b, hb⟩ := (PadicComplexInt.integers p).exists_of_le_one
      (r := L) (by rw [v_norm] at hLnorm; exact_mod_cast hLnorm)
    refine ⟨b, fun n => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, p_mem_pow]
    simp only [vo, map_sub, hb]
    have he : dist (g n) L ≤ a ^ n := by
      apply le_of_tendsto ((continuous_const.dist continuous_id).continuousAt.tendsto.comp hL)
      exact Filter.eventually_atTop.mpr ⟨n, fun m hm => hg n m hm⟩
    rw [dist_eq_norm, v_norm] at he
    exact_mod_cast he

section
variable (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : O p))]
  [IsAdicComplete (P p) (O p)]

private abbrev T := PreTilt (O p) p
private abbrev W := Ainf p
private abbrev F := fontaineTheta (O p) p
private abbrev C := WittVector.constantCoeff (p := p) (R := T p)
private noncomputable abbrev Q := Perfection.quotientMulEquiv p (P p)

private theorem untilt_zero_coord (x : T p) :
    Perfection.coeffMonoidHom (O p) p 0 ((Q p).symm x) = PreTilt.untilt x := by
  exact Perfection.coeff_zero_symm_quotientMulEquiv (I := P p) x

private theorem tilt_dvd {x y : T p}
    (hxy : vo p (PreTilt.untilt y) ≤ vo p (PreTilt.untilt x))
    (hx : PreTilt.untilt x ≠ 0) : x ∣ y := by
  let a := (Q p).symm x
  let b := (Q p).symm y
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hpow (z : Perfection (O p) p) (n : ℕ) : z.1 n ^ p ^ n = z.1 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_mul, z.2 n, ih]
  have haz (n : ℕ) : a.1 n ≠ 0 := by
    intro h
    apply hx
    rw [← untilt_zero_coord p x]
    change a.1 0 = 0
    rw [← hpow a n, h, zero_pow (pow_ne_zero _ hp)]
  have hle (n : ℕ) : vo p (b.1 n) ≤ vo p (a.1 n) := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (pow_ne_zero n hp)).mp
    simp only [← Valuation.map_pow, ← map_pow, hpow]
    change vo p (Perfection.coeffMonoidHom (O p) p 0 ((Q p).symm y)) ≤
      vo p (Perfection.coeffMonoidHom (O p) p 0 ((Q p).symm x))
    simpa only [untilt_zero_coord] using hxy
  have hdiv (n : ℕ) : ∃ c : O p, b.1 n = a.1 n * c :=
    (PadicComplexInt.integers p).le_iff_dvd.mp (hle n)
  choose c hc using hdiv
  let d : Perfection (O p) p := ⟨c, fun n => by
    apply mul_left_cancel₀ (haz n)
    have e := b.2 n
    rw [hc (n + 1), mul_pow, a.2 n, hc n] at e
    exact e⟩
  refine ⟨Q p d, ?_⟩
  apply (Q p).symm.injective
  let x' : Perfection (ModP (O p) p) p := x
  change (Q p).symm y = (Q p).symm (x' * Q p d)
  rw [map_mul, MulEquiv.symm_apply_apply]
  apply Perfection.extMonoid
  intro n
  exact hc n

private theorem fontaine_integral_generator {ξ : W p}
    (hξ : F p ξ = 0) (hv : vo p (PreTilt.untilt (C p ξ)) = v p (p : ℂ_[p])) :
    RingHom.ker (F p) = Ideal.span {ξ} := by
  let J : Ideal (W p) := Ideal.span {(p : W p)}
  have hxi0 : PreTilt.untilt (C p ξ) ≠ 0 := by
    intro he
    change v p (integerMap p (PreTilt.untilt (C p ξ))) = _ at hv
    rw [he, map_zero, map_zero] at hv
    exact ((map_ne_zero (v p)).mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) hv.symm
  have approx (x : RingHom.ker (F p)) :
      ∃ (b : W p) (y : RingHom.ker (F p)), (x : W p) = ξ * b + p * y := by
    have hx : PreTilt.untilt (C p x) ∈ P p := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [PreTilt.mk_untilt_eq_coeff_zero]
      change PreTilt.coeff 0 ((x : W p).coeff 0) = 0
      rw [← WittVector.mk_fontaineTheta]
      simp only [RingHom.mem_ker.mp x.property, map_zero]
    have hle := (p_mem_pow 1 (PreTilt.untilt (C p x))).mp (by simpa using hx)
    rw [pow_one, ← hv] at hle
    obtain ⟨r, hr⟩ := tilt_dvd p hle hxi0
    let b := WittVector.teichmuller p r
    have hz : (x : W p) - ξ * b ∈ J := by
      apply (WittVector.mem_span_p_iff_coeff_zero_eq_zero _).mpr
      change C p ((x : W p) - ξ * b) = 0
      rw [map_sub, map_mul, hr, sub_eq_zero]
      rfl
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hz
    have hy0 : F p y = 0 := by
      have hh := congrArg (F p) hy
      simp only [map_sub, map_mul, map_natCast, hξ, zero_mul, sub_zero,
        RingHom.mem_ker.mp x.property] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact ⟨b, ⟨y, hy0⟩, by change (x : W p) = ξ * b + p * y; linear_combination hy⟩
  classical
  choose digit residual hstep using approx
  refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hξ)
  intro x hx
  let r (n : ℕ) : RingHom.ker (F p) := residual^[n] ⟨x, hx⟩
  let s (n : ℕ) : W p := ∑ i ∈ Finset.range n, (p : W p) ^ i * digit (r i)
  have hr (n : ℕ) : r (n + 1) = residual (r n) := by simp [r, Function.iterate_succ_apply']
  have hs (n : ℕ) : s (n + 1) = s n + (p : W p) ^ n * digit (r n) :=
    Finset.sum_range_succ _ _
  -- Each new digit replaces the residual by one divisible by an additional power of p.
  have hinv (n : ℕ) : x = ξ * s n + (p : W p) ^ n * (r n : W p) := by
    induction n with
    | zero => simp [s, r]
    | succ n ih =>
      rw [hs, hr, pow_succ]
      linear_combination ih + (p : W p) ^ n * hstep (r n)
  have hC : AdicCompletion.IsAdicCauchy J (W p) s :=
    (AdicCompletion.isAdicCauchy_iff J (W p) s).mpr fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, hs]
    have he : s n - (s n + (p : W p) ^ n * digit (r n)) =
        -((p : W p) ^ n * digit (r n)) := by ring
    rw [he, neg_mem_iff]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _)
  obtain ⟨z, hz⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete J (W p)) @hC
  have hsx : x = ξ * z := by
    apply (IsHausdorff.eq_iff_smodEq (I := J)).mpr
    intro n
    have h := hz n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h ⊢
    have he : x - ξ * z = (p : W p) ^ n * (r n : W p) + ξ * (s n - z) := by
      linear_combination hinv n
    rw [he]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow
      (Ideal.mem_span_singleton_self _) _)) (Ideal.mul_mem_left _ _ h)
  exact Ideal.mem_span_singleton.mpr ⟨z, hsx⟩

end

private theorem root_difference (p : ℕ) [Fact p.Prime] {z : O p}
    (hz : IsPrimitiveRoot z p) : vo p (z - 1) ^ (p - 1) = v p (p : ℂ_[p]) := by
  classical
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hle (x : O p) (k : ℕ) : vo p (1 - x ^ k) ≤ vo p (1 - x) := by
    apply (PadicComplexInt.integers p).le_of_dvd
    simpa only [one_pow] using sub_dvd_pow_sub_pow (1 : O p) x k
  have he (k : ℕ) (hk : k ∈ Finset.range (p - 1)) :
      vo p (1 - z ^ (k + 1)) = vo p (1 - z) := by
    have hlt : k + 1 < p := by have := Finset.mem_range.mp hk; omega
    have hcp : (k + 1).Coprime p := (hp.coprime_iff_not_dvd.mpr
      (fun h => (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) h))).symm
    obtain ⟨j, _, hj⟩ := (hz.pow_of_coprime _ hcp).eq_pow_of_pow_eq_one hz.pow_eq_one
    exact le_antisymm (hle z _) (calc
      vo p (1 - z) = vo p (1 - (z ^ (k + 1)) ^ j) := by rw [hj]
      _ ≤ _ := hle _ _)
  have horder : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have h := (horder.symm ▸ hz : IsPrimitiveRoot z (p - 1 + 1)).prod_one_sub_pow_eq_order
  have hm := congrArg (vo p) h
  change (v p).toMonoidHom ((integerMap p) (∏ k ∈ Finset.range (p - 1), (1 - z ^ (k + 1)))) =
    vo p ((p - 1 : ℕ) + 1 : O p) at hm
  rw [map_prod, map_prod] at hm
  have heq : (∏ k ∈ Finset.range (p - 1), vo p (1 - z ^ (k + 1))) =
      vo p (1 - z) ^ (p - 1) := by
    rw [Finset.prod_congr rfl he, Finset.prod_const, Finset.card_range]
  have hneg : vo p (z - 1) = vo p (1 - z) := by
    change v p (integerMap p (z - 1)) = v p (integerMap p (1 - z))
    rw [← neg_sub z 1, map_neg, Valuation.map_neg]
  rw [hneg]
  rw [← heq]
  change (∏ k ∈ Finset.range (p - 1), vo p (1 - z ^ (k + 1))) =
    vo p ((↑(p - 1) : O p) + 1) at hm
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, horder] at hm
  simpa only [vo, map_natCast] using hm

section
variable (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : O p))]
  [IsAdicComplete (P p) (O p)]

private theorem untilt_val_of_lift {x : T p} {z : O p} {n : ℕ}
    (hz : Ideal.Quotient.mk (P p) z = PreTilt.coeff n x)
    (hlt : v p (p : ℂ_[p]) < vo p z) :
    vo p (PreTilt.untilt x) = vo p z ^ p ^ n := by
  let y := ((frobeniusEquiv (T p) p).symm^[n]) x
  have hy : Ideal.Quotient.mk (P p) (PreTilt.untilt y) = Ideal.Quotient.mk (P p) z := by
    rw [PreTilt.mk_untilt_eq_coeff_zero, hz]
    simpa [y] using PreTilt.coeff_iterate_frobeniusEquiv_symm 0 n x
  have hd : PreTilt.untilt y - z ∈ P p := Ideal.Quotient.eq.mp hy
  have hle := (p_mem_pow 1 (PreTilt.untilt y - z)).mp (by simpa using hd)
  simp only [vo, map_sub, pow_one] at hle
  have hval := (v p).map_eq_of_sub_lt (hle.trans_lt hlt)
  have hpow : PreTilt.untilt y ^ p ^ n = PreTilt.untilt x :=
    PreTilt.untilt_iterate_frobeniusEquiv_symm_pow x n
  change v p (integerMap p (PreTilt.untilt x)) = vo p z ^ p ^ n
  rw [← hpow, map_pow, Valuation.map_pow, hval]

private theorem cp_root (x : O p) : ∃ z : O p, z ^ p = x := by
  have hp : p.Prime := Fact.out
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (integerMap p x) hp.pos
  have hle : v p z ≤ 1 := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le hp.ne_zero).mp
    rw [one_pow, ← Valuation.map_pow, hz]
    exact (PadicComplexInt.integers p).map_le_one x
  obtain ⟨y, hy⟩ := (PadicComplexInt.integers p).exists_of_le_one hle
  exact ⟨y, (PadicComplexInt.integers p).hom_inj (by rw [map_pow, hy, hz])⟩

private theorem cyclotomic_tilt :
    ∃ β : T p, IsPrimitiveRoot (PreTilt.untilt β) p ∧
      vo p (PreTilt.untilt (β - 1)) ^ (p - 1) = v p (p : ℂ_[p]) := by
  classical
  have hp : p.Prime := Fact.out
  letI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] p
  have hzv : v p z ≤ 1 := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le hp.ne_zero).mp
    rw [one_pow, ← Valuation.map_pow, hz.pow_eq_one, map_one]
  obtain ⟨w, hw⟩ := (PadicComplexInt.integers p).exists_of_le_one hzv
  have hwprim : IsPrimitiveRoot w p := by
    apply IsPrimitiveRoot.of_map_of_injective (f := integerMap p) _
      (PadicComplexInt.integers p).hom_inj
    rwa [hw]
  let g (x : O p) := (cp_root p x).choose
  let seq (n : ℕ) := g^[n] w
  have hseq (n : ℕ) : seq (n + 1) ^ p = seq n := by
    change (g^[n + 1] w) ^ p = _
    rw [Function.iterate_succ_apply']
    exact (cp_root p _).choose_spec
  let d : Perfection (O p) p := ⟨seq, hseq⟩
  let β : T p := Q p d
  have hβ : PreTilt.untilt β = w := by
    rw [← untilt_zero_coord p β]
    change Perfection.coeffMonoidHom (O p) p 0 ((Q p).symm (Q p d)) = w
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hcoeff (n : ℕ) : PreTilt.coeff n β = Ideal.Quotient.mk (P p) (seq n) :=
    Perfection.coeff_quotientMulEquiv d n
  refine ⟨β, hβ.symm ▸ hwprim, ?_⟩
  have hd := root_difference p hwprim
  have hvp : 0 < v p (p : ℂ_[p]) :=
    pos_iff_ne_zero.mpr ((map_ne_zero (v p)).mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
  -- For p = 2 the valuation at coordinate zero reaches the cutoff modulo p.
  -- The next coordinate has strictly larger valuation and determines the untilt.
  by_cases htwo : p = 2
  · have hsq : vo p (seq 1 - 1) ^ 2 = v p (p : ℂ_[p]) := by
      have hwneg : w = -1 := by
        apply (sq_eq_one_iff.mp (by simpa only [htwo] using hwprim.pow_eq_one)).resolve_left
        exact hwprim.ne_one hp.one_lt
      have hroot : seq 1 ^ 2 = -1 := by
        simpa only [htwo, show seq 0 = w from rfl, hwneg] using hseq 0
      have hpower : (seq 1 - 1) ^ 2 = -(p : O p) * seq 1 := by
        have hcast : (p : O p) = 2 := by exact_mod_cast htwo
        rw [hcast]
        linear_combination hroot
      have hrootv : vo p (seq 1) ^ 2 = 1 := by
        rw [← Valuation.map_pow, ← map_pow, hroot, map_neg, map_one, Valuation.map_neg, map_one]
      have hunit : vo p (seq 1) = 1 :=
        (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (hrootv.trans (one_pow _).symm)
      change v p (integerMap p (seq 1)) = 1 at hunit
      rw [← Valuation.map_pow, ← map_pow, hpower, map_mul, map_neg, map_natCast,
        Valuation.map_mul, Valuation.map_neg, hunit, mul_one]
    have hpos : 0 < vo p (seq 1 - 1) := by
      by_contra! h
      rw [le_antisymm h zero_le, zero_pow two_ne_zero] at hsq
      exact hvp.ne' hsq.symm
    have hlt : vo p (seq 1 - 1) < 1 := by
      apply (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp
      rw [hsq, one_pow]
      exact vp_lt_one p
    have hv := untilt_val_of_lift p (x := β - 1) (n := 1) (z := seq 1 - 1)
      (by rw [map_sub, map_sub, hcoeff, map_one, map_one])
      (hsq.symm.trans_lt (pow_lt_self_of_lt_one₀ hpos hlt one_lt_two))
    rw [show p - 1 = 1 by omega, pow_one]
    rw [(pow_one p).trans htwo] at hv
    exact hv.trans hsq
  · have hlt : 1 < p - 1 := by have := hp.two_le; omega
    have hv0 : 0 < vo p (w - 1) := by
      by_contra! he
      rw [le_antisymm he zero_le, zero_pow (by omega)] at hd
      exact hvp.ne' hd.symm
    have hv1 : vo p (w - 1) < 1 := by
      apply (pow_lt_pow_iff_left₀ zero_le zero_le (by omega : p - 1 ≠ 0)).mp
      rw [hd, one_pow]
      exact vp_lt_one p
    have hv := untilt_val_of_lift p (x := β - 1) (n := 0) (z := w - 1)
      (by rw [map_sub, map_sub, hcoeff, map_one, map_one]; rfl)
      (hd.symm.trans_lt (pow_lt_self_of_lt_one₀ hv0 hv1 hlt))
    rw [pow_zero, pow_one] at hv
    rw [hv, hd]

end

section
variable (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : O p))]
  [IsAdicComplete (P p) (O p)]

private abbrev S := Localization.Away (p : Ainf p)
private abbrev L := Localization.Away (p : O p)
private abbrev theta := fontaineThetaInvertP (O p) p
private abbrev I := RingHom.ker (theta p)

private theorem wp_ne : (p : Ainf p) ≠ 0 := by
  intro h
  have e := congrArg (F p) h
  rw [map_natCast, map_zero] at e
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero e

private theorem op_ne : (p : O p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero

private theorem theta_map (x : Ainf p) :
    theta p (algebraMap (Ainf p) (S p) x) = algebraMap (O p) (L p) (F p x) := by
  have hg : IsUnit (((algebraMap (O p) (L p)).comp (F p)) (p : Ainf p)) := by
    simpa only [RingHom.comp_apply, map_natCast] using
      IsLocalization.Away.algebraMap_isUnit (p : O p)
  exact IsLocalization.Away.lift_eq _ hg x

private theorem fontaine_crux :
    ∃ (ε : T p) (ξ : S p), ε ≠ 1 ∧ PreTilt.untilt ε = 1 ∧
      ξ ≠ 0 ∧ I p = Ideal.span {ξ} ∧
      1 - algebraMap (Ainf p) (S p) (WittVector.teichmuller p ε) ∈ I p ∧
      1 - algebraMap (Ainf p) (S p) (WittVector.teichmuller p ε) ∉ I p ^ 2 := by
  classical
  have hp : p.Prime := Fact.out
  letI : IsDomain (T p) :=
    PreTilt.isDomain ℂ_[p] (v p) (O p) (PadicComplexInt.integers p) p
  letI : IsDomain (S p) := Localization.Away.isDomain (wp_ne p)
  let ψ := algebraMap (Ainf p) (S p)
  have hψ : Function.Injective ψ := IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (wp_ne p))
  have hφ : Function.Injective (algebraMap (O p) (L p)) := IsLocalization.injective _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (op_ne p))
  obtain ⟨β, hβ, hβval⟩ := cyclotomic_tilt p
  have hβ₁ : PreTilt.untilt β ≠ 1 := hβ.ne_one hp.one_lt
  have hβne : β ≠ 1 := fun h => hβ₁ (by simp [h])
  let ε := β ^ p
  have hε₁ : PreTilt.untilt ε = 1 := by
    change PreTilt.untilt (β ^ p) = 1
    rw [map_pow, hβ.pow_eq_one]
  have hε : ε ≠ 1 := by
    intro h
    apply hβne
    apply (frobeniusEquiv (T p) p).injective
    simpa only [_root_.frobeniusEquiv_def, one_pow, ε] using h
  let u := WittVector.teichmuller p β
  let a : W p := ∑ i ∈ Finset.range p, u ^ i
  have hu : F p u = PreTilt.untilt β := WittVector.fontaineTheta_teichmuller β
  have ha : F p a = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hβ₁)
    simp only [a, map_sum, map_pow, hu, zero_mul, geom_sum_mul, hβ.pow_eq_one, sub_self]
  have hca : C p a = (β - 1) ^ (p - 1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hβne)
    have huC : C p u = β := rfl
    simp only [a, map_sum, map_pow, huC, geom_sum_mul]
    rw [← pow_succ, Nat.sub_add_cancel hp.one_le, sub_pow_char β 1, one_pow]
  have hav : vo p (PreTilt.untilt (C p a)) = v p (p : ℂ_[p]) := by
    simpa only [hca, vo, map_pow, Valuation.map_pow] using hβval
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, map_zero] at hca
    exact (pow_ne_zero _ (sub_ne_zero.mpr hβne)) hca.symm
  have hgen := fontaine_integral_generator p ha hav
  have hI : I p = Ideal.span {ψ a} := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr ?_)
    · intro x hx
      obtain ⟨⟨y, s⟩, he⟩ := IsLocalization.surj (Submonoid.powers (p : Ainf p)) x
      change x * ψ s = ψ y at he
      have hy : F p y = 0 := by
        apply hφ
        rw [map_zero, ← theta_map, ← he, map_mul, RingHom.mem_ker.mp hx, zero_mul]
      have hy' : y ∈ Ideal.span {a} := hgen ▸ hy
      have hxy : x * ψ s ∈ Ideal.span {ψ a} := by
        rw [he, Ideal.mem_span_singleton]
        exact map_dvd ψ (Ideal.mem_span_singleton.mp hy')
      obtain ⟨e, he'⟩ := Ideal.mem_span_singleton.mp hxy
      have hs := IsLocalization.map_units (S p) s
      apply Ideal.mem_span_singleton.mpr
      refine ⟨e * ↑hs.unit⁻¹, ?_⟩
      calc
        x = (x * ψ s) * ↑hs.unit⁻¹ := by
          rw [mul_assoc, Units.mul_inv_of_eq hs.unit_spec, mul_one]
        _ = ψ a * (e * ↑hs.unit⁻¹) := by rw [he', mul_assoc]
    · rw [RingHom.mem_ker, theta_map, ha, map_zero]
  have hξ : ψ a ≠ 0 := fun h => ha0 (hψ (h.trans (map_zero ψ).symm))
  have hmul : 1 - ψ (WittVector.teichmuller p ε) = ψ a * (1 - ψ u) := by
    have he : WittVector.teichmuller p ε = u ^ p := map_pow (WittVector.teichmuller p) β p
    rw [he]
    calc
      1 - ψ (u ^ p) = ψ (1 - u ^ p) := by rw [map_sub, map_one]
      _ = ψ (a * (1 - u)) := congrArg ψ (geom_sum_mul_neg u p).symm
      _ = ψ a * (1 - ψ u) := by rw [map_mul, map_sub, map_one]
  refine ⟨ε, ψ a, hε, hε₁, hξ, hI, ?_, ?_⟩
  · rw [hmul, hI]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [hmul, hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two,
      mul_dvd_mul_iff_left hξ]
    intro hd
    have hm : 1 - ψ u ∈ I p := hI.symm ▸ Ideal.mem_span_singleton.mpr hd
    have h0 := RingHom.mem_ker.mp hm
    rw [map_sub, map_one, theta_map, hu, sub_eq_zero, ← map_one (algebraMap (O p) (L p))] at h0
    exact hβ₁ (hφ h0.symm)

end

open AdicCompletion hiding map_zero

private theorem cp_p_nonunit (p : ℕ) [Fact p.Prime] :
    ¬ IsUnit (p : 𝓞_ℂ_[p]) := by
  intro h
  have he := (PadicComplexInt.integers p).one_of_isUnit h
  rw [map_natCast, PadicComplex.valuation_p] at he
  exact (ne_of_lt (by
    have hp : (1 : NNReal) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using one_div_lt_one_div_of_lt zero_lt_one hp)) he

section Period
variable (p : ℕ) [Fact p.Prime] [Fact (¬ IsUnit (p : 𝓞_ℂ_[p]))]
  [IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p]]

private theorem cp_nat_isUnit (n : ℕ) (hn : n ≠ 0) :
    IsUnit (n : S p) := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hk : k ≠ 0 := by intro he; simp [he] at hn
      rw [Nat.cast_mul]
      have hpu : IsUnit (p : S p) := by
        simpa only [map_natCast] using IsLocalization.Away.algebraMap_isUnit (p : Ainf p)
      exact hpu.mul (ih k (by nlinarith [hp.two_le, Nat.pos_of_ne_zero hk]) hk)
    · let f : ℤ_[p] →+* S p := (algebraMap (Ainf p) (S p)).comp
          ((WittVector.map (ZMod.castHom (dvd_refl p) (PreTilt 𝓞_ℂ_[p] p))).comp
            (WittVector.fromPadicInt p))
      have h : IsUnit (n : ℤ_[p]) :=
        PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hd))
      simpa only [map_natCast] using h.map f

private theorem completion_domain {R : Type} [CommRing R] [IsDomain R]
    (J : Ideal R) [J.IsPrime] {a : R} (ha : a ≠ 0) (hJ : J = Ideal.span {a}) :
    IsDomain (AdicCompletion J R) := by
  classical
  -- The first nonzero residue determines the power of a and a coefficient outside J.
  have lift : ∀ z : AdicCompletion J R, z ≠ 0 →
      ∃ m : ℕ, ∀ N : ℕ, m + 1 ≤ N →
        ∃ c : R, c ∉ J ∧ evalₐ J N z = Ideal.Quotient.mk (J ^ N) (a ^ m * c) := by
    intro z hz
    have hex : ∃ k, evalₐ J k z ≠ 0 := by
      by_contra! h
      exact hz (ext_evalₐ (fun n => (h n).trans (map_zero _).symm))
    have hpos : Nat.find hex ≠ 0 := by
      intro he
      have h := Nat.find_spec hex
      rw [he] at h
      haveI : Subsingleton (R ⧸ J ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
      exact h (Subsingleton.elim _ _)
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hm₀ : evalₐ J m z = 0 := by
      by_contra ht
      have := Nat.find_min' hex ht
      omega
    have hm₁ : evalₐ J (m + 1) z ≠ 0 := by
      have h := Nat.find_spec hex
      change evalₐ J (Nat.find hex) z ≠ 0 at h
      rw [hm] at h
      exact h
    refine ⟨m, fun N hN => ?_⟩
    obtain ⟨F, rfl⟩ := AdicCompletion.mk_surjective J R z
    have hcompat (k : ℕ) (hk : k ≤ N) :
        Ideal.Quotient.mk (J ^ k) (F N) = evalₐ J k (AdicCompletion.mk J R F) := by
      rw [evalₐ_mk]
      exact AdicCompletion.Ideal.mk_eq_mk J hk F
    have hmem := Ideal.Quotient.eq_zero_iff_mem.mp ((hcompat m (by omega)).trans hm₀)
    have hdvd : a ^ m ∣ F N := by
      simpa only [hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using hmem
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, fun ht => hm₁ ?_, (hcompat N le_rfl).symm.trans (by rw [hc])⟩
    rw [← hcompat _ hN, hc, Ideal.Quotient.eq_zero_iff_mem, pow_succ]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hJ.symm ▸ Ideal.mem_span_singleton_self a) m) ht
  have hnt : Nontrivial (AdicCompletion J R) :=
    Function.Surjective.nontrivial (evalOneₐ_surjective J)
  letI : NoZeroDivisors (AdicCompletion J R) := ⟨by
    intro x y hxy
    by_contra! hn
    obtain ⟨m, hm⟩ := lift x hn.1
    obtain ⟨n, hn'⟩ := lift y hn.2
    let N := m + n + 1
    obtain ⟨c, hc, hcx⟩ := hm N (by dsimp [N]; omega)
    obtain ⟨d, hd, hdy⟩ := hn' N (by dsimp [N]; omega)
    have h := congrArg (evalₐ J N) hxy
    rw [map_mul, map_zero, hcx, hdy, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
    have he : a ^ m * c * (a ^ n * d) = a ^ (m + n) * (c * d) := by rw [pow_add]; ac_rfl
    rw [he, hJ, Ideal.span_singleton_pow, Ideal.mem_span_singleton, show N = m + n + 1 from rfl,
      pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ ha)] at h
    have hh : c * d ∈ J := hJ.symm ▸ Ideal.mem_span_singleton.mpr h
    exact (‹J.IsPrime›.mem_or_mem hh).elim hc hd⟩
  exact NoZeroDivisors.to_isDomain _

private theorem logarithm {R : Type} [CommRing R] (J : Ideal R)
    (hu : ∀ n : ℕ, IsUnit ((n : R) + 1)) {x : R} (hx : x ∈ J) :
    ∃ t : AdicCompletion J R, ∃ a : ℕ → AdicCompletion J R,
      (∀ j : ℕ, ((j : AdicCompletion J R) + 1) * a j =
        (algebraMap R (AdicCompletion J R) x) ^ (j + 1)) ∧
      (∀ n : ℕ, AdicCompletion.evalₐ J n (t + ∑ j ∈ Finset.range n, a j) = 0) ∧
      AdicCompletion.evalₐ J 1 t = 0 ∧
      AdicCompletion.evalₐ J 2 t = -Ideal.Quotient.mk (J ^ 2) x := by
  classical
  let u (j : ℕ) : Rˣ := (hu j).unit
  have huval (j : ℕ) : (u j : R) = (j : R) + 1 := (hu j).unit_spec
  let b (j : ℕ) : R := ↑((u j)⁻¹) * x ^ (j + 1)
  have hb (n j : ℕ) (h : n ≤ j + 1) : b j ∈ J ^ n :=
    Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right h (Ideal.pow_mem_pow hx _))
  let f (n : ℕ) : R := -∑ j ∈ Finset.range n, b j
  have hstep (n : ℕ) : f n ≡ f (n + 1) [SMOD (J ^ n • ⊤ : Submodule R R)] := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have he : f n - f (n + 1) = b n := by
      simp only [f, Finset.sum_range_succ]
      abel
    rw [he]
    exact hb n n (Nat.le_succ n)
  let F : AdicCauchySequence J R := ⟨f, (isAdicCauchy_iff J R f).mpr hstep⟩
  let t := AdicCompletion.mkₐ J F
  let A := algebraMap R (AdicCompletion J R)
  have hval (n : ℕ) : AdicCompletion.evalₐ J n t = Ideal.Quotient.mk (J ^ n) (f n) := by
    exact AdicCompletion.evalₐ_mkₐ J n F
  refine ⟨t, fun j => A (b j), ?_, ?_, ?_, ?_⟩
  · intro j
    rw [← map_natCast A, ← map_one A, ← map_add, ← map_mul, ← map_pow, ← huval]
    congr 1
    simp [b, ← mul_assoc]
  · intro n
    rw [map_add, map_sum, hval]
    simp only [A, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, f, map_neg, map_sum, neg_add_cancel]
  · rw [hval]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (J ^ 1).neg_mem (Ideal.sum_mem _ fun j _ => hb 1 j (by omega))
  · rw [hval]
    have hb0 : b 0 = x := by
      have h0 : u 0 = 1 := by ext; simpa using huval 0
      simp [b, h0]
    have hb1 := Ideal.Quotient.eq_zero_iff_mem.mpr (hb 2 1 (by decide))
    simp [f, Finset.sum_range_succ, hb0, hb1]

private theorem other_of_ne {K : Type} [Field K] [IsAlgClosed K]
    (ι : B p →+* K) [Algebra ℤ_[p] K] (t : Bplus p)
    (hb0 : ι (algebraMap (Bplus p) (B p) t) ≠ 0)
    (hb1 : ι (algebraMap (Bplus p) (B p) t) ≠ 1) : OtherPoint p K ι t := by
  let b := ι (algebraMap (Bplus p) (B p) t)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq b zero_lt_two
  have hr0 : r ≠ 0 := fun h => hb0 (hr.symm.trans (by simp [h]))
  let u : Kˣ := Units.mk0 r hr0
  let g (X : Variety p) (i : ℕ) : H p K X i ≃ₗ[K] H p K X i :=
    DistribMulAction.toLinearEquiv K _ (u ^ i)
  have hg (X : Variety p) (i : ℕ) (x : H p K X i) : g X i x = r ^ i • x := by
    change (u ^ i) • x = _
    rw [Units.smul_def]
    simp [u]
  refine ⟨r, hr, g, hg, ?_, ?_, hb1⟩
  · refine ⟨inv_ne_zero (pow_ne_zero _ hr0), ?_, ?_, ?_, ?_⟩
    · intros
      simp only [hg, map_smul]
    · intro X i j cup x y
      simp only [hg, pow_add, map_smul, LinearMap.smul_apply, mul_smul]
      exact (smul_comm _ _ _).symm
    · intro X d tr x
      simp only [hg, map_smul, smul_eq_mul, ← mul_assoc, inv_pow, ← pow_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hr0), one_mul]
    · intro X d z
      simp only [hg, smul_smul, inv_pow, ← pow_mul,
        inv_mul_cancel₀ (pow_ne_zero _ hr0), one_smul]
  · rw [hr]
    exact mul_inv_cancel₀ hb0

end Period

theorem OMA.solution : type_of% @OMA.S_mo_200083.main := by
  intro p hp
  letI : Fact (¬ IsUnit (p : 𝓞_ℂ_[p])) := ⟨cp_p_nonunit p⟩
  letI : IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := cp_complete p
  letI : IsDomain (PreTilt 𝓞_ℂ_[p] p) :=
    PreTilt.isDomain ℂ_[p] (PadicComplex.valued p).v 𝓞_ℂ_[p] (PadicComplexInt.integers p) p
  letI : IsDomain (S p) := Localization.Away.isDomain
    (show (p : Ainf p) ≠ 0 from fun h =>
      (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero : (p : 𝓞_ℂ_[p]) ≠ 0)
        (by simpa only [map_natCast, map_zero] using congrArg (WittVector.fontaineTheta 𝓞_ℂ_[p] p) h))
  letI : IsDomain (Localization.Away (p : 𝓞_ℂ_[p])) := Localization.Away.isDomain
    (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  obtain ⟨ε, ξ, hε, hε1, hξ, hI, hx, hx2⟩ := fontaine_crux p
  letI : (I p).IsPrime := RingHom.ker_isPrime _
  letI : IsDomain (Bplus p) := completion_domain (I p) hξ hI
  let K := AlgebraicClosure (B p)
  let ι : B p →+* K := algebraMap (B p) K
  let x : S p := 1 - algebraMap (Ainf p) (S p) (WittVector.teichmuller p ε)
  have hu (n : ℕ) : IsUnit ((n : S p) + 1) := by
    simpa using cp_nat_isUnit p (n + 1) (Nat.succ_ne_zero _)
  obtain ⟨t, a, ha, ht, ht1, ht2⟩ := logarithm (I p) hu hx
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, map_zero, zero_eq_neg, Ideal.Quotient.eq_zero_iff_mem] at ht2
    exact hx2 ht2
  have htne : t ≠ 1 := by
    intro he
    rw [he, map_one] at ht1
    haveI : ((I p) ^ 1).IsPrime := by simpa only [pow_one] using (inferInstance : (I p).IsPrime)
    exact one_ne_zero ht1
  have hi := ι.injective
  have hf : Function.Injective (algebraMap (Bplus p) (B p)) :=
    IsFractionRing.injective (Bplus p) (B p)
  have hc : CharZero K := by
    let f : S p →+* K := ι.comp ((algebraMap (Bplus p) (B p)).comp
      (algebraMap (S p) (AdicCompletion (I p) (S p))))
    refine ⟨fun m n h => ?_⟩
    rcases le_total m n with hmn | hnm
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hk : (k : K) = 0 := by simpa [Nat.cast_add, eq_comm] using h
      by_contra hne
      exact ((cp_nat_isUnit p k (by omega)).map f).ne_zero (by simpa [f] using hk)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have hk : (k : K) = 0 := by simpa [Nat.cast_add] using h
      by_contra hne
      exact ((cp_nat_isUnit p k (by omega)).map f).ne_zero (by simpa [f] using hk)
  refine ⟨inferInstance, inferInstance, K, inferInstance, hc, ι, hi, t,
    ⟨ε, hε, hε1, a, ?_, ht⟩, ?_⟩
  · intro j
    change ((j : AdicCompletion (I p) (S p)) + 1) * a j =
      (1 - algebraMap (S p) (AdicCompletion (I p) (S p))
        (algebraMap (Ainf p) (S p) (WittVector.teichmuller p ε))) ^ (j + 1)
    simpa only [x, map_sub, map_one] using ha j
  · letI := (ι.comp (coefficients p)).toAlgebra
    exact other_of_ne p ι t
      (fun h => ht0 (hf (hi (h.trans ((ι.comp (algebraMap (Bplus p) (B p))).map_zero).symm))))
      (fun h => htne (hf (hi (h.trans ((ι.comp (algebraMap (Bplus p) (B p))).map_one).symm))))
