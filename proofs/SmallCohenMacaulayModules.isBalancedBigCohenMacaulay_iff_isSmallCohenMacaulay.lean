import FormalConjectures.Wikipedia.SmallCohenMacaulayModules
import Mathlib.RingTheory.Depth.Rees
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Regular

/-! Balanced big CM iff small CM for finite modules.
Forward: a system of parameters exists (Krull height theorem; construction reused from the
incumbent proof credited to @Jakeybakeypants). Backward: induction on a system of parameters ss,
with a regular sequence of length |ss| and dim(M/ssM) <= 0 as invariant. The head x is regular,
since otherwise x lies in an associated prime P, whose coheight is at least the depth
(new proof via Nakayama on the p-torsion submodule and Order.coheight_add_one_le), while
coheight P <= dim(M/xM) <= |ss| - 1. Depth drops by one along M/xM via Rees' theorem and the
Ext long exact sequence (reused from the incumbent), universes handled by ULift (as in the
incumbent). Reused from the incumbent: overall induction strategy, the associated-prime
depth bound idea, the module dimension inequality dim M <= dim(M/tsM)+|ts|, and the
Ext depth-drop step. -/

universe u v

open IsLocalRing Module RingTheory.Sequence CategoryTheory Abelian
open scoped Pointwise

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

lemma omaAss (rs : List R) (hreg : IsRegular M rs) (hmem : ∀ r ∈ rs, r ∈ maximalIdeal R)
    {p : Ideal R} (hp : IsAssociatedPrime p M) :
    (rs.length : ℕ∞) ≤ Order.coheight (⟨p, hp.1⟩ : PrimeSpectrum R) := by
  induction rs generalizing M p with
  | nil => simp
  | cons x rs ih =>
    obtain ⟨hx, hreg⟩ := (isRegular_cons_iff M x rs).1 hreg
    obtain ⟨-, m, rfl⟩ := isAssociatedPrime_iff.1 hp
    have hm0 : m ≠ 0 := fun h => hp.1.ne_top (by rw [h, Submodule.colon_singleton_zero])
    let N := Submodule.torsionBySet R M ((⊥ : Submodule R M).colon {m})
    obtain ⟨y, hyN, hy⟩ : ∃ y ∈ N, y ∉ x • (⊤ : Submodule R M) := by
      by_contra! h
      have := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) N
        (IsNoetherian.noetherian N) (fun y hy => ?_) (maximalIdeal_le_jacobson _)
      · refine hm0 ((Submodule.mem_bot R).1 (this ▸ (Submodule.mem_torsionBySet_iff _ _).2
          fun a => ?_))
        exact (Submodule.mem_bot R).1 (Submodule.mem_colon_singleton.1 a.2)
      obtain ⟨z, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 (h y hy)
      refine Submodule.smul_mem_smul (hmem x (by simp))
        ((Submodule.mem_torsionBySet_iff _ _).2 fun a => hx ?_)
      dsimp only
      rw [smul_zero, smul_comm]
      exact (Submodule.mem_torsionBySet_iff _ _).1 hy a
    obtain ⟨P, hP, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R
      (Submodule.Quotient.mk y : QuotSMulTop x M) ((Submodule.Quotient.mk_eq_zero _).not.2 hy)
    have hxP : x ∈ P := hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.smul_mem_pointwise_smul y x ⊤ trivial)
    have hpP : (⊥ : Submodule R M).colon {m} ≤ P := fun a ha => hle (by
      rw [Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
        (Submodule.mem_torsionBySet_iff _ _).1 hyN ⟨a, ha⟩, Submodule.Quotient.mk_zero])
    exact (Nat.cast_succ rs.length).trans_le ((add_le_add
      (ih hreg (fun r h => hmem r (by simp [h])) hP) le_rfl).trans
      (Order.coheight_add_one_le (a := (⟨P, hP.1⟩ : PrimeSpectrum R)) (b := ⟨_, hp.1⟩)
        (hpP.lt_of_not_ge fun h => hm0 (hx (by simpa using h hxP)))))

lemma omaG (ts : List R) (hts : ∀ t ∈ ts, t ∈ maximalIdeal R) :
    supportDim R M ≤ supportDim R (M ⧸ (Ideal.ofList ts • (⊤ : Submodule R M))) + ts.length := by
  induction ts generalizing M with
  | nil =>
    rw [Ideal.ofList_nil, Submodule.bot_smul]
    simpa using (supportDim_eq_of_equiv (Submodule.quotEquivOfEqBot ⊥ rfl)).ge
  | cons y ts ih =>
    refine (supportDim_le_supportDim_quotSMulTop_succ (hts y (by simp))).trans
      ((add_le_add (ih (M := QuotSMulTop y M) fun t h => hts t (by simp [h])) le_rfl).trans ?_)
    simp [supportDim_eq_of_equiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M y ts),
      add_assoc]

lemma omaQ0 {ss : List R} (hss : IsSystemOfParameters R ss) :
    supportDim R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) ≤ 0 := by
  have h (p : support R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M)))) :
      p.1.asIdeal = maximalIdeal R :=
    le_antisymm (le_maximalIdeal p.1.2.ne_top)
      (hss.radical_eq ▸ p.1.2.isRadical.radical_le_iff.2 ((support_quotient _).le p.2).2)
  exact Order.krullDim_nonpos_iff_forall_isMax.2 fun p q _ => (h q).trans_le (h p).ge

set_option maxHeartbeats 800000 in
lemma omaDrop [Small.{v} R] {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x)
    {m : ℕ}
    (hdep : ∃ rs : List R, rs.length = m + 1 ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧ IsRegular M rs) :
    ∃ rs : List R, rs.length = m ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      IsRegular (QuotSMulTop x M) rs := by
  have := hdep.choose_spec.2.2.nontrivial
  let N : ModuleCat.{v} R := .of R (Shrink.{v} (R ⧸ maximalIdeal R))
  have : Nontrivial (QuotSMulTop x M) := nontrivial_quotSMulTop_of_mem_maximalIdeal M hx
  have h := ((ModuleCat.exists_isRegular_tfae (maximalIdeal R) (m + 1) (.of R M)
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (maximalIdeal_le_jacobson _)).symm.lt_top).out 3 1).1 hdep
  refine ((ModuleCat.exists_isRegular_tfae (maximalIdeal R) m (.of R (QuotSMulTop x M))
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (maximalIdeal_le_jacobson _)).symm.lt_top).out 1 3).1 fun i hi => ?_
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    ((Ext.covariant_sequence_exact₃' N (IsSMulRegular.smulShortComplex_shortExact (M := .of R M) hxreg)) i (i + 1) rfl)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.2 (h i (by omega))).eq_zero_of_src _)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.2 (h (i + 1) (by omega))).eq_zero_of_tgt _)

lemma omaMain [Small.{v} R] (ss : List R) (hss : ∀ s ∈ ss, s ∈ maximalIdeal R)
    (hdep : ∃ rs : List R, rs.length = ss.length ∧ (∀ r ∈ rs, r ∈ maximalIdeal R) ∧
      IsRegular M rs)
    (hq : supportDim R (M ⧸ (Ideal.ofList ss • (⊤ : Submodule R M))) ≤ 0) : IsRegular M ss := by
  induction ss generalizing M with
  | nil =>
    have := hdep.choose_spec.2.2.nontrivial
    exact .nil R M
  | cons x ss ih =>
    have hx := hss x (by simp)
    have hss' : ∀ s ∈ ss, s ∈ maximalIdeal R := fun s h => hss s (by simp [h])
    have hq' := supportDim_eq_of_equiv
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M x ss) ▸ hq
    obtain ⟨rs, hl, hrm, hreg⟩ := id hdep
    have hxreg : IsSMulRegular M x := by
      by_contra h
      obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.1 ((biUnion_associatedPrimes_eq_compl_regular R M).ge h)
      have h2 : (Order.coheight (⟨P, hP.1⟩ : PrimeSpectrum R) : WithBot ℕ∞) ≤
          supportDim R (QuotSMulTop x M) := by
        rw [Order.coheight_eq_krullDim_Ici]
        exact Order.krullDim_le_of_strictMono (fun a => ⟨a.1, by
          rw [support_quotSMulTop]
          exact ⟨mem_support_mono a.2 (mem_support_iff_of_finite.2
            ((Submodule.annihilator_top (R := R) (M := M)) ▸ hP.annihilator_le)),
            Set.singleton_subset_iff.2 (a.2 hxP)⟩⟩) fun _ _ h => h
      have := (WithBot.coe_le_coe.2 (omaAss rs hreg hrm hP)).trans (h2.trans
        ((omaG ss hss').trans ((add_le_add hq' le_rfl).trans_eq (zero_add _))))
      rw [hl] at this
      norm_cast at this
      simp at this
    exact IsRegular.cons hxreg (ih hss' (omaDrop (m := ss.length) hx hxreg hdep) hq')

lemma omaFin {rs ss : List R} (hrs : IsSystemOfParameters R rs)
    (hss : IsSystemOfParameters R ss) (hreg : IsRegular M rs) : IsRegular M ss := by
  let e : ULift.{u} M ≃ₗ[R] M := ULift.moduleEquiv
  have : Module.Finite R (ULift.{u} M) := .equiv e.symm
  have : Small.{max v u} R := small_max R
  refine (e.isRegular_congr ss).1 (omaMain ss (fun _ => hss.mem_maximalIdeal)
    ⟨rs, ?_, fun _ => hrs.mem_maximalIdeal, (e.symm.isRegular_congr rs).1 hreg⟩ (omaQ0 hss))
  exact_mod_cast hrs.length_eq.trans hss.length_eq.symm

theorem OMA.solution :
    type_of% @SmallCohenMacaulayModules.isBalancedBigCohenMacaulay_iff_isSmallCohenMacaulay := by
  intro R _ _ _ M _ _ _
  refine ⟨fun h => ?_, fun ⟨_, rs, hrs, hreg⟩ =>
    ⟨smul_top_ne_top_of_isRegular hrs hreg, fun ss hss => omaFin hrs hss hreg⟩⟩
  obtain ⟨s, hs, hc⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal R)
  have hrs : IsSystemOfParameters R s.toList := by
    refine ⟨?_, ?_⟩
    · rw [← maximalIdeal_height_eq_ringKrullDim, ← hc, Finset.length_toList]
      rfl
    · rw [show Ideal.ofList s.toList = Ideal.span s from
        congrArg Ideal.span (Set.ext fun _ => Finset.mem_toList)]
      refine le_antisymm ((maximalIdeal.isMaximal R).isPrime.isRadical.radical_le_iff.2 hs.le) ?_
      rw [Ideal.radical_eq_sInf, le_sInf_iff]
      exact fun q ⟨hle, hq⟩ => hs.2 ⟨hq, hle⟩ (le_maximalIdeal hq.ne_top)
  exact ⟨‹_›, _, hrs, h.isRegular _ hrs⟩
