import OMAStatements.S_mo_507309
import Mathlib

-- Problem: mo-507309
-- Upstream: https://mathoverflow.net/questions/507309
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.P_mo_507309
open OMA.S_mo_507309 OMA.S_mo_507309.NormData

theorem triv (F : NormData) (Q : F.Principal) (hW : Q.WeakApproximation)
    (hO : F.OpenNormCosets) (hfin : F.nonsplit.Finite) (x : F.LowerIdele) :
    x ∈ Q.lower ⊔ F.ideleNorm.range := by
  classical
  obtain ⟨p, hp⟩ := hW hfin.toFinset (fun v => {b | x.1 v - b ∈ (F.norm v).range})
    (fun v _ => hO v (x.1 v)) (fun v _ => ⟨x.1 v, by simp; exact ⟨0, map_zero _⟩⟩)
  have key : ∀ v, ∃ u, F.norm v u = x.1 v - p.1.1 v ∧
      (v ∉ F.nonsplit → x.1 v - p.1.1 v ∈ F.lowerUnit v → u ∈ F.upperUnit v) := by
    intro v
    by_cases hv : v ∈ F.nonsplit
    · obtain ⟨u, hu⟩ := hp v (hfin.mem_toFinset.mpr hv)
      exact ⟨u, hu, fun h => absurd hv h⟩
    · have h1 : v ∉ F.ramified ∧ F.residueDegree v = 1 := by
        simpa [NormData.nonsplit] using hv
      by_cases hu : x.1 v - p.1.1 v ∈ F.lowerUnit v
      · obtain ⟨u, hu1, hu2⟩ := F.unitNorm_split v h1.1 h1.2 _ hu
        exact ⟨u, hu2, fun _ _ => hu1⟩
      · obtain ⟨u, hu2⟩ := F.localNorm_split v h1.1 h1.2 (x.1 v - p.1.1 v)
        exact ⟨u, hu2, fun _ h => absurd h hu⟩
  choose y hy using key
  have hyf : y ∈ restricted F.upperUnit := by
    change {v | y v ∉ F.upperUnit v}.Finite
    apply (hfin.union (x - p.1).2).subset
    intro v hv
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    exact hv ((hy v).2 h.1 h.2)
  have hN : F.ideleNorm ⟨y, hyf⟩ = x - p.1 := Subtype.ext (funext fun v => (hy v).1)
  have : x = p.1 + F.ideleNorm ⟨y, hyf⟩ := by rw [hN]; abel
  rw [this]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left p.2)
    (AddSubgroup.mem_sup_right ⟨_, rfl⟩)

theorem nonsplit_inf (G : Type) [Group G] [Nontrivial G] (E : NormData)
    (M : G → E.Intermediate)
    (hM : ∀ g : G, Nonempty ((M g).principal.ClassCokernel ≃ Subgroup.zpowers g)) :
    E.nonsplit.Infinite := by
  intro hfin
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨e⟩ := hM g
  have hfin' : (M g).extension.nonsplit.Finite :=
    (hfin.preimage' (fun v _ => (M g).finite_fiber v)).subset
      (fun v hv => (M g).nonsplit_below v hv)
  have h0 : ∀ c : (M g).principal.ClassCokernel, c = 0 := by
    intro c
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    exact (QuotientAddGroup.eq_zero_iff x).mpr
      (triv _ _ (M g).approximation (M g).open_norm hfin' x)
  have := e.symm.injective ((h0 _).trans (h0 _).symm :
    e.symm ⟨g, Subgroup.mem_zpowers g⟩ = e.symm 1)
  exact hg (congrArg Subtype.val this)

theorem rest (E : NormData) (P : E.Principal) (hP : Finite P.ClassCokernel)
    (hns : E.nonsplit.Infinite) :
    Infinite E.DivisorCokernel ∧ Infinite E.IdeleCokernel ∧
      Infinite P.PrincipalCokernel := by
  classical
  let D : Set E.Place := {v | E.residueDegree v ≠ 1}
  have hD : D.Infinite := by
    intro h
    apply hns
    apply (E.ramified_finite.union h).subset
    intro v hv
    exact hv
  haveI : Infinite D := hD.to_subtype
  have deg : ∀ v ∈ D, ∀ k : ℤ, (E.residueDegree v : ℤ) * k ≠ -1 := by
    intro v hv k hk
    have : (E.residueDegree v : ℤ) = 1 :=
      Int.eq_one_of_mul_eq_one_right (by positivity)
        (show (E.residueDegree v : ℤ) * (-k) = 1 by rw [mul_neg, hk, neg_neg])
    exact hv (by exact_mod_cast this)
  let e : E.Place → Divisor E.Place := fun v => ⟨Pi.single v 1, by
    change {u | (Pi.single v (1:ℤ) : E.Place → ℤ) u ∉ (⊥ : AddSubgroup ℤ)}.Finite
    apply (Set.finite_singleton v).subset
    intro u hu
    by_contra h
    have h' : u ≠ v := h
    apply hu
    simp [h', Ne.symm h']⟩
  have hdiv : Function.Injective
      (fun v : D => (QuotientAddGroup.mk (e v.1) : E.DivisorCokernel)) := by
    intro v w hvw
    by_contra hne
    have hne' : v.1 ≠ w.1 := fun h => hne (Subtype.ext h)
    obtain ⟨d, hd⟩ := (QuotientAddGroup.eq).mp hvw
    have h1 : (divisorNorm E.residueDegree d).1 v.1 = (-e v.1 + e w.1).1 v.1 := by rw [hd]
    change (E.residueDegree v.1 : ℤ) * d.1 v.1 =
      -(Pi.single v.1 (1:ℤ) : E.Place → ℤ) v.1 + (Pi.single w.1 (1:ℤ) : E.Place → ℤ) v.1 at h1
    simp [hne', Ne.symm hne'] at h1
    exact deg v.1 v.2 _ h1
  have ht : ∀ v, ∃ t : E.Lower v, E.lowerVal v t = 1 := fun v => E.lowerVal_surjective v 1
  choose t ht using ht
  let a : E.Place → E.LowerIdele := fun v => ⟨Pi.single v (t v), by
    change {u | (Pi.single v (t v) : ∀ u, E.Lower u) u ∉ E.lowerUnit u}.Finite
    apply (Set.finite_singleton v).subset
    intro u hu
    by_contra h
    have h' : u ≠ v := h
    apply hu
    simp [h', Ne.symm h']⟩
  have hid : ∀ v w : D, -(a v.1) + a w.1 ∈ E.ideleNorm.range → v = w := by
    intro v w hm
    by_contra hne
    have hne' : v.1 ≠ w.1 := fun h => hne (Subtype.ext h)
    obtain ⟨y, hy⟩ := hm
    have h1 : (E.ideleNorm y).1 v.1 = (-(a v.1) + a w.1).1 v.1 := by rw [hy]
    change E.norm v.1 (y.1 v.1) = -(Pi.single v.1 (t v.1) : ∀ u, E.Lower u) v.1 +
      (Pi.single w.1 (t w.1) : ∀ u, E.Lower u) v.1 at h1
    have h2 := congrArg (E.lowerVal v.1) h1
    rw [E.norm_valuation] at h2
    simp [hne', Ne.symm hne', ht] at h2
    exact deg v.1 v.2 _ h2
  have hidele : Function.Injective
      (fun v : D => (QuotientAddGroup.mk (a v.1) : E.IdeleCokernel)) := by
    intro v w hvw
    exact hid v w ((QuotientAddGroup.eq).mp hvw)
  refine ⟨Infinite.of_injective _ hdiv, Infinite.of_injective _ hidele, ?_⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber
    (fun v : D => (QuotientAddGroup.mk (a v.1) : P.ClassCokernel))
  let F := (fun v : D => (QuotientAddGroup.mk (a v.1) : P.ClassCokernel)) ⁻¹' {c}
  haveI : Infinite F := hc
  obtain ⟨v0⟩ : Nonempty F := inferInstance
  have hsup : ∀ v : F, -(a v0.1.1) + a v.1.1 ∈ P.lower ⊔ E.ideleNorm.range := by
    intro v
    have e0 : (QuotientAddGroup.mk (a v0.1.1) : P.ClassCokernel) = c := v0.2
    have e1 : (QuotientAddGroup.mk (a v.1.1) : P.ClassCokernel) = c := v.2
    exact QuotientAddGroup.eq.mp (e0.trans e1.symm)
  have hs := fun v => AddSubgroup.mem_sup.mp (hsup v)
  choose p hp n hn hpn using hs
  refine Infinite.of_injective
    (fun v : F => (QuotientAddGroup.mk (⟨p v, hp v⟩ : P.lower) : P.PrincipalCokernel)) ?_
  intro v w hvw
  obtain ⟨u, hu⟩ := QuotientAddGroup.eq.mp hvw
  have hu' : E.ideleNorm u.1 = -(p v) + p w := congrArg Subtype.val hu
  have hmem : -(a v.1.1) + a w.1.1 ∈ E.ideleNorm.range := by
    have e2 : -(a v.1.1) + a w.1.1 = E.ideleNorm u.1 + (n w - n v) := by
      rw [hu']
      calc -(a v.1.1) + a w.1.1
          = (-(a v0.1.1) + a w.1.1) - (-(a v0.1.1) + a v.1.1) := by abel
        _ = _ := by rw [← hpn v, ← hpn w]; abel
    rw [e2]
    exact AddSubgroup.add_mem _ ⟨u.1, rfl⟩ (AddSubgroup.sub_mem _ (hn w) (hn v))
  exact Subtype.ext (hid _ _ hmem)

end OMA.P_mo_507309

theorem OMA.solution : type_of% @OMA.S_mo_507309.main := by
  intro G _ _ _ E P M hP hM
  have h := OMA.P_mo_507309.nonsplit_inf G E M hM
  exact ⟨h, OMA.P_mo_507309.rest E P hP h⟩
