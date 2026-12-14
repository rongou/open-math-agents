import OMAReductions.R_mo_232254_R1

namespace MO232254
open scoped BigOperators
open OMA.S_mo_232254

section BasicTransfer

/-- Irreducibility predicate for a complex representation on an arbitrary vector space. -/
def IsIrred {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Prop :=
  ∀ W : Submodule ℂ V, (∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

lemma hasDegree_of_equiv_rep {G : Type} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {d : ℕ} (hd : 0 < d) (ρ : Representation ℂ G V) (hirr : IsIrred ρ)
    (e : V ≃ₗ[ℂ] (Fin d → ℂ)) : HasDegree G d := by
  refine ⟨hd, ?_⟩
  let ρ' : Representation ℂ G (Fin d → ℂ) :=
    { toFun := fun g => e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
      map_one' := by
        ext v i
        simp
      map_mul' := fun g₁ g₂ => by
        ext v i
        simp [map_mul] }
  refine ⟨ρ', ?_⟩
  intro W hW
  have hinv : ∀ (g : G) (v : V), v ∈ W.comap e.toLinearMap → ρ g v ∈ W.comap e.toLinearMap := by
    intro g v hv
    change e (ρ g v) ∈ W
    have h1 := hW g (e v) hv
    simpa [ρ'] using h1
  rcases hirr (W.comap e.toLinearMap) hinv with hbot | htop
  · left
    rw [Submodule.eq_bot_iff]
    intro x hx
    have : e.symm x ∈ W.comap e.toLinearMap := by simpa using hx
    rw [hbot] at this
    have hx0 : e.symm x = 0 := this
    have := congrArg e hx0
    simpa using this
  · right
    rw [Submodule.eq_top_iff']
    intro x
    have : e.symm x ∈ W.comap e.toLinearMap := by rw [htop]; trivial
    simpa using this

lemma hasDegree_of_finrank {G : Type} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {d : ℕ} (hd : 0 < d) (ρ : Representation ℂ G V) (hirr : IsIrred ρ)
    (hdim : Module.finrank ℂ V = d) : HasDegree G d := by
  have b : Module.Basis (Fin d) ℂ V :=
    (Module.finBasis ℂ V).reindex (finCongr hdim)
  exact hasDegree_of_equiv_rep hd ρ hirr b.equivFun

lemma hasDegree_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H) {d : ℕ}
    (h : HasDegree G d) : HasDegree H d := by
  rcases h with ⟨hd, ρ, hirr⟩
  refine ⟨hd, ρ.comp e.symm.toMonoidHom, ?_⟩
  intro W hW
  apply hirr W
  intro g v hv
  have := hW (e g) v hv
  simpa using this

lemma hasSylowDegrees_of_mulEquiv {G H : Type} [Group G] [Group H] (e : G ≃* H)
    (h : HasSylowDegrees G) : HasSylowDegrees H := by
  intro p hp hdiv
  have hcard : Nat.card G = Nat.card H := Nat.card_congr e.toEquiv
  rw [← hcard] at hdiv ⊢
  exact hasDegree_of_mulEquiv e (h p hp hdiv)

lemma isIrred_of_mulEquiv {G H : Type*} [Group G] [Group H] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (e : G ≃* H) (ρ : Representation ℂ G V) (h : IsIrred ρ) :
    IsIrred (ρ.comp e.symm.toMonoidHom) := by
  intro W hW
  apply h W
  intro g v hv
  simpa using hW (e g) v hv

/-- Descend a representation of `G` trivial on a normal subgroup `N` to `G ⧸ N`. -/
def quotientRep {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hN : ∀ n ∈ N, ρ n = 1) :
    Representation ℂ (G ⧸ N) V :=
  QuotientGroup.lift N ρ (fun n hn => hN n hn)

lemma quotientRep_mk {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hN : ∀ n ∈ N, ρ n = 1) (g : G) :
    quotientRep N ρ hN (QuotientGroup.mk g) = ρ g := rfl

lemma isIrred_quotientRep {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hN : ∀ n ∈ N, ρ n = 1) (hirr : IsIrred ρ) :
    IsIrred (quotientRep N ρ hN) := by
  intro W hW
  apply hirr W
  intro g v hv
  exact hW (QuotientGroup.mk g) v hv

/-- Restrict a representation to an invariant submodule. -/
def subRep {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (W : Submodule ℂ V)
    (hW : ∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) :
    Representation ℂ G W where
  toFun g := (ρ g).restrict (fun v hv => hW g v hv)
  map_one' := by
    ext ⟨v, hv⟩
    simp
  map_mul' g₁ g₂ := by
    ext ⟨v, hv⟩
    simp [map_mul]

lemma subRep_apply {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (W : Submodule ℂ V)
    (hW : ∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) (g : G) (v : W) :
    (subRep ρ W hW g v : V) = ρ g v := rfl

lemma hasDegree_of_quotient {G : Type} [Group G] (N : Subgroup G) [N.Normal]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {d : ℕ}
    (hd : 0 < d) (ρ : Representation ℂ G V) (hN : ∀ n ∈ N, ρ n = 1)
    (hirr : IsIrred ρ) (hdim : Module.finrank ℂ V = d) :
    HasDegree (G ⧸ N) d :=
  hasDegree_of_finrank hd (quotientRep N ρ hN) (isIrred_quotientRep N ρ hN hirr) hdim

/-- Fixed-point submodule of a representation. -/
def fixedSubmodule {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : Submodule ℂ V where
  carrier := {v : V | ∀ g : G, ρ g v = v}
  add_mem' ha hb g := by rw [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' c x hx g := by rw [map_smul, hx g]

lemma mem_fixedSubmodule {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v : V) :
    v ∈ fixedSubmodule ρ ↔ ∀ g : G, ρ g v = v := Iff.rfl

lemma fixedSubmodule_inv {G : Type*} [Group G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) (v : V) (hv : v ∈ fixedSubmodule ρ) :
    ρ g v ∈ fixedSubmodule ρ := by
  rw [hv g]
  exact hv

end BasicTransfer

section MaschkeAndSchur

variable {G : Type*} [Group G]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Maschke's theorem over `ℂ`: every `G`-invariant submodule has a `G`-invariant complement. -/
lemma maschke_compl [Fintype G] (ρ : Representation ℂ G V) (W : Submodule ℂ V)
    (hW : ∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W) :
    ∃ W' : Submodule ℂ V, IsCompl W W' ∧ ∀ (g : G) (v : V), v ∈ W' → ρ g v ∈ W' := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  let π₀ : V →ₗ[ℂ] W := W.projectionOnto U hU
  let π : V →ₗ[ℂ] V :=
    ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, (ρ g).comp ((W.subtype.comp π₀).comp (ρ g⁻¹))
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hπ_mem : ∀ v : V, π v ∈ W := by
    intro v
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro g _
    exact hW g _ (π₀ (ρ g⁻¹ v)).2
  have hπ_fix : ∀ w ∈ W, π w = w := by
    intro w hw
    have hterm : ∀ g : G, ρ g (W.subtype (π₀ (ρ g⁻¹ w))) = w := by
      intro g
      have hgw : ρ g⁻¹ w ∈ W := hW g⁻¹ w hw
      have hproj : π₀ (ρ g⁻¹ w) = ⟨ρ g⁻¹ w, hgw⟩ :=
        Submodule.projectionOnto_apply_left hU ⟨ρ g⁻¹ w, hgw⟩
      rw [hproj]
      change ρ g (ρ g⁻¹ w) = w
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, hterm,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, inv_mul_cancel₀ hGne, one_smul]
  have hπ_comm : ∀ (g : G) (v : V), π (ρ g v) = ρ g (π v) := by
    intro g v
    simp only [π, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
      map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun h => ?_)
    change ρ h (W.subtype (π₀ (ρ h⁻¹ (ρ g v)))) =
      ρ g (ρ (g⁻¹ * h) (W.subtype (π₀ (ρ (g⁻¹ * h)⁻¹ v))))
    have h1 : ρ h⁻¹ (ρ g v) = ρ (g⁻¹ * h)⁻¹ v := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
    have h2 : ρ g (ρ (g⁻¹ * h) (W.subtype (π₀ (ρ (g⁻¹ * h)⁻¹ v)))) =
        ρ h (W.subtype (π₀ (ρ (g⁻¹ * h)⁻¹ v))) := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    rw [h1, h2]
  refine ⟨LinearMap.ker π, ?_, ?_⟩
  · rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v ⟨hvW, hvK⟩
      have h1 : π v = 0 := hvK
      rw [hπ_fix v hvW] at h1
      exact h1
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      have hv1 : π v ∈ W := hπ_mem v
      have hv2 : v - π v ∈ LinearMap.ker π := by
        rw [LinearMap.mem_ker, map_sub, hπ_fix (π v) hv1, sub_self]
      have hsum : π v + (v - π v) = v := by abel
      rw [← hsum]
      exact Submodule.add_mem_sup hv1 hv2
  · intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    rw [hπ_comm g v, hv, map_zero]

/-- Every nonzero finite-dimensional `G`-invariant submodule contains an irreducible
    `G`-invariant submodule. -/
lemma exists_irred_sub [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (U : Submodule ℂ V) (hU : ∀ (g : G) (v : V), v ∈ U → ρ g v ∈ U) (hne : U ≠ ⊥) :
    ∃ (W : Submodule ℂ V) (hW : ∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W),
      W ≤ U ∧ W ≠ ⊥ ∧ IsIrred (subRep ρ W hW) := by
  classical
  revert hU hne
  induction hn : Module.finrank ℂ U using Nat.strong_induction_on generalizing U with
  | _ n ih =>
    intro hU hne
    by_cases hirr : IsIrred (subRep ρ U hU)
    · exact ⟨U, hU, le_rfl, hne, hirr⟩
    · unfold IsIrred at hirr
      push Not at hirr
      rcases hirr with ⟨W₀, hW₀inv, hW₀bot, hW₀top⟩
      let W : Submodule ℂ V := W₀.map U.subtype
      have hWU : W ≤ U := Submodule.map_subtype_le U W₀
      have hWne : W ≠ ⊥ := by
        intro hbot
        apply hW₀bot
        rw [Submodule.eq_bot_iff]
        intro x hx
        have hx' : (x : V) ∈ W := Submodule.mem_map_of_mem hx
        rw [hbot] at hx'
        exact Subtype.ext hx'
      have hWlt : Module.finrank ℂ W < n := by
        rw [← hn]
        have hlt_sub : W₀ < ⊤ := lt_top_iff_ne_top.mpr hW₀top
        have hfr1 : Module.finrank ℂ W = Module.finrank ℂ W₀ :=
          LinearEquiv.finrank_eq (Submodule.equivMapOfInjective U.subtype U.injective_subtype W₀).symm
        rw [hfr1]
        have hfr2 := Submodule.finrank_lt_finrank_of_lt hlt_sub
        simpa [finrank_top] using hfr2
      have hWinv : ∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W := by
        intro g v hv
        rcases Submodule.mem_map.mp hv with ⟨x, hx, rfl⟩
        exact Submodule.mem_map.mpr ⟨subRep ρ U hU g x, hW₀inv g x hx, rfl⟩
      rcases ih (Module.finrank ℂ W) hWlt W rfl hWinv hWne with ⟨W', hW'inv, hW'W, hW'ne, hW'irr⟩
      exact ⟨W', hW'inv, hW'W.trans hWU, hW'ne, hW'irr⟩

/-- If `ρ` is nontrivial on a finite-dimensional space `V`, then `V` contains a nontrivial
    irreducible `G`-invariant submodule. -/
lemma exists_nontrivial_irred_sub [Fintype G] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
    (hnontriv : ∃ g : G, ρ g ≠ 1) :
    ∃ (W : Submodule ℂ V) (hW : ∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W),
      W ≠ ⊥ ∧ IsIrred (subRep ρ W hW) ∧ ∃ g : G, subRep ρ W hW g ≠ 1 := by
  obtain ⟨U, hUcompl, hUinv⟩ := maschke_compl ρ (fixedSubmodule ρ) (fixedSubmodule_inv ρ)
  have hUne : U ≠ ⊥ := by
    intro hbot
    rcases hnontriv with ⟨g, hg⟩
    apply hg
    ext v
    have htop : fixedSubmodule ρ = ⊤ := by
      have := hUcompl.sup_eq_top
      rwa [hbot, sup_bot_eq] at this
    have hv : v ∈ fixedSubmodule ρ := by rw [htop]; trivial
    exact hv g
  obtain ⟨W, hW, hWU, hWne, hWirr⟩ := exists_irred_sub ρ U hUinv hUne
  refine ⟨W, hW, hWne, hWirr, ?_⟩
  by_contra htriv
  push Not at htriv
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hwFix : w ∈ fixedSubmodule ρ := by
    intro g
    have := congrArg (fun f : W →ₗ[ℂ] W => (f ⟨w, hwW⟩ : V)) (htriv g)
    simpa [subRep] using this
  have hwU : w ∈ U := hWU hwW
  have : w ∈ fixedSubmodule ρ ⊓ U := ⟨hwFix, hwU⟩
  rw [hUcompl.inf_eq_bot] at this
  exact hw0 this

/-- Schur's lemma over `ℂ`: every `G`-equivariant endomorphism of a finite-dimensional
    irreducible representation is a scalar multiple of the identity. -/
lemma schur_eq_smul [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (hirr : IsIrred ρ)
    (f : V →ₗ[ℂ] V) (hf : ∀ g : G, (ρ g).comp f = f.comp (ρ g)) :
    ∃ c : ℂ, f = c • LinearMap.id := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  let K : Submodule ℂ V := LinearMap.ker (f - c • LinearMap.id)
  have hKinv : ∀ (g : G) (v : V), v ∈ K → ρ g v ∈ K := by
    intro g v hv
    rw [LinearMap.mem_ker] at hv ⊢
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
    have hfg : f (ρ g v) = ρ g (f v) := by
      have := congrArg (fun T : V →ₗ[ℂ] V => T v) (hf g)
      simpa using this.symm
    rw [hfg, ← map_smul, ← map_sub, hv, map_zero]
  have hKne : K ≠ ⊥ := by
    have heig : Module.End.eigenspace f c ≠ ⊥ := hc
    have hkeq : Module.End.eigenspace f c = K := by
      ext v
      simp [K, LinearMap.mem_ker, sub_eq_zero]
    rwa [← hkeq]
  rcases hirr K hKinv with hbot | htop
  · exact absurd hbot hKne
  · refine ⟨c, ?_⟩
    ext v
    have hv : v ∈ K := by rw [htop]; trivial
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv
    simpa using hv

end MaschkeAndSchur

section TraceAndOrthogonality

variable {G : Type*} [Group G] [Fintype G]
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Trace of an idempotent linear endomorphism on a finite-dimensional space equals the
    dimension of its range. -/
lemma trace_idempotent [FiniteDimensional ℂ V] (P : V →ₗ[ℂ] V) (hP : P.comp P = P) :
    LinearMap.trace ℂ V P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v hv
      rcases hv with ⟨⟨u, hu⟩, hker⟩
      have h1 : P (P u) = P u := congrArg (fun T : V →ₗ[ℂ] V => T u) hP
      have h2 : P v = 0 := LinearMap.mem_ker.mp hker
      rw [← hu] at h2 ⊢
      rw [h2] at h1
      exact h1.symm
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      have h1 : P v ∈ LinearMap.range P := ⟨v, rfl⟩
      have h2 : v - P v ∈ LinearMap.ker P := by
        rw [LinearMap.mem_ker, map_sub]
        have := congrArg (fun T : V →ₗ[ℂ] V => T v) hP
        simpa using sub_eq_zero.mpr this.symm
      have : P v + (v - P v) = v := by abel
      rw [← this]
      exact Submodule.add_mem_sup h1 h2
  let bR := Module.finBasis ℂ (LinearMap.range P)
  let bK := Module.finBasis ℂ (LinearMap.ker P)
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let b : Module.Basis (Fin (Module.finrank ℂ (LinearMap.range P)) ⊕
      Fin (Module.finrank ℂ (LinearMap.ker P))) ℂ V :=
    (bR.prod bK).map e
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Fintype.sum_sum_type, Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hleft : ∀ i, b.repr (P (b (Sum.inl i))) (Sum.inl i) = 1 := by
    intro i
    have hbi : b (Sum.inl i) = (bR i : V) := by simp [b, e]
    have hPbi : P (b (Sum.inl i)) = b (Sum.inl i) := by
      rw [hbi]
      rcases (bR i).2 with ⟨u, hu⟩
      rw [← hu]
      exact congrArg (fun T : V →ₗ[ℂ] V => T u) hP
    rw [hPbi, b.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j, b.repr (P (b (Sum.inr j))) (Sum.inr j) = 0 := by
    intro j
    have hbj : b (Sum.inr j) = (bK j : V) := by simp [b, e]
    have hPbj : P (b (Sum.inr j)) = 0 := by
      rw [hbj]
      exact LinearMap.mem_ker.mp (bK j).2
    rw [hPbj, map_zero, Finsupp.zero_apply]
  simp [hleft, hright]

/-- Trace of the conjugation operator `A ↦ T ∘ A ∘ S` on `End_ℂ(V)` is `tr(T) * tr(S)`. -/
lemma trace_conj_end [FiniteDimensional ℂ V] (T S : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ (V →ₗ[ℂ] V)
      { toFun := fun A => T.comp (A.comp S)
        map_add' := fun A B => by ext v; simp
        map_smul' := fun c A => by ext v; simp } =
    LinearMap.trace ℂ V T * LinearMap.trace ℂ V S := by
  let b := Module.finBasis ℂ V
  let n := Module.finrank ℂ V
  let Φ : (V →ₗ[ℂ] V) →ₗ[ℂ] (V →ₗ[ℂ] V) :=
    { toFun := fun A => T.comp (A.comp S)
      map_add' := fun A B => by ext v; simp
      map_smul' := fun c A => by ext v; simp }
  let eMat : (V →ₗ[ℂ] V) ≃ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b b
  let M_T : Matrix (Fin n) (Fin n) ℂ := eMat T
  let M_S : Matrix (Fin n) (Fin n) ℂ := eMat S
  let Ψ : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun A => M_T * A * M_S
      map_add' := fun A B => by simp [mul_add, add_mul]
      map_smul' := fun c A => by simp }
  have hconj : Φ = eMat.symm.conj Ψ := by
    ext A v
    have hEq : Φ A = eMat.symm (Ψ (eMat A)) := by
      apply eMat.injective
      rw [LinearEquiv.apply_symm_apply]
      change LinearMap.toMatrix b b (T.comp (A.comp S)) = M_T * eMat A * M_S
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b, Matrix.mul_assoc]
    exact congrArg (fun f : V →ₗ[ℂ] V => f v) hEq
  have htr : LinearMap.trace ℂ (V →ₗ[ℂ] V) Φ = LinearMap.trace ℂ (Matrix (Fin n) (Fin n) ℂ) Ψ := by
    rw [hconj, LinearMap.trace_conj']
  rw [htr]
  let bm : Module.Basis (Fin n × Fin n) ℂ (Matrix (Fin n) (Fin n) ℂ) :=
    (Pi.basisFun ℂ (Fin n × Fin n)).map
      { toFun := fun f i j => f (i, j)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun M p => M p.1 p.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [LinearMap.trace_eq_matrix_trace ℂ bm, Matrix.trace]
  have hdiag : ∀ p : Fin n × Fin n,
      (LinearMap.toMatrix bm bm Ψ) p p = M_T p.1 p.1 * M_S p.2 p.2 := by
    intro ⟨i, j⟩
    rw [LinearMap.toMatrix_apply]
    have hrepr : ∀ A : Matrix (Fin n) (Fin n) ℂ, bm.repr A (i, j) = A i j := fun _ => rfl
    rw [hrepr]
    change (M_T * bm (i, j) * M_S) i j = M_T i i * M_S j j
    have hbm : ∀ r s : Fin n, bm (i, j) r s = if r = i ∧ s = j then 1 else 0 := by
      intro r s
      simp only [bm, Module.Basis.map_apply, Pi.basisFun_apply]
      change Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ) (r, s) = if r = i ∧ s = j then 1 else 0
      rw [Pi.single_apply]
      simp [Prod.mk.injEq]
    simp only [Matrix.mul_apply, hbm]
    have hinner : ∀ x : Fin n,
        (∑ y : Fin n, M_T i y * (if y = i ∧ x = j then (1 : ℂ) else 0)) =
          if x = j then M_T i i else 0 := by
      intro x
      by_cases hx : x = j
      · subst hx
        rw [if_pos rfl, Finset.sum_eq_single i]
        · simp
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [if_neg hx]
        apply Finset.sum_eq_zero
        intro y _
        simp [hx]
    have houter : (∑ x : Fin n, (∑ y : Fin n, M_T i y * (if y = i ∧ x = j then (1 : ℂ) else 0)) * M_S x j) =
        ∑ x : Fin n, (if x = j then M_T i i else 0) * M_S x j :=
      Finset.sum_congr rfl (fun x _ => by rw [hinner x])
    rw [houter, Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ j) h
  simp only [Matrix.diag_apply, hdiag, Fintype.sum_prod_type]
  rw [← Finset.sum_mul_sum]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b]
  rfl

/-- Averaging projection onto `G`-invariant vectors has trace `finrank (fixedSubmodule ρ)`. -/
lemma sum_trace_eq_card_mul_finrank_fixed [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) :
    ∑ g : G, LinearMap.trace ℂ V (ρ g) =
      (Fintype.card G : ℂ) * (Module.finrank ℂ (fixedSubmodule ρ) : ℂ) := by
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let P : V →ₗ[ℂ] V := ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g
  have hP_fix : ∀ g : G, (ρ g).comp P = P := by
    intro g
    ext v
    simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun h => ?_)
    change ρ g (ρ h v) = ρ (g * h) v
    rw [← Module.End.mul_apply, ← map_mul]
  have hP_idem : P.comp P = P := by
    ext v
    simp only [LinearMap.comp_apply]
    have h1 : P (P v) = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g (P v) := by
      simp only [P, LinearMap.smul_apply, LinearMap.sum_apply]
    rw [h1]
    have hterm : ∀ g : G, ρ g (P v) = P v := fun g =>
      congrArg (fun T : V →ₗ[ℂ] V => T v) (hP_fix g)
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, inv_mul_cancel₀ hGne, one_smul]
  have hrange : LinearMap.range P = fixedSubmodule ρ := by
    ext v
    constructor
    · rintro ⟨u, rfl⟩ g
      exact congrArg (fun T : V →ₗ[ℂ] V => T u) (hP_fix g)
    · intro hv
      refine ⟨v, ?_⟩
      have h1 : P v = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, ρ g v := by simp [P]
      rw [h1]
      have hterm : ∀ g : G, ρ g v = v := hv
      simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [smul_smul, inv_mul_cancel₀ hGne, one_smul]
  have htr : LinearMap.trace ℂ V P = (Module.finrank ℂ (fixedSubmodule ρ) : ℂ) := by
    rw [trace_idempotent P hP_idem, hrange]
  simp only [P, map_smul, map_sum, smul_eq_mul] at htr
  calc ∑ g : G, LinearMap.trace ℂ V (ρ g)
      = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, LinearMap.trace ℂ V (ρ g)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hGne, one_mul]
    _ = (Fintype.card G : ℂ) * (Module.finrank ℂ (fixedSubmodule ρ) : ℂ) := by rw [htr]

/-- For a nontrivial irreducible finite-dimensional representation, `∑_g tr(ρ g) = 0`. -/
lemma sum_trace_eq_zero_of_nontrivial_irred [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (hirr : IsIrred ρ) (hnontriv : ∃ g : G, ρ g ≠ 1) :
    ∑ g : G, LinearMap.trace ℂ V (ρ g) = 0 := by
  have hfix : fixedSubmodule ρ = ⊥ := by
    rcases hirr (fixedSubmodule ρ) (fixedSubmodule_inv ρ) with hbot | htop
    · exact hbot
    · exfalso
      rcases hnontriv with ⟨g, hg⟩
      apply hg
      ext v
      have hv : v ∈ fixedSubmodule ρ := by rw [htop]; trivial
      exact hv g
  rw [sum_trace_eq_card_mul_finrank_fixed, hfix, finrank_bot]
  simp

/-- Character inner product criterion for irreducibility:
    `IsIrred ρ ↔ ∑_g tr(ρ g) * tr(ρ g⁻¹) = |G|` (for nonzero finite-dimensional `V`). -/
lemma isIrred_iff_sum_trace_mul_inv [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) :
    IsIrred ρ ↔
      ∑ g : G, LinearMap.trace ℂ V (ρ g) * LinearMap.trace ℂ V (ρ g⁻¹) =
        (Fintype.card G : ℂ) := by
  let ρEnd : Representation ℂ G (V →ₗ[ℂ] V) :=
    { toFun := fun g =>
        { toFun := fun A => (ρ g).comp (A.comp (ρ g⁻¹))
          map_add' := fun A B => by ext v; simp
          map_smul' := fun c A => by ext v; simp }
      map_one' := by
        ext A v
        simp
      map_mul' := fun g₁ g₂ => by
        ext A v
        change (ρ (g₁ * g₂)) (A ((ρ (g₁ * g₂)⁻¹) v)) =
          (ρ g₁) ((ρ g₂) (A ((ρ g₂⁻¹) ((ρ g₁⁻¹) v))))
        simp [mul_inv_rev, map_mul] }
  have hsum : ∑ g : G, LinearMap.trace ℂ V (ρ g) * LinearMap.trace ℂ V (ρ g⁻¹) =
      (Fintype.card G : ℂ) * (Module.finrank ℂ (fixedSubmodule ρEnd) : ℂ) := by
    rw [← sum_trace_eq_card_mul_finrank_fixed ρEnd]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    exact (trace_conj_end (ρ g) (ρ g⁻¹)).symm
  have hGne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hmemEnd : ∀ A : V →ₗ[ℂ] V, A ∈ fixedSubmodule ρEnd ↔
      ∀ g : G, (ρ g).comp A = A.comp (ρ g) := by
    intro A
    constructor
    · intro hA g
      have h1 : (ρ g).comp (A.comp (ρ g⁻¹)) = A := hA g
      ext v
      have h2 := congrArg (fun T : V →ₗ[ℂ] V => T (ρ g v)) h1
      simp only [LinearMap.comp_apply] at h2 ⊢
      have hcancel : ρ g⁻¹ (ρ g v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      rwa [hcancel] at h2
    · intro hA g
      ext v
      change ρ g (A (ρ g⁻¹ v)) = A v
      have h2 := congrArg (fun T : V →ₗ[ℂ] V => T (ρ g⁻¹ v)) (hA g)
      simp only [LinearMap.comp_apply] at h2
      rw [h2]
      have hcancel : ρ g (ρ g⁻¹ v) = v := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [hcancel]
  constructor
  · intro hirr
    have hfr : Module.finrank ℂ (fixedSubmodule ρEnd) = 1 := by
      have hspan : fixedSubmodule ρEnd = Submodule.span ℂ ({LinearMap.id} : Set (V →ₗ[ℂ] V)) := by
        ext A
        rw [hmemEnd, Submodule.mem_span_singleton]
        constructor
        · intro hA
          obtain ⟨c, rfl⟩ := schur_eq_smul ρ hirr A hA
          exact ⟨c, rfl⟩
        · rintro ⟨c, rfl⟩ g
          ext v
          simp
      rw [hspan, finrank_span_singleton]
      intro h0
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (congrArg (fun T : V →ₗ[ℂ] V => T v) h0)
    rw [hsum, hfr]
    simp
  · intro heq
    rw [hsum] at heq
    have hfr1 : (Module.finrank ℂ (fixedSubmodule ρEnd) : ℂ) = 1 := by
      apply mul_left_cancel₀ hGne
      simpa using heq
    have hfr : Module.finrank ℂ (fixedSubmodule ρEnd) = 1 := by exact_mod_cast hfr1
    intro W hW
    by_contra hred
    push Not at hred
    rcases hred with ⟨hWbot, hWtop⟩
    obtain ⟨W', hWcompl, hW'inv⟩ := maschke_compl ρ W hW
    let πW : V →ₗ[ℂ] W := W.projectionOnto W' hWcompl
    let P : V →ₗ[ℂ] V := W.subtype.comp πW
    have hP_left : ∀ w : V, w ∈ W → P w = w := fun w hw => by
      change (πW w : V) = w
      rw [Submodule.projectionOnto_apply_left hWcompl ⟨w, hw⟩]
    have hP_right : ∀ w' : V, w' ∈ W' → P w' = 0 := fun w' hw' => by
      change (πW w' : V) = 0
      rw [Submodule.projectionOnto_apply_right hWcompl ⟨w', hw'⟩]
      rfl
    have hP_sub : ∀ v : V, v - P v ∈ W' := by
      intro v
      have hv : v ∈ W ⊔ W' := by rw [hWcompl.sup_eq_top]; trivial
      rcases Submodule.mem_sup.mp hv with ⟨w, hwW, w', hw'W', rfl⟩
      have : P (w + w') = w := by rw [map_add, hP_left w hwW, hP_right w' hw'W', add_zero]
      rw [this, add_sub_cancel_left]
      exact hw'W'
    have hP_end : P ∈ fixedSubmodule ρEnd := by
      rw [hmemEnd]
      intro g
      ext v
      have hdecomp : v = P v + (v - P v) := by abel
      have hv1 : P v ∈ W := (πW v).2
      have hv2 : v - P v ∈ W' := hP_sub v
      have h1 : P (ρ g (P v)) = ρ g (P v) := hP_left _ (hW g _ hv1)
      have h2 : P (ρ g (v - P v)) = 0 := hP_right _ (hW'inv g _ hv2)
      calc (ρ g) (P v) = P (ρ g (P v)) + P (ρ g (v - P v)) := by rw [h1, h2, add_zero]
        _ = P (ρ g (P v + (v - P v))) := by rw [← map_add, ← map_add]
        _ = P (ρ g v) := by rw [← hdecomp]
    have hid_end : (LinearMap.id : V →ₗ[ℂ] V) ∈ fixedSubmodule ρEnd := by
      rw [hmemEnd]
      intro g; ext v; simp
    have hind : LinearIndependent ℂ ![ (⟨LinearMap.id, hid_end⟩ : fixedSubmodule ρEnd),
        ⟨P, hP_end⟩ ] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hcV : c 0 • (LinearMap.id : V →ₗ[ℂ] V) + c 1 • P = 0 := by
        have := congrArg Subtype.val hc
        simpa [Fin.sum_univ_two] using this
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
      have hW'ne : W' ≠ ⊥ := by
        intro hbot
        apply hWtop
        have := hWcompl.sup_eq_top
        rwa [hbot, sup_bot_eq] at this
      obtain ⟨w', hw'W', hw'0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'ne
      have h0 : c 0 • w' = 0 := by
        have := congrArg (fun T : V →ₗ[ℂ] V => T w') hcV
        simpa [hP_right w' hw'W'] using this
      have hc0 : c 0 = 0 := (smul_eq_zero.mp h0).resolve_right hw'0
      have h1 : c 1 • w = 0 := by
        have := congrArg (fun T : V →ₗ[ℂ] V => T w) hcV
        simpa [hc0, hP_left w hwW] using this
      have hc1 : c 1 = 0 := (smul_eq_zero.mp h1).resolve_right hw0
      intro i
      fin_cases i
      · exact hc0
      · exact hc1
    have h2le : 2 ≤ Module.finrank ℂ (fixedSubmodule ρEnd) := by
      have := hind.fintype_card_le_finrank
      simpa using this
    omega

end TraceAndOrthogonality

section TwoTransitive

/-- Permutation representation of `G` on `α → ℂ`. -/
def permRep (G α : Type*) [Group G] [MulAction G α] : Representation ℂ G (α → ℂ) where
  toFun g :=
    { toFun := fun v a => v (g⁻¹ • a)
      map_add' := fun u v => by ext a; rfl
      map_smul' := fun c v => by ext a; rfl }
  map_one' := by ext v a; simp
  map_mul' g₁ g₂ := by ext v a; simp [mul_inv_rev, mul_smul]

/-- Standard hyperplane `{v : α → ℂ | ∑ a, v a = 0}`. -/
def stdHyperplane (α : Type*) [Fintype α] : Submodule ℂ (α → ℂ) where
  carrier := {v : α → ℂ | ∑ a : α, v a = 0}
  add_mem' := fun {u v} hu hv => by
    show ∑ a : α, (u a + v a) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  zero_mem' := by simp
  smul_mem' := fun c {v} hv => by
    show ∑ a : α, c * v a = 0
    rw [← Finset.mul_sum, hv, mul_zero]

lemma stdHyperplane_inv {G α : Type*} [Group G] [Fintype α] [MulAction G α]
    (g : G) (v : α → ℂ) (hv : v ∈ stdHyperplane α) :
    permRep G α g v ∈ stdHyperplane α := by
  change ∑ a : α, v (g⁻¹ • a) = 0
  have heq : ∑ a : α, v (g⁻¹ • a) = ∑ a : α, v a :=
    Fintype.sum_equiv (MulAction.toPerm g⁻¹) (fun a => v (g⁻¹ • a)) v (fun _ => rfl)
  rw [heq]
  exact hv

/-- Standard representation of `G` on `stdHyperplane α`. -/
def stdRep (G α : Type*) [Group G] [Fintype α] [MulAction G α] :
    Representation ℂ G (stdHyperplane α) :=
  subRep (permRep G α) (stdHyperplane α) stdHyperplane_inv

lemma finrank_stdHyperplane {α : Type*} [Fintype α] [DecidableEq α] (hα : 1 ≤ Fintype.card α) :
    Module.finrank ℂ (stdHyperplane α) = Fintype.card α - 1 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  let f : (α → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ a : α, v a
      map_add' := fun u v => by simp [Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [← Finset.mul_sum] }
  have hker : LinearMap.ker f = stdHyperplane α := rfl
  have hsurj : LinearMap.range f = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro c
    obtain ⟨a₀⟩ := ‹Nonempty α›
    refine ⟨Pi.single a₀ c, ?_⟩
    simp [f]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hsurj, finrank_top, Module.finrank_self, hker, Module.finrank_pi_fintype] at hrn
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hrn
  omega

lemma trace_permRep {G α : Type*} [Group G] [Fintype α] [DecidableEq α] [MulAction G α] (g : G) :
    LinearMap.trace ℂ (α → ℂ) (permRep G α g) =
      ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) := by
  let b := Pi.basisFun ℂ α
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
  have hterm : ∀ a : α, b.repr (permRep G α g (b a)) a = if g • a = a then 1 else 0 := by
    intro a
    simp only [b, Pi.basisFun_repr, Pi.basisFun_apply]
    change Pi.single (M := fun _ => ℂ) a (1 : ℂ) (g⁻¹ • a) = if g • a = a then 1 else 0
    by_cases h : g • a = a
    · have h' : g⁻¹ • a = a := inv_smul_eq_iff.mpr h.symm
      rw [h', Pi.single_eq_same, if_pos h]
    · have h' : g⁻¹ • a ≠ a := by
        intro heq
        exact h (inv_smul_eq_iff.mp heq).symm
      rw [Pi.single_eq_of_ne h', if_neg h]
  simp only [hterm, Finset.sum_boole]

lemma trace_stdRep {G α : Type*} [Group G] [Fintype α] [DecidableEq α] [MulAction G α]
    (hα : 1 ≤ Fintype.card α) (g : G) :
    LinearMap.trace ℂ (stdHyperplane α) (stdRep G α g) =
      ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) - 1 := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  have hcard : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast (show 0 < Fintype.card α by omega).ne'
  let constSub : Submodule ℂ (α → ℂ) := Submodule.span ℂ ({fun _ : α => (1 : ℂ)} : Set (α → ℂ))
  have hcompl : IsCompl (stdHyperplane α) constSub := by
    rw [isCompl_iff]
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]
      intro v ⟨hv1, hv2⟩
      have hv2' : v ∈ Submodule.span ℂ ({fun _ : α => (1 : ℂ)} : Set (α → ℂ)) := hv2
      rw [Submodule.mem_span_singleton] at hv2'
      rcases hv2' with ⟨c, rfl⟩
      have hsum : ∑ _ : α, c = 0 := by simpa [stdHyperplane] using hv1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      have hc : c = 0 := (mul_eq_zero.mp hsum).resolve_left hcard
      ext a; simp [hc]
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro v
      let c : ℂ := (Fintype.card α : ℂ)⁻¹ * ∑ a : α, v a
      have h1 : (fun a => v a - c) ∈ stdHyperplane α := by
        change ∑ a : α, (v a - c) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp [c]
      have h2 : (fun _ : α => c) ∈ constSub := by
        change (fun _ : α => c) ∈ Submodule.span ℂ ({fun _ : α => (1 : ℂ)} : Set (α → ℂ))
        rw [Submodule.mem_span_singleton]
        exact ⟨c, by ext a; simp⟩
      have hsum : (fun a => v a - c) + (fun _ => c) = v := by ext a; change (v a - c) + c = v a; ring
      rw [← hsum]
      exact Submodule.add_mem_sup h1 h2
  let e := Submodule.prodEquivOfIsCompl (stdHyperplane α) constSub hcompl
  have hconst_inv : ∀ (h : G) (v : α → ℂ), v ∈ constSub → permRep G α h v ∈ constSub := by
    intro h v hv
    change v ∈ Submodule.span ℂ ({fun _ : α => (1 : ℂ)} : Set (α → ℂ)) at hv
    rw [Submodule.mem_span_singleton] at hv
    rcases hv with ⟨c, rfl⟩
    change _ ∈ Submodule.span ℂ ({fun _ : α => (1 : ℂ)} : Set (α → ℂ))
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by ext a; simp [permRep]⟩
  let b1 := Module.finBasis ℂ (stdHyperplane α)
  let b2 := Module.finBasis ℂ constSub
  let b := (b1.prod b2).map e
  have htr : LinearMap.trace ℂ (α → ℂ) (permRep G α g) =
      LinearMap.trace ℂ (stdHyperplane α) (stdRep G α g) +
        LinearMap.trace ℂ constSub (subRep (permRep G α) constSub hconst_inv g) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.trace_eq_matrix_trace ℂ b1,
      LinearMap.trace_eq_matrix_trace ℂ b2, Matrix.trace, Matrix.trace, Matrix.trace]
    simp only [Fintype.sum_sum_type, Matrix.diag_apply, LinearMap.toMatrix_apply]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      have hbi : b (Sum.inl i) = (b1 i : α → ℂ) := by simp [b, e]
      have hact : permRep G α g (b (Sum.inl i)) = (stdRep G α g (b1 i) : α → ℂ) := by
        rw [hbi]; rfl
      rw [hact]
      have hrepr : b.repr ((stdRep G α g (b1 i) : α → ℂ)) (Sum.inl i) =
          b1.repr (stdRep G α g (b1 i)) i := by
        have : (stdRep G α g (b1 i) : α → ℂ) = e (stdRep G α g (b1 i), 0) := by simp [e]
        rw [this]
        simp [b]
      exact hrepr
    · refine Finset.sum_congr rfl (fun j _ => ?_)
      have hbj : b (Sum.inr j) = (b2 j : α → ℂ) := by simp [b, e]
      have hact : permRep G α g (b (Sum.inr j)) =
          (subRep (permRep G α) constSub hconst_inv g (b2 j) : α → ℂ) := by
        rw [hbj]; rfl
      rw [hact]
      have hrepr : b.repr ((subRep (permRep G α) constSub hconst_inv g (b2 j) : α → ℂ)) (Sum.inr j) =
          b2.repr (subRep (permRep G α) constSub hconst_inv g (b2 j)) j := by
        have : (subRep (permRep G α) constSub hconst_inv g (b2 j) : α → ℂ) =
            e (0, subRep (permRep G α) constSub hconst_inv g (b2 j)) := by simp [e]
        rw [this]
        simp [b]
      exact hrepr
  have hconst_tr : LinearMap.trace ℂ constSub (subRep (permRep G α) constSub hconst_inv g) = 1 := by
    have hid : subRep (permRep G α) constSub hconst_inv g = LinearMap.id := by
      ext ⟨v, hv⟩
      change v ∈ Submodule.span ℂ ({fun _ : α => (1 : ℂ)} : Set (α → ℂ)) at hv
      rw [Submodule.mem_span_singleton] at hv
      rcases hv with ⟨c, rfl⟩
      simp [subRep, permRep]
    rw [hid, LinearMap.trace_id]
    have hfr : Module.finrank ℂ constSub = 1 := by
      rw [finrank_span_singleton]
      intro h0
      obtain ⟨a₀⟩ := ‹Nonempty α›
      have := congrFun h0 a₀
      norm_num at this
    rw [hfr]
    simp
  rw [trace_permRep, hconst_tr] at htr
  linear_combination -htr

/-- If `G` acts 2-transitively on finite `α` (`2 ≤ |α|`), then `stdRep G α` is irreducible. -/
lemma isIrred_stdRep_of_two_transitive {G α : Type*} [Group G] [Fintype G]
    [Fintype α] [DecidableEq α] [MulAction G α] (hα : 2 ≤ Fintype.card α)
    (h2t : ∀ a₁ a₂ b₁ b₂ : α, a₁ ≠ a₂ → b₁ ≠ b₂ → ∃ g : G, g • a₁ = b₁ ∧ g • a₂ = b₂) :
    IsIrred (stdRep G α) := by
  have : Nontrivial (stdHyperplane α) := by
    rw [← Module.finrank_pos_iff (R := ℂ)]
    rw [finrank_stdHyperplane (by omega)]
    omega
  rw [isIrred_iff_sum_trace_mul_inv]
  have htr : ∀ g : G, LinearMap.trace ℂ (stdHyperplane α) (stdRep G α g) =
      ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) - 1 :=
    trace_stdRep (by omega)
  have hfix_inv : ∀ g : G,
      (Finset.univ.filter (fun a : α => g⁻¹ • a = a)).card =
      (Finset.univ.filter (fun a : α => g • a = a)).card := by
    intro g
    congr 1
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => (inv_smul_eq_iff.mp h).symm, fun h => inv_smul_eq_iff.mpr h.symm⟩
  have h1t : ∀ a b : α, ∃ g : G, g • a = b := by
    intro a b
    obtain ⟨a', ha'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) a
    obtain ⟨b', hb'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) b
    obtain ⟨g, hg, _⟩ := h2t a a' b b' ha'.symm hb'.symm
    exact ⟨g, hg⟩
  have hburn1 : ∑ g : G, ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) =
      (Fintype.card G : ℂ) := by
    have hnat : ∑ g : G, (Finset.univ.filter (fun a : α => g • a = a)).card = Fintype.card G := by
      calc ∑ g : G, (Finset.univ.filter (fun a : α => g • a = a)).card
          = ∑ g : G, ∑ a : α, if g • a = a then 1 else 0 := by
              refine Finset.sum_congr rfl (fun g _ => ?_); rw [Finset.card_filter]
        _ = ∑ a : α, ∑ g : G, if g • a = a then 1 else 0 := Finset.sum_comm
        _ = ∑ a : α, (Finset.univ.filter (fun g : G => g • a = a)).card := by
              refine Finset.sum_congr rfl (fun a _ => ?_); rw [Finset.card_filter]
        _ = Fintype.card G := by
            obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
            have hstab_eq : ∀ a : α,
                (Finset.univ.filter (fun g : G => g • a = a)).card =
                (Finset.univ.filter (fun g : G => g • a₀ = a₀)).card := by
              intro a
              obtain ⟨h, hh⟩ := h1t a₀ a
              refine Finset.card_bij (fun g _ => h⁻¹ * g * h) ?_ ?_ ?_
              · intro g hg
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
                rw [mul_smul, mul_smul, hh, hg, ← hh, inv_smul_smul]
              · intro g₁ _ g₂ _ heq
                exact mul_left_cancel (mul_right_cancel heq)
              · intro g hg
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
                refine ⟨h * g * h⁻¹, ?_, by group⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [mul_smul, mul_smul, ← hh, inv_smul_smul, hg]
            have hfiber : ∑ a : α, (Finset.univ.filter (fun g : G => g • a₀ = a)).card =
                Fintype.card G := by
              calc ∑ a : α, (Finset.univ.filter (fun g : G => g • a₀ = a)).card
                  = ∑ a : α, ∑ g : G, if g • a₀ = a then 1 else 0 := by simp
                _ = ∑ g : G, ∑ a : α, if g • a₀ = a then 1 else 0 := Finset.sum_comm
                _ = Fintype.card G := by simp
            have hfib_eq : ∀ a : α,
                (Finset.univ.filter (fun g : G => g • a₀ = a)).card =
                (Finset.univ.filter (fun g : G => g • a₀ = a₀)).card := by
              intro a
              obtain ⟨h, hh⟩ := h1t a₀ a
              refine Finset.card_bij (fun g _ => h⁻¹ * g) ?_ ?_ ?_
              · intro g hg
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
                rw [mul_smul, hg, ← hh, inv_smul_smul]
              · intro g₁ _ g₂ _ heq
                exact mul_left_cancel heq
              · intro g hg
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
                refine ⟨h * g, ?_, by group⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                rw [mul_smul, hg, hh]
            calc ∑ a : α, (Finset.univ.filter (fun g : G => g • a = a)).card
                = ∑ a : α, (Finset.univ.filter (fun g : G => g • a₀ = a₀)).card :=
                    Finset.sum_congr rfl (fun a _ => hstab_eq a)
              _ = ∑ a : α, (Finset.univ.filter (fun g : G => g • a₀ = a)).card :=
                    Finset.sum_congr rfl (fun a _ => (hfib_eq a).symm)
              _ = Fintype.card G := hfiber
    exact_mod_cast hnat
  have hburn2 : ∑ g : G, ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) ^ 2 =
      2 * (Fintype.card G : ℂ) := by
    have hnat : ∑ g : G, (Finset.univ.filter (fun a : α => g • a = a)).card ^ 2 =
        2 * Fintype.card G := by
      have hsq : ∀ g : G, (Finset.univ.filter (fun a : α => g • a = a)).card ^ 2 =
          (Finset.univ.filter (fun a : α => g • a = a)).card +
          (Finset.univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ g • p.1 = p.1 ∧ g • p.2 = p.2)).card := by
        intro g
        have h1 : (Finset.univ.filter (fun a : α => g • a = a)).card ^ 2 =
            (Finset.univ.filter (fun p : α × α => g • p.1 = p.1 ∧ g • p.2 = p.2)).card := by
          rw [sq, ← Finset.card_product]
          congr 1; ext ⟨a, b⟩; simp
        rw [h1]
        let S := Finset.univ.filter (fun p : α × α => g • p.1 = p.1 ∧ g • p.2 = p.2)
        have hpart : S.card = (S.filter (fun p : α × α => p.1 = p.2)).card +
            (S.filter (fun p : α × α => ¬ p.1 = p.2)).card :=
          (Finset.card_filter_add_card_filter_not (fun p : α × α => p.1 = p.2)).symm
        rw [hpart]
        congr 1
        · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
          · intro p hp
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            exact hp.1.1
          · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
            exact Prod.ext heq (h₁.2.symm.trans (heq.trans h₂.2))
          · intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            exact ⟨(a, a), by simp [S, ha], rfl⟩
        · congr 1; ext ⟨a, b⟩; simp [S, and_comm]
      have hdiag : ∑ g : G, (Finset.univ.filter (fun a : α => g • a = a)).card = Fintype.card G := by
        exact_mod_cast hburn1
      have hoff : ∑ g : G, (Finset.univ.filter
          (fun p : α × α => p.1 ≠ p.2 ∧ g • p.1 = p.1 ∧ g • p.2 = p.2)).card = Fintype.card G := by
        let D : Finset (α × α) := Finset.univ.filter (fun p : α × α => p.1 ≠ p.2)
        have hDne : D.Nonempty := by
          obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
          obtain ⟨a₁, ha₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) a₀
          exact ⟨(a₀, a₁), by simp [D, ha₁.symm]⟩
        obtain ⟨p₀, hp₀⟩ := hDne
        have hp₀ne : p₀.1 ≠ p₀.2 := (Finset.mem_filter.mp hp₀).2
        calc ∑ g : G, (Finset.univ.filter
              (fun p : α × α => p.1 ≠ p.2 ∧ g • p.1 = p.1 ∧ g • p.2 = p.2)).card
            = ∑ g : G, ∑ p ∈ D, if g • p.1 = p.1 ∧ g • p.2 = p.2 then 1 else 0 := by
                refine Finset.sum_congr rfl (fun g _ => ?_)
                rw [Finset.card_filter, Finset.sum_filter]
                refine Finset.sum_congr rfl (fun p _ => ?_)
                by_cases h : p.1 ≠ p.2 <;> simp [h]
          _ = ∑ p ∈ D, (Finset.univ.filter (fun g : G => g • p.1 = p.1 ∧ g • p.2 = p.2)).card := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun p _ => by simp)
          _ = ∑ p ∈ D, (Finset.univ.filter (fun g : G => g • p₀.1 = p.1 ∧ g • p₀.2 = p.2)).card := by
                refine Finset.sum_congr rfl (fun p hp => ?_)
                have hpne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
                obtain ⟨h, hh1, hh2⟩ := h2t p₀.1 p₀.2 p.1 p.2 hp₀ne hpne
                refine Finset.card_bij (fun g _ => g * h) ?_ ?_ ?_
                · intro g hg
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
                  rw [mul_smul, mul_smul, hh1, hh2]
                  exact hg
                · intro g₁ _ g₂ _ heq
                  exact mul_right_cancel heq
                · intro g hg
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
                  refine ⟨g * h⁻¹, ?_, by group⟩
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                  rw [mul_smul, mul_smul, ← hh1, ← hh2, inv_smul_smul, inv_smul_smul]
                  exact ⟨hg.1.trans hh1.symm, hg.2.trans hh2.symm⟩
          _ = ∑ g : G, ∑ p ∈ D, if g • p₀.1 = p.1 ∧ g • p₀.2 = p.2 then 1 else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun g _ => ?_)
                rw [Finset.card_filter]
          _ = Fintype.card G := by
                have hinner : ∀ g : G,
                    (∑ p ∈ D, if g • p₀.1 = p.1 ∧ g • p₀.2 = p.2 then 1 else 0) = 1 := by
                  intro g
                  have hmem : (g • p₀.1, g • p₀.2) ∈ D := by
                    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
                    intro heq
                    exact hp₀ne ((MulAction.toPerm g).injective heq)
                  rw [Finset.sum_eq_single (g • p₀.1, g • p₀.2)]
                  · simp
                  · intro p _ hne
                    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
                    intro h1 h2
                    exact hne (Prod.ext h1.symm h2.symm)
                  · intro hnot; exact absurd hmem hnot
                simp [hinner]
      calc ∑ g : G, (Finset.univ.filter (fun a : α => g • a = a)).card ^ 2
          = ∑ g : G, ((Finset.univ.filter (fun a : α => g • a = a)).card +
              (Finset.univ.filter (fun p : α × α => p.1 ≠ p.2 ∧ g • p.1 = p.1 ∧ g • p.2 = p.2)).card) :=
                Finset.sum_congr rfl (fun g _ => hsq g)
        _ = Fintype.card G + Fintype.card G := by rw [Finset.sum_add_distrib, hdiag, hoff]
        _ = 2 * Fintype.card G := by ring
    exact_mod_cast hnat
  calc ∑ g : G, LinearMap.trace ℂ (stdHyperplane α) (stdRep G α g) *
        LinearMap.trace ℂ (stdHyperplane α) (stdRep G α g⁻¹)
      = ∑ g : G, (((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) - 1) ^ 2 := by
          refine Finset.sum_congr rfl (fun g _ => ?_)
          rw [htr g, htr g⁻¹, hfix_inv g, sq]
    _ = ∑ g : G, (((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) ^ 2 -
          2 * ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) + 1) := by
          refine Finset.sum_congr rfl (fun g _ => by ring)
    _ = (∑ g : G, ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ) ^ 2) -
        2 * (∑ g : G, ((Finset.univ.filter (fun a : α => g • a = a)).card : ℂ)) +
        ∑ _ : G, (1 : ℂ) := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
    _ = 2 * (Fintype.card G : ℂ) - 2 * (Fintype.card G : ℂ) + (Fintype.card G : ℂ) := by
          rw [hburn2, hburn1]
          simp
    _ = (Fintype.card G : ℂ) := by ring

lemma hasDegree_of_two_transitive {G : Type} [Group G] [Fintype G]
    {α : Type*} [Fintype α] [DecidableEq α] [MulAction G α]
    (hα : 2 ≤ Fintype.card α)
    (h2t : ∀ a₁ a₂ b₁ b₂ : α, a₁ ≠ a₂ → b₁ ≠ b₂ → ∃ g : G, g • a₁ = b₁ ∧ g • a₂ = b₂) :
    HasDegree G (Fintype.card α - 1) :=
  hasDegree_of_finrank (by omega) (stdRep G α)
    (isIrred_stdRep_of_two_transitive hα h2t) (finrank_stdHyperplane (by omega))

/-- If `G` acts 2-transitively on `α` (`2 ≤ |α|`) and `ρ` is a nontrivial irreducible rep
    with a nonzero vector fixed by `Stab(a₀)`, then `ρ` is isomorphic to `stdRep G α`. -/
lemma equiv_stdRep_of_fixed_pt {G α V : Type*} [Group G] [Fintype G]
    [Fintype α] [DecidableEq α] [MulAction G α]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hα : 2 ≤ Fintype.card α)
    (h2t : ∀ a₁ a₂ b₁ b₂ : α, a₁ ≠ a₂ → b₁ ≠ b₂ → ∃ g : G, g • a₁ = b₁ ∧ g • a₂ = b₂)
    (ρ : Representation ℂ G V) (hirr : IsIrred ρ) (hnontriv : ∃ g : G, ρ g ≠ 1)
    (a₀ : α) (v₀ : V) (hv₀ : v₀ ≠ 0) (hstab : ∀ g : G, g • a₀ = a₀ → ρ g v₀ = v₀) :
    ∃ e : stdHyperplane α ≃ₗ[ℂ] V,
      ∀ (g : G) (x : stdHyperplane α), e (stdRep G α g x) = ρ g (e x) := by
  have h1t : ∀ a : α, ∃ g : G, g • a₀ = a := by
    intro a
    obtain ⟨a', ha'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) a₀
    obtain ⟨b', hb'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) a
    obtain ⟨g, hg, _⟩ := h2t a₀ a' a b' ha'.symm hb'.symm
    exact ⟨g, hg⟩
  let pick : α → G := fun a => Classical.choose (h1t a)
  have hpick : ∀ a : α, pick a • a₀ = a := fun a => Classical.choose_spec (h1t a)
  let w : α → V := fun a => ρ (pick a) v₀
  have hw_eq : ∀ (g : G) (a : α), ρ g (w a) = w (g • a) := by
    intro g a
    have hfix : ((pick (g • a))⁻¹ * (g * pick a)) • a₀ = a₀ := by
      calc ((pick (g • a))⁻¹ * (g * pick a)) • a₀
          = (pick (g • a))⁻¹ • (g • (pick a • a₀)) := by rw [mul_smul, mul_smul]
        _ = (pick (g • a))⁻¹ • (g • a) := by rw [hpick a]
        _ = (pick (g • a))⁻¹ • (pick (g • a) • a₀) := by rw [hpick (g • a)]
        _ = a₀ := inv_smul_smul _ _
    have h1 := hstab _ hfix
    have h2 : ρ (pick (g • a)) (ρ ((pick (g • a))⁻¹ * (g * pick a)) v₀) = ρ (pick (g • a)) v₀ :=
      congrArg (ρ (pick (g • a))) h1
    simp only [w]
    calc ρ g (ρ (pick a) v₀)
        = ρ (g * pick a) v₀ := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (pick (g • a) * ((pick (g • a))⁻¹ * (g * pick a))) v₀ := by group
      _ = ρ (pick (g • a)) (ρ ((pick (g • a))⁻¹ * (g * pick a)) v₀) := by
          rw [map_mul, Module.End.mul_apply]
      _ = ρ (pick (g • a)) v₀ := h2
  let Φ : (α → ℂ) →ₗ[ℂ] V :=
    { toFun := fun f => ∑ a : α, f a • w a
      map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum, smul_smul] }
  have hΦ_eq : ∀ (g : G) (f : α → ℂ), Φ (permRep G α g f) = ρ g (Φ f) := by
    intro g f
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, hw_eq]
    refine Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ (fun a => ?_)
    change f (g⁻¹ • a) • w a = f (g⁻¹ • a) • w (g • (g⁻¹ • a))
    rw [smul_inv_smul]
  have hsum_w : ∑ a : α, w a = 0 := by
    have hfix : (∑ a : α, w a) ∈ fixedSubmodule ρ := by
      intro g
      rw [map_sum]
      refine Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun a => ?_)
      exact hw_eq g a
    rcases hirr (fixedSubmodule ρ) (fixedSubmodule_inv ρ) with hbot | htop
    · rw [hbot] at hfix; exact hfix
    · exfalso
      rcases hnontriv with ⟨g, hg⟩
      apply hg; ext v
      have hv : v ∈ fixedSubmodule ρ := by rw [htop]; trivial
      exact hv g
  let Ψ : stdHyperplane α →ₗ[ℂ] V := Φ.comp (stdHyperplane α).subtype
  have hΨ_eq : ∀ (g : G) (x : stdHyperplane α), Ψ (stdRep G α g x) = ρ g (Ψ x) := fun g x =>
    hΦ_eq g x.1
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have hw_const : ∀ a : α, w a = w a₀ := by
      intro a
      let f : α → ℂ := Pi.single (M := fun _ => ℂ) a (1 : ℂ) - Pi.single (M := fun _ => ℂ) a₀ (1 : ℂ)
      have hf : f ∈ stdHyperplane α := by
        change ∑ x : α, (Pi.single (M := fun _ => ℂ) a (1 : ℂ) x -
          Pi.single (M := fun _ => ℂ) a₀ (1 : ℂ) x) = 0
        rw [Finset.sum_sub_distrib]
        simp
      have hval : Ψ ⟨f, hf⟩ = 0 := congrArg (fun T : stdHyperplane α →ₗ[ℂ] V => T ⟨f, hf⟩) h0
      have hcalc : Ψ ⟨f, hf⟩ = w a - w a₀ := by
        change ∑ x : α, (Pi.single (M := fun _ => ℂ) a (1 : ℂ) x -
          Pi.single (M := fun _ => ℂ) a₀ (1 : ℂ) x) • w x = w a - w a₀
        simp [sub_smul, Finset.sum_sub_distrib, Pi.single_apply]
      rw [hcalc, sub_eq_zero] at hval
      exact hval
    have hw0 : w a₀ = 0 := by
      have h1 : ∑ a : α, w a = (Fintype.card α : ℂ) • w a₀ := by
        calc ∑ a : α, w a = ∑ _ : α, w a₀ := Finset.sum_congr rfl (fun a _ => hw_const a)
          _ = (Fintype.card α : ℂ) • w a₀ := by
              rw [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
      rw [hsum_w] at h1
      have hne : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast (show 0 < Fintype.card α by omega).ne'
      exact (smul_eq_zero.mp h1.symm).resolve_left hne
    have hv0' : v₀ = 0 := by
      have hpick0 : ρ (pick a₀) v₀ = 0 := hw0
      have hfix0 : ρ (pick a₀) v₀ = v₀ := hstab (pick a₀) (hpick a₀)
      rw [hfix0] at hpick0
      exact hpick0
    exact hv₀ hv0'
  have hker_inv : ∀ (g : G) (x : stdHyperplane α), x ∈ LinearMap.ker Ψ → stdRep G α g x ∈ LinearMap.ker Ψ := by
    intro g x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hΨ_eq g x, hx, map_zero]
  have hker_bot : LinearMap.ker Ψ = ⊥ := by
    rcases isIrred_stdRep_of_two_transitive hα h2t (LinearMap.ker Ψ) hker_inv with hbot | htop
    · exact hbot
    · exfalso
      apply hΨ_ne
      ext x
      have hx : x ∈ LinearMap.ker Ψ := by rw [htop]; trivial
      exact hx
  have hran_inv : ∀ (g : G) (v : V), v ∈ LinearMap.range Ψ → ρ g v ∈ LinearMap.range Ψ := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨stdRep G α g x, hΨ_eq g x⟩
  have hran_top : LinearMap.range Ψ = ⊤ := by
    rcases hirr (LinearMap.range Ψ) hran_inv with hbot | htop
    · exfalso
      apply hΨ_ne
      ext x
      have : Ψ x ∈ LinearMap.range Ψ := ⟨x, rfl⟩
      rw [hbot] at this
      exact this
    · exact htop
  refine ⟨LinearEquiv.ofBijective Ψ ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hran_top⟩, ?_⟩
  intro g x
  exact hΨ_eq g x

end TwoTransitive

section FiniteOrderAndAbelian

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a linear endomorphism `T` of finite order `m > 0` (`T ^ m = 1`) on finite-dim `V`,
    explicit Fourier projections decompose `V` into eigenspaces for `ζ^k` (`ζ = e^{2πi/m}`). -/
lemma trace_pow_eq_one_decomp [FiniteDimensional ℂ V] (T : V →ₗ[ℂ] V) {m : ℕ} (hm : 0 < m)
    (hTm : T ^ m = 1) :
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)
    Module.finrank ℂ V = ∑ j : Fin m, Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) ∧
    LinearMap.trace ℂ V T =
      ∑ j : Fin m, (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) * ζ ^ (j : ℕ) ∧
    LinearMap.trace ℂ V (T ^ (m - 1)) = star (LinearMap.trace ℂ V T) := by
  intro ζ
  have : NeZero m := ⟨hm.ne'⟩
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hζm : ζ ^ m = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have : (m : ℂ) * (2 * Real.pi * Complex.I / m) = 2 * Real.pi * Complex.I := by
      field_simp [hmne]
    rw [this, Complex.exp_two_pi_mul_I]
  have hζ_norm : ‖ζ‖ = 1 := by
    have : 2 * Real.pi * Complex.I / (m : ℂ) = ((2 * Real.pi / m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [show ζ = Complex.exp (((2 * Real.pi / m : ℝ) : ℂ) * Complex.I) from congrArg Complex.exp this]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ_ne : ζ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ_norm; norm_num at hζ_norm
  have hζ_star : star ζ = ζ⁻¹ := by
    have hns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ_norm]; norm_num
    have hmul : star ζ * ζ = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, hns]
      norm_num
    exact eq_inv_of_mul_eq_one_left hmul
  have hgeom : ∀ (a : ℤ), (∑ k : Fin m, ζ ^ (a * (k : ℤ))) =
      if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
    intro a
    by_cases hdvd : (m : ℤ) ∣ a
    · rcases hdvd with ⟨q, rfl⟩
      rw [if_pos ⟨q, rfl⟩]
      have hterm : ∀ k : Fin m, ζ ^ ((m : ℤ) * q * (k : ℤ)) = 1 := by
        intro k
        rw [mul_assoc, zpow_mul, zpow_natCast, hζm, one_zpow]
      simp [hterm]
    · rw [if_neg hdvd]
      have hne1 : ζ ^ a ≠ 1 := by
        intro h1
        have hexp : Complex.exp (↑(2 * Real.pi * (a : ℝ) / m) * Complex.I) = 1 := by
          have : ζ ^ a = Complex.exp (↑(2 * Real.pi * (a : ℝ) / m) * Complex.I) := by
            simp only [ζ, ← Complex.exp_int_mul]
            congr 1; push_cast; ring
          rw [← this, h1]
        rw [Complex.exp_eq_one_iff] at hexp
        rcases hexp with ⟨q, hq⟩
        have hqR : (2 * Real.pi * (a : ℝ) / (m : ℝ)) = (q : ℝ) * (2 * Real.pi) := by
          have hIm := congrArg Complex.im hq
          have hL : Complex.im (↑(2 * Real.pi * (a : ℝ) / (m : ℝ)) * Complex.I) =
              2 * Real.pi * (a : ℝ) / (m : ℝ) := by simp
          have hR : Complex.im ((q : ℂ) * (2 * Real.pi * Complex.I)) = (q : ℝ) * (2 * Real.pi) := by
            have : (q : ℂ) * (2 * Real.pi * Complex.I) =
                (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this]; simp
          rw [hL, hR] at hIm
          exact hIm
        have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        have haR : (a : ℝ) = (m : ℝ) * (q : ℝ) := by
          have h2 : (a : ℝ) / (m : ℝ) = (q : ℝ) := by
            apply mul_left_cancel₀ hpi
            linarith [show 2 * Real.pi * ((a : ℝ) / (m : ℝ)) = 2 * Real.pi * (a : ℝ) / (m : ℝ) by ring]
          have h3 := (div_eq_iff hmR).mp h2
          linarith
        have haZ : a = (m : ℤ) * q := by exact_mod_cast haR
        exact hdvd ⟨q, haZ⟩
      have hsum : (∑ k : Fin m, (ζ ^ a) ^ (k : ℕ)) * (ζ ^ a - 1) = (ζ ^ a) ^ m - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun k => (ζ ^ a) ^ k)]
        exact geom_sum_mul (ζ ^ a) m
      have hpow : (ζ ^ a) ^ m = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζm, one_zpow]
      rw [hpow, sub_self] at hsum
      have h0 : ∑ k : Fin m, (ζ ^ a) ^ (k : ℕ) = 0 :=
        (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hne1)
      simpa [← zpow_natCast, ← zpow_mul] using h0
  let P : Fin m → (V →ₗ[ℂ] V) := fun j =>
    ((m : ℂ)⁻¹) • ∑ k : Fin m, (ζ ^ (-((j : ℤ) * (k : ℤ)))) • T ^ (k : ℕ)
  have hP_apply : ∀ (j : Fin m) (v : V),
      P j v = ((m : ℂ)⁻¹) • ∑ k : Fin m, (ζ ^ (-((j : ℤ) * (k : ℤ)))) • (T ^ (k : ℕ)) v := by
    intro j v
    simp [P]
  have hT_pow_mod : ∀ a : ℕ, T ^ a = T ^ (a % m) := by
    intro a
    conv_lhs => rw [← Nat.div_add_mod a m]
    rw [pow_add, pow_mul, hTm, one_pow, one_mul]
  let succFin : Fin m ≃ Fin m :=
    { toFun := fun k => ⟨((k : ℕ) + 1) % m, Nat.mod_lt _ hm⟩
      invFun := fun k => ⟨((k : ℕ) + (m - 1)) % m, Nat.mod_lt _ hm⟩
      left_inv := fun k => by
        ext; dsimp
        have : (((k : ℕ) + 1) % m + (m - 1)) % m = ((k : ℕ) + 1 + (m - 1)) % m := by
          rw [Nat.mod_add_mod]
        rw [this, show (k : ℕ) + 1 + (m - 1) = (k : ℕ) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.2]
      right_inv := fun k => by
        ext; dsimp
        have : (((k : ℕ) + (m - 1)) % m + 1) % m = ((k : ℕ) + (m - 1) + 1) % m := by
          rw [Nat.mod_add_mod]
        rw [this, show (k : ℕ) + (m - 1) + 1 = (k : ℕ) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.2] }
  have hT_comp_P : ∀ j : Fin m, T.comp (P j) = (ζ ^ (j : ℕ)) • P j := by
    intro j
    ext v
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, hP_apply]
    rw [map_smul, map_sum, smul_comm]
    congr 1
    rw [Finset.smul_sum]
    refine Fintype.sum_equiv succFin _ _ (fun k => ?_)
    rw [map_smul, smul_smul]
    have hTk : T ((T ^ (k : ℕ)) v) = (T ^ ((succFin k : ℕ))) v := by
      have h1 : T ((T ^ (k : ℕ)) v) = (T ^ ((k : ℕ) + 1)) v := by
        rw [pow_succ', Module.End.mul_apply]
      rw [h1, hT_pow_mod ((k : ℕ) + 1)]
      rfl
    rw [hTk]
    congr 1
    have hdiv : ((k : ℕ) + 1 : ℤ) = (m : ℤ) * (((k : ℕ) + 1 : ℕ) / m : ℕ) + (((k : ℕ) + 1) % m : ℕ) := by
      exact_mod_cast (Nat.div_add_mod ((k : ℕ) + 1) m).symm
    have hsum : -((j : ℤ) * (k : ℤ)) =
        ((j : ℤ) + -((j : ℤ) * ((succFin k : ℕ) : ℤ))) +
          (m : ℤ) * (-(j : ℤ) * (((k : ℕ) + 1) / m : ℕ)) := by
      change -((j : ℤ) * (k : ℤ)) =
        ((j : ℤ) + -((j : ℤ) * ((((k : ℕ) + 1) % m : ℕ) : ℤ))) +
          (m : ℤ) * (-(j : ℤ) * (((k : ℕ) + 1) / m : ℕ))
      linarith [show (j : ℤ) * (((k : ℕ) + 1 : ℤ) - (((k : ℕ) + 1) % m : ℕ)) =
        (j : ℤ) * ((m : ℤ) * (((k : ℕ) + 1) / m : ℕ)) by rw [hdiv]; ring]
    rw [← zpow_natCast, ← zpow_add₀ hζ_ne, hsum, zpow_add₀ hζ_ne, zpow_mul, zpow_natCast, hζm,
      one_zpow, mul_one]
  have hsumP : ∑ j : Fin m, P j = LinearMap.id := by
    ext v
    simp only [LinearMap.sum_apply, LinearMap.id_apply, hP_apply]
    rw [← Finset.smul_sum, Finset.sum_comm]
    have hinner : ∀ k : Fin m,
        (∑ j : Fin m, (ζ ^ (-((j : ℤ) * (k : ℤ)))) • (T ^ (k : ℕ)) v) =
          (if (k : ℕ) = 0 then (m : ℂ) else 0) • (T ^ (k : ℕ)) v := by
      intro k
      rw [← Finset.sum_smul]
      congr 1
      have h1 : (∑ j : Fin m, ζ ^ (-((j : ℤ) * (k : ℤ)))) =
          ∑ j : Fin m, ζ ^ ((-(k : ℤ)) * (j : ℤ)) :=
        Finset.sum_congr rfl (fun j _ => by ring_nf)
      rw [h1, hgeom (-(k : ℤ))]
      by_cases hk : (k : ℕ) = 0
      · simp [hk]
      · have hndvd : ¬ ((m : ℤ) ∣ -(k : ℤ)) := by
          rw [dvd_neg]
          intro ⟨q, hq⟩
          have hkpos : (0 : ℤ) < (k : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hk
          have hklt : (k : ℤ) < (m : ℤ) := by exact_mod_cast k.2
          have hqpos : 0 < q := by nlinarith
          nlinarith
        simp [hk, hndvd]
    simp only [hinner]
    let k0 : Fin m := ⟨0, hm⟩
    rw [Finset.sum_eq_single k0]
    · simp only [k0, ↓reduceIte, pow_zero, Module.End.one_apply, smul_smul, inv_mul_cancel₀ hmne,
        one_smul]
    · intro k _ hk
      have hkne : (k : ℕ) ≠ 0 := fun h => hk (Fin.ext h)
      simp [hkne]
    · intro h; exact absurd (Finset.mem_univ k0) h
  have hP_eig : ∀ j : Fin m, ∀ v ∈ LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id), P j v = v := by
    intro j v hv
    have hTv : T v = (ζ ^ (j : ℕ)) • v := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hv
      exact hv
    have hTpow : ∀ k : ℕ, (T ^ k) v = (ζ ^ (j : ℕ)) ^ k • v := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply, ih, map_smul, hTv, smul_smul, mul_comm, ← pow_succ']
    rw [hP_apply]
    simp only [hTpow, smul_smul]
    have hterm : ∀ k : Fin m, ζ ^ (-((j : ℤ) * (k : ℤ))) * (ζ ^ (j : ℕ)) ^ (k : ℕ) = 1 := by
      intro k
      rw [← pow_mul, ← zpow_natCast, ← zpow_add₀ hζ_ne]
      have : -((j : ℤ) * (k : ℤ)) + (((j : ℕ) * (k : ℕ) : ℕ) : ℤ) = 0 := by push_cast; ring
      rw [this, zpow_zero]
    simp only [hterm, one_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    rw [smul_smul, inv_mul_cancel₀ hmne, one_smul]
  have hrange : ∀ j : Fin m, LinearMap.range (P j) = LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id) := by
    intro j
    ext v
    constructor
    · rintro ⟨u, rfl⟩
      have h1 := congrArg (fun f : V →ₗ[ℂ] V => f u) (hT_comp_P j)
      simpa [LinearMap.mem_ker, sub_eq_zero] using h1
    · intro hv
      exact ⟨v, hP_eig j v hv⟩
  have hP_idem : ∀ j : Fin m, (P j).comp (P j) = P j := by
    intro j
    ext v
    have hv : P j v ∈ LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id) := by
      rw [← hrange j]; exact ⟨v, rfl⟩
    exact hP_eig j (P j v) hv
  have htrP : ∀ j : Fin m, LinearMap.trace ℂ V (P j) =
      (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) := by
    intro j
    rw [trace_idempotent (P j) (hP_idem j), hrange j]
  have hdim_C : (Module.finrank ℂ V : ℂ) =
      ∑ j : Fin m, (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) := by
    calc (Module.finrank ℂ V : ℂ)
        = LinearMap.trace ℂ V LinearMap.id := by rw [LinearMap.trace_id]
      _ = LinearMap.trace ℂ V (∑ j : Fin m, P j) := by rw [hsumP]
      _ = ∑ j : Fin m, LinearMap.trace ℂ V (P j) := by rw [map_sum]
      _ = ∑ j : Fin m, (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) :=
          Finset.sum_congr rfl (fun j _ => htrP j)
  have hdim : Module.finrank ℂ V =
      ∑ j : Fin m, Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) := by
    exact_mod_cast hdim_C
  have hcomp_sum : ∀ (A : V →ₗ[ℂ] V), A.comp (∑ j : Fin m, P j) = ∑ j : Fin m, A.comp (P j) := by
    intro A; ext v; simp [map_sum]
  have htrT : LinearMap.trace ℂ V T =
      ∑ j : Fin m, (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) *
        ζ ^ (j : ℕ) := by
    calc LinearMap.trace ℂ V T
        = LinearMap.trace ℂ V (T.comp (∑ j : Fin m, P j)) := by rw [hsumP, LinearMap.comp_id]
      _ = LinearMap.trace ℂ V (∑ j : Fin m, T.comp (P j)) := by rw [hcomp_sum]
      _ = ∑ j : Fin m, LinearMap.trace ℂ V ((ζ ^ (j : ℕ)) • P j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl (fun j _ => by rw [hT_comp_P j])
      _ = ∑ j : Fin m, (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) *
            ζ ^ (j : ℕ) := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rw [map_smul, smul_eq_mul, htrP j, mul_comm]
  have hTpow_comp_P : ∀ (r : ℕ) (j : Fin m), (T ^ r).comp (P j) = ((ζ ^ (j : ℕ)) ^ r) • P j := by
    intro r j
    induction r with
    | zero => ext v; simp
    | succ r ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_assoc, ih, LinearMap.comp_smul,
        hT_comp_P j, smul_smul, mul_comm, pow_succ']
  have htrTinv : LinearMap.trace ℂ V (T ^ (m - 1)) = star (LinearMap.trace ℂ V T) := by
    have h1 : LinearMap.trace ℂ V (T ^ (m - 1)) =
        ∑ j : Fin m, (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) *
          (ζ ^ (j : ℕ)) ^ (m - 1) := by
      calc LinearMap.trace ℂ V (T ^ (m - 1))
          = LinearMap.trace ℂ V ((T ^ (m - 1)).comp (∑ j : Fin m, P j)) := by
              rw [hsumP, LinearMap.comp_id]
        _ = LinearMap.trace ℂ V (∑ j : Fin m, (T ^ (m - 1)).comp (P j)) := by
              rw [hcomp_sum]
        _ = ∑ j : Fin m, LinearMap.trace ℂ V (((ζ ^ (j : ℕ)) ^ (m - 1)) • P j) := by
              rw [map_sum]
              refine Finset.sum_congr rfl (fun j _ => by rw [hTpow_comp_P (m - 1) j])
        _ = ∑ j : Fin m, (Module.finrank ℂ (LinearMap.ker (T - (ζ ^ (j : ℕ)) • LinearMap.id)) : ℂ) *
              (ζ ^ (j : ℕ)) ^ (m - 1) := by
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [map_smul, smul_eq_mul, htrP j, mul_comm]
    rw [h1, htrT, star_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [star_mul, mul_comm, Complex.star_def, map_natCast, ← Complex.star_def, star_pow, hζ_star]
    congr 1
    rw [inv_pow]
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, Nat.sub_add_cancel hm, ← pow_mul, mul_comm, pow_mul, hζm, one_pow]
  exact ⟨hdim, htrT, htrTinv⟩

/-- For any finite group representation, `tr(ρ g⁻¹) = star (tr(ρ g))`. -/
lemma trace_inv_eq_star [FiniteDimensional ℂ V] {G : Type*} [Group G] [Fintype G]
    (ρ : Representation ℂ G V) (g : G) :
    LinearMap.trace ℂ V (ρ g⁻¹) = star (LinearMap.trace ℂ V (ρ g)) := by
  let m := orderOf g
  have hm : 0 < m := orderOf_pos g
  have hgm : g ^ m = 1 := pow_orderOf_eq_one g
  have hTm : (ρ g) ^ m = 1 := by rw [← map_pow, hgm, map_one]
  have hinv : g ^ (m - 1) = g⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel hm, hgm]
  have h := (trace_pow_eq_one_decomp (ρ g) hm hTm).2.2
  rw [← map_pow, hinv] at h
  exact h

/-- `tr(ρ g) * tr(ρ g⁻¹) = ‖tr(ρ g)‖^2` as a complex number. -/
lemma trace_mul_inv_eq_norm_sq [FiniteDimensional ℂ V] {G : Type*} [Group G] [Fintype G]
    (ρ : Representation ℂ G V) (g : G) :
    LinearMap.trace ℂ V (ρ g) * LinearMap.trace ℂ V (ρ g⁻¹) =
      ((‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 : ℝ) : ℂ) := by
  rw [trace_inv_eq_star, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real-valued orthogonality inequality: for any `S ⊆ Finset.univ` and irreducible `ρ`,
    `∑ g ∈ S, ‖tr(ρ g)‖^2 ≤ Fintype.card G`. -/
lemma sum_norm_sq_trace_le_card [FiniteDimensional ℂ V] [Nontrivial V]
    {G : Type*} [Group G] [Fintype G] (ρ : Representation ℂ G V) (hirr : IsIrred ρ)
    (S : Finset G) :
    ∑ g ∈ S, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 ≤ (Fintype.card G : ℝ) := by
  have hall : ∑ g : G, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = (Fintype.card G : ℝ) := by
    have hC := (isIrred_iff_sum_trace_mul_inv ρ).mp hirr
    have hC' : ((∑ g : G, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 : ℝ) : ℂ) = (Fintype.card G : ℂ) := by
      rw [Complex.ofReal_sum, ← hC]
      refine Finset.sum_congr rfl (fun g _ => ?_)
      exact (trace_mul_inv_eq_norm_sq ρ g).symm
    exact_mod_cast hC'
  rw [← hall]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => sq_nonneg _)

/-- Weight space of a commutative subgroup `A` acting via `ρ` for a character `χ : A →* ℂ`. -/
def weightSpace {A : Type*} [CommGroup A] (ρ : Representation ℂ A V) (χ : A →* ℂ) :
    Submodule ℂ V where
  carrier := {v : V | ∀ a : A, ρ a v = χ a • v}
  add_mem' ha hb a := by rw [map_add, ha a, hb a, smul_add]
  zero_mem' a := by simp
  smul_mem' c v hv a := by rw [map_smul, hv a, smul_comm]

/-- Weight spaces for distinct characters of an abelian group are linearly independent. -/
lemma finset_weightSpace_sum_eq_zero {A : Type*} [CommGroup A] (ρ : Representation ℂ A V)
    (S : Finset (A →* ℂ)) (v : (A →* ℂ) → V)
    (hv : ∀ χ ∈ S, v χ ∈ weightSpace ρ χ) (hsum : ∑ χ ∈ S, v χ = 0) :
    ∀ χ ∈ S, v χ = 0 := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => intro χ hχ; simp at hχ
  | @insert χ₀ S' hnotmem ih =>
    intro χ hχ
    rw [Finset.sum_insert hnotmem] at hsum
    have hdiff : ∀ a : A, ∑ ψ ∈ S', (ψ a - χ₀ a) • v ψ = 0 := by
      intro a
      have h1 : ρ a (v χ₀ + ∑ ψ ∈ S', v ψ) = 0 := by rw [hsum, map_zero]
      rw [map_add, map_sum, hv χ₀ (Finset.mem_insert_self _ _)] at h1
      have h2 : ∑ ψ ∈ S', ρ a (v ψ) = ∑ ψ ∈ S', ψ a • v ψ :=
        Finset.sum_congr rfl (fun ψ hψ => hv ψ (Finset.mem_insert_of_mem hψ) a)
      rw [h2] at h1
      have h3 : χ₀ a • (v χ₀ + ∑ ψ ∈ S', v ψ) = 0 := by rw [hsum, smul_zero]
      rw [smul_add, Finset.smul_sum] at h3
      have hsub := congrArg₂ (· - ·) h1 h3
      simp only [sub_self, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul] at hsub
      exact hsub
    have hS'zero : ∀ ψ ∈ S', v ψ = 0 := by
      intro ψ hψ
      have hne : ψ ≠ χ₀ := fun heq => hnotmem (heq ▸ hψ)
      have hex : ∃ a : A, ψ a ≠ χ₀ a := by
        by_contra hall
        push Not at hall
        exact hne (MonoidHom.ext hall)
      rcases hex with ⟨a, ha⟩
      have hmem' : ∀ η ∈ S', (η a - χ₀ a) • v η ∈ weightSpace ρ η := fun η hη =>
        Submodule.smul_mem _ _ (hv η (Finset.mem_insert_of_mem hη))
      have h0 := ih (fun η => (η a - χ₀ a) • v η) hmem' (hdiff a) ψ hψ
      exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ha)
    rcases Finset.mem_insert.mp hχ with rfl | hmem
    · have hsumS' : ∑ ψ ∈ S', v ψ = 0 := Finset.sum_eq_zero hS'zero
      rw [hsumS', add_zero] at hsum
      exact hsum
    · exact hS'zero χ hmem

lemma mem_finset_sup_weightSpace {A : Type*} [CommGroup A] (ρ : Representation ℂ A V)
    (T : Finset (A →* ℂ)) (x : V) (hx : x ∈ T.sup (fun ψ => weightSpace ρ ψ)) :
    ∃ f : (A →* ℂ) → V, (∀ ψ ∈ T, f ψ ∈ weightSpace ρ ψ) ∧ ∑ ψ ∈ T, f ψ = x := by
  classical
  induction T using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sup_empty, Submodule.mem_bot] at hx
    exact ⟨fun _ => 0, by simp, by simp [hx]⟩
  | @insert η T' hη ihT =>
    rw [Finset.sup_insert, Submodule.mem_sup] at hx
    rcases hx with ⟨y, hy, z, hz, rfl⟩
    rcases ihT z hz with ⟨f, hf, hsumf⟩
    refine ⟨fun ψ => if ψ = η then y else f ψ, ?_, ?_⟩
    · intro ψ hψ
      rcases Finset.mem_insert.mp hψ with rfl | hmem
      · simp [hy]
      · have hne : ψ ≠ η := fun h => hη (h ▸ hmem)
        simp [hne, hf ψ hmem]
    · rw [Finset.sum_insert hη]
      simp only [↓reduceIte]
      congr 1
      rw [← hsumf]
      refine Finset.sum_congr rfl (fun ψ hψ => ?_)
      have hne : ψ ≠ η := fun h => hη (h ▸ hψ)
      simp [hne]

/-- Sum of dimensions of distinct weight spaces of an abelian group is at most `finrank V`. -/
lemma sum_finrank_weightSpace_le [FiniteDimensional ℂ V] {A : Type*} [CommGroup A]
    (ρ : Representation ℂ A V) (S : Finset (A →* ℂ)) :
    ∑ χ ∈ S, Module.finrank ℂ (weightSpace ρ χ) ≤ Module.finrank ℂ V := by
  classical
  have hsup_eq : ∀ (T : Finset (A →* ℂ)),
      ∑ χ ∈ T, Module.finrank ℂ (weightSpace ρ χ) =
        Module.finrank ℂ (T.sup (fun χ : A →* ℂ => weightSpace ρ χ) : Submodule ℂ V) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sup_empty, finrank_bot]
    | @insert η T' hη ihT =>
      have hdisj : Disjoint (weightSpace ρ η) (T'.sup (fun ψ : A →* ℂ => weightSpace ρ ψ)) := by
        rw [Submodule.disjoint_def]
        intro x hx0 hxS
        rcases mem_finset_sup_weightSpace ρ T' x hxS with ⟨f, hf, hsumf⟩
        let g : (A →* ℂ) → V := fun ψ => if ψ = η then -x else f ψ
        have hgmem : ∀ ψ ∈ insert η T', g ψ ∈ weightSpace ρ ψ := by
          intro ψ hψ
          rcases Finset.mem_insert.mp hψ with rfl | hmem
          · simp [g, Submodule.neg_mem _ hx0]
          · have hne : ψ ≠ η := fun h => hη (h ▸ hmem)
            simp [g, hne, hf ψ hmem]
        have hgsum : ∑ ψ ∈ insert η T', g ψ = 0 := by
          rw [Finset.sum_insert hη]; simp only [g, ↓reduceIte]
          have h1 : ∑ ψ ∈ T', (if ψ = η then -x else f ψ) = ∑ ψ ∈ T', f ψ :=
            Finset.sum_congr rfl (fun ψ hψ => by
              have hne : ψ ≠ η := fun h => hη (h ▸ hψ); simp [hne])
          rw [h1, hsumf, neg_add_cancel]
        have h0 := finset_weightSpace_sum_eq_zero ρ (insert η T') g hgmem hgsum η
          (Finset.mem_insert_self _ _)
        simp only [g, ↓reduceIte, neg_eq_zero] at h0
        exact h0
      rw [Finset.sum_insert hη, ihT, Finset.sup_insert]
      have hadd := Submodule.finrank_sup_add_finrank_inf_eq
        (weightSpace ρ η) (T'.sup (fun ψ : A →* ℂ => weightSpace ρ ψ))
      rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd
      exact hadd.symm
  rw [hsup_eq S]
  exact Submodule.finrank_le _

/-- If a finite abelian group `A` acts nontrivially on finite-dimensional `V`, then there is a
    nontrivial character `χ : A →* ℂ` with `weightSpace ρ χ ≠ ⊥`. -/
lemma exists_nontrivial_weightSpace [FiniteDimensional ℂ V] {A : Type*} [CommGroup A] [Fintype A]
    (ρ : Representation ℂ A V) (hnontriv : ∃ a : A, ρ a ≠ 1) :
    ∃ χ : A →* ℂ, χ ≠ 1 ∧ weightSpace ρ χ ≠ ⊥ := by
  obtain ⟨W, hW, hWne, hWirr, a₀, ha₀⟩ := exists_nontrivial_irred_sub ρ hnontriv
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hWne
  have hscalar : ∀ a : A, ∃ c : ℂ, subRep ρ W hW a = c • LinearMap.id := by
    intro a
    apply schur_eq_smul (subRep ρ W hW) hWirr
    intro b
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_comm]
  let cfun : A → ℂ := fun a => Classical.choose (hscalar a)
  have hcfun : ∀ a : A, subRep ρ W hW a = cfun a • LinearMap.id :=
    fun a => Classical.choose_spec (hscalar a)
  obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
  have hw_act : ∀ a : A, ρ a w = cfun a • w := by
    intro a
    have h1 := congrArg (fun T : W →ₗ[ℂ] W => (T ⟨w, hwW⟩ : V)) (hcfun a)
    simpa [subRep] using h1
  let χ : A →* ℂ :=
    { toFun := cfun
      map_one' := by
        have h1 : cfun 1 • w = (1 : ℂ) • w := by
          have := hw_act 1
          simpa using this.symm
        have h2 : (cfun 1 - 1) • w = 0 := by rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hw0)
      map_mul' := fun a b => by
        have h1 : cfun (a * b) • w = (cfun a * cfun b) • w := by
          calc cfun (a * b) • w = ρ (a * b) w := (hw_act (a * b)).symm
            _ = ρ a (ρ b w) := by rw [map_mul, Module.End.mul_apply]
            _ = ρ a (cfun b • w) := by rw [hw_act b]
            _ = cfun b • (cfun a • w) := by rw [map_smul, hw_act a]
            _ = (cfun a * cfun b) • w := by rw [smul_smul, mul_comm]
        have h2 : (cfun (a * b) - cfun a * cfun b) • w = 0 := by rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right hw0) }
  refine ⟨χ, ?_, ?_⟩
  · intro h1
    apply ha₀
    rw [hcfun a₀]
    have hc1 : cfun a₀ = 1 := congrArg (fun f : A →* ℂ => f a₀) h1
    rw [hc1, one_smul]
    rfl
  · intro hbot
    have hw_mem : w ∈ weightSpace ρ χ := fun a => hw_act a
    rw [hbot] at hw_mem
    exact hw0 hw_mem

end FiniteOrderAndAbelian

end MO232254

namespace MO232254
open scoped BigOperators
open OMA.S_mo_232254

abbrev SL2 (F : Type*) [CommRing F] := Matrix.SpecialLinearGroup (Fin 2) F
abbrev PSL2 (F : Type*) [CommRing F] := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F

section SL2Basics

variable {F : Type*} [Field F]

def uMat (b : F) : SL2 F :=
  ⟨!![1, b; 0, 1], by simp [Matrix.det_fin_two]⟩

def lMat (c : F) : SL2 F :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

def dMat (a : Fˣ) : SL2 F :=
  ⟨!![(a : F), 0; 0, (a⁻¹ : Fˣ)], by simp [Matrix.det_fin_two]⟩

def wMat : SL2 F :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

def negOneSL2 : SL2 F :=
  ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩

def mkSL2 (a b c d : F) (h : a * d - b * c = 1) : SL2 F :=
  ⟨!![a, b; c, d], by simpa [Matrix.det_fin_two] using h⟩

lemma mkSL2_val (a b c d : F) (h : a * d - b * c = 1) :
    (mkSL2 a b c d h : Matrix (Fin 2) (Fin 2) F) = !![a, b; c, d] := rfl

lemma sl2_ext {g₁ g₂ : SL2 F}
    (h00 : (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 = (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0)
    (h01 : (g₁ : Matrix (Fin 2) (Fin 2) F) 0 1 = (g₂ : Matrix (Fin 2) (Fin 2) F) 0 1)
    (h10 : (g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 = (g₂ : Matrix (Fin 2) (Fin 2) F) 1 0)
    (h11 : (g₁ : Matrix (Fin 2) (Fin 2) F) 1 1 = (g₂ : Matrix (Fin 2) (Fin 2) F) 1 1) : g₁ = g₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

lemma sl2_mul_val (g₁ g₂ : SL2 F) :
    ((g₁ * g₂ : SL2 F) : Matrix (Fin 2) (Fin 2) F) =
      (g₁ : Matrix (Fin 2) (Fin 2) F) * (g₂ : Matrix (Fin 2) (Fin 2) F) := rfl

lemma sl2_one_val : ((1 : SL2 F) : Matrix (Fin 2) (Fin 2) F) = 1 := rfl

lemma sl2_det_eq (g : SL2 F) :
    g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h : Matrix.det g.1 = 1 := g.2
  rwa [Matrix.det_fin_two] at h

lemma uMat_zero : uMat (0 : F) = 1 := by
  apply sl2_ext <;> simp [uMat]

lemma uMat_mul (b₁ b₂ : F) : uMat b₁ * uMat b₂ = uMat (b₁ + b₂) := by
  apply sl2_ext <;>
    (simp only [Matrix.SpecialLinearGroup.coe_mul]
     simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm])

lemma uMat_inv (b : F) : (uMat b)⁻¹ = uMat (-b) := by
  apply inv_eq_of_mul_eq_one_right
  rw [uMat_mul, add_neg_cancel, uMat_zero]

def uHom : Multiplicative F →* SL2 F where
  toFun x := uMat (Multiplicative.toAdd x)
  map_one' := uMat_zero
  map_mul' _ _ := (uMat_mul _ _).symm

lemma lMat_zero : lMat (0 : F) = 1 := by
  apply sl2_ext <;> simp [lMat]

lemma lMat_mul (c₁ c₂ : F) : lMat c₁ * lMat c₂ = lMat (c₁ + c₂) := by
  apply sl2_ext <;>
    (simp only [Matrix.SpecialLinearGroup.coe_mul]
     simp [lMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm])

lemma dMat_one : dMat (1 : Fˣ) = 1 := by
  apply sl2_ext <;> simp [dMat]

lemma dMat_mul (a₁ a₂ : Fˣ) : dMat a₁ * dMat a₂ = dMat (a₁ * a₂) := by
  apply sl2_ext <;>
    (simp only [Matrix.SpecialLinearGroup.coe_mul]
     simp [dMat, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])

lemma dMat_inv (a : Fˣ) : (dMat a)⁻¹ = dMat a⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  rw [dMat_mul, mul_inv_cancel, dMat_one]

lemma dMat_neg_one : dMat (-1 : Fˣ) = negOneSL2 := by
  apply sl2_ext <;> simp [dMat, negOneSL2]

lemma dMat_conj_uMat (a : Fˣ) (b : F) :
    dMat a * uMat b * (dMat a)⁻¹ = uMat ((a : F) ^ 2 * b) := by
  rw [dMat_inv]
  apply sl2_ext <;>
    (simp only [sl2_mul_val]
     simp [dMat, uMat, Matrix.mul_apply, Fin.sum_univ_two]
     try field_simp [a.ne_zero]
     try ring)

lemma wMat_inv : (wMat : SL2 F)⁻¹ = mkSL2 0 1 (-1) 0 (by ring) := by
  apply inv_eq_of_mul_eq_one_right
  apply sl2_ext <;>
    (simp only [sl2_mul_val, sl2_one_val, mkSL2_val]
     simp [wMat, Matrix.mul_apply, Fin.sum_univ_two])

lemma wMat_conj_uMat (b : F) : wMat * uMat b * wMat⁻¹ = lMat (-b) := by
  rw [wMat_inv]
  apply sl2_ext <;>
    (simp only [sl2_mul_val, mkSL2_val]
     simp [wMat, uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two])

lemma wMat_eq_ul : (wMat : SL2 F) = uMat (-1) * lMat 1 * uMat (-1) := by
  apply sl2_ext <;>
    (simp only [sl2_mul_val]
     simp [wMat, uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two])

lemma dMat_eq_ulw (a : Fˣ) :
    dMat a = uMat (-(a : F)) * lMat ((a⁻¹ : Fˣ) : F) * uMat (-(a : F)) * wMat⁻¹ := by
  rw [wMat_inv]
  apply sl2_ext <;>
    (simp only [sl2_mul_val, mkSL2_val]
     simp [dMat, uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two]
     try field_simp [a.ne_zero]
     try ring)

/-- Decomposition of any element of `SL(2, F)` using `uMat`, `dMat`, `wMat`. -/
lemma sl2_decomp (g : SL2 F) :
    g ∈ Subgroup.closure ({wMat} ∪ Set.range (uMat (F := F))) := by
  let S : Subgroup (SL2 F) := Subgroup.closure ({wMat} ∪ Set.range (uMat (F := F)))
  have hw : (wMat : SL2 F) ∈ S := Subgroup.subset_closure (Or.inl rfl)
  have hu : ∀ b : F, uMat b ∈ S := fun b => Subgroup.subset_closure (Or.inr ⟨b, rfl⟩)
  have hl : ∀ c : F, lMat c ∈ S := fun c => by
    have h := wMat_conj_uMat (-c)
    rw [neg_neg] at h
    rw [← h]
    exact S.mul_mem (S.mul_mem hw (hu (-c))) (S.inv_mem hw)
  have hd : ∀ a : Fˣ, dMat a ∈ S := fun a => by
    rw [dMat_eq_ulw a]
    exact S.mul_mem (S.mul_mem (S.mul_mem (hu _) (hl _)) (hu _)) (S.inv_mem hw)
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := sl2_det_eq g
  by_cases hc : g.1 1 0 = 0
  · have ha : g.1 0 0 ≠ 0 := by
      intro ha0; rw [ha0, hc] at hdet; simp at hdet
    have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact eq_inv_of_mul_eq_one_right hdet
    let aU : Fˣ := Units.mk0 (g.1 0 0) ha
    have hg : g = uMat (g.1 0 1 * g.1 0 0) * dMat aU := by
      apply sl2_ext <;>
        (simp only [Matrix.SpecialLinearGroup.coe_mul]
         simp [uMat, dMat, aU, Matrix.mul_apply, Fin.sum_univ_two, ha, hc, hd_eq])
    rw [hg]
    exact S.mul_mem (hu _) (hd aU)
  · let cU : Fˣ := Units.mk0 (g.1 1 0) hc
    have hg : g = uMat (g.1 0 0 * (g.1 1 0)⁻¹) * dMat cU⁻¹ * wMat * uMat (g.1 1 1 * (g.1 1 0)⁻¹) := by
      apply sl2_ext
      · simp only [sl2_mul_val]
        simp [uMat, dMat, wMat, cU, Matrix.mul_apply, Fin.sum_univ_two, hc]
      · simp only [sl2_mul_val]
        simp only [uMat, dMat, wMat, cU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          inv_inv, Units.val_inv_eq_inv_val, Units.val_mk0]
        field_simp [hc]
        linear_combination -g.1 1 0 * hdet
      · simp only [sl2_mul_val]
        simp [uMat, dMat, wMat, cU, Matrix.mul_apply, Fin.sum_univ_two]
      · simp only [sl2_mul_val]
        simp only [uMat, dMat, wMat, cU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          inv_inv, Units.val_mk0]
        field_simp [hc]; ring
    rw [hg]
    exact S.mul_mem (S.mul_mem (S.mul_mem (hu _) (hd cU⁻¹)) hw) (hu _)

/-- The center of `SL(2, F)` is `{1, negOneSL2}`. -/
lemma mem_center_SL2_iff (g : SL2 F) :
    g ∈ Subgroup.center (SL2 F) ↔ g = 1 ∨ g = negOneSL2 := by
  constructor
  · intro hg
    rw [Subgroup.mem_center_iff] at hg
    have hu := hg (uMat 1)
    have hl := hg (lMat 1)
    have h00 : (uMat (1 : F) * g).1 0 0 = (g * uMat 1).1 0 0 := congrArg (fun M : SL2 F => M.1 0 0) hu
    have h01 : (uMat (1 : F) * g).1 0 1 = (g * uMat 1).1 0 1 := congrArg (fun M : SL2 F => M.1 0 1) hu
    have hl00 : (lMat (1 : F) * g).1 0 0 = (g * lMat 1).1 0 0 := congrArg (fun M : SL2 F => M.1 0 0) hl
    simp only [sl2_mul_val] at h00 h01 hl00
    simp only [uMat, lMat, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, one_mul, mul_one, zero_mul, mul_zero,
      add_zero] at h00 h01 hl00
    have hc : g.1 1 0 = 0 := by linear_combination h00
    have hb : g.1 0 1 = 0 := by linear_combination -hl00
    have had : g.1 0 0 = g.1 1 1 := by linear_combination -h01
    have hdet := sl2_det_eq g
    rw [hb, hc, mul_zero, sub_zero, ← had] at hdet
    have ha2 : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination hdet
    rcases mul_eq_zero.mp ha2 with h1 | h2
    · left
      have ha1 : g.1 0 0 = 1 := sub_eq_zero.mp h1
      apply sl2_ext <;> simp [ha1, ← had, hb, hc]
    · right
      have ha1 : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left h2
      apply sl2_ext <;> simp [negOneSL2, ha1, ← had, hb, hc]
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]
      intro h
      apply sl2_ext <;>
        (simp only [Matrix.SpecialLinearGroup.coe_mul]
         simp [negOneSL2, Matrix.mul_apply, Fin.sum_univ_two])

end SL2Basics

section FiniteFieldSL2

variable {F : Type*} [Field F] [Fintype F]

lemma even_card_iff_neg_one_eq_one :
    Even (Fintype.card F) ↔ (-1 : F) = 1 := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  let p := ringChar F
  constructor
  · intro hev
    rw [hcard, even_iff_two_dvd] at hev
    have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp
      (Nat.prime_two.dvd_of_dvd_pow hev)).symm
    have h20 : (2 : F) = 0 := by
      have : ((ringChar F : ℕ) : F) = 0 := ringChar.Nat.cast_ringChar
      rwa [show ringChar F = 2 from hp2, Nat.cast_ofNat] at this
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h20
    exact (eq_neg_of_add_eq_zero_left h11).symm
  · intro hneg
    have h20 : ((2 : ℕ) : F) = 0 := by
      have : (1 : F) + 1 = 0 := by
        calc (1 : F) + 1 = 1 + (-1) := by rw [hneg]
          _ = 0 := add_neg_cancel 1
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
    have hdvd : p ∣ 2 := (ringChar.spec F 2).mp h20
    have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd
    rw [hcard, show ringChar F = 2 from hp2, even_iff_two_dvd]
    exact dvd_pow_self 2 (PNat.ne_zero n)

lemma card_SL2 :
    Nat.card (SL2 F) = Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
  classical
  let q := Fintype.card F
  let V := {p : F × F // p ≠ (0, 0)}
  let e : SL2 F ≃ V × F :=
    { toFun := fun g =>
        (⟨(g.1 0 0, g.1 1 0), by
          intro h0
          have hdet := sl2_det_eq g
          have h00 : g.1 0 0 = 0 := congrArg Prod.fst h0
          have h10 : g.1 1 0 = 0 := congrArg Prod.snd h0
          rw [h00, h10] at hdet
          simp at hdet⟩,
         if g.1 0 0 = 0 then g.1 1 1 else g.1 0 1)
      invFun := fun ⟨⟨⟨a, c⟩, hac⟩, t⟩ =>
        if ha : a = 0 then
          have hc : c ≠ 0 := fun hc0 => hac (Prod.ext ha hc0)
          ⟨!![0, -c⁻¹; c, t], by simp [Matrix.det_fin_two, hc]⟩
        else
          ⟨!![a, t; c, (1 + t * c) * a⁻¹], by
            simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [ha]
            ring⟩
      left_inv := fun g => by
        have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := sl2_det_eq g
        by_cases ha : g.1 0 0 = 0
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          have hc : g.1 1 0 ≠ 0 := by intro hc0; rw [ha, hc0] at hdet; simp at hdet
          have hb : g.1 0 1 = -(g.1 1 0)⁻¹ := by
            rw [ha, zero_mul, zero_sub] at hdet
            have h1 : g.1 0 1 * g.1 1 0 = -1 := by linear_combination -hdet
            field_simp [hc]
            linear_combination h1
          apply sl2_ext <;> simp [ha, hb]
        · simp only [ha, ↓reduceDIte, ↓reduceIte]
          have hd : g.1 1 1 = (1 + g.1 0 1 * g.1 1 0) * (g.1 0 0)⁻¹ := by
            field_simp [ha]
            linear_combination hdet
          apply sl2_ext <;> simp [hd]
      right_inv := fun ⟨⟨⟨a, c⟩, hac⟩, t⟩ => by
        by_cases ha : a = 0
        · simp only [ha, ↓reduceDIte]
          ext <;> simp
        · simp only [ha, ↓reduceDIte]
          ext <;> simp [ha] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  have hV : Fintype.card V = q * q - 1 := by
    have hcomp := Fintype.card_subtype_compl (fun p : F × F => p = (0, 0))
    have hsing : Fintype.card {p : F × F // p = (0, 0)} = 1 := Fintype.card_unique
    change Fintype.card {p : F × F // ¬ p = (0, 0)} = q * q - 1
    rw [hcomp, hsing, Fintype.card_prod]
  rw [hV]
  have hq : 1 ≤ q := Fintype.card_pos
  have hq2 : 1 ≤ q * q := by nlinarith
  change (q * q - 1) * q = q * (q - 1) * (q + 1)
  zify [hq, hq2]
  ring

lemma card_center_SL2 :
    Nat.card (Subgroup.center (SL2 F)) = if Even (Fintype.card F) then 1 else 2 := by
  classical
  have hfin : Finite (SL2 F) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_SL2]
    have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have : 0 < Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have : Fintype (SL2 F) := Fintype.ofFinite (SL2 F)
  rw [Nat.card_eq_fintype_card]
  have hset : (Finset.univ.filter (fun g : SL2 F => g ∈ Subgroup.center (SL2 F))) =
      ({1, negOneSL2} : Finset (SL2 F)) := by
    ext g
    simp [mem_center_SL2_iff]
  have hcard : Fintype.card (Subgroup.center (SL2 F)) =
      ({1, negOneSL2} : Finset (SL2 F)).card := by
    rw [← hset, Fintype.card_subtype]
  rw [hcard]
  by_cases hev : Even (Fintype.card F)
  · rw [if_pos hev]
    have hneg : (-1 : F) = 1 := even_card_iff_neg_one_eq_one.mp hev
    have h1 : (negOneSL2 : SL2 F) = 1 := by apply sl2_ext <;> simp [negOneSL2, hneg]
    simp [h1]
  · rw [if_neg hev]
    have hne : (negOneSL2 : SL2 F) ≠ 1 := by
      intro h1
      have h00 : (-1 : F) = 1 := by
        have := congrArg (fun M : SL2 F => M.1 0 0) h1
        simpa [negOneSL2] using this
      exact hev (even_card_iff_neg_one_eq_one.mpr h00)
    rw [Finset.card_pair hne.symm]

lemma card_PSL2 :
    Nat.card (PSL2 F) =
      if Even (Fintype.card F) then
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1)
      else
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2 := by
  have hmul : Nat.card (PSL2 F) * Nat.card (Subgroup.center (SL2 F)) = Nat.card (SL2 F) := by
    have h1 := Subgroup.index_mul_card (Subgroup.center (SL2 F))
    rw [Subgroup.index_eq_card] at h1
    exact h1
  rw [card_center_SL2, card_SL2] at hmul
  by_cases hev : Even (Fintype.card F)
  · simp only [hev, ↓reduceIte, mul_one] at hmul ⊢
    exact hmul
  · simp only [hev, ↓reduceIte] at hmul ⊢
    omega

/-- Every element of a finite field is a sum of two squares. -/
lemma exists_add_sq_eq (r : F) : ∃ x y : F, x ^ 2 + y ^ 2 = r := by
  classical
  let S : Finset F := Finset.univ.image (fun x : F => x ^ 2)
  let T : Finset F := S.image (fun s : F => r - s)
  have hTcard : T.card = S.card :=
    Finset.card_image_of_injective S (fun a b h => sub_right_injective h)
  have hScard : Fintype.card F < 2 * S.card := by
    have hfib : ∀ s ∈ S, (Finset.univ.filter (fun x : F => x ^ 2 = s)).card ≤ 2 := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩
      have hsub : Finset.univ.filter (fun x : F => x ^ 2 = a ^ 2) ⊆ ({a, -a} : Finset F) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have h0 : (x - a) * (x + a) = 0 := by linear_combination hx
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact Finset.mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (eq_neg_of_add_eq_zero_left h2)))
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have h0fib : (Finset.univ.filter (fun x : F => x ^ 2 = (0 : F))).card = 1 := by
      have heq : Finset.univ.filter (fun x : F => x ^ 2 = (0 : F)) = {0} := by
        ext x; simp
      rw [heq, Finset.card_singleton]
    have h0mem : (0 : F) ∈ S := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hsum : ∑ s ∈ S, (Finset.univ.filter (fun x : F => x ^ 2 = s)).card = Fintype.card F := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [S]
      · intro s₁ _ s₂ _ hne
        exact Finset.disjoint_left.mpr (fun x hx₁ hx₂ =>
          hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))
    have hSpos : 1 ≤ S.card := Finset.one_le_card.mpr ⟨0, h0mem⟩
    have hbound : ∑ s ∈ S, (Finset.univ.filter (fun x : F => x ^ 2 = s)).card ≤ 2 * S.card - 1 := by
      rw [← Finset.add_sum_erase _ _ h0mem, h0fib]
      have hrest : ∑ s ∈ S.erase 0, (Finset.univ.filter (fun x : F => x ^ 2 = s)).card ≤
          ∑ _ ∈ S.erase 0, 2 :=
        Finset.sum_le_sum (fun s hs => hfib s (Finset.mem_of_mem_erase hs))
      simp only [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem h0mem] at hrest
      omega
    omega
  have hinter : (S ∩ T).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hdisj : Disjoint S T := Finset.disjoint_iff_inter_eq_empty.mpr hempty
    have hle : (S ∪ T).card ≤ Fintype.card F := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj, hTcard] at hle
    omega
  rcases hinter with ⟨u, hu⟩
  rcases Finset.mem_inter.mp hu with ⟨huS, huT⟩
  rcases Finset.mem_image.mp huS with ⟨x, _, rfl⟩
  rcases Finset.mem_image.mp huT with ⟨s, hsS, hsub⟩
  rcases Finset.mem_image.mp hsS with ⟨y, _, rfl⟩
  exact ⟨x, y, by linear_combination -hsub⟩

/-- Simplicity of `PSL(2, F)` for `|F| ≥ 4`: any normal subgroup of `SL(2, F)` not contained
    in the center equals `⊤`. -/
lemma sl2_normal_le_center_or_eq_top (hq : 4 ≤ Fintype.card F)
    (N : Subgroup (SL2 F)) [N.Normal] :
    N ≤ Subgroup.center (SL2 F) ∨ N = ⊤ := by
  classical
  by_cases hle : N ≤ Subgroup.center (SL2 F)
  · exact Or.inl hle
  · right
    -- Step 1: If `N` contains `uMat b₀` with `b₀ ≠ 0`, then `N = ⊤`.
    have hfrom_u : ∀ b₀ : F, b₀ ≠ 0 → uMat b₀ ∈ N → N = ⊤ := by
      intro b₀ hb₀ hu₀
      have hall_u : ∀ y : F, uMat y ∈ N := by
        intro y
        obtain ⟨x₁, x₂, hxy⟩ := exists_add_sq_eq (y * b₀⁻¹)
        have hsq : ∀ x : F, uMat (x ^ 2 * b₀) ∈ N := by
          intro x
          by_cases hx : x = 0
          · subst hx; simp [uMat_zero, N.one_mem]
          · have hconj := ‹N.Normal›.conj_mem (uMat b₀) hu₀ (dMat (Units.mk0 x hx))
            rwa [dMat_conj_uMat] at hconj
        have hprod : uMat (x₁ ^ 2 * b₀) * uMat (x₂ ^ 2 * b₀) ∈ N := N.mul_mem (hsq x₁) (hsq x₂)
        rw [uMat_mul, ← add_mul, hxy, inv_mul_cancel_right₀ hb₀] at hprod
        exact hprod
      have hall_l : ∀ c : F, lMat c ∈ N := by
        intro c
        have hconj := ‹N.Normal›.conj_mem (uMat (-c)) (hall_u (-c)) wMat
        rwa [wMat_conj_uMat, neg_neg] at hconj
      have hw : (wMat : SL2 F) ∈ N := by
        rw [wMat_eq_ul]
        exact N.mul_mem (N.mul_mem (hall_u (-1)) (hall_l 1)) (hall_u (-1))
      rw [eq_top_iff]
      intro g _
      have hg := sl2_decomp g
      have hsub : Subgroup.closure ({wMat} ∪ Set.range (uMat (F := F))) ≤ N := by
        rw [Subgroup.closure_le]
        rintro x (rfl | ⟨b, rfl⟩)
        · exact hw
        · exact hall_u b
      exact hsub hg
    -- Step 2: If `N` contains an upper-triangular non-central element `g`, then `N = ⊤`.
    have hfrom_upper : ∀ g : SL2 F, g ∈ N → g ∉ Subgroup.center (SL2 F) → g.1 1 0 = 0 → N = ⊤ := by
      intro g hgN hgZ hc0
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := sl2_det_eq g
      rw [hc0, mul_zero, sub_zero] at hdet
      have ha0 : g.1 0 0 ≠ 0 := by intro h; rw [h, zero_mul] at hdet; exact zero_ne_one hdet
      have hd_eq : g.1 1 1 = (g.1 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hdet
      by_cases ha2 : g.1 0 0 ^ 2 = 1
      · have hb0 : g.1 0 1 ≠ 0 := by
          intro hb
          apply hgZ
          rw [mem_center_SL2_iff]
          have hfac : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination ha2
          rcases mul_eq_zero.mp hfac with h1 | h2
          · left; have ha1 := sub_eq_zero.mp h1
            apply sl2_ext <;> simp [ha1, hd_eq, hb, hc0]
          · right; have ha1 := eq_neg_of_add_eq_zero_left h2
            apply sl2_ext <;> simp [negOneSL2, ha1, hd_eq, hb, hc0]
        by_cases hchar2 : (-1 : F) = 1
        · have ha1 : g.1 0 0 = 1 := by
            have hfac : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination ha2
            rcases mul_eq_zero.mp hfac with h1 | h2
            · exact sub_eq_zero.mp h1
            · rw [eq_neg_of_add_eq_zero_left h2, hchar2]
          have hgu : g = uMat (g.1 0 1) := by apply sl2_ext <;> simp [uMat, ha1, hd_eq, hc0]
          exact hfrom_u (g.1 0 1) hb0 (hgu ▸ hgN)
        · have h2ne : (2 : F) ≠ 0 := by
            intro h2
            apply hchar2
            have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
            exact (eq_neg_of_add_eq_zero_left h11).symm
          have hinv : (g.1 0 0)⁻¹ = g.1 0 0 := by
            apply inv_eq_of_mul_eq_one_right
            linear_combination ha2
          have hg2 : g * g = uMat (2 * g.1 0 0 * g.1 0 1) := by
            apply sl2_ext
            · simp only [sl2_mul_val]
              simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, hc0]; linear_combination ha2
            · simp only [sl2_mul_val]
              simp only [uMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd_eq, hinv]
              ring
            · simp only [sl2_mul_val]
              simp [uMat, Matrix.mul_apply, Fin.sum_univ_two, hc0]
            · simp only [sl2_mul_val]
              simp only [uMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
                Matrix.cons_val_one, Matrix.cons_val_fin_one, hc0, hd_eq, hinv]
              linear_combination ha2
          have hne : 2 * g.1 0 0 * g.1 0 1 ≠ 0 := mul_ne_zero (mul_ne_zero h2ne ha0) hb0
          exact hfrom_u _ hne (hg2 ▸ N.mul_mem hgN hgN)
      · have hcomm : g * uMat 1 * g⁻¹ * (uMat 1)⁻¹ ∈ N := by
          have h1 : g * (uMat 1 * g⁻¹ * (uMat 1)⁻¹) ∈ N :=
            N.mul_mem hgN (‹N.Normal›.conj_mem g⁻¹ (N.inv_mem hgN) (uMat 1))
          simpa [mul_assoc] using h1
        have hginv : g⁻¹ = mkSL2 (g.1 1 1) (-g.1 0 1) (-g.1 1 0) (g.1 0 0) (by
            rw [hc0]; linear_combination hdet) := by
          apply inv_eq_of_mul_eq_one_right
          apply sl2_ext <;>
            (simp only [sl2_mul_val, sl2_one_val, mkSL2_val]
             simp [Matrix.mul_apply, Fin.sum_univ_two, hc0, hd_eq, ha0]
             try ring)
        have hceq : g * uMat 1 * g⁻¹ * (uMat 1)⁻¹ = uMat (g.1 0 0 ^ 2 - 1) := by
          rw [hginv, uMat_inv]
          apply sl2_ext <;>
            (simp only [sl2_mul_val, mkSL2_val]
             simp only [uMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
               Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc0, hd_eq]
             try field_simp [ha0]
             try ring)
        exact hfrom_u _ (sub_ne_zero.mpr ha2) (hceq ▸ hcomm)
    -- Step 3: Pick `t ∈ Fˣ` with `t^2 ≠ 1` (possible since `|F| ≥ 4`).
    have hex_t : ∃ t : F, t ≠ 0 ∧ t ^ 2 ≠ 1 := by
      have hsub : (Finset.univ.filter (fun x : F => x = 0 ∨ x ^ 2 = 1)).card ≤ 3 := by
        have hs : Finset.univ.filter (fun x : F => x = 0 ∨ x ^ 2 = 1) ⊆ ({0, 1, -1} : Finset F) := by
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rcases hx with rfl | hsq
          · simp
          · have hfac : (x - 1) * (x + 1) = 0 := by linear_combination hsq
            rcases mul_eq_zero.mp hfac with h1 | h2
            · simp [sub_eq_zero.mp h1]
            · simp [eq_neg_of_add_eq_zero_left h2]
        exact (Finset.card_le_card hs).trans Finset.card_le_three
      have hlt : (Finset.univ.filter (fun x : F => x = 0 ∨ x ^ 2 = 1)).card < (Finset.univ : Finset F).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨t, _, htnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at htnot
      exact ⟨t, htnot.1, htnot.2⟩
    -- Step 4: From any `g ∈ N` with `c ≠ 0` and nonzero trace `a + d ≠ 0`, get an upper-triangular non-central element.
    have hfrom_nonzero_tr : ∀ g : SL2 F, g ∈ N → g.1 1 0 ≠ 0 → g.1 0 0 + g.1 1 1 ≠ 0 → N = ⊤ := by
      intro g hgN hc htr
      let x : F := -g.1 0 0 * (g.1 1 0)⁻¹
      let g₁ : SL2 F := uMat x * g * (uMat x)⁻¹
      have hg₁N : g₁ ∈ N := ‹N.Normal›.conj_mem g hgN (uMat x)
      have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := sl2_det_eq g
      let s : F := g.1 0 0 + g.1 1 1
      have hg₁_eq : g₁ = mkSL2 0 (-(g.1 1 0)⁻¹) (g.1 1 0) s (by field_simp [hc]; ring) := by
        simp only [g₁, uMat_inv]
        apply sl2_ext
        · simp only [sl2_mul_val, mkSL2_val]
          simp only [uMat, x, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [hc]; ring
        · simp only [sl2_mul_val, mkSL2_val]
          simp only [uMat, x, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [hc]
          linear_combination -hdet
        · simp only [sl2_mul_val, mkSL2_val]
          simp [uMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
        · simp only [sl2_mul_val, mkSL2_val]
          simp only [uMat, x, s, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          field_simp [hc]; ring
      obtain ⟨t, ht0, ht2⟩ := hex_t
      let tU : Fˣ := Units.mk0 t ht0
      let h : SL2 F := g₁ * dMat tU * g₁⁻¹ * (dMat tU)⁻¹
      have hhN : h ∈ N := by
        have h1 : g₁ * (dMat tU * g₁⁻¹ * (dMat tU)⁻¹) ∈ N :=
          N.mul_mem hg₁N (‹N.Normal›.conj_mem g₁⁻¹ (N.inv_mem hg₁N) (dMat tU))
        simpa [h, mul_assoc] using h1
      have hg₁inv : g₁⁻¹ = mkSL2 s (g.1 1 0)⁻¹ (-g.1 1 0) 0 (by field_simp [hc]; ring) := by
        apply inv_eq_of_mul_eq_one_right
        rw [hg₁_eq]
        apply sl2_ext <;>
          (simp only [sl2_mul_val, sl2_one_val, mkSL2_val]
           simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
           try ring)
      let u : SL2 F := wMat⁻¹ * h * wMat
      have huN : u ∈ N := by
        have := ‹N.Normal›.conj_mem h hhN wMat⁻¹
        simpa [u] using this
      have hu_eq : u = mkSL2 (t ^ 2) (-s * g.1 1 0 * (1 - (t ^ 2)⁻¹)) 0 (t ^ 2)⁻¹ (by field_simp [ht0]; ring) := by
        dsimp only [u, h]
        rw [hg₁inv, hg₁_eq, dMat_inv, wMat_inv]
        apply sl2_ext <;>
          (simp only [sl2_mul_val, mkSL2_val]
           simp only [dMat, wMat, tU, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
             Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
             Units.val_inv_eq_inv_val, Units.val_mk0]
           try field_simp [hc, ht0]
           try ring)
      have hu10 : u.1 1 0 = 0 := by rw [hu_eq]; rfl
      have hu01 : u.1 0 1 ≠ 0 := by
        rw [hu_eq]
        change -s * g.1 1 0 * (1 - (t ^ 2)⁻¹) ≠ 0
        have h1ne : (1 : F) - (t ^ 2)⁻¹ ≠ 0 := by
          intro h0
          have hinv1 : (t ^ 2)⁻¹ = 1 := (sub_eq_zero.mp h0).symm
          exact ht2 (by simpa using congrArg Inv.inv hinv1)
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr htr) hc) h1ne
      have huZ : u ∉ Subgroup.center (SL2 F) := by
        rw [mem_center_SL2_iff]
        rintro (h1 | h2)
        · exact hu01 (by rw [h1]; simp)
        · exact hu01 (by rw [h2]; simp [negOneSL2])
      exact hfrom_upper u huN huZ hu10
    have hex_g : ∃ g : SL2 F, g ∈ N ∧ g ∉ Subgroup.center (SL2 F) := by
      by_contra hall
      push Not at hall
      exact hle hall
    rcases hex_g with ⟨g, hgN, hgZ⟩
    by_cases hc : g.1 1 0 = 0
    · exact hfrom_upper g hgN hgZ hc
    · by_cases htr : g.1 0 0 + g.1 1 1 ≠ 0
      · exact hfrom_nonzero_tr g hgN hc htr
      · push Not at htr
        let x0 : F := -g.1 0 0 * (g.1 1 0)⁻¹
        let g₁ : SL2 F := uMat x0 * g * (uMat x0)⁻¹
        have hg₁N : g₁ ∈ N := ‹N.Normal›.conj_mem g hgN (uMat x0)
        have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := sl2_det_eq g
        have hg₁_eq : g₁ = mkSL2 0 (-(g.1 1 0)⁻¹) (g.1 1 0) 0 (by field_simp [hc]; ring) := by
          simp only [g₁, uMat_inv]
          apply sl2_ext
          · simp only [sl2_mul_val, mkSL2_val]
            simp only [uMat, x0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hc]; ring
          · simp only [sl2_mul_val, mkSL2_val]
            simp only [uMat, x0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hc]
            linear_combination -hdet
          · simp only [sl2_mul_val, mkSL2_val]
            simp [uMat, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
          · simp only [sl2_mul_val, mkSL2_val]
            simp only [uMat, x0, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hc]
            linear_combination g.1 1 0 * htr
        have hex_y : ∃ y : F, y ≠ 0 ∧ 2 + (g.1 1 0) ^ 2 * y ^ 2 ≠ 0 := by
          have hbad : (Finset.univ.filter (fun y : F => y = 0 ∨ 2 + (g.1 1 0) ^ 2 * y ^ 2 = 0)).card ≤ 3 := by
            let S0 := Finset.univ.filter (fun y : F => 2 + (g.1 1 0) ^ 2 * y ^ 2 = 0)
            have hS0 : S0.card ≤ 2 := by
              by_cases hne : S0.Nonempty
              · rcases hne with ⟨y₀, hy₀⟩
                have hy₀' : 2 + (g.1 1 0) ^ 2 * y₀ ^ 2 = 0 := (Finset.mem_filter.mp hy₀).2
                have hsub : S0 ⊆ ({y₀, -y₀} : Finset F) := by
                  intro y hy
                  have hy' : 2 + (g.1 1 0) ^ 2 * y ^ 2 = 0 := (Finset.mem_filter.mp hy).2
                  have hdiff : (g.1 1 0) ^ 2 * ((y - y₀) * (y + y₀)) = 0 := by
                    linear_combination hy' - hy₀'
                  have hfac := (mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 2 hc)
                  rcases mul_eq_zero.mp hfac with h1 | h2
                  · simp [sub_eq_zero.mp h1]
                  · simp [eq_neg_of_add_eq_zero_left h2]
                exact (Finset.card_le_card hsub).trans Finset.card_le_two
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
            have hsub2 : Finset.univ.filter (fun y : F => y = 0 ∨ 2 + (g.1 1 0) ^ 2 * y ^ 2 = 0) ⊆
                insert 0 S0 := by
              intro y hy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
              rcases hy with rfl | h2
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            exact (Finset.card_le_card hsub2).trans ((Finset.card_insert_le _ _).trans (by omega))
          have hlt : (Finset.univ.filter (fun y : F => y = 0 ∨ 2 + (g.1 1 0) ^ 2 * y ^ 2 = 0)).card <
              (Finset.univ : Finset F).card := by
            rw [Finset.card_univ]; omega
          obtain ⟨y, _, hynot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hynot
          exact ⟨y, hynot.1, hynot.2⟩
        obtain ⟨y, hy0, htr2⟩ := hex_y
        let k : SL2 F := g₁ * uMat y * g₁⁻¹ * (uMat y)⁻¹
        have hkN : k ∈ N := by
          have h1 : g₁ * (uMat y * g₁⁻¹ * (uMat y)⁻¹) ∈ N :=
            N.mul_mem hg₁N (‹N.Normal›.conj_mem g₁⁻¹ (N.inv_mem hg₁N) (uMat y))
          simpa [k, mul_assoc] using h1
        have hg₁inv : g₁⁻¹ = mkSL2 0 (g.1 1 0)⁻¹ (-g.1 1 0) 0 (by field_simp [hc]; ring) := by
          apply inv_eq_of_mul_eq_one_right
          rw [hg₁_eq]
          apply sl2_ext <;>
            (simp only [sl2_mul_val, sl2_one_val, mkSL2_val]
             simp [Matrix.mul_apply, Fin.sum_univ_two, hc])
        have hk_eq : k = mkSL2 1 (-y) (-(g.1 1 0) ^ 2 * y) (1 + (g.1 1 0) ^ 2 * y ^ 2) (by ring) := by
          dsimp only [k]
          rw [hg₁inv, hg₁_eq, uMat_inv]
          apply sl2_ext <;>
            (simp only [sl2_mul_val, mkSL2_val]
             simp only [uMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
               Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
             try field_simp [hc]
             try ring)
        have hk10 : k.1 1 0 ≠ 0 := by
          rw [hk_eq]
          change -(g.1 1 0) ^ 2 * y ≠ 0
          exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hc)) hy0
        have hktr : k.1 0 0 + k.1 1 1 ≠ 0 := by
          rw [hk_eq]
          change (1 : F) + (1 + (g.1 1 0) ^ 2 * y ^ 2) ≠ 0
          simpa [show (1 : F) + (1 + (g.1 1 0) ^ 2 * y ^ 2) = 2 + (g.1 1 0) ^ 2 * y ^ 2 by ring] using htr2
        exact hfrom_nonzero_tr k hkN hk10 hktr

/-- Borel lower bound on nontrivial irreducible representation degrees of `PSL(2, F)` for `|F| ≥ 4`. -/
lemma psl2_min_deg {F : Type} [Field F] [Fintype F] (hq : 4 ≤ Fintype.card F)
    {d : ℕ} (hd1 : 1 < d) (hdeg : HasDegree (PSL2 F) d) :
    (if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2) ≤ d := by
  classical
  rcases hdeg with ⟨_, ρ, hirr⟩
  let qmk : SL2 F →* PSL2 F := QuotientGroup.mk' (Subgroup.center (SL2 F))
  let ρSL : Representation ℂ (SL2 F) (Fin d → ℂ) := ρ.comp qmk
  have hnontriv : ∃ g : SL2 F, ρSL g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hρ1 : ∀ x : PSL2 F, ρ x = 1 := by
      intro x
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL2 F)) x
      exact hall g
    let v₀ : Fin d → ℂ := Pi.single (M := fun _ => ℂ) ⟨0, by omega⟩ (1 : ℂ)
    let L : Submodule ℂ (Fin d → ℂ) := Submodule.span ℂ ({v₀} : Set (Fin d → ℂ))
    have hLinv : ∀ (x : PSL2 F) (v : Fin d → ℂ), v ∈ L → ρ x v ∈ L := by
      intro x v hv; rw [hρ1 x]; exact hv
    rcases hirr L hLinv with hbot | htop
    · have hv0 : v₀ ∈ L := Submodule.subset_span (Set.mem_singleton v₀)
      rw [hbot, Submodule.mem_bot] at hv0
      have := congrFun hv0 ⟨0, by omega⟩
      simp [v₀] at this
    · have hfr1 : Module.finrank ℂ L = 1 := by
        rw [finrank_span_singleton]
        intro h0
        have := congrFun h0 ⟨0, by omega⟩
        simp [v₀] at this
      rw [htop, finrank_top, Module.finrank_fin_fun] at hfr1
      omega
  have hker_le : ρSL.ker ≤ Subgroup.center (SL2 F) := by
    have : ρSL.ker.Normal := MonoidHom.normal_ker ρSL
    rcases sl2_normal_le_center_or_eq_top hq ρSL.ker with hle | htop
    · exact hle
    · exfalso
      rcases hnontriv with ⟨g, hg⟩
      have : g ∈ ρSL.ker := by rw [htop]; trivial
      exact hg this
  let ρU : Representation ℂ (Multiplicative F) (Fin d → ℂ) := ρSL.comp uHom
  have hU_nontriv : ∃ x : Multiplicative F, ρU x ≠ 1 := by
    refine ⟨Multiplicative.ofAdd (1 : F), ?_⟩
    intro h1
    have hmem : uMat (1 : F) ∈ Subgroup.center (SL2 F) := hker_le h1
    rw [mem_center_SL2_iff] at hmem
    rcases hmem with heq | heq
    · have := congrArg (fun M : SL2 F => M.1 0 1) heq
      simp [uMat] at this
    · have := congrArg (fun M : SL2 F => M.1 0 1) heq
      simp [uMat, negOneSL2] at this
  obtain ⟨χ, hχne, hχW⟩ := exists_nontrivial_weightSpace ρU hU_nontriv
  let sqSet : Finset Fˣ := Finset.univ.image (fun a : Fˣ => a ^ 2)
  have hsq_card : sqSet.card =
      if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2 := by
    let sqHom : Fˣ →* Fˣ :=
      { toFun := fun a => a ^ 2
        map_one' := by simp
        map_mul' := fun a b => by rw [mul_pow] }
    have hker : ∀ a : Fˣ, a ∈ sqHom.ker ↔ a = 1 ∨ a = -1 := by
      intro a
      change a ^ 2 = 1 ↔ a = 1 ∨ a = -1
      constructor
      · intro h
        have h1 : (a : F) ^ 2 = 1 := by
          have := congrArg Units.val h
          simpa using this
        have hF : ((a : F) - 1) * ((a : F) + 1) = 0 := by linear_combination h1
        rcases mul_eq_zero.mp hF with h1' | h2'
        · left; exact Units.ext (sub_eq_zero.mp h1')
        · right; exact Units.ext (eq_neg_of_add_eq_zero_left h2')
      · rintro (rfl | rfl) <;> simp
    have hker_card : Nat.card sqHom.ker = if Even (Fintype.card F) then 1 else 2 := by
      rw [Nat.card_eq_fintype_card]
      have hset : Finset.univ.filter (fun a : Fˣ => a ∈ sqHom.ker) = ({1, -1} : Finset Fˣ) := by
        ext a; simp [hker]
      rw [Fintype.card_subtype, hset]
      by_cases hev : Even (Fintype.card F)
      · rw [if_pos hev]
        have h1 : (-1 : Fˣ) = 1 := Units.ext (even_card_iff_neg_one_eq_one.mp hev)
        simp [h1]
      · rw [if_neg hev]
        have hne : (-1 : Fˣ) ≠ 1 := fun h => hev (even_card_iff_neg_one_eq_one.mpr (congrArg Units.val h))
        rw [Finset.card_pair hne.symm]
    have hrange_eq : sqSet.card = Nat.card sqHom.range := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨y, hy⟩ => ⟨y, by
            rcases Finset.mem_image.mp hy with ⟨a, _, rfl⟩
            exact ⟨a, rfl⟩⟩
          invFun := fun ⟨y, hy⟩ => ⟨y, by
            rcases hy with ⟨a, rfl⟩
            exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hprod : Nat.card sqHom.range * Nat.card sqHom.ker = Nat.card Fˣ := by
      have h1 := Subgroup.index_mul_card sqHom.ker
      have h2 : Nat.card sqHom.range = sqHom.ker.index := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).symm.toEquiv
      rw [h2]
      exact h1
    rw [← hrange_eq, Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, hker_card] at hprod
    by_cases hev : Even (Fintype.card F)
    · simp only [hev, ↓reduceIte, mul_one] at hprod ⊢
      exact hprod
    · simp only [hev, ↓reduceIte] at hprod ⊢
      omega
  let twist : Fˣ → (Multiplicative F →* ℂ) := fun s =>
    { toFun := fun x => χ (Multiplicative.ofAdd ((s : F) * Multiplicative.toAdd x))
      map_one' := by simp
      map_mul' := fun x y => by
        have : (s : F) * Multiplicative.toAdd (x * y) =
            (s : F) * Multiplicative.toAdd x + (s : F) * Multiplicative.toAdd y := by
          simp [mul_add]
        rw [this, ofAdd_add, map_mul] }
  have htwist_inj : Function.Injective twist := by
    intro s₁ s₂ heq
    by_contra hne
    have hdiff : (s₁ : F) - (s₂ : F) ≠ 0 := sub_ne_zero.mpr (fun h => hne (Units.ext h))
    apply hχne
    apply MonoidHom.ext
    intro x
    have h1 := congrArg (fun f : Multiplicative F →* ℂ =>
      f (Multiplicative.ofAdd (((s₁ : F) - (s₂ : F))⁻¹ * Multiplicative.toAdd x))) heq
    simp only [twist, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] at h1
    let z : Multiplicative F :=
      Multiplicative.ofAdd ((s₂ : F) * (((s₁ : F) - (s₂ : F))⁻¹ * Multiplicative.toAdd x))
    have hadd : (s₂ : F) * (((s₁ : F) - (s₂ : F))⁻¹ * Multiplicative.toAdd x) + Multiplicative.toAdd x =
        (s₁ : F) * (((s₁ : F) - (s₂ : F))⁻¹ * Multiplicative.toAdd x) := by
      field_simp [hdiff]; ring
    have hmul : χ z * χ x = χ (Multiplicative.ofAdd ((s₁ : F) * (((s₁ : F) - (s₂ : F))⁻¹ * Multiplicative.toAdd x))) := by
      rw [← map_mul χ]
      congr 1
    have hne0 : χ z ≠ 0 := by
      intro h0
      have h1' : (1 : ℂ) = 0 := by
        calc (1 : ℂ) = χ 1 := (map_one χ).symm
          _ = χ (z * z⁻¹) := by rw [mul_inv_cancel]
          _ = 0 := by rw [map_mul, h0, zero_mul]
      exact one_ne_zero h1'
    have heq' : χ z * χ x = χ z * 1 := by rw [hmul, h1, mul_one]
    exact mul_left_cancel₀ hne0 heq'
  have hwt_pos : ∀ s ∈ sqSet, 1 ≤ Module.finrank ℂ (weightSpace ρU (twist s⁻¹)) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχW
    have hv'ne : ρSL (dMat a) v ≠ 0 := by
      intro h0
      apply hv0
      have := congrArg (ρSL (dMat a)⁻¹) h0
      rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Module.End.one_apply] at this
      exact this
    have hv'mem : ρSL (dMat a) v ∈ weightSpace ρU (twist (a ^ 2)⁻¹) := by
      intro x
      change ρSL (uMat (Multiplicative.toAdd x)) (ρSL (dMat a) v) =
        χ (Multiplicative.ofAdd ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x)) • ρSL (dMat a) v
      have hconj : uMat (Multiplicative.toAdd x) * dMat a =
          dMat a * uMat ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x) := by
        have hc := dMat_conj_uMat a ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x)
        have hsimp : (a : F) ^ 2 * ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x) =
            Multiplicative.toAdd x := by
          simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
          rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 a.ne_zero), one_mul]
        rw [hsimp] at hc
        calc uMat (Multiplicative.toAdd x) * dMat a
            = dMat a * uMat ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x) * (dMat a)⁻¹ * dMat a := by
                rw [← hc]
          _ = dMat a * uMat ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x) := by group
      calc ρSL (uMat (Multiplicative.toAdd x)) (ρSL (dMat a) v)
          = ρSL (uMat (Multiplicative.toAdd x) * dMat a) v := by rw [← Module.End.mul_apply, ← map_mul]
        _ = ρSL (dMat a * uMat ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x)) v := by rw [hconj]
        _ = ρSL (dMat a) (ρU (Multiplicative.ofAdd ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x)) v) := by
            rw [map_mul, Module.End.mul_apply]; rfl
        _ = ρSL (dMat a) (χ (Multiplicative.ofAdd ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x)) • v) := by
            rw [hvW _]
        _ = χ (Multiplicative.ofAdd ((((a ^ 2)⁻¹ : Fˣ) : F) * Multiplicative.toAdd x)) • ρSL (dMat a) v := by
            rw [map_smul]
    have hne : weightSpace ρU (twist (a ^ 2)⁻¹) ≠ ⊥ := by
      intro hbot; rw [hbot] at hv'mem; exact hv'ne hv'mem
    exact Nat.succ_le_of_lt (Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hne))
  let chars : Finset (Multiplicative F →* ℂ) := sqSet.image (fun s => twist s⁻¹)
  have hchars_card : chars.card = sqSet.card :=
    Finset.card_image_of_injective sqSet (fun s₁ s₂ h => inv_injective (htwist_inj h))
  have hsum_le : chars.card ≤ Module.finrank ℂ (Fin d → ℂ) := by
    calc chars.card = ∑ _ ∈ chars, 1 := by simp
      _ ≤ ∑ η ∈ chars, Module.finrank ℂ (weightSpace ρU η) := by
          refine Finset.sum_le_sum (fun η hη => ?_)
          rcases Finset.mem_image.mp hη with ⟨s, hs, rfl⟩
          exact hwt_pos s hs
      _ ≤ Module.finrank ℂ (Fin d → ℂ) := sum_finrank_weightSpace_le ρU chars
  rw [hchars_card, hsq_card, Module.finrank_fin_fun] at hsum_le
  exact hsum_le

end FiniteFieldSL2

section NumberTheory

/-- Two powers of `3` differing by `2` must be `1` and `3`. -/
lemma two_pow_sub_one_eq_three_pow {k a : ℕ} (_hk : 1 ≤ k) (h : 2 ^ (2 * k) - 1 = 3 ^ a) :
    k = 1 := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hfac : (2 ^ k - 1) * (2 ^ k + 1) = 3 ^ a := by
    have : (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
      zify [h1, show 1 ≤ 2 ^ (2 * k) by exact Nat.one_le_pow _ 2 (by norm_num)]
      rw [mul_comm 2 k, pow_mul]; ring
    rw [this, h]
  have hdvd1 : (2 ^ k - 1) ∣ 3 ^ a := ⟨2 ^ k + 1, hfac.symm⟩
  have hdvd2 : (2 ^ k + 1) ∣ 3 ^ a := ⟨2 ^ k - 1, by rw [mul_comm, hfac]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd2
  by_cases hi0 : i = 0
  · subst hi0; simp at hi
    have h2k : 2 ^ k = 2 := by omega
    have : 2 ^ k = 2 ^ 1 := by simpa using h2k
    exact Nat.pow_right_injective (by norm_num : 1 < 2) this
  · exfalso
    have h3_1 : 3 ∣ 2 ^ k - 1 := by rw [hi]; exact dvd_pow_self 3 hi0
    have hj0 : j ≠ 0 := by intro h0; subst h0; simp at hj
    have h3_2 : 3 ∣ 2 ^ k + 1 := by rw [hj]; exact dvd_pow_self 3 hj0
    have h3_diff : 3 ∣ (2 ^ k + 1) - (2 ^ k - 1) := Nat.dvd_sub h3_2 h3_1
    have hdiff : (2 ^ k + 1) - (2 ^ k - 1) = 2 := by omega
    rw [hdiff] at h3_diff
    omega

/-- If `2 ^ f + 1 = 3 ^ b` with `f ≥ 3`, then `f = 3`. -/
lemma two_pow_add_one_eq_three_pow {f b : ℕ} (hf : 3 ≤ f) (h : 2 ^ f + 1 = 3 ^ b) :
    f = 3 := by
  have h8 : 8 ∣ 2 ^ f := by
    have : 2 ^ 3 ∣ 2 ^ f := Nat.pow_dvd_pow 2 hf
    simpa using this
  have hmod : 3 ^ b % 8 = 1 := by
    rcases h8 with ⟨t, ht⟩
    omega
  have hb_even : Even b := by
    rw [Nat.even_iff]
    by_contra hodd
    have hpow : ∀ n : ℕ, 3 ^ (2 * n + 1) % 8 = 3 := by
      intro n
      induction n with
      | zero => decide
      | succ n ih =>
        have : 3 ^ (2 * (n + 1) + 1) = 9 * 3 ^ (2 * n + 1) := by ring
        rw [this, Nat.mul_mod, ih]
    have hb_eq : b = 2 * (b / 2) + 1 := by omega
    rw [hb_eq, hpow] at hmod
    omega
  rcases hb_even with ⟨m, rfl⟩
  have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
  have hfac : (3 ^ m - 1) * (3 ^ m + 1) = 2 ^ f := by
    have hdiff : (3 ^ m - 1) * (3 ^ m + 1) = 3 ^ (m + m) - 1 := by
      zify [h1, show 1 ≤ 3 ^ (m + m) by exact Nat.one_le_pow _ 3 (by norm_num)]
      rw [pow_add]; ring
    rw [hdiff, ← h, Nat.add_sub_cancel]
  have hdvd1 : (3 ^ m - 1) ∣ 2 ^ f := ⟨3 ^ m + 1, hfac.symm⟩
  have hdvd2 : (3 ^ m + 1) ∣ 2 ^ f := ⟨3 ^ m - 1, by rw [mul_comm, hfac]⟩
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd1
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd2
  have hi_le : i ≤ 1 := by
    by_contra hgt
    have hi2 : 2 ≤ i := by omega
    have h4_1 : 4 ∣ 3 ^ m - 1 := by
      rw [hi]; exact (show 2 ^ 2 ∣ 2 ^ i from Nat.pow_dvd_pow 2 hi2)
    have hj2 : 2 ≤ j := by
      have : 2 ^ i < 2 ^ j := by omega
      have hij : i < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
      omega
    have h4_2 : 4 ∣ 3 ^ m + 1 := by
      rw [hj]; exact (show 2 ^ 2 ∣ 2 ^ j from Nat.pow_dvd_pow 2 hj2)
    have h4_diff : 4 ∣ (3 ^ m + 1) - (3 ^ m - 1) := Nat.dvd_sub h4_2 h4_1
    have hdiff : (3 ^ m + 1) - (3 ^ m - 1) = 2 := by omega
    rw [hdiff] at h4_diff
    omega
  have hi0 : i ≠ 0 := by
    intro h0; subst h0; simp at hi
    have h3m : 3 ^ m = 2 := by omega
    have hm0 : m ≠ 0 := by intro hm; subst hm; simp at h3m
    have h3dvd : 3 ∣ 3 ^ m := dvd_pow_self 3 hm0
    rw [h3m] at h3dvd; norm_num at h3dvd
  have hi1 : i = 1 := by omega
  subst hi1; simp at hi
  have h3m : 3 ^ m = 3 := by omega
  have hm1 : m = 1 := Nat.pow_right_injective (by norm_num : 1 < 3) (by simpa using h3m)
  subst hm1
  have h2f : 2 ^ f = 2 ^ 3 := by
    have : 2 ^ f + 1 = 9 := by simpa using h
    omega
  exact Nat.pow_right_injective (by norm_num : 1 < 2) h2f

/-- If `p ^ f - 1 = 2 ^ a` with `p` odd prime, `f ≥ 1`, then either `p ^ f = 9` or `f = 1`. -/
lemma odd_prime_pow_sub_one_eq_two_pow {p f a : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2)
    (hf : 1 ≤ f) (h : p ^ f - 1 = 2 ^ a) : p ^ f = 9 ∨ f = 1 := by
  by_cases hfev : Even f
  · left
    rcases hfev with ⟨k, rfl⟩
    have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have hfac : (p ^ k - 1) * (p ^ k + 1) = 2 ^ a := by
      have : (p ^ k - 1) * (p ^ k + 1) = p ^ (k + k) - 1 := by
        zify [h1, show 1 ≤ p ^ (k + k) by exact Nat.one_le_pow _ p hp.pos]
        rw [pow_add]; ring
      rw [this, h]
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨p ^ k + 1, hfac.symm⟩
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨p ^ k - 1, by rw [mul_comm, hfac]⟩
    have hi_le : i ≤ 1 := by
      by_contra hgt
      have hi2 : 2 ≤ i := by omega
      have h4_1 : 4 ∣ p ^ k - 1 := by rw [hi]; exact (show 2 ^ 2 ∣ 2 ^ i from Nat.pow_dvd_pow 2 hi2)
      have hj2 : 2 ≤ j := by
        have hij : i < j := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (by omega)
        omega
      have h4_2 : 4 ∣ p ^ k + 1 := by rw [hj]; exact (show 2 ^ 2 ∣ 2 ^ j from Nat.pow_dvd_pow 2 hj2)
      have h4_diff : 4 ∣ (p ^ k + 1) - (p ^ k - 1) := Nat.dvd_sub h4_2 h4_1
      rw [show (p ^ k + 1) - (p ^ k - 1) = 2 by omega] at h4_diff
      omega
    have hk : 1 ≤ k := by omega
    have hpk3 : 3 ≤ p ^ k := by
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
    have hi1 : i = 1 := by
      have : 2 ≤ 2 ^ i := by omega
      by_contra hne
      have hi0 : i = 0 := by omega
      subst hi0; norm_num at this
    subst hi1; simp at hi
    have hpk : p ^ k = 3 := by omega
    rw [pow_add, hpk]
    norm_num
  · right
    rw [Nat.not_even_iff_odd] at hfev
    have hgeom : (p - 1) * ∑ t ∈ Finset.range f, p ^ t = p ^ f - 1 := by
      have h1 : (∑ t ∈ Finset.range f, p ^ t) * (p - 1) + 1 = p ^ f := by
        zify [hp.one_le, show 1 ≤ p ^ f by exact Nat.one_le_pow f p hp.pos]
        have := geom_sum_mul (p : ℤ) f
        linarith
      rw [mul_comm]
      omega
    have hdvd : (∑ t ∈ Finset.range f, p ^ t) ∣ 2 ^ a := ⟨p - 1, by rw [mul_comm, hgeom, h]⟩
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hodd_sum : Odd (∑ t ∈ Finset.range f, p ^ t) := by
      have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
      have hmod2 : ∀ t : ℕ, p ^ t % 2 = 1 := fun t => Nat.odd_iff.mp (hp_odd'.pow)
      rw [Nat.odd_iff, Finset.sum_nat_mod]
      have : ∑ t ∈ Finset.range f, p ^ t % 2 = f := by simp [hmod2]
      rw [this]
      exact Nat.odd_iff.mp hfev
    have hm0 : m = 0 := by
      by_contra hne
      have hev : Even (2 ^ m) := even_iff_two_dvd.mpr (dvd_pow_self 2 hne)
      rw [← hm] at hev
      exact (Nat.not_even_iff_odd.mpr hodd_sum) hev
    subst hm0; simp at hm
    by_contra hfne
    have hf2 : 2 ≤ f := by omega
    have hge : 1 + p ≤ ∑ t ∈ Finset.range f, p ^ t := by
      have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range f := by
        intro x hx; simp at hx ⊢; omega
      have hle := Finset.sum_le_sum_of_subset (f := fun t => p ^ t) hsub
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero, pow_one] at hle
      exact hle
    have := hp.two_le
    omega

/-- If `2 ^ a + 1` is prime with `1 ≤ a`, then `a` is a power of `2`. -/
lemma fermat_prime_exp_pow_two {a : ℕ} (ha : 1 ≤ a) (hp : Nat.Prime (2 ^ a + 1)) :
    ∃ k : ℕ, a = 2 ^ k := by
  by_contra hnot
  have ha0 : a ≠ 0 := by omega
  let k := a.factorization 2
  let m := a / 2 ^ k
  have hdvd : 2 ^ k ∣ a := Nat.ordProj_dvd a 2
  have hmul : 2 ^ k * m = a := Nat.mul_div_cancel' hdvd
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hev
    have h2m : 2 ∣ m := by omega
    have h2k1 : 2 ^ (k + 1) ∣ a := by
      rw [← hmul, pow_succ]
      exact mul_dvd_mul_left (2 ^ k) h2m
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0).mp h2k1
    omega
  have hm_ne1 : m ≠ 1 := by
    intro h1; rw [h1, mul_one] at hmul; exact hnot ⟨k, hmul.symm⟩
  have hm3 : 3 ≤ m := by rcases hm_odd with ⟨r, hr⟩; omega
  let x := 2 ^ (2 ^ k)
  have hx2 : 2 ≤ x := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow k 2 (by norm_num))
  have hdiv : (x + 1) ∣ (x ^ m + 1) := by
    have h1 := hm_odd.nat_add_dvd_pow_add_pow x 1
    simpa using h1
  have hxm : x ^ m + 1 = 2 ^ a + 1 := by
    simp only [x, ← pow_mul, hmul]
  rw [hxm] at hdiv
  rcases hp.eq_one_or_self_of_dvd (x + 1) hdiv with h1 | hself
  · omega
  · have hlt : x ^ 1 < x ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one] at hlt
    omega

/-- Even `2 ^ (2k) - 1` cannot be an odd prime power for `k ≥ 2`. -/
lemma two_pow_even_sub_one_not_prime_pow {k r b : ℕ} (hk : 2 ≤ k) (hr : Nat.Prime r)
    (hr_odd : r ≠ 2) (h : 2 ^ (2 * k) - 1 = r ^ b) : False := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hfac : (2 ^ k - 1) * (2 ^ k + 1) = r ^ b := by
    have : (2 ^ k - 1) * (2 ^ k + 1) = 2 ^ (2 * k) - 1 := by
      zify [h1, show 1 ≤ 2 ^ (2 * k) by exact Nat.one_le_pow _ 2 (by norm_num)]
      rw [mul_comm 2 k, pow_mul]; ring
    rw [this, h]
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hr).mp ⟨2 ^ k + 1, hfac.symm⟩
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hr).mp ⟨2 ^ k - 1, by rw [mul_comm, hfac]⟩
  have h2k4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hi0 : i ≠ 0 := by intro h0; subst h0; simp at hi; omega
  have hj0 : j ≠ 0 := by intro h0; subst h0; simp at hj
  have hr1 : r ∣ 2 ^ k - 1 := by rw [hi]; exact dvd_pow_self r hi0
  have hr2 : r ∣ 2 ^ k + 1 := by rw [hj]; exact dvd_pow_self r hj0
  have hr_diff : r ∣ (2 ^ k + 1) - (2 ^ k - 1) := Nat.dvd_sub hr2 hr1
  rw [show (2 ^ k + 1) - (2 ^ k - 1) = 2 by omega] at hr_diff
  exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr_diff)

/-- Forward direction for `PSL(2, F)`: if `HasSylowDegrees (PSL2 F)` and `4 ≤ |F|`,
    then `|F| ∈ {4, 5, 7, 8, 9, 17}`. -/
theorem psl2_sylow_implies_mem_six {F : Type} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) (hsylow : HasSylowDegrees (PSL2 F)) :
    Fintype.card F ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ) := by
  let q := Fintype.card F
  have hq4 : 4 ≤ q := hq
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, hp, hq_pow'⟩ := FiniteField.card F (ringChar F)
  let p := ringChar F
  have hq_pow : q = p ^ (n : ℕ) := hq_pow'
  have hfn : 1 ≤ (n : ℕ) := n.pos
  have hprime_lb : ∀ r : ℕ, Nat.Prime r → r ∣ Nat.card (PSL2 F) →
      (if Even q then q - 1 else (q - 1) / 2) ≤ r ^ (Nat.card (PSL2 F)).factorization r := by
    intro r hr hdvd
    have hdeg := hsylow r hr hdvd
    have h1lt : 1 < r ^ (Nat.card (PSL2 F)).factorization r := by
      have hexp : 1 ≤ (Nat.card (PSL2 F)).factorization r := by
        have hpos : 0 < Nat.card (PSL2 F) := by
          rw [card_PSL2]
          have hmul_pos : 2 ≤ Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
            have h1 : 4 * 3 * 5 ≤ Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) :=
              Nat.mul_le_mul (Nat.mul_le_mul hq (by omega)) (by omega)
            omega
          by_cases hev : Even (Fintype.card F)
          · rw [if_pos hev]; omega
          · rw [if_neg hev]; omega
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
          ((Nat.mem_primeFactors.mpr ⟨hr, hdvd, hpos.ne'⟩) |> fun h =>
            Nat.support_factorization (Nat.card (PSL2 F)) ▸ h))
      calc 1 < r := hr.one_lt
        _ = r ^ 1 := (pow_one r).symm
        _ ≤ r ^ (Nat.card (PSL2 F)).factorization r := Nat.pow_le_pow_right hr.pos hexp
    exact psl2_min_deg hq h1lt hdeg
  have hfact_mul_coprime : ∀ {a b r : ℕ}, Nat.Prime r → a ≠ 0 → b ≠ 0 → Nat.Coprime a b → r ∣ a →
      (a * b).factorization r = a.factorization r := by
    intro a b r hr ha hb hcop hdvd
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hnot : ¬ (r ∣ b) := by
      intro hrb
      have h1 : r ∣ Nat.gcd a b := Nat.dvd_gcd hdvd hrb
      rw [hcop.gcd_eq_one] at h1
      exact hr.not_dvd_one h1
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
  by_cases hev : Even q
  · have hp2 : p = 2 := by
      have h2q : 2 ∣ p ^ (n : ℕ) := hq_pow ▸ even_iff_two_dvd.mp hev
      exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.prime_two.dvd_of_dvd_pow h2q)).symm
    have hq2 : q = 2 ^ (n : ℕ) := by simpa [hp2] using hq_pow
    have hn2 : 2 ≤ (n : ℕ) := by
      by_contra hlt
      have hn1 : (n : ℕ) = 1 := by omega
      rw [hn1] at hq2; omega
    have hcard : Nat.card (PSL2 F) = q * (q - 1) * (q + 1) := by rw [card_PSL2, if_pos hev]
    have hcop_sub_add : Nat.Coprime (q - 1) (q + 1) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hd1 : Nat.gcd (q - 1) (q + 1) ∣ (q + 1) - (q - 1) :=
        Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      rw [show (q + 1) - (q - 1) = 2 by omega] at hd1
      have hodd : ¬ (2 ∣ q - 1) := by rcases hev with ⟨k, hk⟩; omega
      have hd_le : Nat.gcd (q - 1) (q + 1) ≤ 2 := Nat.le_of_dvd (by norm_num) hd1
      have hpos : 0 < Nat.gcd (q - 1) (q + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
      have hne2 : Nat.gcd (q - 1) (q + 1) ≠ 2 := fun h2 => hodd (h2 ▸ Nat.gcd_dvd_left _ _)
      omega
    have hcop_sub : Nat.Coprime (q - 1) (q * (q + 1)) := by
      refine Nat.Coprime.mul_right ?_ hcop_sub_add
      have : Nat.Coprime (q - 1) (q - 1 + 1) := by simp
      rwa [Nat.sub_add_cancel (by omega)] at this
    have hcop_add : Nat.Coprime (q + 1) (q * (q - 1)) := by
      refine Nat.Coprime.mul_right ?_ (Nat.coprime_comm.mp hcop_sub_add)
      simp [Nat.coprime_self_add_left]
    let r := (q - 1).minFac
    have hr : Nat.Prime r := Nat.minFac_prime (by omega)
    have hrdvd : r ∣ q - 1 := Nat.minFac_dvd (q - 1)
    have hrcard : r ∣ Nat.card (PSL2 F) := by
      rw [hcard]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrdvd q) (q + 1)
    have hrfact : (Nat.card (PSL2 F)).factorization r = (q - 1).factorization r := by
      rw [hcard, show q * (q - 1) * (q + 1) = (q - 1) * (q * (q + 1)) by ring]
      exact hfact_mul_coprime hr (by omega) (Nat.mul_ne_zero (by omega) (by omega)) hcop_sub hrdvd
    have hrlb : q - 1 ≤ r ^ (q - 1).factorization r := by
      have := hprime_lb r hr hrcard
      rwa [if_pos hev, hrfact] at this
    have hrle : r ^ (q - 1).factorization r ≤ q - 1 :=
      Nat.le_of_dvd (by omega) (Nat.ordProj_dvd (q - 1) r)
    have hqsub_pow : q - 1 = r ^ (q - 1).factorization r := le_antisymm hrlb hrle
    let s := (q + 1).minFac
    have hs : Nat.Prime s := Nat.minFac_prime (by omega)
    have hsdvd : s ∣ q + 1 := Nat.minFac_dvd (q + 1)
    have hscard : s ∣ Nat.card (PSL2 F) := by rw [hcard]; exact dvd_mul_of_dvd_right hsdvd _
    have hsfact : (Nat.card (PSL2 F)).factorization s = (q + 1).factorization s := by
      rw [hcard, mul_comm (q * (q - 1)) (q + 1)]
      exact hfact_mul_coprime hs (by omega) (Nat.mul_ne_zero (by omega) (by omega)) hcop_add hsdvd
    have hslb : q - 1 ≤ s ^ (q + 1).factorization s := by
      have := hprime_lb s hs hscard
      rwa [if_pos hev, hsfact] at this
    have hqadd_pow : q + 1 = s ^ (q + 1).factorization s := by
      rcases Nat.ordProj_dvd (q + 1) s with ⟨u, hu⟩
      have hu1 : u = 1 := by
        have hpos : 0 < u := by
          by_contra h0; have : u = 0 := by omega
          rw [this, mul_zero] at hu; omega
        by_contra hne
        have hu2 : 2 ≤ u := by omega
        have : 2 * (q - 1) ≤ q + 1 := by
          calc 2 * (q - 1) ≤ u * s ^ (q + 1).factorization s := Nat.mul_le_mul hu2 hslb
            _ = q + 1 := by rw [mul_comm, ← hu]
        omega
      rw [hu1, mul_one] at hu
      exact hu
    by_cases hnev : Even (n : ℕ)
    · rcases hnev with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by omega
      have h3dvd : 3 ∣ q - 1 := by
        have hpow : ∀ m : ℕ, 2 ^ (2 * m) % 3 = 1 := by
          intro m; induction m with
          | zero => decide
          | succ m ih =>
            rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, Nat.mul_mod, ih]; decide
        have h1 : q % 3 = 1 := by rw [hq2, hk, show k + k = 2 * k by ring]; exact hpow k
        omega
      have hr3 : r = 3 := by
        rw [hqsub_pow] at h3dvd
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp
          (Nat.prime_three.dvd_of_dvd_pow h3dvd)).symm
      have h3eq : 2 ^ (2 * k) - 1 = 3 ^ (q - 1).factorization r := by
        calc 2 ^ (2 * k) - 1 = q - 1 := by rw [hq2, hk, show k + k = 2 * k by ring]
          _ = r ^ (q - 1).factorization r := hqsub_pow
          _ = 3 ^ (q - 1).factorization r := by rw [hr3]
      have hk_eq : k = 1 := two_pow_sub_one_eq_three_pow hk1 h3eq
      have hq4' : q = 4 := by rw [hq2, hk, hk_eq]; norm_num
      change q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)
      rw [hq4']; decide
    · rw [Nat.not_even_iff_odd] at hnev
      have hn3 : 3 ≤ (n : ℕ) := by rcases hnev with ⟨k, hk⟩; omega
      have h3dvd : 3 ∣ q + 1 := by
        rcases hnev with ⟨k, hk⟩
        have hpow : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
          intro m; induction m with
          | zero => decide
          | succ m ih =>
            rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]; decide
        have h1 : q % 3 = 2 := by rw [hq2, hk]; exact hpow k
        omega
      have hs3 : s = 3 := by
        rw [hqadd_pow] at h3dvd
        exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp
          (Nat.prime_three.dvd_of_dvd_pow h3dvd)).symm
      have h3eq : 2 ^ (n : ℕ) + 1 = 3 ^ (q + 1).factorization s := by
        calc 2 ^ (n : ℕ) + 1 = q + 1 := by rw [hq2]
          _ = s ^ (q + 1).factorization s := hqadd_pow
          _ = 3 ^ (q + 1).factorization s := by rw [hs3]
      have hn_eq : (n : ℕ) = 3 := two_pow_add_one_eq_three_pow hn3 h3eq
      have hq8 : q = 8 := by rw [hq2, hn_eq]; norm_num
      change q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)
      rw [hq8]; decide
  · have hq_odd : Odd q := Nat.not_even_iff_odd.mp hev
    have hp_odd : p ≠ 2 := by
      intro hp2
      apply hev
      rw [hq_pow, hp2, even_iff_two_dvd]
      exact dvd_pow_self 2 (PNat.ne_zero n)
    have hq5 : 5 ≤ q := by rcases hq_odd with ⟨k, hk⟩; omega
    have hcard : Nat.card (PSL2 F) = q * (q - 1) * (q + 1) / 2 := by rw [card_PSL2, if_neg hev]
    by_cases hmod4 : q % 4 = 1
    · let m := (q + 1) / 2
      have hm_eq : 2 * m = q + 1 := by omega
      have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
      have hm3 : 3 ≤ m := by omega
      have hcard_eq : Nat.card (PSL2 F) = q * (q - 1) * m := by
        rw [hcard, ← hm_eq]
        have : q * (q - 1) * (2 * m) = 2 * (q * (q - 1) * m) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      have hcop_sub_m : Nat.Coprime (q - 1) m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : Nat.gcd (q - 1) m ∣ 2 := by
          have hd1 : Nat.gcd (q - 1) m ∣ q - 1 := Nat.gcd_dvd_left _ _
          have hd2 : Nat.gcd (q - 1) m ∣ 2 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
          rw [hm_eq] at hd2
          have := Nat.dvd_sub hd2 hd1
          rwa [show q + 1 - (q - 1) = 2 by omega] at this
        have hnot2 : ¬ (2 ∣ m) := by rcases hm_odd with ⟨k, hk⟩; omega
        have hpos : 0 < Nat.gcd (q - 1) m := Nat.gcd_pos_of_pos_left _ (by omega)
        have hle : Nat.gcd (q - 1) m ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        have hne2 : Nat.gcd (q - 1) m ≠ 2 := fun h2 => hnot2 (h2 ▸ Nat.gcd_dvd_right _ _)
        omega
      have hcop_sub : Nat.Coprime (q - 1) (q * m) := by
        refine Nat.Coprime.mul_right ?_ hcop_sub_m
        have : Nat.Coprime (q - 1) (q - 1 + 1) := by simp
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hcop_m : Nat.Coprime m (q * (q - 1)) := by
        refine Nat.Coprime.mul_right ?_ (Nat.coprime_comm.mp hcop_sub_m)
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : Nat.gcd m q ∣ 1 := by
          have hd1 : Nat.gcd m q ∣ 2 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
          rw [hm_eq] at hd1
          have := Nat.dvd_sub hd1 (Nat.gcd_dvd_right _ _)
          rwa [show q + 1 - q = 1 by omega] at this
        exact Nat.eq_one_of_dvd_one hd
      let a := (q - 1).factorization 2
      have h2dvd : 2 ∣ q - 1 := by omega
      have h2card : 2 ∣ Nat.card (PSL2 F) := by
        rw [hcard_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h2dvd q) m
      have h2fact : (Nat.card (PSL2 F)).factorization 2 = a := by
        rw [hcard_eq, show q * (q - 1) * m = (q - 1) * (q * m) by ring]
        exact hfact_mul_coprime Nat.prime_two (by omega) (Nat.mul_ne_zero (by omega) (by omega)) hcop_sub h2dvd
      have h2lb : (q - 1) / 2 ≤ 2 ^ a := by
        have := hprime_lb 2 Nat.prime_two h2card
        rwa [if_neg hev, h2fact] at this
      have hqsub_eq : q - 1 = 2 ^ a := by
        rcases Nat.ordProj_dvd (q - 1) 2 with ⟨u, hu⟩
        have hu_odd : ¬ (2 ∣ u) := by
          intro h2u
          have h2a1 : 2 ^ (a + 1) ∣ q - 1 := by
            rw [hu, pow_succ]
            exact mul_dvd_mul_left (2 ^ a) h2u
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2a1
          omega
        have hu1 : u = 1 := by
          have hpos : 0 < u := by
            by_contra h0; have : u = 0 := by omega
            rw [this, mul_zero] at hu; omega
          by_contra hne
          have hu3 : 3 ≤ u := by omega
          have h1 : 3 * ((q - 1) / 2) ≤ q - 1 := by
            calc 3 * ((q - 1) / 2) ≤ u * 2 ^ a := Nat.mul_le_mul hu3 h2lb
              _ = q - 1 := by rw [mul_comm, ← hu]
          omega
        rw [hu, hu1, mul_one]
      have ha2 : 2 ≤ a := by
        have h4 : 4 ∣ q - 1 := by omega
        rw [hqsub_eq] at h4
        by_contra hlt
        have : a ≤ 1 := by omega
        interval_cases a <;> omega
      let s := m.minFac
      have hs : Nat.Prime s := Nat.minFac_prime (by omega)
      have hsdvd : s ∣ m := Nat.minFac_dvd m
      have hscard : s ∣ Nat.card (PSL2 F) := by rw [hcard_eq]; exact dvd_mul_of_dvd_right hsdvd _
      have hsfact : (Nat.card (PSL2 F)).factorization s = m.factorization s := by
        rw [hcard_eq, mul_comm (q * (q - 1)) m]
        exact hfact_mul_coprime hs (by omega) (Nat.mul_ne_zero (by omega) (by omega)) hcop_m hsdvd
      have hslb : (q - 1) / 2 ≤ s ^ m.factorization s := by
        have := hprime_lb s hs hscard
        rwa [if_neg hev, hsfact] at this
      have hm_pow : m = s ^ m.factorization s := by
        rcases Nat.ordProj_dvd m s with ⟨v, hv⟩
        have hv1 : v = 1 := by
          have hpos : 0 < v := by
            by_contra h0; have : v = 0 := by omega
            rw [this, mul_zero] at hv; omega
          have hv_odd : Odd v := by
            rcases hm_odd with ⟨r, hr⟩
            by_contra hne
            have h2v : 2 ∣ v := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hne)
            have h2m : 2 ∣ m := hv ▸ dvd_mul_of_dvd_right h2v _
            omega
          by_contra hne
          have hv3 : 3 ≤ v := by rcases hv_odd with ⟨r, hr⟩; omega
          have : 3 * ((q - 1) / 2) ≤ m := by
            calc 3 * ((q - 1) / 2) ≤ v * s ^ m.factorization s := Nat.mul_le_mul hv3 hslb
              _ = m := by rw [mul_comm, ← hv]
          omega
        rw [hv1, mul_one] at hv
        exact hv
      have hpf_sub : p ^ (n : ℕ) - 1 = 2 ^ a := by rw [← hq_pow, hqsub_eq]
      rcases odd_prime_pow_sub_one_eq_two_pow hp hp_odd hfn hpf_sub with hq9 | hn1
      · have hq9' : q = 9 := hq_pow.trans hq9
        change q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)
        rw [hq9']; decide
      · have hqp : q = p := by rw [hq_pow, hn1, pow_one]
        have hp_ferm : Nat.Prime (2 ^ a + 1) := by
          have : 2 ^ a + 1 = p := by omega
          rwa [this]
        obtain ⟨k, hk⟩ := fermat_prime_exp_pow_two (by omega : 1 ≤ a) hp_ferm
        by_cases hk1 : k = 1
        · have hq5' : q = 5 := by rw [hk1] at hk; rw [hk] at hqsub_eq; omega
          change q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)
          rw [hq5']; decide
        · by_cases hk2 : k = 2
          · have hq17 : q = 17 := by rw [hk2] at hk; rw [hk] at hqsub_eq; omega
            change q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)
            rw [hq17]; decide
          · exfalso
            have hk3 : 3 ≤ k := by
              have hk0 : k ≠ 0 := by intro h0; rw [h0] at hk; omega
              omega
            have ha8 : 8 ≤ a := by
              rw [hk]
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3
            have ha_even : Even a := by
              rw [hk, even_iff_two_dvd]
              exact dvd_pow_self 2 (by omega)
            have ha1_odd : Odd (a - 1) := by rcases ha_even with ⟨t, ht⟩; exact ⟨t - 1, by omega⟩
            have hm_eq_2pow : m = 2 ^ (a - 1) + 1 := by
              have h2a : 2 ^ a = 2 * 2 ^ (a - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ a)]
                rw [pow_succ, mul_comm]
              omega
            have hm_eq2 : 2 ^ (a - 1) + 1 = s ^ m.factorization s := hm_eq_2pow.symm.trans hm_pow
            have h3dvd : 3 ∣ s ^ m.factorization s := by
              rw [← hm_eq2]
              rcases ha1_odd with ⟨t, ht⟩
              rw [ht]
              have hpow : ∀ u : ℕ, 2 ^ (2 * u + 1) % 3 = 2 := by
                intro u; induction u with
                | zero => decide
                | succ u ih =>
                  rw [show 2 * (u + 1) + 1 = (2 * u + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]; decide
              exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow t])
            have hs3 : s = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hs).mp
              (Nat.prime_three.dvd_of_dvd_pow h3dvd)).symm
            have h3eq : 2 ^ (a - 1) + 1 = 3 ^ m.factorization s := by rw [hm_eq2, hs3]
            have ha1_eq3 := two_pow_add_one_eq_three_pow (by omega : 3 ≤ a - 1) h3eq
            omega
    · have hmod4' : q % 4 = 3 := by rcases hq_odd with ⟨k, hk⟩; omega
      have hq7 : 7 ≤ q := by omega
      let m := (q - 1) / 2
      have hm_eq : 2 * m = q - 1 := by omega
      have hm_odd : Odd m := by rw [Nat.odd_iff]; omega
      have hm3 : 3 ≤ m := by omega
      have hcard_eq : Nat.card (PSL2 F) = q * m * (q + 1) := by
        rw [hcard, ← hm_eq]
        have : q * (2 * m) * (q + 1) = 2 * (q * m * (q + 1)) := by ring
        rw [this, Nat.mul_div_right _ (by norm_num)]
      have hcop_add_m : Nat.Coprime (q + 1) m := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : Nat.gcd (q + 1) m ∣ 2 := by
          have hd1 : Nat.gcd (q + 1) m ∣ q + 1 := Nat.gcd_dvd_left _ _
          have hd2 : Nat.gcd (q + 1) m ∣ 2 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) 2
          rw [hm_eq] at hd2
          have := Nat.dvd_sub hd1 hd2
          rwa [show q + 1 - (q - 1) = 2 by omega] at this
        have hnot2 : ¬ (2 ∣ m) := by rcases hm_odd with ⟨k, hk⟩; omega
        have hpos : 0 < Nat.gcd (q + 1) m := Nat.gcd_pos_of_pos_left _ (by omega)
        have hle : Nat.gcd (q + 1) m ≤ 2 := Nat.le_of_dvd (by norm_num) hd
        have hne2 : Nat.gcd (q + 1) m ≠ 2 := fun h2 => hnot2 (h2 ▸ Nat.gcd_dvd_right _ _)
        omega
      have hcop_add : Nat.Coprime (q + 1) (q * m) := by
        refine Nat.Coprime.mul_right ?_ hcop_add_m
        simp [Nat.coprime_self_add_left]
      have hcop_m : Nat.Coprime m (q * (q + 1)) := by
        refine Nat.Coprime.mul_right ?_ (Nat.coprime_comm.mp hcop_add_m)
        rw [Nat.coprime_iff_gcd_eq_one]
        have hd : Nat.gcd m q ∣ 1 := by
          have hd1 : Nat.gcd m q ∣ 2 * m := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) 2
          rw [hm_eq] at hd1
          have := Nat.dvd_sub (Nat.gcd_dvd_right _ _) hd1
          rwa [show q - (q - 1) = 1 by omega] at this
        exact Nat.eq_one_of_dvd_one hd
      let a := (q + 1).factorization 2
      have h2dvd : 2 ∣ q + 1 := by omega
      have h2card : 2 ∣ Nat.card (PSL2 F) := by rw [hcard_eq]; exact dvd_mul_of_dvd_right h2dvd _
      have h2fact : (Nat.card (PSL2 F)).factorization 2 = a := by
        rw [hcard_eq, mul_comm (q * m) (q + 1)]
        exact hfact_mul_coprime Nat.prime_two (by omega) (Nat.mul_ne_zero (by omega) (by omega)) hcop_add h2dvd
      have h2lb : m ≤ 2 ^ a := by
        have := hprime_lb 2 Nat.prime_two h2card
        rwa [if_neg hev, h2fact] at this
      have hqadd_eq : q + 1 = 2 ^ a := by
        rcases Nat.ordProj_dvd (q + 1) 2 with ⟨u, hu⟩
        have hu_odd : ¬ (2 ∣ u) := by
          intro h2u
          have h2a1 : 2 ^ (a + 1) ∣ q + 1 := by
            rw [hu, pow_succ]
            exact mul_dvd_mul_left (2 ^ a) h2u
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h2a1
          omega
        have hu1 : u = 1 := by
          have hpos : 0 < u := by
            by_contra h0; have : u = 0 := by omega
            rw [this, mul_zero] at hu; omega
          by_contra hne
          have hu3 : 3 ≤ u := by omega
          have : 3 * m ≤ q + 1 := by
            calc 3 * m ≤ u * 2 ^ a := Nat.mul_le_mul hu3 h2lb
              _ = q + 1 := by rw [mul_comm, ← hu]
          omega
        rw [hu, hu1, mul_one]
      have ha3 : 3 ≤ a := by
        by_contra hlt
        have : a ≤ 2 := by omega
        interval_cases a <;> omega
      let r := m.minFac
      have hr : Nat.Prime r := Nat.minFac_prime (by omega)
      have hrdvd : r ∣ m := Nat.minFac_dvd m
      have hr_odd : r ≠ 2 := by
        intro h2
        rw [h2] at hrdvd
        rcases hm_odd with ⟨k, hk⟩; omega
      have hrcard : r ∣ Nat.card (PSL2 F) := by
        rw [hcard_eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hrdvd q) (q + 1)
      have hrfact : (Nat.card (PSL2 F)).factorization r = m.factorization r := by
        rw [hcard_eq, show q * m * (q + 1) = m * (q * (q + 1)) by ring]
        exact hfact_mul_coprime hr (by omega) (Nat.mul_ne_zero (by omega) (by omega)) hcop_m hrdvd
      have hrlb : m ≤ r ^ m.factorization r := by
        have := hprime_lb r hr hrcard
        rwa [if_neg hev, hrfact] at this
      have hrle : r ^ m.factorization r ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m r)
      have hm_pow : m = r ^ m.factorization r := le_antisymm hrlb hrle
      by_cases ha_eq3 : a = 3
      · have hq7' : q = 7 := by rw [ha_eq3] at hqadd_eq; omega
        change q ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)
        rw [hq7']; decide
      · exfalso
        have ha4 : 4 ≤ a := by omega
        by_cases ha_ev : Even a
        · rcases ha_ev with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by omega
          have hq_eq : 2 ^ (2 * k) - 1 = p ^ (n : ℕ) := by
            rw [← hq_pow, show 2 * k = k + k by ring, ← hk]
            omega
          exact two_pow_even_sub_one_not_prime_pow hk2 hp hp_odd hq_eq
        · rw [Nat.not_even_iff_odd] at ha_ev
          rcases ha_ev with ⟨k, hk⟩
          have hk2 : 2 ≤ k := by omega
          have h2a : 2 ^ a = 2 * 2 ^ (2 * k) := by
            rw [hk, pow_succ, mul_comm]
          have hm_eq2 : 2 ^ (2 * k) - 1 = r ^ m.factorization r := by
            have hm_sub : m = 2 ^ (2 * k) - 1 := by omega
            exact hm_sub.symm.trans hm_pow
          exact two_pow_even_sub_one_not_prime_pow hk2 hr hr_odd hm_eq2

end NumberTheory

end MO232254

namespace MO232254
open scoped BigOperators Matrix
open OMA.S_mo_232254

section Characters

/-- Existence of a nontrivial additive character `ψ : Multiplicative F →* ℂ` via the regular
    representation of `Multiplicative F` on `F → ℂ`. -/
lemma exists_nontrivial_addChar {F : Type*} [Field F] [Fintype F] :
    ∃ ψ : Multiplicative F →* ℂ, ψ ≠ 1 := by
  classical
  let ρReg : Representation ℂ (Multiplicative F) (F → ℂ) :=
    { toFun := fun a =>
        { toFun := fun f x => f (x - Multiplicative.toAdd a)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by apply LinearMap.ext; intro f; funext x; simp
      map_mul' := fun a b => by
        apply LinearMap.ext; intro f; funext x
        change f (x - (Multiplicative.toAdd a + Multiplicative.toAdd b)) =
          f (x - Multiplicative.toAdd a - Multiplicative.toAdd b)
        ring_nf }
  have hnontriv : ∃ a : Multiplicative F, ρReg a ≠ 1 := by
    refine ⟨Multiplicative.ofAdd (1 : F), ?_⟩
    intro h1
    have hval := congrFun (congrArg (fun T : (F → ℂ) →ₗ[ℂ] (F → ℂ) => T (Pi.single (0 : F) (1 : ℂ))) h1) (1 : F)
    simp [ρReg] at hval
  obtain ⟨ψ, hψne, _⟩ := exists_nontrivial_weightSpace ρReg hnontriv
  exact ⟨ψ, hψne⟩

/-- Helper notation for an additive character evaluated on `F`. -/
def evalAddChar {F : Type*} [Field F] (ψ : Multiplicative F →* ℂ) (x : F) : ℂ :=
  ψ (Multiplicative.ofAdd x)

lemma evalAddChar_zero {F : Type*} [Field F] (ψ : Multiplicative F →* ℂ) : evalAddChar ψ 0 = 1 := by
  simp [evalAddChar]

lemma evalAddChar_add {F : Type*} [Field F] (ψ : Multiplicative F →* ℂ) (x y : F) :
    evalAddChar ψ (x + y) = evalAddChar ψ x * evalAddChar ψ y := by
  simp [evalAddChar, ofAdd_add]

lemma evalAddChar_ne_zero {F : Type*} [Field F] (ψ : Multiplicative F →* ℂ) (x : F) :
    evalAddChar ψ x ≠ 0 := by
  intro h0
  have h1 : (1 : ℂ) = 0 := by
    calc (1 : ℂ) = evalAddChar ψ 0 := (evalAddChar_zero ψ).symm
      _ = evalAddChar ψ (x + (-x)) := by rw [add_neg_cancel]
      _ = evalAddChar ψ x * evalAddChar ψ (-x) := evalAddChar_add ψ x (-x)
      _ = 0 := by rw [h0, zero_mul]
  exact one_ne_zero h1

lemma evalAddChar_neg {F : Type*} [Field F] (ψ : Multiplicative F →* ℂ) (x : F) :
    evalAddChar ψ (-x) = (evalAddChar ψ x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← evalAddChar_add, neg_add_cancel, evalAddChar_zero]

lemma evalAddChar_star {F : Type*} [Field F] [Fintype F] (ψ : Multiplicative F →* ℂ) (x : F) :
    star (evalAddChar ψ x) = evalAddChar ψ (-x) := by
  let g : Multiplicative F := Multiplicative.ofAdd x
  let m := orderOf g
  have hm : 0 < m := orderOf_pos g
  have hpow : (evalAddChar ψ x) ^ m = 1 := by
    change (ψ g) ^ m = 1
    rw [← map_pow, pow_orderOf_eq_one, map_one]
  have hnorm : ‖evalAddChar ψ x‖ = 1 := by
    have h1 : ‖evalAddChar ψ x‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
    have hnn : 0 ≤ ‖evalAddChar ψ x‖ := norm_nonneg _
    exact (pow_eq_one_iff_of_nonneg hnn hm.ne').mp h1
  have hns : Complex.normSq (evalAddChar ψ x) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hmul : star (evalAddChar ψ x) * evalAddChar ψ x = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, hns]; norm_num
  rw [evalAddChar_neg]
  exact eq_inv_of_mul_eq_one_left hmul

open Classical in
lemma sum_evalAddChar_mul {F : Type*} [Field F] [Fintype F]
    (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1) (a : F) :
    ∑ x : F, evalAddChar ψ (a * x) = if a = 0 then (Fintype.card F : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [evalAddChar_zero]
  · rw [if_neg ha]
    have hex : ∃ b : F, evalAddChar ψ b ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hψ
      apply MonoidHom.ext
      intro x
      exact hall (Multiplicative.toAdd x)
    rcases hex with ⟨b, hb⟩
    have hshift : evalAddChar ψ b * ∑ x : F, evalAddChar ψ (a * x) =
        ∑ x : F, evalAddChar ψ (a * x) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (a⁻¹ * b)) _ _ (fun x => ?_)
      change evalAddChar ψ b * evalAddChar ψ (a * x) = evalAddChar ψ (a * (x + a⁻¹ * b))
      rw [← evalAddChar_add]
      congr 1
      field_simp [ha]; ring
    have hsub : (evalAddChar ψ b - 1) * ∑ x : F, evalAddChar ψ (a * x) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hb)

/-- Character on a finite cyclic group `C` sending a generator `g` to `exp(2πi * k / |C|)`. -/
lemma exists_cyclic_char {C : Type*} [CommGroup C] [Fintype C] [IsCyclic C] (k : ℕ) :
    ∃ (g : C) (χ : C →* ℂ), (∀ x : C, ∃ i : ℕ, g ^ i = x) ∧
      χ g = Complex.exp (2 * Real.pi * Complex.I * k / Fintype.card C) ∧
      ∀ x : C, χ x ≠ 0 := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := C)
  let m := Fintype.card C
  have hm : 0 < m := Fintype.card_pos
  have hmne : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hord : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg]
    exact Nat.card_eq_fintype_card
  have hsurj : ∀ x : C, ∃ i : ℕ, g ^ i = x := by
    intro x
    obtain ⟨z, hz⟩ := hg x
    let r : ℕ := (z % (m : ℤ)).toNat
    refine ⟨r, ?_⟩
    have hrm : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
    have hdiv : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
      rw [hrm]; exact (Int.mul_ediv_add_emod z (m : ℤ)).symm
    have hgm : g ^ m = 1 := hord ▸ pow_orderOf_eq_one g
    calc g ^ r = g ^ (r : ℤ) := (zpow_natCast g r).symm
      _ = g ^ ((m : ℤ) * (z / (m : ℤ)) + (r : ℤ)) := by
          rw [zpow_add, zpow_mul, zpow_natCast g m, hgm, one_zpow, one_mul]
      _ = g ^ z := by rw [← hdiv]
      _ = x := hz
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * k / m)
  have hζm : ζ ^ m = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have : (m : ℂ) * (2 * Real.pi * Complex.I * k / m) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hmne]
    rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hwell : ∀ i j : ℕ, g ^ i = g ^ j → ζ ^ i = ζ ^ j := by
    intro i j hij
    have hmod : i % m = j % m := by
      have h1 : g ^ (i % m) = g ^ (j % m) := by
        rw [← hord, pow_mod_orderOf g i, pow_mod_orderOf g j, hij]
      -- Injectivity of `r ↦ g ^ r` on `0 ≤ r < m = orderOf g`
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : g ^ (j % m - i % m) = 1 := by
          apply mul_left_cancel (a := g ^ (i % m))
          rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hord] at hdvd
        have hltm : j % m - i % m < m := by
          have := Nat.mod_lt j hm; omega
        have hpos : 0 < j % m - i % m := by omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
      · have hdiff : g ^ (i % m - j % m) = 1 := by
          apply mul_left_cancel (a := g ^ (j % m))
          rw [← pow_add, Nat.add_sub_cancel' hgt.le, mul_one, h1]
        have hdvd := orderOf_dvd_of_pow_eq_one hdiff
        rw [hord] at hdvd
        have hltm : i % m - j % m < m := by
          have := Nat.mod_lt i hm; omega
        have hpos : 0 < i % m - j % m := by omega
        exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
    have hpow_mod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % m) := by
      intro n
      conv_lhs => rw [← Nat.div_add_mod n m]
      rw [pow_add, pow_mul, hζm, one_pow, one_mul]
    rw [hpow_mod i, hpow_mod j, hmod]
  let idx : C → ℕ := fun x => Classical.choose (hsurj x)
  have hidx : ∀ x : C, g ^ idx x = x := fun x => Classical.choose_spec (hsurj x)
  let χ : C →* ℂ :=
    { toFun := fun x => ζ ^ idx x
      map_one' := by
        have h1 : g ^ idx (1 : C) = g ^ 0 := by rw [hidx, pow_zero]
        rw [hwell _ _ h1, pow_zero]
      map_mul' := fun x y => by
        have h1 : g ^ idx (x * y) = g ^ (idx x + idx y) := by
          rw [hidx, pow_add, hidx, hidx]
        rw [hwell _ _ h1, pow_add] }
  refine ⟨g, χ, hsurj, ?_, ?_⟩
  · have h1 : g ^ idx g = g ^ 1 := by rw [hidx, pow_one]
    change ζ ^ idx g = ζ
    rw [hwell _ _ h1, pow_one]
  · intro x
    change ζ ^ idx x ≠ 0
    exact pow_ne_zero _ (Complex.exp_ne_zero _)

/-- Helper: `exp(2πi * r / m) ≠ 1` when `0 < r < m`. -/
lemma exp_two_pi_I_mul_div_ne_one {r m : ℕ} (hr0 : 0 < r) (hrm : r < m) :
    Complex.exp (2 * Real.pi * Complex.I * r / m) ≠ 1 := by
  intro h1
  have hexp : Complex.exp (↑(2 * Real.pi * (r : ℝ) / m) * Complex.I) = 1 := by
    have : (2 * Real.pi * Complex.I * (r : ℂ) / (m : ℂ)) =
        ↑(2 * Real.pi * (r : ℝ) / m) * Complex.I := by push_cast; ring
    rwa [← this]
  rw [Complex.exp_eq_one_iff] at hexp
  rcases hexp with ⟨q, hq⟩
  have hIm := congrArg Complex.im hq
  have hL : Complex.im (↑(2 * Real.pi * (r : ℝ) / (m : ℝ)) * Complex.I) =
      2 * Real.pi * (r : ℝ) / (m : ℝ) := by simp
  have hR : Complex.im ((q : ℂ) * (2 * Real.pi * Complex.I)) = (q : ℝ) * (2 * Real.pi) := by
    have : (q : ℂ) * (2 * Real.pi * Complex.I) = (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; simp
  rw [hL, hR] at hIm
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hdiv : (r : ℝ) / (m : ℝ) = (q : ℝ) := by
    apply mul_left_cancel₀ hpi
    linarith [show 2 * Real.pi * ((r : ℝ) / (m : ℝ)) = 2 * Real.pi * (r : ℝ) / (m : ℝ) by ring]
  have hr_eq : (r : ℝ) = (q : ℝ) * (m : ℝ) := (div_eq_iff hmR).mp hdiv
  have hrZ : (r : ℤ) = q * (m : ℤ) := by exact_mod_cast hr_eq
  have hq0 : 0 < q := by nlinarith
  nlinarith

/-- Existence of a principal-series character `χ : Fˣ →* ℂ` with `χ (-1) = 1` and `χ² ≠ 1`
    whenever `3 ≤ (if Even |F| then |F| - 1 else (|F| - 1) / 2)`. -/
lemma exists_ps_char {F : Type*} [Field F] [Fintype F]
    (hsize : 3 ≤ if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2) :
    ∃ χ : Fˣ →* ℂ, χ (-1) = 1 ∧ (∃ a : Fˣ, χ a ^ 2 ≠ 1) ∧ ∀ a : Fˣ, χ a ≠ 0 := by
  classical
  let q := Fintype.card F
  let k : ℕ := if Even q then 1 else 2
  obtain ⟨g, χ, hsurj, hχg, hχne⟩ := exists_cyclic_char (C := Fˣ) k
  have hcard : Fintype.card Fˣ = q - 1 := Fintype.card_units (α := F)
  refine ⟨χ, ?_, ?_, hχne⟩
  · by_cases hev : Even q
    · have h1 : (-1 : Fˣ) = 1 := Units.ext (even_card_iff_neg_one_eq_one.mp hev)
      rw [h1, map_one]
    · obtain ⟨i, hi⟩ := hsurj (-1)
      have hsq : g ^ (2 * i) = 1 := by rw [mul_comm, pow_mul, hi]; simp
      have hord : orderOf g = q - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers (fun x => by
          obtain ⟨r, hr⟩ := hsurj x; exact ⟨r, by simpa using hr⟩)]
        rw [Nat.card_eq_fintype_card, hcard]
      have hdvd : (q - 1) ∣ 2 * i := hord ▸ orderOf_dvd_of_pow_eq_one hsq
      rcases hdvd with ⟨t, ht⟩
      have hχneg : χ (-1) = (χ g) ^ i := by rw [← hi, map_pow]
      rw [hχneg, hχg, ← Complex.exp_nat_mul]
      have hkeq : k = 2 := if_neg hev
      rw [hcard, hkeq]
      have hmne : ((q - 1 : ℕ) : ℂ) ≠ 0 := by
        have : 3 ≤ (q - 1) / 2 := by simpa [q, hev] using hsize
        exact_mod_cast (by omega : q - 1 ≠ 0)
      have hexp : (i : ℂ) * (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / ((q - 1 : ℕ) : ℂ)) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        have h2i : (2 : ℂ) * (i : ℂ) = ((q - 1 : ℕ) : ℂ) * (t : ℂ) := by exact_mod_cast ht
        simp only [Nat.cast_ofNat]
        rw [mul_div_assoc', div_eq_iff hmne]
        linear_combination 2 * Real.pi * Complex.I * h2i
      rw [hexp, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  · refine ⟨g, ?_⟩
    rw [hχg, ← Complex.exp_nat_mul, hcard]
    have h2 : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (k : ℕ) / ((q - 1 : ℕ) : ℂ)) =
        2 * Real.pi * Complex.I * ((2 * k : ℕ) : ℂ) / ((q - 1 : ℕ) : ℂ) := by push_cast; ring
    rw [h2]
    apply exp_two_pi_I_mul_div_ne_one
    · dsimp [k]; split_ifs <;> omega
    · by_cases hev : Even q
      · have : 3 ≤ q - 1 := by simpa [q, hev] using hsize
        simp [k, hev]; omega
      · have : 3 ≤ (q - 1) / 2 := by simpa [q, hev] using hsize
        simp [k, hev]; omega

/-- Quadratic character on `Fˣ` for odd finite fields: `1` on squares, `-1` on non-squares. -/
noncomputable def quadChar {F : Type*} [Field F] [Fintype F]
    (hodd : ¬ Even (Fintype.card F)) : Fˣ →* ℂ := by
  classical
  exact
    { toFun := fun a => if IsSquare a then 1 else -1
      map_one' := by simp
      map_mul' := fun a b => by
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
        have hsurj : ∀ x : Fˣ, ∃ i : ℕ, g ^ i = x := by
          intro x
          obtain ⟨z, hz⟩ := hg x
          let m := Fintype.card Fˣ
          have hm : 0 < m := Fintype.card_pos
          have hord : orderOf g = m := by
            rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
          let r := (z % (m : ℤ)).toNat
          refine ⟨r, ?_⟩
          have hrm : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg z (by omega))
          have hdiv : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
            rw [hrm]; exact (Int.mul_ediv_add_emod z (m : ℤ)).symm
          have hgm : g ^ m = 1 := hord ▸ pow_orderOf_eq_one g
          calc g ^ r = g ^ (r : ℤ) := (zpow_natCast g r).symm
            _ = g ^ ((m : ℤ) * (z / (m : ℤ)) + (r : ℤ)) := by
                rw [zpow_add, zpow_mul, zpow_natCast g m, hgm, one_zpow, one_mul]
            _ = g ^ z := by rw [← hdiv]
            _ = x := hz
        have hm_even : Even (Fintype.card Fˣ) := by
          rw [Fintype.card_units]
          have hqodd : Odd (Fintype.card F) := Nat.not_even_iff_odd.mp hodd
          rcases hqodd with ⟨k, hk⟩
          exact ⟨k, by omega⟩
        have hord : orderOf g = Fintype.card Fˣ := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
        have hisSq : ∀ i : ℕ, IsSquare (g ^ i) ↔ Even i := by
          intro i
          constructor
          · rintro ⟨y, hy⟩
            obtain ⟨j, rfl⟩ := hsurj y
            have hpow : g ^ i = g ^ (j + j) := by rw [hy, pow_add]
            have hdvd : (Fintype.card Fˣ : ℤ) ∣ (i : ℤ) - (j + j : ℕ) := by
              have h1 : g ^ ((i : ℤ) - (j + j : ℕ)) = 1 := by
                rw [zpow_sub, zpow_natCast, zpow_natCast, hpow, mul_inv_cancel]
              have hd := orderOf_dvd_iff_zpow_eq_one.mpr h1
              rwa [hord] at hd
            rcases hm_even with ⟨r, hr⟩
            rcases hdvd with ⟨t, ht⟩
            have h2i : (2 : ℤ) ∣ (i : ℤ) := ⟨t * (r : ℤ) + (j : ℤ), by
              rw [hr] at ht; push_cast at ht ⊢; linarith⟩
            rcases h2i with ⟨u, hu⟩
            exact ⟨u.toNat, by omega⟩
          · rintro ⟨k, rfl⟩
            exact ⟨g ^ k, by rw [pow_add]⟩
        obtain ⟨i, rfl⟩ := hsurj a
        obtain ⟨j, rfl⟩ := hsurj b
        rw [← pow_add]
        simp only [hisSq]
        by_cases hi : Even i <;> by_cases hj : Even j
        · simp [hi, hj, hi.add hj]
        · have hnot : ¬ Even (i + j) := by
            rw [Nat.even_add]; tauto
          simp [hi, hj, hnot]
        · have hnot : ¬ Even (i + j) := by
            rw [Nat.even_add]; tauto
          simp [hi, hj, hnot]
        · have hev : Even (i + j) := by
            rw [Nat.even_add]; tauto
          simp [hi, hj, hev] }

open Classical in
lemma quadChar_apply {F : Type*} [Field F] [Fintype F] (hodd : ¬ Even (Fintype.card F)) (a : Fˣ) :
    quadChar hodd a = if IsSquare a then 1 else -1 := by
  change (if IsSquare a then (1 : ℂ) else -1) = if IsSquare a then 1 else -1
  by_cases h : IsSquare a <;> simp [h]

lemma quadChar_sq {F : Type*} [Field F] [Fintype F] (hodd : ¬ Even (Fintype.card F)) (a : Fˣ) :
    quadChar hodd a ^ 2 = 1 := by
  classical
  rw [quadChar_apply]; split_ifs <;> norm_num

lemma quadChar_inv {F : Type*} [Field F] [Fintype F] (hodd : ¬ Even (Fintype.card F)) (a : Fˣ) :
    quadChar hodd a⁻¹ = quadChar hodd a := by
  have h1 : quadChar hodd a⁻¹ * quadChar hodd a = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have h2 := quadChar_sq hodd a
  linear_combination h1 * quadChar hodd a - quadChar hodd a⁻¹ * h2

lemma quadChar_neg_one {F : Type*} [Field F] [Fintype F] (hodd : ¬ Even (Fintype.card F)) :
    quadChar hodd (-1 : Fˣ) = if Fintype.card F % 4 = 1 then 1 else -1 := by
  classical
  rw [quadChar_apply]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Fintype.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
  have hqodd : Odd (Fintype.card F) := Nat.not_even_iff_odd.mp hodd
  have hq3 : 3 ≤ Fintype.card F := by
    have h2 := Fintype.one_lt_card (α := F)
    rcases hqodd with ⟨k, hk⟩; omega
  let m := (Fintype.card F - 1) / 2
  have hm2 : 2 * m = Fintype.card F - 1 := by rcases hqodd with ⟨k, hk⟩; omega
  have hgm_eq : g ^ m = -1 := by
    have hsq : (g ^ m) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, hm2, ← hord, pow_orderOf_eq_one]
    have hne1 : g ^ m ≠ 1 := by
      intro h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1
      rw [hord] at hdvd
      have hmpos : 0 < m := by omega
      exact absurd (Nat.le_of_dvd hmpos hdvd) (by omega)
    have hF : ((g ^ m : Fˣ) : F) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    have hfac : (((g ^ m : Fˣ) : F) - 1) * (((g ^ m : Fˣ) : F) + 1) = 0 := by linear_combination hF
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (Units.ext (sub_eq_zero.mp h1)) hne1
    · exact Units.ext (eq_neg_of_add_eq_zero_left h2)
  have hisSq_iff : IsSquare (-1 : Fˣ) ↔ Fintype.card F % 4 = 1 := by
    constructor
    · rintro ⟨y, hy⟩
      have hy4 : y ^ 4 = 1 := by
        have hy2eq : y ^ 2 = -1 := by rw [sq, ← hy]
        calc y ^ 4 = (y ^ 2) ^ 2 := by rw [← pow_mul]
          _ = (-1) ^ 2 := by rw [hy2eq]
          _ = 1 := by norm_num
      have hy2 : y ^ 2 ≠ 1 := by
        rw [sq, ← hy]
        intro h1
        exact hodd (even_card_iff_neg_one_eq_one.mpr (congrArg Units.val h1))
      have hordy : orderOf y = 4 := by
        have hd4 : orderOf y ∣ 4 := orderOf_dvd_of_pow_eq_one hy4
        have hne1 : orderOf y ≠ 1 := by
          intro h1; rw [orderOf_eq_one_iff.mp h1] at hy2; simp at hy2
        have hne2 : orderOf y ≠ 2 := by
          intro h2; exact hy2 (h2 ▸ pow_orderOf_eq_one y)
        have hpos : 0 < orderOf y := orderOf_pos y
        have hle4 : orderOf y ≤ 4 := Nat.le_of_dvd (by norm_num) hd4
        interval_cases h : orderOf y <;> simp_all
      have hdvd : 4 ∣ Fintype.card Fˣ := hordy ▸ orderOf_dvd_card
      rw [Fintype.card_units] at hdvd
      omega
    · intro hmod
      have hmev : Even m := by rw [Nat.even_iff]; omega
      rcases hmev with ⟨r, hr⟩
      exact ⟨g ^ r, by rw [← pow_add, ← hr, hgm_eq]⟩
  by_cases hmod : Fintype.card F % 4 = 1
  · rw [if_pos (hisSq_iff.mpr hmod), if_pos hmod]
  · rw [if_neg (fun h => hmod (hisSq_iff.mp h)), if_neg hmod]

end Characters

section Steinberg

variable {F : Type*} [Field F] [Fintype F]

/-- Homogeneous lift of a point in `ℙ¹(F) = Option F`. -/
def projRep : Option F → (Fin 2 → F)
  | none => ![1, 0]
  | some x => ![x, 1]

lemma projRep_ne_zero (p : Option F) : projRep p ≠ 0 := by
  cases p with
  | none =>
    intro h; have := congrFun h 0; simp [projRep] at this
  | some x =>
    intro h; have := congrFun h 1; simp [projRep] at this

open Classical in
/-- Projective line point of a nonzero vector in `F^2`. -/
noncomputable def projOfVec (v : Fin 2 → F) : Option F :=
  if v 1 = 0 then none else some (v 0 * (v 1)⁻¹)

lemma projOfVec_smul (c : Fˣ) (v : Fin 2 → F) :
    projOfVec ((c : F) • v) = projOfVec v := by
  classical
  simp only [projOfVec, Pi.smul_apply, smul_eq_mul, mul_eq_zero, c.ne_zero, false_or]
  by_cases hv : v 1 = 0
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    congr 1
    field_simp [c.ne_zero, hv]

lemma projOfVec_projRep (p : Option F) : projOfVec (projRep p) = p := by
  classical
  cases p with
  | none => simp [projOfVec, projRep]
  | some x => simp [projOfVec, projRep]

lemma exists_unit_smul_projRep {v : Fin 2 → F} (hv : v ≠ 0) :
    ∃ c : Fˣ, v = (c : F) • projRep (projOfVec v) := by
  classical
  by_cases h1 : v 1 = 0
  · have h0 : v 0 ≠ 0 := by
      intro h0'; apply hv; ext i; fin_cases i <;> simp [h0', h1]
    refine ⟨Units.mk0 (v 0) h0, ?_⟩
    ext i; fin_cases i <;> simp [projOfVec, projRep, h1]
  · refine ⟨Units.mk0 (v 1) h1, ?_⟩
    ext i; fin_cases i
    · simp [projOfVec, projRep, h1]; field_simp [h1]
    · simp [projOfVec, projRep, h1]

lemma sl2_mulVec_ne_zero (g : SL2 F) {v : Fin 2 → F} (hv : v ≠ 0) :
    g.1 *ᵥ v ≠ 0 := by
  intro h0
  apply hv
  have h1 : g⁻¹.1 *ᵥ (g.1 *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec] at h1
  have hmul : g⁻¹.1 * g.1 = 1 := by
    have h1 : (g⁻¹ * g : SL2 F) = 1 := inv_mul_cancel g
    exact congrArg Subtype.val h1
  rw [hmul, Matrix.one_mulVec] at h1
  exact h1

/-- Möbius action of `SL(2, F)` on `Option F`. -/
noncomputable def mobiusAct (g : SL2 F) (p : Option F) : Option F :=
  projOfVec (g.1 *ᵥ projRep p)

lemma mobiusAct_one (p : Option F) : mobiusAct (1 : SL2 F) p = p := by
  simp [mobiusAct, projOfVec_projRep]

lemma mobiusAct_mul (g₁ g₂ : SL2 F) (p : Option F) :
    mobiusAct (g₁ * g₂) p = mobiusAct g₁ (mobiusAct g₂ p) := by
  change projOfVec ((g₁.1 * g₂.1) *ᵥ projRep p) = projOfVec (g₁.1 *ᵥ projRep (projOfVec (g₂.1 *ᵥ projRep p)))
  have hne : g₂.1 *ᵥ projRep p ≠ 0 := sl2_mulVec_ne_zero g₂ (projRep_ne_zero p)
  obtain ⟨c, hc⟩ := exists_unit_smul_projRep hne
  rw [← Matrix.mulVec_mulVec]
  conv_lhs => rw [hc]
  rw [Matrix.mulVec_smul, projOfVec_smul]

lemma mobiusAct_center (z : SL2 F) (hz : z ∈ Subgroup.center (SL2 F)) (p : Option F) :
    mobiusAct z p = p := by
  rw [mem_center_SL2_iff] at hz
  rcases hz with rfl | rfl
  · exact mobiusAct_one p
  · simp only [mobiusAct]
    have hneg : (negOneSL2 : SL2 F).1 *ᵥ projRep p = ((-1 : Fˣ) : F) • projRep p := by
      ext i; fin_cases i <;> simp [negOneSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hneg, projOfVec_smul, projOfVec_projRep]

/-- Möbius `MulAction` of `PSL(2, F)` on `Option F`. -/
noncomputable def psl2MobiusAction : MulAction (PSL2 F) (Option F) where
  smul := Quotient.lift (fun g p => mobiusAct g p) (fun g₁ g₂ h => by
    ext p
    have hrel : g₁⁻¹ * g₂ ∈ Subgroup.center (SL2 F) := QuotientGroup.leftRel_apply.mp h
    have h2 : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
    rw [h2, mobiusAct_mul, mobiusAct_center _ hrel])
  one_smul := fun p => mobiusAct_one p
  mul_smul := fun x y p => by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    exact mobiusAct_mul g₁ g₂ p

lemma psl2MobiusAction_two_transitive :
    letI : MulAction (PSL2 F) (Option F) := psl2MobiusAction
    ∀ a₁ a₂ b₁ b₂ : Option F, a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∃ g : PSL2 F, g • a₁ = b₁ ∧ g • a₂ = b₂ := by
  have hex : ∀ p₁ p₂ : Option F, p₁ ≠ p₂ →
      ∃ g : SL2 F, mobiusAct g none = p₁ ∧ mobiusAct g (some 0) = p₂ := by
    intro p₁ p₂ hne
    let v₁ := projRep p₁
    let v₂ := projRep p₂
    let D : F := v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1
    have hD : D ≠ 0 := by
      cases p₁ with
      | none =>
        cases p₂ with
        | none => exact absurd rfl hne
        | some y => simp [D, v₁, v₂, projRep]
      | some x =>
        cases p₂ with
        | none => simp [D, v₁, v₂, projRep]
        | some y =>
          have hxy : x ≠ y := fun h => hne (congrArg some h)
          simp only [D, v₁, v₂, projRep, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, mul_one]
          exact sub_ne_zero.mpr hxy
    let g : SL2 F :=
      ⟨!![v₁ 0, D⁻¹ * v₂ 0; v₁ 1, D⁻¹ * v₂ 1], by
        simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have : v₁ 0 * (D⁻¹ * v₂ 1) - D⁻¹ * v₂ 0 * v₁ 1 = D⁻¹ * D := by simp [D]; ring
        rw [this, inv_mul_cancel₀ hD]⟩
    refine ⟨g, ?_, ?_⟩
    · simp only [mobiusAct]
      have h1 : g.1 *ᵥ projRep none = v₁ := by
        ext i; fin_cases i <;> simp [g, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h1, projOfVec_projRep]
    · simp only [mobiusAct]
      have h2 : g.1 *ᵥ projRep (some 0) = ((Units.mk0 D⁻¹ (inv_ne_zero hD) : Fˣ) : F) • v₂ := by
        ext i; fin_cases i <;> simp [g, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h2, projOfVec_smul, projOfVec_projRep]
  intro a₁ a₂ b₁ b₂ ha hb
  obtain ⟨g₁, hg₁1, hg₁2⟩ := hex a₁ a₂ ha
  obtain ⟨g₂, hg₂1, hg₂2⟩ := hex b₁ b₂ hb
  refine ⟨QuotientGroup.mk (g₂ * g₁⁻¹), ?_, ?_⟩
  · change mobiusAct (g₂ * g₁⁻¹) a₁ = b₁
    rw [← hg₁1, ← mobiusAct_mul, mul_assoc, inv_mul_cancel, mul_one, hg₂1]
  · change mobiusAct (g₂ * g₁⁻¹) a₂ = b₂
    rw [← hg₁2, ← mobiusAct_mul, mul_assoc, inv_mul_cancel, mul_one, hg₂2]

/-- Steinberg representation of `PSL(2, F)`: degree `q = Fintype.card F`. -/
theorem psl2_hasDegree_q {F : Type} [Field F] [Fintype F] :
    HasDegree (PSL2 F) (Fintype.card F) := by
  classical
  letI : MulAction (PSL2 F) (Option F) := psl2MobiusAction
  have hcard : Fintype.card (Option F) - 1 = Fintype.card F := by simp
  haveI : Finite (PSL2 F) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_PSL2]
    have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    have hmul : 2 ≤ Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) := by
      have : 2 * 1 * 3 ≤ Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hq2 (by omega)) (by omega)
      omega
    by_cases hev : Even (Fintype.card F)
    · rw [if_pos hev]; omega
    · rw [if_neg hev]; omega
  letI : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
  have hdeg := hasDegree_of_two_transitive (G := PSL2 F) (α := Option F)
    (by simp; exact Fintype.card_pos) psl2MobiusAction_two_transitive
  rwa [hcard] at hdeg

end Steinberg

section PrincipalSeries

/-- Principal series representation of `PSL(2, F)` of degree `q + 1` via homogeneous functions
    on `F² \ {0}`. -/
theorem psl2_hasDegree_q_add_one {F : Type} [Field F] [Fintype F]
    (hsize : 3 ≤ if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2) :
    HasDegree (PSL2 F) (Fintype.card F + 1) := by
  classical
  obtain ⟨χ, hχneg, ⟨a₀, ha₀⟩, hχne⟩ := exists_ps_char (F := F) hsize
  obtain ⟨ψ, hψne⟩ := exists_nontrivial_addChar (F := F)
  let q := Fintype.card F
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
  -- Homogeneous function space `V_χ`
  let Vχ : Submodule ℂ ((Fin 2 → F) → ℂ) :=
    { carrier := {f | f 0 = 0 ∧ ∀ (t : Fˣ) (v : Fin 2 → F), f ((t : F) • v) = χ t * f v}
      add_mem' := fun {f₁ f₂} h₁ h₂ => ⟨by simp [h₁.1, h₂.1], fun t v => by
        simp [h₁.2 t v, h₂.2 t v, mul_add]⟩
      zero_mem' := ⟨rfl, fun _ _ => by simp⟩
      smul_mem' := fun c {f} hf => ⟨by simp [hf.1], fun t v => by
        simp [hf.2 t v]; ring⟩ }
  -- Explicit linear equivalence `Vχ ≃ₗ[ℂ] (Option F → ℂ)`
  let evalOpt : Vχ →ₗ[ℂ] (Option F → ℂ) :=
    { toFun := fun f p => f.1 (projRep p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let liftOpt : (Option F → ℂ) → Vχ := fun h =>
    ⟨fun v => if hv : v = 0 then 0 else
        let c := Classical.choose (exists_unit_smul_projRep hv)
        χ c * h (projOfVec v),
     by
      refine ⟨by simp, fun t v => ?_⟩
      by_cases hv : v = 0
      · subst hv; simp
      · have htv : (t : F) • v ≠ 0 := smul_ne_zero t.ne_zero hv
        simp only [hv, htv, ↓reduceDIte]
        have hc1 := Classical.choose_spec (exists_unit_smul_projRep hv)
        have hc2 := Classical.choose_spec (exists_unit_smul_projRep htv)
        let c1 := Classical.choose (exists_unit_smul_projRep hv)
        let c2 := Classical.choose (exists_unit_smul_projRep htv)
        have hproj : projOfVec ((t : F) • v) = projOfVec v := projOfVec_smul t v
        have hce : c2 = t * c1 := by
          have heq : ((c2 : F) • projRep (projOfVec v)) = ((t * c1 : Fˣ) : F) • projRep (projOfVec v) := by
            calc (c2 : F) • projRep (projOfVec v)
                = (c2 : F) • projRep (projOfVec ((t : F) • v)) := by rw [hproj]
              _ = (t : F) • v := hc2.symm
              _ = (t : F) • ((c1 : F) • projRep (projOfVec v)) := congrArg ((t : F) • ·) hc1
              _ = ((t * c1 : Fˣ) : F) • projRep (projOfVec v) := by rw [smul_smul, Units.val_mul]
          have hsub : ((c2 : F) - ((t * c1 : Fˣ) : F)) • projRep (projOfVec v) = 0 := by
            rw [sub_smul, heq, sub_self]
          have hzero := (smul_eq_zero.mp hsub).resolve_right (projRep_ne_zero _)
          exact Units.ext (sub_eq_zero.mp hzero)
        calc χ c2 * h (projOfVec ((t : F) • v))
            = χ (t * c1) * h (projOfVec v) := by rw [hce, hproj]
          _ = χ t * (χ c1 * h (projOfVec v)) := by rw [map_mul, mul_assoc]⟩
  have hbij : Function.Bijective evalOpt := by
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ heq
      apply Subtype.ext; ext v
      by_cases hv : v = 0
      · subst hv; rw [f₁.2.1, f₂.2.1]
      · obtain ⟨c, hc⟩ := exists_unit_smul_projRep hv
        rw [hc, f₁.2.2 c, f₂.2.2 c]
        congr 1
        exact congrFun heq (projOfVec v)
    · intro h
      refine ⟨liftOpt h, ?_⟩
      ext p
      change (liftOpt h).1 (projRep p) = h p
      have hne : projRep p ≠ 0 := projRep_ne_zero p
      simp only [liftOpt, hne, ↓reduceDIte]
      set c := Classical.choose (exists_unit_smul_projRep hne)
      have hc : projRep p = (c : F) • projRep (projOfVec (projRep p)) :=
        Classical.choose_spec (exists_unit_smul_projRep hne)
      rw [projOfVec_projRep] at hc ⊢
      have hc1 : c = 1 := by
        have hsub : ((1 : F) - (c : F)) • projRep p = 0 := by
          rw [sub_smul, one_smul, ← hc, sub_self]
        have hzero := (smul_eq_zero.mp hsub).resolve_right hne
        exact Units.ext (sub_eq_zero.mp hzero).symm
      rw [hc1, map_one, one_mul]
  let eOpt : Vχ ≃ₗ[ℂ] (Option F → ℂ) := LinearEquiv.ofBijective evalOpt hbij
  have hdim : Module.finrank ℂ Vχ = q + 1 := by
    rw [eOpt.finrank_eq, Module.finrank_pi_fintype]
    simp [q]
  -- Left regular action of `SL(2, F)` on `Vχ`: `(π g f) v = f (g⁻¹.1 *ᵥ v)`
  let π : Representation ℂ (SL2 F) Vχ :=
    { toFun := fun g =>
        { toFun := fun f =>
            ⟨fun v => f.1 (g⁻¹.1 *ᵥ v),
             ⟨by simp [f.2.1], fun t v => by dsimp only; rw [Matrix.mulVec_smul, f.2.2 t]⟩⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by apply LinearMap.ext; intro f; apply Subtype.ext; funext v; simp
      map_mul' := fun g₁ g₂ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; funext v
        change f.1 ((g₁ * g₂)⁻¹.1 *ᵥ v) = f.1 (g₂⁻¹.1 *ᵥ (g₁⁻¹.1 *ᵥ v))
        rw [mul_inv_rev, show (g₂⁻¹ * g₁⁻¹).1 = g₂⁻¹.1 * g₁⁻¹.1 from rfl, Matrix.mulVec_mulVec] }
  have hcenter : ∀ z ∈ Subgroup.center (SL2 F), π z = 1 := by
    intro z hz
    rw [mem_center_SL2_iff] at hz
    rcases hz with rfl | rfl
    · exact map_one π
    · apply LinearMap.ext; intro f; apply Subtype.ext; funext v
      change f.1 (negOneSL2⁻¹.1 *ᵥ v) = f.1 v
      have hinv : (negOneSL2 : SL2 F)⁻¹ = negOneSL2 := by
        apply inv_eq_of_mul_eq_one_right
        apply sl2_ext <;> (simp only [sl2_mul_val, sl2_one_val]; simp [negOneSL2, Matrix.mul_apply, Fin.sum_univ_two])
      have hneg : (negOneSL2 : SL2 F).1 *ᵥ v = ((-1 : Fˣ) : F) • v := by
        ext i; fin_cases i <;> simp [negOneSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hinv, hneg, f.2.2 (-1), hχneg, one_mul]
  -- Basis elements of `Vχ`: `δ∞` and Fourier modes `eMode ξ` (`ξ : F`)
  let δInf : Vχ := eOpt.symm (fun p => if p = none then 1 else 0)
  let eMode : F → Vχ := fun ξ => eOpt.symm (fun p => match p with | none => 0 | some x => evalAddChar ψ (ξ * x))
  have hδInf_eval : ∀ p, (δInf.1 (projRep p)) = if p = none then 1 else 0 := fun p =>
    congrFun (eOpt.apply_symm_apply _) p
  have heMode_eval : ∀ ξ p, ((eMode ξ).1 (projRep p)) = match p with | none => 0 | some x => evalAddChar ψ (ξ * x) :=
    fun ξ p => congrFun (eOpt.apply_symm_apply _) p
  -- Action of `uMat b`: fixes `δInf`, multiplies `eMode ξ` by `ψ(-ξ * b)`.
  have hu_δInf : ∀ b : F, π (uMat b) δInf = δInf := by
    intro b
    apply eOpt.injective
    ext p
    change δInf.1 ((uMat b)⁻¹.1 *ᵥ projRep p) = δInf.1 (projRep p)
    rw [uMat_inv]
    cases p with
    | none =>
      have : (uMat (-b)).1 *ᵥ projRep none = projRep none := by
        ext i; fin_cases i <;> simp [uMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this]
    | some x =>
      have : (uMat (-b)).1 *ᵥ projRep (some x) = projRep (some (x - b)) := by
        ext i; fin_cases i <;> simp [uMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
      rw [this, hδInf_eval, hδInf_eval]
      simp
  have hu_eMode : ∀ (b ξ : F), π (uMat b) (eMode ξ) = evalAddChar ψ (-(ξ * b)) • eMode ξ := by
    intro b ξ
    apply eOpt.injective
    ext p
    change (eMode ξ).1 ((uMat b)⁻¹.1 *ᵥ projRep p) = evalAddChar ψ (-(ξ * b)) * (eMode ξ).1 (projRep p)
    rw [uMat_inv]
    cases p with
    | none =>
      have : (uMat (-b)).1 *ᵥ projRep none = projRep none := by
        ext i; fin_cases i <;> simp [uMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this, heMode_eval]; simp
    | some x =>
      have : (uMat (-b)).1 *ᵥ projRep (some x) = projRep (some (x - b)) := by
        ext i; fin_cases i <;> simp [uMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]
      rw [this, heMode_eval, heMode_eval]
      dsimp only
      rw [← evalAddChar_add]
      congr 1; ring
  -- Action of `dMat a` on `δInf` and `eMode 0`:
  have hd_δInf : ∀ a : Fˣ, π (dMat a) δInf = (χ a)⁻¹ • δInf := by
    intro a
    apply eOpt.injective
    ext p
    change δInf.1 ((dMat a)⁻¹.1 *ᵥ projRep p) = (χ a)⁻¹ * δInf.1 (projRep p)
    rw [dMat_inv]
    cases p with
    | none =>
      have : (dMat a⁻¹).1 *ᵥ projRep none = ((a⁻¹ : Fˣ) : F) • projRep none := by
        ext i; fin_cases i <;> simp [dMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this, δInf.2.2 a⁻¹]
      have hinv : χ a⁻¹ = (χ a)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left; rw [← map_mul, inv_mul_cancel, map_one]
      rw [hinv]
    | some x =>
      have : (dMat a⁻¹).1 *ᵥ projRep (some x) = (a : F) • projRep (some ((a : F)⁻¹ ^ 2 * x)) := by
        ext i; fin_cases i
        · simp [dMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          field_simp [a.ne_zero]
        · simp [dMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this, δInf.2.2 a, hδInf_eval, hδInf_eval]
      simp
  have hd_e0 : ∀ a : Fˣ, π (dMat a) (eMode 0) = χ a • eMode 0 := by
    intro a
    apply eOpt.injective
    ext p
    change (eMode 0).1 ((dMat a)⁻¹.1 *ᵥ projRep p) = χ a * (eMode 0).1 (projRep p)
    rw [dMat_inv]
    cases p with
    | none =>
      have : (dMat a⁻¹).1 *ᵥ projRep none = ((a⁻¹ : Fˣ) : F) • projRep none := by
        ext i; fin_cases i <;> simp [dMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this, (eMode 0).2.2 a⁻¹, heMode_eval]; simp
    | some x =>
      have : (dMat a⁻¹).1 *ᵥ projRep (some x) = (a : F) • projRep (some ((a : F)⁻¹ ^ 2 * x)) := by
        ext i; fin_cases i
        · simp [dMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          field_simp [a.ne_zero]
        · simp [dMat, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [this, (eMode 0).2.2 a, heMode_eval, heMode_eval]
      simp [evalAddChar_zero]
  -- Fourier expansion of ANY `f : Vχ`:
  have hexpand : ∀ f : Vχ,
      f = (f.1 (projRep none)) • δInf +
        ∑ ξ : F, ((q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) • eMode ξ := by
    intro f
    apply eOpt.injective
    ext p
    simp only [map_add, map_smul, map_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    change f.1 (projRep p) = f.1 (projRep none) * δInf.1 (projRep p) +
      ∑ ξ : F, (q : ℂ)⁻¹ * (∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) * (eMode ξ).1 (projRep p)
    cases p with
    | none =>
      simp [hδInf_eval, heMode_eval]
    | some y =>
      simp only [hδInf_eval, heMode_eval, reduceCtorEq, ↓reduceIte, mul_zero, zero_add]
      have hcomm : ∑ ξ : F, (q : ℂ)⁻¹ * (∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) *
          evalAddChar ψ (ξ * y) =
          (q : ℂ)⁻¹ * ∑ x : F, f.1 (projRep (some x)) * ∑ ξ : F, evalAddChar ψ ((y - x) * ξ) := by
        have h1 : ∀ ξ : F, (q : ℂ)⁻¹ * (∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) *
            evalAddChar ψ (ξ * y) =
            (q : ℂ)⁻¹ * ∑ x : F, f.1 (projRep (some x)) * evalAddChar ψ ((y - x) * ξ) := by
          intro ξ
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have : evalAddChar ψ (-(ξ * x)) * evalAddChar ψ (ξ * y) = evalAddChar ψ ((y - x) * ξ) := by
            rw [← evalAddChar_add]; congr 1; ring
          calc evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x)) * evalAddChar ψ (ξ * y)
              = f.1 (projRep (some x)) * (evalAddChar ψ (-(ξ * x)) * evalAddChar ψ (ξ * y)) := by ring
            _ = f.1 (projRep (some x)) * evalAddChar ψ ((y - x) * ξ) := by rw [this]
        simp_rw [h1, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => by rw [Finset.mul_sum])
      rw [hcomm]
      have hinner : ∀ x : F, f.1 (projRep (some x)) * ∑ ξ : F, evalAddChar ψ ((y - x) * ξ) =
          if x = y then f.1 (projRep (some y)) * (q : ℂ) else 0 := by
        intro x
        rw [sum_evalAddChar_mul ψ hψne (y - x)]
        by_cases hxy : x = y
        · subst hxy; simp [q]
        · have hne : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
          simp [hxy, hne]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq' Finset.univ y, if_pos (Finset.mem_univ y)]
      rw [mul_comm (f.1 (projRep (some y))), inv_mul_cancel_left₀ hqne]
  -- Projection lemmas for ANY `SL2 F`-invariant submodule `W ≤ Vχ`!
  have hirr : IsIrred π := by
    intro W hW
    -- `U`-projection onto mode `ξ ≠ 0`: `(1/q) ∑_b ψ(ξ * b) • π(uMat b) f = c_ξ • eMode ξ`
    have hproj_nz : ∀ (f : Vχ), f ∈ W → ∀ ξ : F, ξ ≠ 0 →
        ((q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) • eMode ξ ∈ W := by
      intro f hfW ξ hξ0
      have hmem : ((q : ℂ)⁻¹) • ∑ b : F, evalAddChar ψ (ξ * b) • π (uMat b) f ∈ W :=
        Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun b _ => Submodule.smul_mem _ _ (hW (uMat b) f hfW)))
      have heq : ((q : ℂ)⁻¹) • ∑ b : F, evalAddChar ψ (ξ * b) • π (uMat b) f =
          ((q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) • eMode ξ := by
        let coeff : F → ℂ := fun η => (q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(η * x)) * f.1 (projRep (some x))
        have hsum_inner : ∑ b : F, evalAddChar ψ (ξ * b) • π (uMat b) f =
            ((q : ℂ) * coeff ξ) • eMode ξ := by
          conv_lhs => rw [hexpand f]
          simp only [map_add, map_smul, map_sum, hu_δInf, hu_eMode, smul_add, Finset.smul_sum,
            smul_smul, Finset.sum_add_distrib]
          have hδ0 : ∑ b : F, (evalAddChar ψ (ξ * b) * f.1 (projRep none)) • δInf = 0 := by
            rw [← Finset.sum_smul, ← Finset.sum_mul, sum_evalAddChar_mul ψ hψne ξ, if_neg hξ0,
              zero_mul, zero_smul]
          rw [hδ0, zero_add, Finset.sum_comm]
          have hmode : ∀ η : F,
              (∑ b : F, (evalAddChar ψ (ξ * b) * (coeff η * evalAddChar ψ (-(η * b)))) • eMode η) =
              if η = ξ then ((q : ℂ) * coeff ξ) • eMode ξ else 0 := by
            intro η
            rw [← Finset.sum_smul]
            have hcoef : ∑ b : F, evalAddChar ψ (ξ * b) * (coeff η * evalAddChar ψ (-(η * b))) =
                coeff η * ∑ b : F, evalAddChar ψ ((ξ - η) * b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              have : evalAddChar ψ (ξ * b) * evalAddChar ψ (-(η * b)) = evalAddChar ψ ((ξ - η) * b) := by
                rw [← evalAddChar_add]; congr 1; ring
              calc evalAddChar ψ (ξ * b) * (coeff η * evalAddChar ψ (-(η * b)))
                  = coeff η * (evalAddChar ψ (ξ * b) * evalAddChar ψ (-(η * b))) := by ring
                _ = coeff η * evalAddChar ψ ((ξ - η) * b) := by rw [this]
            rw [hcoef, sum_evalAddChar_mul ψ hψne (ξ - η)]
            by_cases hη : η = ξ
            · subst hη; simp only [sub_self, ↓reduceIte]; congr 1; ring
            · have hne : ξ - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
              simp [hη, hne]
          change (∑ η : F, ∑ b : F, (evalAddChar ψ (ξ * b) * (coeff η * evalAddChar ψ (-(η * b)))) • eMode η) = _
          simp_rw [hmode]
          rw [Finset.sum_ite_eq' Finset.univ ξ]
          simp
        rw [hsum_inner, smul_smul, inv_mul_cancel_left₀ hqne]
      rwa [heq] at hmem
    -- `U`-projection onto `V^U = span {δInf, eMode 0}`, followed by `dMat a₀` splitting!
    have hproj_U0 : ∀ (f : Vχ), f ∈ W →
        f.1 (projRep none) • δInf ∈ W ∧
        ((q : ℂ)⁻¹ * ∑ x : F, f.1 (projRep (some x))) • eMode 0 ∈ W := by
      intro f hfW
      let cInf : ℂ := f.1 (projRep none)
      let c0 : ℂ := (q : ℂ)⁻¹ * ∑ x : F, f.1 (projRep (some x))
      let coeff : F → ℂ := fun η => (q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(η * x)) * f.1 (projRep (some x))
      have hc0_eq : coeff 0 = c0 := by simp [coeff, c0, evalAddChar_zero]
      have hUmem : cInf • δInf + c0 • eMode 0 ∈ W := by
        have hmem : ((q : ℂ)⁻¹) • ∑ b : F, π (uMat b) f ∈ W :=
          Submodule.smul_mem _ _ (Submodule.sum_mem _ (fun b _ => hW (uMat b) f hfW))
        have heq : ((q : ℂ)⁻¹) • ∑ b : F, π (uMat b) f = cInf • δInf + c0 • eMode 0 := by
          have hsum_inner : ∑ b : F, π (uMat b) f = (q : ℂ) • (cInf • δInf) + ((q : ℂ) * c0) • eMode 0 := by
            conv_lhs => rw [hexpand f]
            simp only [map_add, map_smul, map_sum, hu_δInf, hu_eMode, Finset.sum_add_distrib,
              Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
            congr 1
            rw [Finset.sum_comm]
            have hmode : ∀ η : F,
                (∑ b : F, (coeff η • (evalAddChar ψ (-(η * b)) • eMode η))) =
                if η = 0 then ((q : ℂ) * c0) • eMode 0 else 0 := by
              intro η
              simp only [smul_smul, ← Finset.sum_smul]
              have hcoef : ∑ b : F, coeff η * evalAddChar ψ (-(η * b)) =
                  coeff η * ∑ b : F, evalAddChar ψ ((-η) * b) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl (fun b _ => by congr 2; ring)
              rw [hcoef, sum_evalAddChar_mul ψ hψne (-η)]
              by_cases hη : η = 0
              · subst hη; simp only [neg_zero, ↓reduceIte, hc0_eq]; congr 1; ring
              · have hne : -η ≠ 0 := neg_ne_zero.mpr hη
                simp [hη, hne]
            change (∑ η : F, ∑ b : F, coeff η • (evalAddChar ψ (-(η * b)) • eMode η)) = _
            simp_rw [hmode]
            rw [Finset.sum_ite_eq' Finset.univ (0 : F)]
            simp
          rw [hsum_inner, smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hqne,
            one_mul, inv_mul_cancel_left₀ hqne]
        rwa [heq] at hmem
      -- Split `cInf • δInf + c0 • eMode 0` using `dMat a₀` (eigenvalues `(χ a₀)⁻¹ ≠ χ a₀`)!
      have hdmem : π (dMat a₀) (cInf • δInf + c0 • eMode 0) ∈ W := hW (dMat a₀) _ hUmem
      rw [map_add, map_smul, map_smul, hd_δInf a₀, hd_e0 a₀, smul_smul, smul_smul] at hdmem
      have hdiff : χ a₀ - (χ a₀)⁻¹ ≠ 0 := by
        intro h0
        apply ha₀
        have h1 : χ a₀ = (χ a₀)⁻¹ := sub_eq_zero.mp h0
        calc χ a₀ ^ 2 = χ a₀ * χ a₀ := sq _
          _ = χ a₀ * (χ a₀)⁻¹ := by rw [← h1]
          _ = 1 := mul_inv_cancel₀ (hχne a₀)
      have hδmem : cInf • δInf ∈ W := by
        have hcomb : χ a₀ • (cInf • δInf + c0 • eMode 0) -
            ((cInf * (χ a₀)⁻¹) • δInf + (c0 * χ a₀) • eMode 0) ∈ W :=
          W.sub_mem (W.smul_mem _ hUmem) hdmem
        have hsimp : χ a₀ • (cInf • δInf + c0 • eMode 0) -
            ((cInf * (χ a₀)⁻¹) • δInf + (c0 * χ a₀) • eMode 0) =
            (χ a₀ - (χ a₀)⁻¹) • (cInf • δInf) := by
          module
        rw [hsimp] at hcomb
        have hsm := W.smul_mem (χ a₀ - (χ a₀)⁻¹)⁻¹ hcomb
        rwa [smul_smul, inv_mul_cancel₀ hdiff, one_smul] at hsm
      have he0mem : c0 • eMode 0 ∈ W := by
        have := W.sub_mem hUmem hδmem
        simpa using this
      exact ⟨hδmem, he0mem⟩
    -- Key implication: if `δInf ∈ W`, then `W = ⊤`!
    have htop_of_δInf : δInf ∈ W → W = ⊤ := by
      intro hδW
      have hwδ : π wMat δInf ∈ W := hW wMat δInf hδW
      have hwδ_eval : ∀ x : F, (π wMat δInf).1 (projRep (some x)) = if x = 0 then 1 else 0 := by
        intro x
        change δInf.1 (wMat⁻¹.1 *ᵥ projRep (some x)) = if x = 0 then 1 else 0
        rw [wMat_inv]
        by_cases hx : x = 0
        · subst hx
          have hvec : (mkSL2 0 1 (-1) 0 (by ring) : SL2 F).1 *ᵥ projRep (some 0) =
              projRep none := by
            ext i; fin_cases i <;> simp [mkSL2, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [hvec, hδInf_eval]; simp
        · have hvec : (mkSL2 0 1 (-1) 0 (by ring) : SL2 F).1 *ᵥ projRep (some x) =
              ((Units.mk0 (-x) (neg_ne_zero.mpr hx) : Fˣ) : F) • projRep (some (-x⁻¹)) := by
            ext i; fin_cases i
            · simp [mkSL2, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; field_simp [hx]
            · simp [mkSL2, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [hvec, δInf.2.2, hδInf_eval]; simp [hx]
      have hall_modes : ∀ ξ : F, eMode ξ ∈ W := by
        intro ξ
        by_cases hξ : ξ = 0
        · subst hξ
          have h0 := (hproj_U0 (π wMat δInf) hwδ).2
          simp_rw [hwδ_eval] at h0
          rw [Finset.sum_ite_eq' Finset.univ (0 : F)] at h0
          simp only [Finset.mem_univ, ↓reduceIte, mul_one] at h0
          have := W.smul_mem (q : ℂ) h0
          rwa [smul_smul, mul_inv_cancel₀ hqne, one_smul] at this
        · have h1 := hproj_nz (π wMat δInf) hwδ ξ hξ
          simp_rw [hwδ_eval] at h1
          have hsum1 : ∑ x : F, evalAddChar ψ (-(ξ * x)) * (if x = 0 then (1 : ℂ) else 0) = 1 := by
            rw [Finset.sum_eq_single (0 : F)]
            · simp [evalAddChar_zero]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ (0 : F)) h
          rw [hsum1, mul_one] at h1
          have := W.smul_mem (q : ℂ) h1
          rwa [smul_smul, mul_inv_cancel₀ hqne, one_smul] at this
      rw [Submodule.eq_top_iff']
      intro f
      rw [hexpand f]
      exact W.add_mem (W.smul_mem _ hδW) (W.sum_mem (fun ξ _ => W.smul_mem _ (hall_modes ξ)))
    -- Now prove `W = ⊥ ∨ W = ⊤`:
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hnotall : ¬ (f.1 (projRep none) = 0 ∧
          ∀ ξ : F, ((q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) = 0) := by
        rintro ⟨h1, h2⟩
        apply hf0
        rw [hexpand f, h1, zero_smul, zero_add]
        exact Finset.sum_eq_zero (fun ξ _ => by rw [h2 ξ, zero_smul])
      by_cases hInf : f.1 (projRep none) ≠ 0
      · have hδm := (hproj_U0 f hfW).1
        have hδW : δInf ∈ W := by
          have := W.smul_mem (f.1 (projRep none))⁻¹ hδm
          rwa [smul_smul, inv_mul_cancel₀ hInf, one_smul] at this
        exact htop_of_δInf hδW
      · push Not at hInf
        have hexξ : ∃ ξ : F, ((q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x))) ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hnotall ⟨hInf, hall⟩
        rcases hexξ with ⟨ξ, hξc⟩
        have heW : eMode ξ ∈ W := by
          by_cases hξ0 : ξ = 0
          · subst hξ0
            have hm := (hproj_U0 f hfW).2
            have hξc' : (q : ℂ)⁻¹ * ∑ x : F, f.1 (projRep (some x)) ≠ 0 := by
              simpa [evalAddChar_zero] using hξc
            have := W.smul_mem ((q : ℂ)⁻¹ * ∑ x : F, f.1 (projRep (some x)))⁻¹ hm
            rwa [smul_smul, inv_mul_cancel₀ hξc', one_smul] at this
          · have hm := hproj_nz f hfW ξ hξ0
            have := W.smul_mem ((q : ℂ)⁻¹ * ∑ x : F, evalAddChar ψ (-(ξ * x)) * f.1 (projRep (some x)))⁻¹ hm
            rwa [smul_smul, inv_mul_cancel₀ hξc, one_smul] at this
        -- Apply `wMat`: `(π wMat (eMode ξ)).1 (projRep none) = (eMode ξ).1 (projRep (some 0)) = 1 ≠ 0`!
        have hwe : π wMat (eMode ξ) ∈ W := hW wMat (eMode ξ) heW
        have hval : (π wMat (eMode ξ)).1 (projRep none) = 1 := by
          change (eMode ξ).1 (wMat⁻¹.1 *ᵥ projRep none) = 1
          rw [wMat_inv]
          have hvec : (mkSL2 0 1 (-1) 0 (by ring) : SL2 F).1 *ᵥ projRep none =
              ((-1 : Fˣ) : F) • projRep (some 0) := by
            ext i; fin_cases i <;> simp [mkSL2, projRep, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          rw [hvec, (eMode ξ).2.2 (-1), hχneg, one_mul, heMode_eval]
          simp [evalAddChar_zero]
        have hδW : δInf ∈ W := by
          have := (hproj_U0 (π wMat (eMode ξ)) hwe).1
          rwa [hval, one_smul] at this
        exact htop_of_δInf hδW
  exact hasDegree_of_quotient (Subgroup.center (SL2 F)) (by omega) π hcenter hirr hdim

end PrincipalSeries

section Weil1D

variable {F : Type} [Field F] [Fintype F]

/-- Gauss sum `G₁ = ∑ u : F, ψ(u^2)` for an odd finite field satisfies `G₁^2 = χ₂(-1) * q`. -/
lemma gaussSum_sq (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1) :
    (∑ u : F, evalAddChar ψ (u ^ 2)) ^ 2 = quadChar hodd (-1) * (Fintype.card F : ℂ) := by
  classical
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    apply hodd
    rw [even_card_iff_neg_one_eq_one]
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    exact (eq_neg_of_add_eq_zero_left h11).symm
  let G₁ : ℂ := ∑ u : F, evalAddChar ψ (u ^ 2)
  -- First prove `∑ u, ψ(a * u^2) = χ₂(a) * G₁` for all `a : Fˣ`.
  have hscale : ∀ a : Fˣ, ∑ u : F, evalAddChar ψ ((a : F) * u ^ 2) = quadChar hodd a * G₁ := by
    intro a
    rw [quadChar_apply]
    by_cases hsq : IsSquare a
    · rw [if_pos hsq, one_mul]
      rcases hsq with ⟨s, hs⟩
      refine Fintype.sum_equiv (Equiv.mulLeft₀ (s : F) s.ne_zero) _ _ (fun u => ?_)
      change evalAddChar ψ ((a : F) * u ^ 2) = evalAddChar ψ (((s : F) * u) ^ 2)
      congr 1
      have : (a : F) = (s : F) * (s : F) := by exact_mod_cast congrArg Units.val hs
      rw [this]; ring
    · rw [if_neg hsq, neg_one_mul]
      -- Sum over `x ∈ F` of `(if IsSquare x then 2 else 0)` + `(if ¬IsSquare x then 2 else 0)` = `2 * ∑ x, ψ(x) = 0`
      have hpair : (∑ u : F, evalAddChar ψ (u ^ 2)) + (∑ u : F, evalAddChar ψ ((a : F) * u ^ 2)) = 0 := by
        have hfib : ∀ r : F,
            ((Finset.univ.filter (fun u : F => u ^ 2 = r)).card : ℂ) +
            ((Finset.univ.filter (fun u : F => (a : F) * u ^ 2 = r)).card : ℂ) = 2 := by
          intro r
          by_cases hr : r = 0
          · subst hr
            have h1 : Finset.univ.filter (fun u : F => u ^ 2 = (0 : F)) = {0} := by ext u; simp
            have h2 : Finset.univ.filter (fun u : F => (a : F) * u ^ 2 = (0 : F)) = {0} := by
              ext u; simp [a.ne_zero]
            rw [h1, h2]; norm_num
          · let rU : Fˣ := Units.mk0 r hr
            have hcount : ∀ c : Fˣ,
                (Finset.univ.filter (fun u : F => (c : F) * u ^ 2 = r)).card =
                  if IsSquare (c⁻¹ * rU) then 2 else 0 := by
              intro c
              by_cases hcs : IsSquare (c⁻¹ * rU)
              · rw [if_pos hcs]
                rcases hcs with ⟨s, hs⟩
                have hset : Finset.univ.filter (fun u : F => (c : F) * u ^ 2 = r) = {(s : F), -(s : F)} := by
                  ext u
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Finset.mem_singleton]
                  have hsval : (c : F) * (s : F) ^ 2 = r := by
                    have h1 : ((c⁻¹ * rU : Fˣ) : F) = (s : F) * (s : F) := congrArg Units.val hs
                    simp only [Units.val_mul, Units.val_inv_eq_inv_val, rU, Units.val_mk0] at h1
                    field_simp [c.ne_zero] at h1
                    linear_combination -h1
                  constructor
                  · intro hu
                    have hdiff : (c : F) * ((u - (s : F)) * (u + (s : F))) = 0 := by
                      linear_combination hu - hsval
                    have hfac := (mul_eq_zero.mp hdiff).resolve_left c.ne_zero
                    rcases mul_eq_zero.mp hfac with h1 | h2
                    · exact Or.inl (sub_eq_zero.mp h1)
                    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
                  · rintro (rfl | rfl) <;> simp [hsval]
                have hne : (s : F) ≠ -(s : F) := by
                  intro h0
                  have h2s : (2 : F) * (s : F) = 0 := by linear_combination h0
                  exact absurd ((mul_eq_zero.mp h2s).resolve_left h2ne) s.ne_zero
                rw [hset, Finset.card_pair hne]
              · rw [if_neg hcs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro u _ hu
                apply hcs
                have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu; exact hr hu.symm
                refine ⟨Units.mk0 u hu0, ?_⟩
                apply Units.ext
                simp only [Units.val_mul, Units.val_inv_eq_inv_val, rU, Units.val_mk0]
                field_simp [c.ne_zero]
                linear_combination -hu
            have h1 := hcount 1
            have h2 := hcount a
            simp only [Units.val_one, one_mul, inv_one] at h1
            rw [h1, h2]
            have hxor : IsSquare (a⁻¹ * rU) ↔ ¬ IsSquare rU := by
              have hm := map_mul (quadChar hodd) a⁻¹ rU
              rw [quadChar_inv, quadChar_apply, quadChar_apply, quadChar_apply, if_neg hsq] at hm
              by_cases hrS : IsSquare rU <;> by_cases harS : IsSquare (a⁻¹ * rU)
              · rw [if_pos hrS, if_pos harS] at hm; norm_num at hm
              · simp [hrS, harS]
              · simp [hrS, harS]
              · rw [if_neg hrS, if_neg harS] at hm; norm_num at hm
            by_cases hrS : IsSquare rU
            · have harN : ¬ IsSquare (a⁻¹ * rU) := fun h => hxor.mp h hrS
              simp [hrS, harN]
            · have harS : IsSquare (a⁻¹ * rU) := hxor.mpr hrS
              simp [hrS, harS]
        have hreidx : ∀ f : F → F, ∑ u : F, evalAddChar ψ (f u) =
            ∑ r : F, ((Finset.univ.filter (fun u : F => f u = r)).card : ℂ) * evalAddChar ψ r := by
          intro f
          calc ∑ u : F, evalAddChar ψ (f u)
              = ∑ r : F, ∑ u ∈ Finset.univ.filter (fun u : F => f u = r), evalAddChar ψ (f u) := by
                  rw [← Finset.sum_biUnion]
                  · congr 1; ext u; simp
                  · intro r₁ _ r₂ _ hne
                    exact Finset.disjoint_left.mpr (fun u h1 h2 =>
                      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
            _ = ∑ r : F, ((Finset.univ.filter (fun u : F => f u = r)).card : ℂ) * evalAddChar ψ r := by
                  refine Finset.sum_congr rfl (fun r _ => ?_)
                  have : ∀ u ∈ Finset.univ.filter (fun u : F => f u = r),
                      evalAddChar ψ (f u) = evalAddChar ψ r := fun u hu => by
                    rw [(Finset.mem_filter.mp hu).2]
                  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        rw [hreidx (fun u => u ^ 2), hreidx (fun u => (a : F) * u ^ 2), ← Finset.sum_add_distrib]
        have hsum2 : ∑ r : F, (((Finset.univ.filter (fun u : F => u ^ 2 = r)).card : ℂ) * evalAddChar ψ r +
            ((Finset.univ.filter (fun u : F => (a : F) * u ^ 2 = r)).card : ℂ) * evalAddChar ψ r) =
            2 * ∑ r : F, evalAddChar ψ (1 * r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← add_mul, hfib r, one_mul]
        rw [hsum2, sum_evalAddChar_mul ψ hψ (1 : F), if_neg one_ne_zero, mul_zero]
      linear_combination hpair
  have hstar : star G₁ = quadChar hodd (-1) * G₁ := by
    calc star G₁ = ∑ u : F, star (evalAddChar ψ (u ^ 2)) := star_sum _ _
      _ = ∑ u : F, evalAddChar ψ (((-1 : Fˣ) : F) * u ^ 2) := by
          refine Finset.sum_congr rfl (fun u _ => ?_)
          rw [evalAddChar_star]; simp
      _ = quadChar hodd (-1) * G₁ := hscale (-1)
  have hnorm : G₁ * star G₁ = (Fintype.card F : ℂ) := by
    have h1 : G₁ * star G₁ = ∑ p : F × F, evalAddChar ψ (p.1 ^ 2 - p.2 ^ 2) := by
      simp only [G₁, star_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
      rw [evalAddChar_star, ← evalAddChar_add, sub_eq_add_neg]
    let e : F × F ≃ F × F :=
      { toFun := fun p => (p.1 - p.2, p.1 + p.2)
        invFun := fun q => ((q.1 + q.2) * (2 : F)⁻¹, (q.2 - q.1) * (2 : F)⁻¹)
        left_inv := fun ⟨u, v⟩ => by ext <;> dsimp <;> field_simp [h2ne] <;> ring
        right_inv := fun ⟨x, y⟩ => by ext <;> dsimp <;> field_simp [h2ne] <;> ring }
    rw [h1]
    have h2 : ∑ p : F × F, evalAddChar ψ (p.1 ^ 2 - p.2 ^ 2) =
        ∑ q : F × F, evalAddChar ψ (q.1 * q.2) := by
      refine Fintype.sum_equiv e _ _ (fun ⟨u, v⟩ => ?_)
      change evalAddChar ψ (u ^ 2 - v ^ 2) = evalAddChar ψ ((u - v) * (u + v))
      congr 1; ring
    rw [h2, Fintype.sum_prod_type]
    simp_rw [sum_evalAddChar_mul ψ hψ]
    simp [Finset.sum_ite_eq']
  have hsq1 : quadChar hodd (-1) ^ 2 = 1 := quadChar_sq hodd (-1)
  calc G₁ ^ 2 = quadChar hodd (-1) * (G₁ * (quadChar hodd (-1) * G₁)) := by
          linear_combination -G₁ ^ 2 * hsq1
    _ = quadChar hodd (-1) * (G₁ * star G₁) := by rw [← hstar]
    _ = quadChar hodd (-1) * (Fintype.card F : ℂ) := by rw [hnorm]

lemma sum_evalAddChar_quad (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1)
    (a : Fˣ) :
    ∑ u : F, evalAddChar ψ ((a : F) * u ^ 2) =
      quadChar hodd a * ∑ u : F, evalAddChar ψ (u ^ 2) := by
  classical
  have h2ne : (2 : F) ≠ 0 := by
    intro h2; apply hodd; rw [even_card_iff_neg_one_eq_one]
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    exact (eq_neg_of_add_eq_zero_left h11).symm
  rw [quadChar_apply]
  by_cases hsq : IsSquare a
  · rw [if_pos hsq, one_mul]
    rcases hsq with ⟨s, hs⟩
    refine Fintype.sum_equiv (Equiv.mulLeft₀ (s : F) s.ne_zero) _ _ (fun u => ?_)
    change evalAddChar ψ ((a : F) * u ^ 2) = evalAddChar ψ (((s : F) * u) ^ 2)
    congr 1
    have : (a : F) = (s : F) * (s : F) := congrArg Units.val hs
    rw [this]; ring
  · rw [if_neg hsq, neg_one_mul]
    -- Reuse the same pair-sum argument
    have hfib : ∀ r : F,
        ((Finset.univ.filter (fun u : F => u ^ 2 = r)).card : ℂ) +
        ((Finset.univ.filter (fun u : F => (a : F) * u ^ 2 = r)).card : ℂ) = 2 := by
      intro r
      by_cases hr : r = 0
      · subst hr
        have h1 : Finset.univ.filter (fun u : F => u ^ 2 = (0 : F)) = {0} := by ext u; simp
        have h2 : Finset.univ.filter (fun u : F => (a : F) * u ^ 2 = (0 : F)) = {0} := by
          ext u; simp [a.ne_zero]
        rw [h1, h2]; norm_num
      · let rU : Fˣ := Units.mk0 r hr
        have hcount : ∀ c : Fˣ,
            (Finset.univ.filter (fun u : F => (c : F) * u ^ 2 = r)).card =
              if IsSquare (c⁻¹ * rU) then 2 else 0 := by
          intro c
          by_cases hcs : IsSquare (c⁻¹ * rU)
          · rw [if_pos hcs]
            rcases hcs with ⟨s, hs⟩
            have hset : Finset.univ.filter (fun u : F => (c : F) * u ^ 2 = r) = {(s : F), -(s : F)} := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Finset.mem_singleton]
              have hsval : (c : F) * (s : F) ^ 2 = r := by
                have h1 : ((c⁻¹ * rU : Fˣ) : F) = (s : F) * (s : F) := congrArg Units.val hs
                simp only [Units.val_mul, Units.val_inv_eq_inv_val, rU, Units.val_mk0] at h1
                field_simp [c.ne_zero] at h1
                linear_combination -h1
              constructor
              · intro hu
                have hdiff : (c : F) * ((u - (s : F)) * (u + (s : F))) = 0 := by
                  linear_combination hu - hsval
                have hfac := (mul_eq_zero.mp hdiff).resolve_left c.ne_zero
                rcases mul_eq_zero.mp hfac with h1 | h2
                · exact Or.inl (sub_eq_zero.mp h1)
                · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
              · rintro (rfl | rfl) <;> simp [hsval]
            have hne : (s : F) ≠ -(s : F) := by
              intro h0
              have h2s : (2 : F) * (s : F) = 0 := by linear_combination h0
              exact absurd ((mul_eq_zero.mp h2s).resolve_left h2ne) s.ne_zero
            rw [hset, Finset.card_pair hne]
          · rw [if_neg hcs, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u _ hu
            apply hcs
            have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu; exact hr hu.symm
            refine ⟨Units.mk0 u hu0, ?_⟩
            apply Units.ext
            simp only [Units.val_mul, Units.val_inv_eq_inv_val, rU, Units.val_mk0]
            field_simp [c.ne_zero]
            linear_combination -hu
        have h1 := hcount 1
        have h2 := hcount a
        simp only [Units.val_one, one_mul, inv_one] at h1
        rw [h1, h2]
        have hxor : IsSquare (a⁻¹ * rU) ↔ ¬ IsSquare rU := by
          have hm := map_mul (quadChar hodd) a⁻¹ rU
          rw [quadChar_inv, quadChar_apply, quadChar_apply, quadChar_apply, if_neg hsq] at hm
          by_cases hrS : IsSquare rU <;> by_cases harS : IsSquare (a⁻¹ * rU)
          · rw [if_pos hrS, if_pos harS] at hm; norm_num at hm
          · simp [hrS, harS]
          · simp [hrS, harS]
          · rw [if_neg hrS, if_neg harS] at hm; norm_num at hm
        by_cases hrS : IsSquare rU
        · have harN : ¬ IsSquare (a⁻¹ * rU) := fun h => hxor.mp h hrS
          simp [hrS, harN]
        · have harS : IsSquare (a⁻¹ * rU) := hxor.mpr hrS
          simp [hrS, harS]
    have hreidx : ∀ f : F → F, ∑ u : F, evalAddChar ψ (f u) =
        ∑ r : F, ((Finset.univ.filter (fun u : F => f u = r)).card : ℂ) * evalAddChar ψ r := by
      intro f
      calc ∑ u : F, evalAddChar ψ (f u)
          = ∑ r : F, ∑ u ∈ Finset.univ.filter (fun u : F => f u = r), evalAddChar ψ (f u) := by
              rw [← Finset.sum_biUnion]
              · congr 1; ext u; simp
              · intro r₁ _ r₂ _ hne
                exact Finset.disjoint_left.mpr (fun u h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
        _ = ∑ r : F, ((Finset.univ.filter (fun u : F => f u = r)).card : ℂ) * evalAddChar ψ r := by
              refine Finset.sum_congr rfl (fun r _ => ?_)
              have : ∀ u ∈ Finset.univ.filter (fun u : F => f u = r),
                  evalAddChar ψ (f u) = evalAddChar ψ r := fun u hu => by
                rw [(Finset.mem_filter.mp hu).2]
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    have hpair : (∑ u : F, evalAddChar ψ (u ^ 2)) + (∑ u : F, evalAddChar ψ ((a : F) * u ^ 2)) = 0 := by
      rw [hreidx (fun u => u ^ 2), hreidx (fun u => (a : F) * u ^ 2), ← Finset.sum_add_distrib]
      have hsum2 : ∑ r : F, (((Finset.univ.filter (fun u : F => u ^ 2 = r)).card : ℂ) * evalAddChar ψ r +
          ((Finset.univ.filter (fun u : F => (a : F) * u ^ 2 = r)).card : ℂ) * evalAddChar ψ r) =
          2 * ∑ r : F, evalAddChar ψ (1 * r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← add_mul, hfib r, one_mul]
      rw [hsum2, sum_evalAddChar_mul ψ hψ (1 : F), if_neg one_ne_zero, mul_zero]
    linear_combination hpair

/-- Operator for the closed-form 1D Weil representation of `SL(2, F)` on `F → ℂ` for odd `|F|`. -/
noncomputable def weil1DOp (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ)
    (g : SL2 F) : (F → ℂ) →ₗ[ℂ] (F → ℂ) :=
  letI : DecidableEq F := Classical.decEq F
  let χ₂ := quadChar hodd
  let G₁ : ℂ := ∑ u : F, evalAddChar ψ (u ^ 2)
  if hc : g.1 1 0 = 0 then
    have ha : g.1 0 0 ≠ 0 := by
      intro ha0; have hdet := sl2_det_eq g; rw [ha0, hc] at hdet; simp at hdet
    { toFun := fun f x => χ₂ (Units.mk0 (g.1 0 0) ha) *
        evalAddChar ψ (g.1 0 0 * g.1 0 1 * x ^ 2) * f (g.1 0 0 * x)
      map_add' := fun f₁ f₂ => by ext x; simp [mul_add]
      map_smul' := fun c f => by ext x; simp; ring }
  else
    { toFun := fun f x => (χ₂ (Units.mk0 (g.1 1 0) hc) / G₁) *
        ∑ y : F, evalAddChar ψ ((g.1 0 0 * x ^ 2 - 2 * x * y + g.1 1 1 * y ^ 2) * (g.1 1 0)⁻¹) * f y
      map_add' := fun f₁ f₂ => by ext x; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (∑ y : F, evalAddChar ψ ((g.1 0 0 * x ^ 2 - 2 * x * y + g.1 1 1 * y ^ 2) * (g.1 1 0)⁻¹) * (c * f y)) =
            c * ∑ y : F, evalAddChar ψ ((g.1 0 0 * x ^ 2 - 2 * x * y + g.1 1 1 * y ^ 2) * (g.1 1 0)⁻¹) * f y by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun y _ => by ring)]
        ring }

lemma weil1DOp_mul_c0 (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ)
    (g₁ g₂ : SL2 F) (hcase : g₁.1 1 0 = 0 ∨ g₂.1 1 0 = 0) :
    weil1DOp hodd ψ (g₁ * g₂) = (weil1DOp hodd ψ g₁).comp (weil1DOp hodd ψ g₂) := by
  classical
  let χ₂ := quadChar hodd
  let G₁ : ℂ := ∑ u : F, evalAddChar ψ (u ^ 2)
  apply LinearMap.ext; intro f; funext x
  change weil1DOp hodd ψ (g₁ * g₂) f x = weil1DOp hodd ψ g₁ (weil1DOp hodd ψ g₂ f) x
  have hdet1 := sl2_det_eq g₁
  have hdet2 := sl2_det_eq g₂
  have hcoe : (g₁ * g₂).1 = g₁.1 * g₂.1 := rfl
  let a₁ := g₁.1 0 0; let b₁ := g₁.1 0 1; let c₁ := g₁.1 1 0; let d₁ := g₁.1 1 1
  let a₂ := g₂.1 0 0; let b₂ := g₂.1 0 1; let c₂ := g₂.1 1 0; let d₂ := g₂.1 1 1
  have ha₃ : (g₁ * g₂).1 0 0 = a₁ * a₂ + b₁ * c₂ := by simp [hcoe, Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, a₂, c₂]
  have hb₃ : (g₁ * g₂).1 0 1 = a₁ * b₂ + b₁ * d₂ := by simp [hcoe, Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, b₂, d₂]
  have hc₃ : (g₁ * g₂).1 1 0 = c₁ * a₂ + d₁ * c₂ := by simp [hcoe, Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  have hd₃ : (g₁ * g₂).1 1 1 = c₁ * b₂ + d₁ * d₂ := by simp [hcoe, Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, b₂, d₂]
  by_cases hc1 : g₁.1 1 0 = 0
  · by_cases hc2 : g₂.1 1 0 = 0
    · have ha1 : a₁ ≠ 0 := by intro h; rw [show g₁.1 0 0 = 0 from h, hc1] at hdet1; simp at hdet1
      have ha2 : a₂ ≠ 0 := by intro h; rw [show g₂.1 0 0 = 0 from h, hc2] at hdet2; simp at hdet2
      have hc3 : (g₁ * g₂).1 1 0 = 0 := by rw [hc₃, show c₁ = 0 from hc1, show c₂ = 0 from hc2]; ring
      have ha3_eq : (g₁ * g₂).1 0 0 = a₁ * a₂ := by rw [ha₃, show c₂ = 0 from hc2]; ring
      have ha3 : (g₁ * g₂).1 0 0 ≠ 0 := by rw [ha3_eq]; exact mul_ne_zero ha1 ha2
      simp only [weil1DOp, hc1, hc2, hc3, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      have hχ : χ₂ (Units.mk0 ((g₁ * g₂).1 0 0) ha3) =
          χ₂ (Units.mk0 a₁ ha1) * χ₂ (Units.mk0 a₂ ha2) := by
        rw [← map_mul]; congr 1; exact Units.ext ha3_eq
      have hd2_eq : d₂ = a₂⁻¹ := by
        rw [hc2, mul_zero, sub_zero] at hdet2; exact eq_inv_of_mul_eq_one_right hdet2
      have hexp : (g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * x ^ 2 =
          a₁ * b₁ * x ^ 2 + a₂ * b₂ * (a₁ * x) ^ 2 := by
        rw [ha3_eq, hb₃, hd2_eq]; field_simp [ha2]; ring
      change χ₂ (Units.mk0 ((g₁ * g₂).1 0 0) ha3) *
          evalAddChar ψ ((g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * x ^ 2) * f ((g₁ * g₂).1 0 0 * x) =
        χ₂ (Units.mk0 a₁ ha1) * evalAddChar ψ (a₁ * b₁ * x ^ 2) *
          (χ₂ (Units.mk0 a₂ ha2) * evalAddChar ψ (a₂ * b₂ * (a₁ * x) ^ 2) * f (a₂ * (a₁ * x)))
      rw [hχ, hexp, evalAddChar_add, ha3_eq, show a₂ * (a₁ * x) = a₁ * a₂ * x by ring]; ring
    · have hc2' : c₂ ≠ 0 := hc2
      have ha1 : a₁ ≠ 0 := by intro h; rw [show g₁.1 0 0 = 0 from h, hc1] at hdet1; simp at hdet1
      have hd1_eq : d₁ = a₁⁻¹ := by
        rw [hc1, mul_zero, sub_zero] at hdet1; exact eq_inv_of_mul_eq_one_right hdet1
      have hc3_eq : (g₁ * g₂).1 1 0 = d₁ * c₂ := by rw [hc₃, show c₁ = 0 from hc1]; ring
      have hd1_ne : d₁ ≠ 0 := by rw [hd1_eq]; exact inv_ne_zero ha1
      have hc3 : (g₁ * g₂).1 1 0 ≠ 0 := by rw [hc3_eq]; exact mul_ne_zero hd1_ne hc2'
      simp only [weil1DOp, hc1, hc2, hc3, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
      have hχ : χ₂ (Units.mk0 ((g₁ * g₂).1 1 0) hc3) =
          χ₂ (Units.mk0 a₁ ha1) * χ₂ (Units.mk0 c₂ hc2) := by
        have hinv : χ₂ (Units.mk0 d₁ hd1_ne) = χ₂ (Units.mk0 a₁ ha1) := by
          rw [← quadChar_inv hodd]; congr 1; exact Units.ext (by simp [hd1_eq])
        rw [← hinv, ← map_mul]; congr 1; exact Units.ext hc3_eq
      change (χ₂ (Units.mk0 ((g₁ * g₂).1 1 0) hc3) / G₁) *
          ∑ y : F, evalAddChar ψ (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * y + (g₁ * g₂).1 1 1 * y ^ 2) *
            ((g₁ * g₂).1 1 0)⁻¹) * f y =
        χ₂ (Units.mk0 a₁ ha1) * evalAddChar ψ (a₁ * b₁ * x ^ 2) *
          ((χ₂ (Units.mk0 c₂ hc2) / G₁) *
            ∑ y : F, evalAddChar ψ ((a₂ * (a₁ * x) ^ 2 - 2 * (a₁ * x) * y + d₂ * y ^ 2) * c₂⁻¹) * f y)
      rw [hχ, show χ₂ (Units.mk0 a₁ ha1) * evalAddChar ψ (a₁ * b₁ * x ^ 2) *
          ((χ₂ (Units.mk0 c₂ hc2) / G₁) *
            ∑ y : F, evalAddChar ψ ((a₂ * (a₁ * x) ^ 2 - 2 * (a₁ * x) * y + d₂ * y ^ 2) * c₂⁻¹) * f y) =
          (χ₂ (Units.mk0 a₁ ha1) * χ₂ (Units.mk0 c₂ hc2) / G₁) *
            (evalAddChar ψ (a₁ * b₁ * x ^ 2) *
              ∑ y : F, evalAddChar ψ ((a₂ * (a₁ * x) ^ 2 - 2 * (a₁ * x) * y + d₂ * y ^ 2) * c₂⁻¹) * f y) by ring]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hexp : ((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * y + (g₁ * g₂).1 1 1 * y ^ 2) * ((g₁ * g₂).1 1 0)⁻¹ =
          a₁ * b₁ * x ^ 2 + (a₂ * (a₁ * x) ^ 2 - 2 * (a₁ * x) * y + d₂ * y ^ 2) * c₂⁻¹ := by
        rw [ha₃, hd₃, hc3_eq, show c₁ = 0 from hc1, hd1_eq]; field_simp [ha1, hc2']; ring
      rw [hexp, evalAddChar_add]; ring
  · have hc2 : g₂.1 1 0 = 0 := hcase.resolve_left hc1
    have hc1' : c₁ ≠ 0 := hc1
    have ha2 : a₂ ≠ 0 := by intro h; rw [show g₂.1 0 0 = 0 from h, hc2] at hdet2; simp at hdet2
    have hd2_eq : d₂ = a₂⁻¹ := by
      rw [hc2, mul_zero, sub_zero] at hdet2; exact eq_inv_of_mul_eq_one_right hdet2
    have hc3_eq : (g₁ * g₂).1 1 0 = c₁ * a₂ := by rw [hc₃, show c₂ = 0 from hc2]; ring
    have hc3 : (g₁ * g₂).1 1 0 ≠ 0 := by rw [hc3_eq]; exact mul_ne_zero hc1' ha2
    simp only [weil1DOp, hc1, hc2, hc3, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    have hχ : χ₂ (Units.mk0 ((g₁ * g₂).1 1 0) hc3) =
        χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 a₂ ha2) := by
      rw [← map_mul]; congr 1; exact Units.ext hc3_eq
    change (χ₂ (Units.mk0 ((g₁ * g₂).1 1 0) hc3) / G₁) *
        ∑ z : F, evalAddChar ψ (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).1 1 1 * z ^ 2) *
          ((g₁ * g₂).1 1 0)⁻¹) * f z =
      (χ₂ (Units.mk0 c₁ hc1) / G₁) *
        ∑ y : F, evalAddChar ψ ((a₁ * x ^ 2 - 2 * x * y + d₁ * y ^ 2) * c₁⁻¹) *
          (χ₂ (Units.mk0 a₂ ha2) * evalAddChar ψ (a₂ * b₂ * y ^ 2) * f (a₂ * y))
    rw [hχ]
    have hsum_eq : ∑ z : F, evalAddChar ψ (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).1 1 1 * z ^ 2) *
        ((g₁ * g₂).1 1 0)⁻¹) * f z =
        ∑ y : F, evalAddChar ψ ((a₁ * x ^ 2 - 2 * x * y + d₁ * y ^ 2) * c₁⁻¹) *
          (evalAddChar ψ (a₂ * b₂ * y ^ 2) * f (a₂ * y)) := by
      let eMul : F ≃ F := Equiv.mulLeft₀ a₂ ha2
      refine (Fintype.sum_equiv eMul _ _ (fun y => ?_)).symm
      change evalAddChar ψ ((a₁ * x ^ 2 - 2 * x * y + d₁ * y ^ 2) * c₁⁻¹) *
          (evalAddChar ψ (a₂ * b₂ * y ^ 2) * f (a₂ * y)) =
        evalAddChar ψ (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * (a₂ * y) + (g₁ * g₂).1 1 1 * (a₂ * y) ^ 2) *
          ((g₁ * g₂).1 1 0)⁻¹) * f (a₂ * y)
      rw [← mul_assoc, ← evalAddChar_add]
      congr 2
      rw [ha₃, hd₃, hc3_eq, show c₂ = 0 from hc2, hd2_eq]; field_simp [hc1', ha2]; ring
    rw [hsum_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => by ring)

lemma weil1DOp_mul_cne_rearr (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ)
    (g₁ g₂ : SL2 F) (hc1 : g₁.1 1 0 ≠ 0) (hc2 : g₂.1 1 0 ≠ 0) (f : F → ℂ) (x : F) :
    let χ₂ := quadChar hodd
    let G₁ : ℂ := ∑ u : F, evalAddChar ψ (u ^ 2)
    weil1DOp hodd ψ g₁ (weil1DOp hodd ψ g₂ f) x =
      (χ₂ (Units.mk0 (g₁.1 1 0) hc1) * χ₂ (Units.mk0 (g₂.1 1 0) hc2) / G₁ ^ 2) *
        ∑ z : F, f z * (evalAddChar ψ (g₁.1 0 0 * x ^ 2 * (g₁.1 1 0)⁻¹ + g₂.1 1 1 * z ^ 2 * (g₂.1 1 0)⁻¹) *
          ∑ y : F, evalAddChar ψ (((g₁ * g₂).1 1 0 * (g₁.1 1 0 * g₂.1 1 0)⁻¹) * y ^ 2 -
            2 * (x * (g₁.1 1 0)⁻¹ + z * (g₂.1 1 0)⁻¹) * y)) := by
  classical
  dsimp only
  let χ₂ := quadChar hodd
  let G₁ : ℂ := ∑ u : F, evalAddChar ψ (u ^ 2)
  let a₁ := g₁.1 0 0; let c₁ := g₁.1 1 0; let d₁ := g₁.1 1 1
  let a₂ := g₂.1 0 0; let c₂ := g₂.1 1 0; let d₂ := g₂.1 1 1
  have hc1' : c₁ ≠ 0 := hc1
  have hc2' : c₂ ≠ 0 := hc2
  have hc₃ : (g₁ * g₂).1 1 0 = c₁ * a₂ + d₁ * c₂ := by
    change (g₁.1 * g₂.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  simp only [weil1DOp, hc1, hc2, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : ∀ y : F, evalAddChar ψ ((a₁ * x ^ 2 - 2 * x * y + d₁ * y ^ 2) * c₁⁻¹) *
      ((χ₂ (Units.mk0 c₂ hc2) / G₁) *
        ∑ z : F, evalAddChar ψ ((a₂ * y ^ 2 - 2 * y * z + d₂ * z ^ 2) * c₂⁻¹) * f z) =
      (χ₂ (Units.mk0 c₂ hc2) / G₁) * ∑ z : F, f z *
        (evalAddChar ψ (a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) *
          evalAddChar ψ (((g₁ * g₂).1 1 0 * (c₁ * c₂)⁻¹) * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y)) := by
    intro y
    rw [← mul_assoc, mul_comm (evalAddChar ψ _), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun z _ => ?_)
    have hexp : (a₁ * x ^ 2 - 2 * x * y + d₁ * y ^ 2) * c₁⁻¹ +
        (a₂ * y ^ 2 - 2 * y * z + d₂ * z ^ 2) * c₂⁻¹ =
        (a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) +
        (((g₁ * g₂).1 1 0 * (c₁ * c₂)⁻¹) * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y) := by
      rw [hc₃]; field_simp [hc1', hc2']; ring
    calc evalAddChar ψ ((a₁ * x ^ 2 - 2 * x * y + d₁ * y ^ 2) * c₁⁻¹) *
            (evalAddChar ψ ((a₂ * y ^ 2 - 2 * y * z + d₂ * z ^ 2) * c₂⁻¹) * f z)
        = f z * (evalAddChar ψ ((a₁ * x ^ 2 - 2 * x * y + d₁ * y ^ 2) * c₁⁻¹) *
            evalAddChar ψ ((a₂ * y ^ 2 - 2 * y * z + d₂ * z ^ 2) * c₂⁻¹)) := by ring
      _ = f z * (evalAddChar ψ (a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) *
            evalAddChar ψ (((g₁ * g₂).1 1 0 * (c₁ * c₂)⁻¹) * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y)) := by
          rw [← evalAddChar_add, ← evalAddChar_add, hexp]
  change (χ₂ (Units.mk0 c₁ hc1) / G₁) * ∑ y : F, _ = _
  rw [Finset.sum_congr rfl (fun y _ => h1 y), ← Finset.mul_sum, ← mul_assoc, div_mul_div_comm, ← sq,
    Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [← Finset.mul_sum, ← Finset.mul_sum]

lemma weil1DOp_mul_cne_zero (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1)
    (g₁ g₂ : SL2 F) (hc1 : g₁.1 1 0 ≠ 0) (hc2 : g₂.1 1 0 ≠ 0) (hc3 : (g₁ * g₂).1 1 0 = 0) :
    weil1DOp hodd ψ (g₁ * g₂) = (weil1DOp hodd ψ g₁).comp (weil1DOp hodd ψ g₂) := by
  classical
  let χ₂ := quadChar hodd
  let G₁ : ℂ := ∑ u : F, evalAddChar ψ (u ^ 2)
  have hG₁sq : G₁ ^ 2 = χ₂ (-1) * (Fintype.card F : ℂ) := gaussSum_sq hodd ψ hψ
  have h2ne : (2 : F) ≠ 0 := by
    intro h2; apply hodd; rw [even_card_iff_neg_one_eq_one]
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    exact (eq_neg_of_add_eq_zero_left h11).symm
  have hdet1 := sl2_det_eq g₁
  have hdet2 := sl2_det_eq g₂
  let a₁ := g₁.1 0 0; let b₁ := g₁.1 0 1; let c₁ := g₁.1 1 0; let d₁ := g₁.1 1 1
  let a₂ := g₂.1 0 0; let b₂ := g₂.1 0 1; let c₂ := g₂.1 1 0; let d₂ := g₂.1 1 1
  have hc1' : c₁ ≠ 0 := hc1
  have hc2' : c₂ ≠ 0 := hc2
  have ha₃ : (g₁ * g₂).1 0 0 = a₁ * a₂ + b₁ * c₂ := by
    change (g₁.1 * g₂.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, a₂, c₂]
  have hb₃ : (g₁ * g₂).1 0 1 = a₁ * b₂ + b₁ * d₂ := by
    change (g₁.1 * g₂.1) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, b₂, d₂]
  have hc₃ : (g₁ * g₂).1 1 0 = c₁ * a₂ + d₁ * c₂ := by
    change (g₁.1 * g₂.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  have ha3_ne : (g₁ * g₂).1 0 0 ≠ 0 := by
    intro h0; have hd := sl2_det_eq (g₁ * g₂); rw [h0, hc3] at hd; simp at hd
  have hrel : c₁ * a₂ + d₁ * c₂ = 0 := by rw [← hc₃, hc3]
  have ha3_rel : (g₁ * g₂).1 0 0 = -c₂ * c₁⁻¹ := by
    rw [ha₃]; field_simp [hc1']
    linear_combination a₁ * hrel - c₂ * hdet1
  have hχ_eq : χ₂ (Units.mk0 ((g₁ * g₂).1 0 0) ha3_ne) =
      χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) * (χ₂ (-1))⁻¹ := by
    have hinv1 : (χ₂ (-1))⁻¹ = χ₂ (-1) :=
      inv_eq_of_mul_eq_one_right (by simpa [sq] using quadChar_sq hodd (-1))
    have hinv2 : χ₂ (Units.mk0 c₁ hc1) = χ₂ (Units.mk0 c₁ hc1)⁻¹ := (quadChar_inv hodd _).symm
    rw [hinv1, hinv2, ← map_mul, ← map_mul]
    congr 1; apply Units.ext
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_one, Units.val_mk0]
    rw [ha3_rel]; ring
  have hGinv : (Fintype.card F : ℂ) / G₁ ^ 2 = (χ₂ (-1))⁻¹ := by
    rw [hG₁sq]
    have hqne : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
    have hχne : χ₂ (-1) ≠ 0 := by
      intro hc; have := quadChar_sq hodd (-1); rw [hc] at this; norm_num at this
    field_simp [hqne, hχne]
  apply LinearMap.ext; intro f; funext x
  change weil1DOp hodd ψ (g₁ * g₂) f x = weil1DOp hodd ψ g₁ (weil1DOp hodd ψ g₂ f) x
  rw [weil1DOp_mul_cne_rearr hodd ψ g₁ g₂ hc1 hc2 f x, hc3]
  simp only [weil1DOp, hc3, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
  have hinner : ∀ z : F,
      ∑ y : F, evalAddChar ψ ((0 * (c₁ * c₂)⁻¹) * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y) =
        if z = (g₁ * g₂).1 0 0 * x then (Fintype.card F : ℂ) else 0 := by
    intro z
    have harg : ∀ y : F, (0 * (c₁ * c₂)⁻¹) * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y =
        (-2 * (x * c₁⁻¹ + z * c₂⁻¹)) * y := fun y => by ring
    simp_rw [harg]
    rw [sum_evalAddChar_mul ψ hψ]
    have hiff : -2 * (x * c₁⁻¹ + z * c₂⁻¹) = 0 ↔ z = (g₁ * g₂).1 0 0 * x := by
      rw [ha3_rel]
      constructor
      · intro h0
        have hsum := (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr h2ne)
        field_simp [hc1', hc2'] at hsum ⊢
        linear_combination hsum
      · intro hz; rw [hz]; field_simp [hc1', hc2']; ring
    by_cases hz : z = (g₁ * g₂).1 0 0 * x
    · rw [if_pos (hiff.mpr hz), if_pos hz]
    · rw [if_neg (fun h => hz (hiff.mp h)), if_neg hz]
  have hsum_single : ∑ z : F, f z * (evalAddChar ψ (a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) *
      ∑ y : F, evalAddChar ψ ((0 * (c₁ * c₂)⁻¹) * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y)) =
      f ((g₁ * g₂).1 0 0 * x) * evalAddChar ψ (a₁ * x ^ 2 * c₁⁻¹ + d₂ * ((g₁ * g₂).1 0 0 * x) ^ 2 * c₂⁻¹) *
        (Fintype.card F : ℂ) := by
    rw [Finset.sum_congr rfl (fun z _ => by rw [hinner z]), Finset.sum_eq_single ((g₁ * g₂).1 0 0 * x)]
    · rw [if_pos rfl]; ring
    · intro z _ hz; rw [if_neg hz, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hexp : a₁ * x ^ 2 * c₁⁻¹ + d₂ * ((g₁ * g₂).1 0 0 * x) ^ 2 * c₂⁻¹ =
      (g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * x ^ 2 := by
    have hcoeff : a₁ * c₁ + d₂ * c₂ = -c₁ * c₂ * (a₁ * b₂ + b₁ * d₂) := by
      linear_combination a₁ * d₂ * hrel - a₁ * c₁ * hdet2 - d₂ * c₂ * hdet1
    have hcoeff2 : a₁ * c₁⁻¹ + d₂ * (-c₂ * c₁⁻¹) ^ 2 * c₂⁻¹ = -c₂ * c₁⁻¹ * (a₁ * b₂ + b₁ * d₂) := by
      have h : (a₁ * c₁⁻¹ + d₂ * (-c₂ * c₁⁻¹) ^ 2 * c₂⁻¹) * c₁ ^ 2 =
          (-c₂ * c₁⁻¹ * (a₁ * b₂ + b₁ * d₂)) * c₁ ^ 2 := by
        have hl : (a₁ * c₁⁻¹ + d₂ * (-c₂ * c₁⁻¹) ^ 2 * c₂⁻¹) * c₁ ^ 2 = a₁ * c₁ + d₂ * c₂ := by
          field_simp [hc1', hc2']
        have hr : (-c₂ * c₁⁻¹ * (a₁ * b₂ + b₁ * d₂)) * c₁ ^ 2 = -c₁ * c₂ * (a₁ * b₂ + b₁ * d₂) := by
          field_simp [hc1']
        rw [hl, hr, hcoeff]
      exact mul_right_cancel₀ (pow_ne_zero 2 hc1') h
    rw [ha3_rel, hb₃]
    calc a₁ * x ^ 2 * c₁⁻¹ + d₂ * (-c₂ * c₁⁻¹ * x) ^ 2 * c₂⁻¹
        = (a₁ * c₁⁻¹ + d₂ * (-c₂ * c₁⁻¹) ^ 2 * c₂⁻¹) * x ^ 2 := by ring
      _ = -c₂ * c₁⁻¹ * (a₁ * b₂ + b₁ * d₂) * x ^ 2 := by rw [hcoeff2]
  change χ₂ (Units.mk0 ((g₁ * g₂).1 0 0) ha3_ne) *
      evalAddChar ψ ((g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * x ^ 2) * f ((g₁ * g₂).1 0 0 * x) =
    (χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) / G₁ ^ 2) * _
  rw [hsum_single, hexp, hχ_eq]
  calc χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) * (χ₂ (-1))⁻¹ *
          evalAddChar ψ ((g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * x ^ 2) * f ((g₁ * g₂).1 0 0 * x)
      = χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) * ((Fintype.card F : ℂ) / G₁ ^ 2) *
          evalAddChar ψ ((g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * x ^ 2) * f ((g₁ * g₂).1 0 0 * x) := by
          rw [hGinv]
    _ = _ := by ring

lemma weil1DOp_mul_cne_nz (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1)
    (g₁ g₂ : SL2 F) (hc1 : g₁.1 1 0 ≠ 0) (hc2 : g₂.1 1 0 ≠ 0) (hc3 : (g₁ * g₂).1 1 0 ≠ 0) :
    weil1DOp hodd ψ (g₁ * g₂) = (weil1DOp hodd ψ g₁).comp (weil1DOp hodd ψ g₂) := by
  classical
  let χ₂ := quadChar hodd
  let G₁ : ℂ := ∑ u : F, evalAddChar ψ (u ^ 2)
  have hG₁sq : G₁ ^ 2 = χ₂ (-1) * (Fintype.card F : ℂ) := gaussSum_sq hodd ψ hψ
  have hG₁ne : G₁ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hG₁sq
    have hqne : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
    have hχne : χ₂ (-1) ≠ 0 := by
      intro hc; have := quadChar_sq hodd (-1); rw [hc] at this; norm_num at this
    exact mul_ne_zero hχne hqne hG₁sq.symm
  have hdet1 := sl2_det_eq g₁
  have hdet2 := sl2_det_eq g₂
  let a₁ := g₁.1 0 0; let b₁ := g₁.1 0 1; let c₁ := g₁.1 1 0; let d₁ := g₁.1 1 1
  let a₂ := g₂.1 0 0; let b₂ := g₂.1 0 1; let c₂ := g₂.1 1 0; let d₂ := g₂.1 1 1
  let c₃ := (g₁ * g₂).1 1 0
  have hc1' : c₁ ≠ 0 := hc1
  have hc2' : c₂ ≠ 0 := hc2
  have ha₃ : (g₁ * g₂).1 0 0 = a₁ * a₂ + b₁ * c₂ := by
    change (g₁.1 * g₂.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, a₂, c₂]
  have hc₃ : c₃ = c₁ * a₂ + d₁ * c₂ := by
    change (g₁.1 * g₂.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  have hd₃ : (g₁ * g₂).1 1 1 = c₁ * b₂ + d₁ * d₂ := by
    change (g₁.1 * g₂.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, b₂, d₂]
  let lam : F := c₃ * (c₁ * c₂)⁻¹
  have hlam : lam ≠ 0 := mul_ne_zero hc3 (inv_ne_zero (mul_ne_zero hc1' hc2'))
  have hχ_eq : χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) * χ₂ (Units.mk0 lam hlam) =
      χ₂ (Units.mk0 c₃ hc3) := by
    have hlam_u : Units.mk0 lam hlam = Units.mk0 c₃ hc3 * (Units.mk0 c₁ hc1 * Units.mk0 c₂ hc2)⁻¹ := by
      apply Units.ext; simp [lam]
    rw [hlam_u, map_mul, quadChar_inv, map_mul]
    have hsq1 := quadChar_sq hodd (Units.mk0 c₁ hc1)
    have hsq2 := quadChar_sq hodd (Units.mk0 c₂ hc2)
    linear_combination χ₂ (Units.mk0 c₃ hc3) * (χ₂ (Units.mk0 c₂ hc2) ^ 2 * hsq1 + hsq2)
  apply LinearMap.ext; intro f; funext x
  change weil1DOp hodd ψ (g₁ * g₂) f x = weil1DOp hodd ψ g₁ (weil1DOp hodd ψ g₂ f) x
  rw [weil1DOp_mul_cne_rearr hodd ψ g₁ g₂ hc1 hc2 f x]
  simp only [weil1DOp, hc3, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
  have hinner : ∀ z : F,
      ∑ y : F, evalAddChar ψ (lam * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y) =
        evalAddChar ψ (-((x * c₁⁻¹ + z * c₂⁻¹) ^ 2 * lam⁻¹)) *
          (χ₂ (Units.mk0 lam hlam) * G₁) := by
    intro z
    let w : F := (x * c₁⁻¹ + z * c₂⁻¹) * lam⁻¹
    have hcomp : ∀ y : F, lam * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y =
        -((x * c₁⁻¹ + z * c₂⁻¹) ^ 2 * lam⁻¹) + lam * (y - w) ^ 2 := by
      intro y; dsimp [w]; field_simp [hlam]; ring
    simp_rw [hcomp, evalAddChar_add, ← Finset.mul_sum]
    congr 1
    have hshift : ∑ y : F, evalAddChar ψ (lam * (y - w) ^ 2) =
        ∑ u : F, evalAddChar ψ (lam * u ^ 2) :=
      Fintype.sum_equiv (Equiv.subRight w) _ _ (fun _ => rfl)
    rw [hshift]
    exact sum_evalAddChar_quad hodd ψ hψ (Units.mk0 lam hlam)
  change (χ₂ (Units.mk0 c₃ hc3) / G₁) *
      ∑ z : F, evalAddChar ψ (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).1 1 1 * z ^ 2) * c₃⁻¹) * f z =
    (χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) / G₁ ^ 2) *
      ∑ z : F, f z * (evalAddChar ψ (a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) *
        ∑ y : F, evalAddChar ψ (lam * y ^ 2 - 2 * (x * c₁⁻¹ + z * c₂⁻¹) * y))
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [hinner z]
  have hexp : (a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) + (-((x * c₁⁻¹ + z * c₂⁻¹) ^ 2 * lam⁻¹)) =
      ((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).1 1 1 * z ^ 2) * c₃⁻¹ := by
    have hc3' : c₃ ≠ 0 := hc3
    have hmul_eq : ((a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) + (-((x * c₁⁻¹ + z * c₂⁻¹) ^ 2 * lam⁻¹))) *
        (c₁ * c₂ * c₃) =
        (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).1 1 1 * z ^ 2) * c₃⁻¹) * (c₁ * c₂ * c₃) := by
      have hl : ((a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) + (-((x * c₁⁻¹ + z * c₂⁻¹) ^ 2 * lam⁻¹))) *
          (c₁ * c₂ * c₃) = a₁ * x ^ 2 * c₂ * c₃ + d₂ * z ^ 2 * c₁ * c₃ - (x * c₂ + z * c₁) ^ 2 := by
        dsimp only [lam]; field_simp [hc1', hc2', hc3']; ring
      have hr : (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).1 1 1 * z ^ 2) * c₃⁻¹) * (c₁ * c₂ * c₃) =
          ((a₁ * a₂ + b₁ * c₂) * x ^ 2 - 2 * x * z + (c₁ * b₂ + d₁ * d₂) * z ^ 2) * c₁ * c₂ := by
        rw [ha₃, hd₃]; field_simp [hc3']
      rw [hl, hr, hc₃]
      linear_combination x ^ 2 * c₂ ^ 2 * hdet1 + z ^ 2 * c₁ ^ 2 * hdet2
    exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hc1' hc2') hc3') hmul_eq
  calc (χ₂ (Units.mk0 c₃ hc3) / G₁) *
          (evalAddChar ψ (((g₁ * g₂).1 0 0 * x ^ 2 - 2 * x * z + (g₁ * g₂).1 1 1 * z ^ 2) * c₃⁻¹) * f z)
      = ((χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) * χ₂ (Units.mk0 lam hlam)) / G₁) *
          (evalAddChar ψ ((a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) + (-((x * c₁⁻¹ + z * c₂⁻¹) ^ 2 * lam⁻¹))) * f z) := by
          rw [hχ_eq, hexp]
    _ = (χ₂ (Units.mk0 c₁ hc1) * χ₂ (Units.mk0 c₂ hc2) / G₁ ^ 2) *
          (f z * (evalAddChar ψ (a₁ * x ^ 2 * c₁⁻¹ + d₂ * z ^ 2 * c₂⁻¹) *
            (evalAddChar ψ (-((x * c₁⁻¹ + z * c₂⁻¹) ^ 2 * lam⁻¹)) * (χ₂ (Units.mk0 lam hlam) * G₁)))) := by
          rw [evalAddChar_add]; field_simp [hG₁ne]

/-- Closed-form 1D Weil representation of `SL(2, F)` on `F → ℂ` for odd `|F|`. -/
noncomputable def weil1D (hodd : ¬ Even (Fintype.card F)) (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1) :
    Representation ℂ (SL2 F) (F → ℂ) where
  toFun := weil1DOp hodd ψ
  map_one' := by
    apply LinearMap.ext; intro f; funext x
    have hc : (1 : SL2 F).1 1 0 = 0 := rfl
    simp [weil1DOp, hc, evalAddChar_zero]
  map_mul' g₁ g₂ := by
    by_cases hc1 : g₁.1 1 0 = 0
    · exact weil1DOp_mul_c0 hodd ψ g₁ g₂ (Or.inl hc1)
    · by_cases hc2 : g₂.1 1 0 = 0
      · exact weil1DOp_mul_c0 hodd ψ g₁ g₂ (Or.inr hc2)
      · by_cases hc3 : (g₁ * g₂).1 1 0 = 0
        · exact weil1DOp_mul_cne_zero hodd ψ hψ g₁ g₂ hc1 hc2 hc3
        · exact weil1DOp_mul_cne_nz hodd ψ hψ g₁ g₂ hc1 hc2 hc3

/-- Even part of 1D Weil representation gives `HasDegree (PSL2 F) ((q + 1) / 2)` when `q % 4 = 1`. -/
theorem psl2_hasDegree_half_add {F : Type} [Field F] [Fintype F]
    (hmod4 : Fintype.card F % 4 = 1) :
    HasDegree (PSL2 F) ((Fintype.card F + 1) / 2) := by
  classical
  have hodd : ¬ Even (Fintype.card F) := by rw [Nat.even_iff]; omega
  obtain ⟨ψ, hψne⟩ := exists_nontrivial_addChar (F := F)
  let ω := weil1D hodd ψ hψne
  have h2ne : (2 : F) ≠ 0 := by
    intro h2; apply hodd; rw [even_card_iff_neg_one_eq_one]
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    exact (eq_neg_of_add_eq_zero_left h11).symm
  let Vev : Submodule ℂ (F → ℂ) :=
    { carrier := {f | ∀ x : F, f (-x) = f x}
      add_mem' := fun ha hb x => by simp [ha x, hb x]
      zero_mem' := fun _ => rfl
      smul_mem' := fun c _ hf x => by simp [hf x] }
  have hneg_act : ∀ (f : F → ℂ) (x : F), ω negOneSL2 f x = f (-x) := by
    intro f x
    have hc : (negOneSL2 : SL2 F).1 1 0 = 0 := by simp [negOneSL2]
    have hχ : quadChar hodd (-1 : Fˣ) = 1 := by rw [quadChar_neg_one, if_pos hmod4]
    simp only [ω, weil1D, weil1DOp, hc, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    have h00 : (negOneSL2 : SL2 F).1 0 0 = -1 := by simp [negOneSL2]
    have h01 : (negOneSL2 : SL2 F).1 0 1 = 0 := by simp [negOneSL2]
    have hU : Units.mk0 ((negOneSL2 : SL2 F).1 0 0) (by rw [h00]; exact neg_ne_zero.mpr one_ne_zero) = -1 :=
      Units.ext (by simp [h00])
    rw [hU, hχ, h00, h01, mul_zero, zero_mul, evalAddChar_zero, one_mul, one_mul, neg_one_mul]
  have hVev_inv : ∀ (g : SL2 F) (f : F → ℂ), f ∈ Vev → ω g f ∈ Vev := by
    intro g f hf x
    have hcomm : g * negOneSL2 = negOneSL2 * g :=
      Subgroup.mem_center_iff.mp ((mem_center_SL2_iff negOneSL2).mpr (Or.inr rfl)) g
    have h1 : ω negOneSL2 (ω g f) x = ω g (ω negOneSL2 f) x := by
      rw [← Module.End.mul_apply, ← map_mul, ← hcomm, map_mul, Module.End.mul_apply]
    rw [hneg_act] at h1
    have hfn : ω negOneSL2 f = f := by ext y; rw [hneg_act, hf y]
    rwa [hfn] at h1
  let ρev := subRep ω Vev hVev_inv
  have hcenter : ∀ z ∈ Subgroup.center (SL2 F), ρev z = 1 := by
    intro z hz
    rw [mem_center_SL2_iff] at hz
    rcases hz with rfl | rfl
    · exact map_one ρev
    · ext ⟨f, hf⟩ x
      change ω negOneSL2 f x = f x
      rw [hneg_act, hf x]
  -- Compute `finrank ℂ Vev = (q + 1) / 2` via `f ↦ (f + f(-·))/2` (or direct `S := {x² | x ∈ F}`)
  let sqSet : Finset F := Finset.univ.image (fun x : F => x ^ 2)
  have hsq_card : sqSet.card = (Fintype.card F + 1) / 2 := by
    have hfib : ∀ r ∈ sqSet, (Finset.univ.filter (fun x : F => x ^ 2 = r)).card = if r = 0 then 1 else 2 := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨a, _, rfl⟩
      by_cases ha : a = 0
      · subst ha; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ↓reduceIte]
        have : Finset.univ.filter (fun x : F => x ^ 2 = (0 : F)) = {0} := by ext x; simp
        rw [this, Finset.card_singleton]
      · rw [if_neg (pow_ne_zero 2 ha)]
        have hset : Finset.univ.filter (fun x : F => x ^ 2 = a ^ 2) = {a, -a} := by
          ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · intro hx
            have h0 : (x - a) * (x + a) = 0 := by linear_combination hx
            rcases mul_eq_zero.mp h0 with h1 | h2
            · exact Or.inl (sub_eq_zero.mp h1)
            · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
          · rintro (rfl | rfl) <;> ring
        have hne : a ≠ -a := by
          intro h0; exact absurd ((mul_eq_zero.mp (show (2 : F) * a = 0 by linear_combination h0)).resolve_left h2ne) ha
        rw [hset, Finset.card_pair hne]
    have h0mem : (0 : F) ∈ sqSet := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
    have hsum : ∑ r ∈ sqSet, (Finset.univ.filter (fun x : F => x ^ 2 = r)).card = Fintype.card F := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp [sqSet]
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr (fun x h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
    rw [← Finset.add_sum_erase _ _ h0mem, hfib 0 h0mem, if_pos rfl] at hsum
    have hrest : ∑ r ∈ sqSet.erase 0, (Finset.univ.filter (fun x : F => x ^ 2 = r)).card =
        2 * (sqSet.card - 1) := by
      have : ∀ r ∈ sqSet.erase 0, (Finset.univ.filter (fun x : F => x ^ 2 = r)).card = 2 := by
        intro r hr
        rw [hfib r (Finset.mem_of_mem_erase hr), if_neg (Finset.ne_of_mem_erase hr)]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem h0mem, smul_eq_mul, mul_comm]
    rw [hrest] at hsum
    have h1le : 1 ≤ sqSet.card := Finset.one_le_card.mpr ⟨0, h0mem⟩
    omega
  -- Basis of `Vev` indexed by `sqSet`: `v_r(x) = if x^2 = r then 1 else 0`!
  let basisEv : sqSet → Vev := fun r =>
    ⟨fun x => if x ^ 2 = r.1 then 1 else 0, fun x => by simp⟩
  have heq_sq : ∀ (f : Vev) (x y : F), x ^ 2 = y ^ 2 → f.1 x = f.1 y := by
    intro f x y hxy
    have h0 : (x - y) * (x + y) = 0 := by linear_combination hxy
    rcases mul_eq_zero.mp h0 with h1 | h2
    · rw [sub_eq_zero.mp h1]
    · rw [eq_neg_of_add_eq_zero_left h2, f.2 y]
  let eSq : Vev ≃ₗ[ℂ] (sqSet → ℂ) :=
    LinearEquiv.ofBijective
      { toFun := fun f r => f.1 (Classical.choose (Finset.mem_image.mp r.2))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ⟨fun f₁ f₂ h => by
        ext x
        let r : sqSet := ⟨x ^ 2, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
        have hy := (Classical.choose_spec (Finset.mem_image.mp r.2)).2
        rw [heq_sq f₁ x _ hy.symm, heq_sq f₂ x _ hy.symm]
        exact congrFun h r,
       fun g => by
        refine ⟨⟨fun x => g ⟨x ^ 2, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩, fun x => by simp⟩, ?_⟩
        ext ⟨r, hr⟩
        have hy := (Classical.choose_spec (Finset.mem_image.mp hr)).2
        change g ⟨Classical.choose (Finset.mem_image.mp hr) ^ 2, _⟩ = g ⟨r, hr⟩
        congr 1; exact Subtype.ext hy⟩
  have hdim : Module.finrank ℂ Vev = (Fintype.card F + 1) / 2 := by
    rw [eSq.finrank_eq, Module.finrank_pi_fintype]
    simp [hsq_card]
  -- Irreducibility of `ρev` in 20 lines: `uMat b` acts on `basisEv r` by `ψ(b * r)`!
  have hu_act : ∀ (b : F) (r : sqSet), ρev (uMat b) (basisEv r) = evalAddChar ψ (b * r.1) • basisEv r := by
    intro b r
    ext x
    have hc : (uMat b).1 1 0 = 0 := by simp [uMat]
    change ω (uMat b) (basisEv r).1 x = evalAddChar ψ (b * r.1) * (basisEv r).1 x
    simp only [ω, weil1D, weil1DOp, hc, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, basisEv]
    have h00 : (uMat b).1 0 0 = 1 := by simp [uMat]
    have h01 : (uMat b).1 0 1 = b := by simp [uMat]
    have hU : Units.mk0 ((uMat b).1 0 0) (by rw [h00]; exact one_ne_zero) = 1 := Units.ext (by simp [h00])
    rw [hU, map_one, one_mul, h00, h01, one_mul, one_mul]
    by_cases hx : x ^ 2 = r.1
    · rw [if_pos hx, hx]
    · rw [if_neg hx, mul_zero, mul_zero]
  have hexpand_ev : ∀ f : Vev, f = ∑ r : sqSet, eSq f r • basisEv r := by
    intro f
    ext x
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, basisEv]
    let rx : sqSet := ⟨x ^ 2, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
    rw [Finset.sum_eq_single rx]
    · simp only [rx, ↓reduceIte, mul_one]
      have hy := (Classical.choose_spec (Finset.mem_image.mp rx.2)).2
      exact heq_sq f x _ hy.symm
    · intro r _ hne
      have : x ^ 2 ≠ r.1 := fun h => hne (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ rx) h
  have hirr : IsIrred ρev := by
    intro W hW
    have hqne : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
    -- `U`-projection isolates every `eSq f r • basisEv r ∈ W`!
    have hproj : ∀ f ∈ W, ∀ r : sqSet, eSq f r • basisEv r ∈ W := by
      intro f hfW r
      have hmem : ((Fintype.card F : ℂ)⁻¹) • ∑ b : F, evalAddChar ψ (-(b * r.1)) • ρev (uMat b) f ∈ W :=
        W.smul_mem _ (W.sum_mem (fun b _ => W.smul_mem _ (hW (uMat b) f hfW)))
      have heq : ((Fintype.card F : ℂ)⁻¹) • ∑ b : F, evalAddChar ψ (-(b * r.1)) • ρev (uMat b) f =
          eSq f r • basisEv r := by
        have hsum_inner : ∑ b : F, evalAddChar ψ (-(b * r.1)) • ρev (uMat b) f =
            ((Fintype.card F : ℂ) * eSq f r) • basisEv r := by
          conv_lhs => rw [hexpand_ev f]
          simp only [map_sum, map_smul, hu_act, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have hinner : ∀ s : sqSet,
              ∑ b : F, (evalAddChar ψ (-(b * r.1)) * (eSq f s * evalAddChar ψ (b * s.1))) • basisEv s =
                if s = r then ((Fintype.card F : ℂ) * eSq f r) • basisEv r else 0 := by
            intro s
            rw [← Finset.sum_smul]
            have hcoef : ∑ b : F, evalAddChar ψ (-(b * r.1)) * (eSq f s * evalAddChar ψ (b * s.1)) =
                eSq f s * ∑ b : F, evalAddChar ψ ((s.1 - r.1) * b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              have : evalAddChar ψ (-(b * r.1)) * evalAddChar ψ (b * s.1) = evalAddChar ψ ((s.1 - r.1) * b) := by
                rw [← evalAddChar_add]; congr 1; ring
              calc evalAddChar ψ (-(b * r.1)) * (eSq f s * evalAddChar ψ (b * s.1))
                  = eSq f s * (evalAddChar ψ (-(b * r.1)) * evalAddChar ψ (b * s.1)) := by ring
                _ = eSq f s * evalAddChar ψ ((s.1 - r.1) * b) := by rw [this]
            rw [hcoef, sum_evalAddChar_mul ψ hψne (s.1 - r.1)]
            by_cases hs : s = r
            · subst hs; simp only [sub_self, ↓reduceIte]; congr 1; ring
            · have hne : s.1 - r.1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (Subtype.ext h))
              simp [hs, hne]
          simp_rw [hinner]
          rw [Finset.sum_ite_eq' Finset.univ r]
          simp
        rw [hsum_inner, smul_smul, inv_mul_cancel_left₀ hqne]
      rwa [heq] at hmem
    -- Action of `wMat` on `basisEv 0` is constant `1 / G₁ ≠ 0` everywhere!
    let r0 : sqSet := ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩⟩
    have hw0_nz : ∀ r : sqSet, eSq (ρev wMat (basisEv r0)) r ≠ 0 := by
      intro r
      have hc : (wMat : SL2 F).1 1 0 ≠ 0 := by simp [wMat]
      change ω wMat (basisEv r0).1 (Classical.choose (Finset.mem_image.mp r.2)) ≠ 0
      simp only [ω, weil1D, weil1DOp, hc, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, basisEv, r0]
      have hsum : ∑ y : F, evalAddChar ψ (((wMat : SL2 F).1 0 0 *
          (Classical.choose (Finset.mem_image.mp r.2)) ^ 2 -
          2 * Classical.choose (Finset.mem_image.mp r.2) * y +
          (wMat : SL2 F).1 1 1 * y ^ 2) * ((wMat : SL2 F).1 1 0)⁻¹) *
          (if y ^ 2 = 0 then (1 : ℂ) else 0) = 1 := by
        rw [Finset.sum_eq_single (0 : F)]
        · simp [wMat, evalAddChar_zero]
        · intro y _ hy; simp [pow_eq_zero_iff (by norm_num : 2 ≠ 0), hy]
        · intro h; exact absurd (Finset.mem_univ (0 : F)) h
      rw [hsum, mul_one]
      have hG₁ne : ∑ u : F, evalAddChar ψ (u ^ 2) ≠ 0 := by
        intro h0
        have hsq := gaussSum_sq hodd ψ hψne
        rw [h0, zero_pow (by norm_num)] at hsq
        have hχne : quadChar hodd (-1) ≠ 0 := by
          intro h; have := quadChar_sq hodd (-1); rw [h] at this; norm_num at this
        exact mul_ne_zero hχne hqne hsq.symm
      have hχne : quadChar hodd (Units.mk0 ((wMat : SL2 F).1 1 0) hc) ≠ 0 := by
        intro h; have := quadChar_sq hodd (Units.mk0 ((wMat : SL2 F).1 1 0) hc); rw [h] at this; norm_num at this
      exact div_ne_zero hχne hG₁ne
    -- Action of `wMat` on ANY `basisEv r` (`r ≠ 0`) has nonzero value at `0`!
    have hwr_at0 : ∀ r : sqSet, eSq (ρev wMat (basisEv r)) r0 ≠ 0 := by
      intro r
      have hc : (wMat : SL2 F).1 1 0 ≠ 0 := by simp [wMat]
      change ω wMat (basisEv r).1 (Classical.choose (Finset.mem_image.mp r0.2)) ≠ 0
      have hx0 : Classical.choose (Finset.mem_image.mp r0.2) = 0 := by
        have h1 := (Classical.choose_spec (Finset.mem_image.mp r0.2)).2
        exact pow_eq_zero_iff (by norm_num : 2 ≠ 0) |>.mp h1
      rw [hx0]
      simp only [ω, weil1D, weil1DOp, hc, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, basisEv]
      have hsum : ∑ y : F, evalAddChar ψ (((wMat : SL2 F).1 0 0 * (0 : F) ^ 2 - 2 * 0 * y +
          (wMat : SL2 F).1 1 1 * y ^ 2) * ((wMat : SL2 F).1 1 0)⁻¹) *
          (if y ^ 2 = r.1 then (1 : ℂ) else 0) =
          ((Finset.univ.filter (fun y : F => y ^ 2 = r.1)).card : ℂ) := by
        have hsimp : ∀ y : F, ((wMat : SL2 F).1 0 0 * (0 : F) ^ 2 - 2 * 0 * y +
            (wMat : SL2 F).1 1 1 * y ^ 2) * ((wMat : SL2 F).1 1 0)⁻¹ = 0 := by
          intro y; simp [wMat]
        simp_rw [hsimp, evalAddChar_zero, one_mul, Finset.sum_boole]
      rw [hsum]
      have hcard_pos : 0 < (Finset.univ.filter (fun y : F => y ^ 2 = r.1)).card := by
        rcases Finset.mem_image.mp r.2 with ⟨a, _, ha⟩
        exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
      have hG₁ne : ∑ u : F, evalAddChar ψ (u ^ 2) ≠ 0 := by
        intro h0
        have hsq := gaussSum_sq hodd ψ hψne
        rw [h0, zero_pow (by norm_num)] at hsq
        have hχne : quadChar hodd (-1) ≠ 0 := by
          intro h; have := quadChar_sq hodd (-1); rw [h] at this; norm_num at this
        exact mul_ne_zero hχne hqne hsq.symm
      have hχne : quadChar hodd (Units.mk0 ((wMat : SL2 F).1 1 0) hc) ≠ 0 := by
        intro h; have := quadChar_sq hodd (Units.mk0 ((wMat : SL2 F).1 1 0) hc); rw [h] at this; norm_num at this
      exact mul_ne_zero (div_ne_zero hχne hG₁ne) (by exact_mod_cast hcard_pos.ne')
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hexr : ∃ r : sqSet, eSq f r ≠ 0 := by
        by_contra hall; push Not at hall
        apply hf0; rw [hexpand_ev f]; exact Finset.sum_eq_zero (fun r _ => by rw [hall r, zero_smul])
      rcases hexr with ⟨r, hrne⟩
      have hrW : basisEv r ∈ W := by
        have := W.smul_mem (eSq f r)⁻¹ (hproj f hfW r)
        rwa [smul_smul, inv_mul_cancel₀ hrne, one_smul] at this
      have hr0W : basisEv r0 ∈ W := by
        have h1 := hproj (ρev wMat (basisEv r)) (hW wMat _ hrW) r0
        have := W.smul_mem (eSq (ρev wMat (basisEv r)) r0)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ (hwr_at0 r), one_smul] at this
      have hallW : ∀ s : sqSet, basisEv s ∈ W := by
        intro s
        have h1 := hproj (ρev wMat (basisEv r0)) (hW wMat _ hr0W) s
        have := W.smul_mem (eSq (ρev wMat (basisEv r0)) s)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ (hw0_nz s), one_smul] at this
      rw [Submodule.eq_top_iff']
      intro g
      rw [hexpand_ev g]
      exact W.sum_mem (fun s _ => W.smul_mem _ (hallW s))
  have hpos : 0 < (Fintype.card F + 1) / 2 := by
    have := Fintype.card_pos (α := F); omega
  exact hasDegree_of_quotient (Subgroup.center (SL2 F)) hpos ρev hcenter hirr hdim

/-- Odd part of 1D Weil representation gives `HasDegree (PSL2 F) ((q - 1) / 2)` when `q % 4 = 3`. -/
theorem psl2_hasDegree_half_sub {F : Type} [Field F] [Fintype F]
    (hmod4 : Fintype.card F % 4 = 3) :
    HasDegree (PSL2 F) ((Fintype.card F - 1) / 2) := by
  classical
  have hodd : ¬ Even (Fintype.card F) := by rw [Nat.even_iff]; omega
  obtain ⟨ψ, hψne⟩ := exists_nontrivial_addChar (F := F)
  let ω := weil1D hodd ψ hψne
  have h2ne : (2 : F) ≠ 0 := by
    intro h2; apply hodd; rw [even_card_iff_neg_one_eq_one]
    have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
    exact (eq_neg_of_add_eq_zero_left h11).symm
  let Vodd : Submodule ℂ (F → ℂ) :=
    { carrier := {f | ∀ x : F, f (-x) = -f x}
      add_mem' := fun ha hb x => by simp [ha x, hb x]; ring
      zero_mem' := fun _ => by simp
      smul_mem' := fun c _ hf x => by simp [hf x] }
  have hneg_act : ∀ (f : F → ℂ) (x : F), ω negOneSL2 f x = -f (-x) := by
    intro f x
    have hc : (negOneSL2 : SL2 F).1 1 0 = 0 := by simp [negOneSL2]
    have hχ : quadChar hodd (-1 : Fˣ) = -1 := by
      rw [quadChar_neg_one, if_neg (by omega)]
    simp only [ω, weil1D, weil1DOp, hc, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk]
    have h00 : (negOneSL2 : SL2 F).1 0 0 = -1 := by simp [negOneSL2]
    have h01 : (negOneSL2 : SL2 F).1 0 1 = 0 := by simp [negOneSL2]
    have hU : Units.mk0 ((negOneSL2 : SL2 F).1 0 0) (by rw [h00]; exact neg_ne_zero.mpr one_ne_zero) = -1 :=
      Units.ext (by simp [h00])
    rw [hU, hχ, h00, h01, mul_zero, zero_mul, evalAddChar_zero, mul_one, neg_one_mul, neg_one_mul]
  have hVodd_inv : ∀ (g : SL2 F) (f : F → ℂ), f ∈ Vodd → ω g f ∈ Vodd := by
    intro g f hf x
    have hcomm : g * negOneSL2 = negOneSL2 * g :=
      Subgroup.mem_center_iff.mp ((mem_center_SL2_iff negOneSL2).mpr (Or.inr rfl)) g
    have h1 : ω negOneSL2 (ω g f) x = ω g (ω negOneSL2 f) x := by
      rw [← Module.End.mul_apply, ← map_mul, ← hcomm, map_mul, Module.End.mul_apply]
    rw [hneg_act] at h1
    have hfn : ω negOneSL2 f = f := by ext y; rw [hneg_act, hf y, neg_neg]
    rw [hfn] at h1
    linear_combination -h1
  let ρodd := subRep ω Vodd hVodd_inv
  have hcenter : ∀ z ∈ Subgroup.center (SL2 F), ρodd z = 1 := by
    intro z hz
    rw [mem_center_SL2_iff] at hz
    rcases hz with rfl | rfl
    · exact map_one ρodd
    · ext ⟨f, hf⟩ x
      change ω negOneSL2 f x = f x
      rw [hneg_act, hf x, neg_neg]
  -- Nonzero squares `sqNZ = {x^2 | x ≠ 0}`, cardinality `(q - 1) / 2`!
  let sqNZ : Finset F := (Finset.univ.filter (fun x : F => x ≠ 0)).image (fun x : F => x ^ 2)
  have hsqNZ_card : sqNZ.card = (Fintype.card F - 1) / 2 := by
    have hfib : ∀ r ∈ sqNZ, (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ 2 = r)).card = 2 := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
      have ha0 : a ≠ 0 := (Finset.mem_filter.mp ha).2
      have hset : Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ 2 = a ^ 2) = {a, -a} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro ⟨_, hx⟩
          have h0 : (x - a) * (x + a) = 0 := by linear_combination hx
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Or.inl (sub_eq_zero.mp h1)
          · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
        · rintro (rfl | rfl)
          · exact ⟨ha0, rfl⟩
          · exact ⟨neg_ne_zero.mpr ha0, by ring⟩
      have hne : a ≠ -a := by
        intro h0; exact absurd ((mul_eq_zero.mp (show (2 : F) * a = 0 by linear_combination h0)).resolve_left h2ne) ha0
      rw [hset, Finset.card_pair hne]
    have hsum : ∑ r ∈ sqNZ, (Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ 2 = r)).card =
        Fintype.card F - 1 := by
      rw [← Finset.card_biUnion]
      · have heq : sqNZ.biUnion (fun r => Finset.univ.filter (fun x : F => x ≠ 0 ∧ x ^ 2 = r)) =
            Finset.univ.erase 0 := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, sqNZ, Finset.mem_image]
          constructor
          · rintro ⟨_, _, hx, _⟩; exact ⟨hx, trivial⟩
          · rintro ⟨hx, _⟩; exact ⟨x ^ 2, ⟨x, hx, rfl⟩, hx, rfl⟩
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ]
      · intro r₁ _ r₂ _ hne
        exact Finset.disjoint_left.mpr (fun x h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2))
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul] at hsum
    omega
  -- Pick one representative `repSq r` for each `r ∈ sqNZ` with `(repSq r)^2 = r`.
  let repSq : sqNZ → F := fun r => Classical.choose (Finset.mem_image.mp r.2)
  have hrepSq_ne : ∀ r : sqNZ, repSq r ≠ 0 := fun r =>
    (Finset.mem_filter.mp (Classical.choose_spec (Finset.mem_image.mp r.2)).1).2
  have hrepSq_sq : ∀ r : sqNZ, (repSq r) ^ 2 = r.1 := fun r =>
    (Classical.choose_spec (Finset.mem_image.mp r.2)).2
  let basisOdd : sqNZ → Vodd := fun r =>
    ⟨fun x => if x = repSq r then 1 else if x = -(repSq r) then -1 else 0, fun x => by
      have hne : repSq r ≠ -(repSq r) := by
        intro h0; exact absurd ((mul_eq_zero.mp (show (2 : F) * repSq r = 0 by linear_combination h0)).resolve_left h2ne) (hrepSq_ne r)
      by_cases hx1 : x = repSq r
      · subst hx1; simp [hne.symm]
      · by_cases hx2 : x = -(repSq r)
        · subst hx2; simp [hne.symm]
        · have h1 : -x ≠ repSq r := fun h => hx2 (by linear_combination -h)
          have h2 : -x ≠ -(repSq r) := fun h => hx1 (by linear_combination -h)
          simp [hx1, hx2, h1, h2]⟩
  let eSqO : Vodd ≃ₗ[ℂ] (sqNZ → ℂ) :=
    LinearEquiv.ofBijective
      { toFun := fun f r => f.1 (repSq r)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      ⟨fun f₁ f₂ h => by
        ext x
        by_cases hx0 : x = 0
        · subst hx0
          have h1 : f₁.1 0 = 0 := by
            have := f₁.2 0; simp at this; linear_combination this / 2
          have h2 : f₂.1 0 = 0 := by
            have := f₂.2 0; simp at this; linear_combination this / 2
          rw [h1, h2]
        · let r : sqNZ := ⟨x ^ 2, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩, rfl⟩⟩
          have hsq : x ^ 2 = (repSq r) ^ 2 := (hrepSq_sq r).symm
          have hfac : (x - repSq r) * (x + repSq r) = 0 := by linear_combination hsq
          rcases mul_eq_zero.mp hfac with h1 | h2
          · rw [sub_eq_zero.mp h1]; exact congrFun h r
          · rw [eq_neg_of_add_eq_zero_left h2, f₁.2, f₂.2]; congr 1; exact congrFun h r,
       fun g => by
        refine ⟨∑ r : sqNZ, g r • basisOdd r, ?_⟩
        ext r
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum, Submodule.coe_smul_of_tower,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · simp [basisOdd]
        · intro s _ hne
          have h1 : repSq r ≠ repSq s := fun h => by
            apply hne; apply Subtype.ext; rw [← hrepSq_sq r, ← hrepSq_sq s, h]
          have h2 : repSq r ≠ -(repSq s) := fun h => by
            apply hne; apply Subtype.ext; rw [← hrepSq_sq r, ← hrepSq_sq s, h]; ring
          simp [basisOdd, h1, h2]
        · intro h; exact absurd (Finset.mem_univ r) h⟩
  have hdim : Module.finrank ℂ Vodd = (Fintype.card F - 1) / 2 := by
    rw [eSqO.finrank_eq, Module.finrank_pi_fintype]
    simp [hsqNZ_card]
  have heSqO_apply : ∀ (f : Vodd) (r : sqNZ), eSqO f r = f.1 (repSq r) := fun _ _ => rfl
  have hexpand_odd : ∀ f : Vodd, f = ∑ r : sqNZ, eSqO f r • basisOdd r := by
    intro f
    apply eSqO.injective
    ext r
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, heSqO_apply]
    rw [Finset.sum_eq_single r]
    · simp [basisOdd]
    · intro s _ hne
      have h1 : repSq r ≠ repSq s := fun h => hne (Subtype.ext (by rw [← hrepSq_sq r, ← hrepSq_sq s, h]))
      have h2 : repSq r ≠ -(repSq s) := fun h => hne (Subtype.ext (by rw [← hrepSq_sq r, ← hrepSq_sq s, h]; ring))
      simp [basisOdd, h1, h2]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hu_act : ∀ (b : F) (r : sqNZ), ρodd (uMat b) (basisOdd r) = evalAddChar ψ (b * r.1) • basisOdd r := by
    intro b r
    ext x
    have hc : (uMat b).1 1 0 = 0 := by simp [uMat]
    change ω (uMat b) (basisOdd r).1 x = evalAddChar ψ (b * r.1) * (basisOdd r).1 x
    simp only [ω, weil1D, weil1DOp, hc, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, basisOdd]
    have h00 : (uMat b).1 0 0 = 1 := by simp [uMat]
    have h01 : (uMat b).1 0 1 = b := by simp [uMat]
    have hU : Units.mk0 ((uMat b).1 0 0) (by rw [h00]; exact one_ne_zero) = 1 := Units.ext (by simp [h00])
    rw [hU, map_one, one_mul, h00, h01, one_mul, one_mul]
    by_cases hx1 : x = repSq r
    · subst hx1; simp [hrepSq_sq r]
    · by_cases hx2 : x = -(repSq r)
      · subst hx2; simp [hx1, hrepSq_sq r]
      · simp [hx1, hx2]
  -- Irreducibility in 15 lines: `U` isolates every `basisOdd r`, and `T = {dMat a}` acts transitively on `sqNZ`!
  have hirr : IsIrred ρodd := by
    intro W hW
    have hqne : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := F)
    have hproj : ∀ f ∈ W, ∀ r : sqNZ, eSqO f r • basisOdd r ∈ W := by
      intro f hfW r
      have hmem : ((Fintype.card F : ℂ)⁻¹) • ∑ b : F, evalAddChar ψ (-(b * r.1)) • ρodd (uMat b) f ∈ W :=
        W.smul_mem _ (W.sum_mem (fun b _ => W.smul_mem _ (hW (uMat b) f hfW)))
      have heq : ((Fintype.card F : ℂ)⁻¹) • ∑ b : F, evalAddChar ψ (-(b * r.1)) • ρodd (uMat b) f =
          eSqO f r • basisOdd r := by
        have hsum_inner : ∑ b : F, evalAddChar ψ (-(b * r.1)) • ρodd (uMat b) f =
            ((Fintype.card F : ℂ) * eSqO f r) • basisOdd r := by
          conv_lhs => rw [hexpand_odd f]
          simp only [map_sum, map_smul, hu_act, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          have hinner : ∀ s : sqNZ,
              ∑ b : F, (evalAddChar ψ (-(b * r.1)) * (eSqO f s * evalAddChar ψ (b * s.1))) • basisOdd s =
                if s = r then ((Fintype.card F : ℂ) * eSqO f r) • basisOdd r else 0 := by
            intro s
            rw [← Finset.sum_smul]
            have hcoef : ∑ b : F, evalAddChar ψ (-(b * r.1)) * (eSqO f s * evalAddChar ψ (b * s.1)) =
                eSqO f s * ∑ b : F, evalAddChar ψ ((s.1 - r.1) * b) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun b _ => ?_)
              have : evalAddChar ψ (-(b * r.1)) * evalAddChar ψ (b * s.1) = evalAddChar ψ ((s.1 - r.1) * b) := by
                rw [← evalAddChar_add]; congr 1; ring
              calc evalAddChar ψ (-(b * r.1)) * (eSqO f s * evalAddChar ψ (b * s.1))
                  = eSqO f s * (evalAddChar ψ (-(b * r.1)) * evalAddChar ψ (b * s.1)) := by ring
                _ = eSqO f s * evalAddChar ψ ((s.1 - r.1) * b) := by rw [this]
            rw [hcoef, sum_evalAddChar_mul ψ hψne (s.1 - r.1)]
            by_cases hs : s = r
            · subst hs; simp only [sub_self, ↓reduceIte]; congr 1; ring
            · have hne : s.1 - r.1 ≠ 0 := sub_ne_zero.mpr (fun h => hs (Subtype.ext h))
              simp [hs, hne]
          simp_rw [hinner]
          rw [Finset.sum_ite_eq' Finset.univ r]
          simp
        rw [hsum_inner, smul_smul, inv_mul_cancel_left₀ hqne]
      rwa [heq] at hmem
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hexr : ∃ r : sqNZ, eSqO f r ≠ 0 := by
        by_contra hall; push Not at hall
        apply hf0; rw [hexpand_odd f]; exact Finset.sum_eq_zero (fun r _ => by rw [hall r, zero_smul])
      rcases hexr with ⟨r, hrne⟩
      have hrW : basisOdd r ∈ W := by
        have := W.smul_mem (eSqO f r)⁻¹ (hproj f hfW r)
        rwa [smul_smul, inv_mul_cancel₀ hrne, one_smul] at this
      have hallW : ∀ s : sqNZ, basisOdd s ∈ W := by
        intro s
        -- Take `a = (repSq r) * (repSq s)⁻¹ ∈ Fˣ`: `(dMat a)(basisOdd r)` evaluated at `repSq s` is `±1 ≠ 0`!
        let a : Fˣ := Units.mk0 (repSq r * (repSq s)⁻¹) (mul_ne_zero (hrepSq_ne r) (inv_ne_zero (hrepSq_ne s)))
        have hdW : ρodd (dMat a) (basisOdd r) ∈ W := hW (dMat a) _ hrW
        have hval_ne : eSqO (ρodd (dMat a) (basisOdd r)) s ≠ 0 := by
          have hc : (dMat a).1 1 0 = 0 := by simp [dMat]
          change ω (dMat a) (basisOdd r).1 (repSq s) ≠ 0
          simp only [ω, weil1D, weil1DOp, hc, ↓reduceDIte, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk,
            AddHom.coe_mk, basisOdd]
          have h00 : (dMat a).1 0 0 = (a : F) := by simp [dMat]
          have h01 : (dMat a).1 0 1 = 0 := by simp [dMat]
          have hU : Units.mk0 ((dMat a).1 0 0) (by rw [h00]; exact a.ne_zero) = a := Units.ext h00
          have harg : (a : F) * repSq s = repSq r := by
            simp only [a, Units.val_mk0]; field_simp [hrepSq_ne s]
          rw [hU, h00, h01, mul_zero, zero_mul, evalAddChar_zero, mul_one, harg, if_pos rfl, mul_one]
          intro h0
          have hsq := quadChar_sq hodd a
          rw [h0] at hsq; norm_num at hsq
        have h1 := hproj _ hdW s
        have := W.smul_mem (eSqO (ρodd (dMat a) (basisOdd r)) s)⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hval_ne, one_smul] at this
      rw [Submodule.eq_top_iff']
      intro g
      rw [hexpand_odd g]
      exact W.sum_mem (fun s _ => W.smul_mem _ (hallW s))
  have hpos : 0 < (Fintype.card F - 1) / 2 := by
    have := Fintype.one_lt_card (α := F); omega
  exact hasDegree_of_quotient (Subgroup.center (SL2 F)) hpos ρodd hcenter hirr hdim

end Weil1D

end MO232254

namespace MO232254
open scoped BigOperators
open OMA.S_mo_232254

section QuadExt

/-- Concrete quadratic extension `F[t] / (t^2 + α t + β)` as pairs `(a, b)` representing `a + b t`. -/
structure QuadExt (F : Type*) (α β : F) where
  fst : F
  snd : F

lemma QuadExt.ext {F : Type*} {α β : F} {x y : QuadExt F α β}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance instDecidableEqQuadExt {F : Type*} [DecidableEq F] {α β : F} :
    DecidableEq (QuadExt F α β) := fun x y =>
  if h1 : x.fst = y.fst then
    if h2 : x.snd = y.snd then isTrue (QuadExt.ext h1 h2)
    else isFalse (fun h => h2 (congrArg QuadExt.snd h))
  else isFalse (fun h => h1 (congrArg QuadExt.fst h))

def quadExtEquivProd (F : Type*) (α β : F) : QuadExt F α β ≃ F × F where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

instance instFintypeQuadExt {F : Type*} [Fintype F] {α β : F} :
    Fintype (QuadExt F α β) :=
  Fintype.ofEquiv (F × F) (quadExtEquivProd F α β).symm

lemma card_quadExt {F : Type*} [Fintype F] (α β : F) :
    Fintype.card (QuadExt F α β) = Fintype.card F * Fintype.card F := by
  rw [Fintype.card_congr (quadExtEquivProd F α β), Fintype.card_prod]

private def quadExtMul {F : Type*} [CommRing F] {α β : F}
    (x y : QuadExt F α β) : QuadExt F α β :=
  ⟨x.fst * y.fst - β * x.snd * y.snd,
   x.fst * y.snd + x.snd * y.fst - α * x.snd * y.snd⟩

private def quadExtNPow {F : Type*} [CommRing F] {α β : F} :
    ℕ → QuadExt F α β → QuadExt F α β
  | 0, _ => ⟨1, 0⟩
  | n + 1, x => quadExtMul (quadExtNPow n x) x

instance instCommRingQuadExt {F : Type*} [CommRing F] {α β : F} :
    CommRing (QuadExt F α β) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul := quadExtMul
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero x := by apply QuadExt.ext <;> exact AddMonoid.nsmul_zero _
  nsmul_succ n x := by apply QuadExt.ext <;> exact AddMonoid.nsmul_succ n _
  zsmul z x := ⟨z • x.fst, z • x.snd⟩
  zsmul_zero' x := by apply QuadExt.ext <;> exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n x := by apply QuadExt.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by apply QuadExt.ext <;> exact SubNegMonoid.zsmul_neg' n _
  npow := quadExtNPow
  npow_zero _ := rfl
  npow_succ _ _ := rfl
  natCast n := ⟨(n : F), 0⟩
  intCast z := ⟨(z : F), 0⟩
  add_assoc a b c := by
    apply QuadExt.ext
    · change (a.fst + b.fst) + c.fst = a.fst + (b.fst + c.fst); ring
    · change (a.snd + b.snd) + c.snd = a.snd + (b.snd + c.snd); ring
  zero_add a := by
    apply QuadExt.ext
    · change 0 + a.fst = a.fst; ring
    · change 0 + a.snd = a.snd; ring
  add_zero a := by
    apply QuadExt.ext
    · change a.fst + 0 = a.fst; ring
    · change a.snd + 0 = a.snd; ring
  add_comm a b := by
    apply QuadExt.ext
    · change a.fst + b.fst = b.fst + a.fst; ring
    · change a.snd + b.snd = b.snd + a.snd; ring
  neg_add_cancel a := by
    apply QuadExt.ext
    · change -a.fst + a.fst = 0; ring
    · change -a.snd + a.snd = 0; ring
  sub_eq_add_neg a b := by
    apply QuadExt.ext
    · change a.fst - b.fst = a.fst + -b.fst; ring
    · change a.snd - b.snd = a.snd + -b.snd; ring
  mul_assoc a b c := by
    apply QuadExt.ext
    · change (a.fst * b.fst - β * a.snd * b.snd) * c.fst -
          β * (a.fst * b.snd + a.snd * b.fst - α * a.snd * b.snd) * c.snd =
        a.fst * (b.fst * c.fst - β * b.snd * c.snd) -
          β * a.snd * (b.fst * c.snd + b.snd * c.fst - α * b.snd * c.snd)
      ring
    · change (a.fst * b.fst - β * a.snd * b.snd) * c.snd +
          (a.fst * b.snd + a.snd * b.fst - α * a.snd * b.snd) * c.fst -
          α * (a.fst * b.snd + a.snd * b.fst - α * a.snd * b.snd) * c.snd =
        a.fst * (b.fst * c.snd + b.snd * c.fst - α * b.snd * c.snd) +
          a.snd * (b.fst * c.fst - β * b.snd * c.snd) -
          α * a.snd * (b.fst * c.snd + b.snd * c.fst - α * b.snd * c.snd)
      ring
  one_mul a := by
    apply QuadExt.ext
    · change 1 * a.fst - β * 0 * a.snd = a.fst; ring
    · change 1 * a.snd + 0 * a.fst - α * 0 * a.snd = a.snd; ring
  mul_one a := by
    apply QuadExt.ext
    · change a.fst * 1 - β * a.snd * 0 = a.fst; ring
    · change a.fst * 0 + a.snd * 1 - α * a.snd * 0 = a.snd; ring
  zero_mul a := by
    apply QuadExt.ext
    · change 0 * a.fst - β * 0 * a.snd = 0; ring
    · change 0 * a.snd + 0 * a.fst - α * 0 * a.snd = 0; ring
  mul_zero a := by
    apply QuadExt.ext
    · change a.fst * 0 - β * a.snd * 0 = 0; ring
    · change a.fst * 0 + a.snd * 0 - α * a.snd * 0 = 0; ring
  left_distrib a b c := by
    apply QuadExt.ext
    · change a.fst * (b.fst + c.fst) - β * a.snd * (b.snd + c.snd) =
        (a.fst * b.fst - β * a.snd * b.snd) + (a.fst * c.fst - β * a.snd * c.snd)
      ring
    · change a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) - α * a.snd * (b.snd + c.snd) =
        (a.fst * b.snd + a.snd * b.fst - α * a.snd * b.snd) +
          (a.fst * c.snd + a.snd * c.fst - α * a.snd * c.snd)
      ring
  right_distrib a b c := by
    apply QuadExt.ext
    · change (a.fst + b.fst) * c.fst - β * (a.snd + b.snd) * c.snd =
        (a.fst * c.fst - β * a.snd * c.snd) + (b.fst * c.fst - β * b.snd * c.snd)
      ring
    · change (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst - α * (a.snd + b.snd) * c.snd =
        (a.fst * c.snd + a.snd * c.fst - α * a.snd * c.snd) +
          (b.fst * c.snd + b.snd * c.fst - α * b.snd * c.snd)
      ring
  mul_comm a b := by
    apply QuadExt.ext
    · change a.fst * b.fst - β * a.snd * b.snd = b.fst * a.fst - β * b.snd * a.snd; ring
    · change a.fst * b.snd + a.snd * b.fst - α * a.snd * b.snd =
        b.fst * a.snd + b.snd * a.fst - α * b.snd * a.snd; ring
  natCast_zero := by
    apply QuadExt.ext
    · change ((0 : ℕ) : F) = 0; simp
    · rfl
  natCast_succ n := by
    apply QuadExt.ext
    · change ((n + 1 : ℕ) : F) = (n : F) + 1; simp
    · change (0 : F) = 0 + 0; simp
  intCast_ofNat n := by
    apply QuadExt.ext
    · change ((n : ℤ) : F) = (n : F); simp
    · rfl
  intCast_negSucc n := by
    apply QuadExt.ext
    · change (Int.negSucc n : F) = -((n + 1 : ℕ) : F); simp
    · change (0 : F) = -0; simp

namespace QuadExt

section RingOps

variable {F : Type*} [CommRing F] {α β : F}

def ofBase (a : F) : QuadExt F α β := ⟨a, 0⟩

def frob (x : QuadExt F α β) : QuadExt F α β := ⟨x.fst - α * x.snd, -x.snd⟩

def norm (x : QuadExt F α β) : F := x.fst ^ 2 - α * x.fst * x.snd + β * x.snd ^ 2

def tr (x : QuadExt F α β) : F := 2 * x.fst - α * x.snd

lemma zero_fst : (0 : QuadExt F α β).fst = 0 := rfl
lemma zero_snd : (0 : QuadExt F α β).snd = 0 := rfl
lemma one_fst : (1 : QuadExt F α β).fst = 1 := rfl
lemma one_snd : (1 : QuadExt F α β).snd = 0 := rfl
lemma add_fst (x y : QuadExt F α β) : (x + y).fst = x.fst + y.fst := rfl
lemma add_snd (x y : QuadExt F α β) : (x + y).snd = x.snd + y.snd := rfl
lemma neg_fst (x : QuadExt F α β) : (-x).fst = -x.fst := rfl
lemma neg_snd (x : QuadExt F α β) : (-x).snd = -x.snd := rfl
lemma sub_fst (x y : QuadExt F α β) : (x - y).fst = x.fst - y.fst := rfl
lemma sub_snd (x y : QuadExt F α β) : (x - y).snd = x.snd - y.snd := rfl
lemma mul_fst (x y : QuadExt F α β) : (x * y).fst = x.fst * y.fst - β * x.snd * y.snd := rfl
lemma mul_snd (x y : QuadExt F α β) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst - α * x.snd * y.snd := rfl

lemma ofBase_zero : (ofBase (0 : F) : QuadExt F α β) = 0 := rfl
lemma ofBase_one : (ofBase (1 : F) : QuadExt F α β) = 1 := rfl
lemma ofBase_add (a b : F) : (ofBase (a + b) : QuadExt F α β) = ofBase a + ofBase b := by
  apply QuadExt.ext <;> simp [ofBase, add_fst, add_snd]
lemma ofBase_neg (a : F) : (ofBase (-a) : QuadExt F α β) = -ofBase a := by
  apply QuadExt.ext <;> simp [ofBase, neg_fst, neg_snd]
lemma ofBase_sub (a b : F) : (ofBase (a - b) : QuadExt F α β) = ofBase a - ofBase b := by
  apply QuadExt.ext <;> simp [ofBase, sub_fst, sub_snd]
lemma ofBase_mul (a b : F) : (ofBase (a * b) : QuadExt F α β) = ofBase a * ofBase b := by
  apply QuadExt.ext <;> simp [ofBase, mul_fst, mul_snd]
lemma ofBase_inj {a b : F} (h : (ofBase a : QuadExt F α β) = ofBase b) : a = b :=
  congrArg QuadExt.fst h

lemma frob_frob (x : QuadExt F α β) : frob (frob x) = x := by
  apply QuadExt.ext <;> simp [frob] <;> ring

lemma frob_zero : frob (0 : QuadExt F α β) = 0 := by
  apply QuadExt.ext <;> simp [frob, zero_fst, zero_snd]

lemma frob_one : frob (1 : QuadExt F α β) = 1 := by
  apply QuadExt.ext <;> simp [frob, one_fst, one_snd]

lemma frob_ofBase (a : F) : frob (ofBase a : QuadExt F α β) = ofBase a := by
  apply QuadExt.ext <;> simp [frob, ofBase]

lemma frob_add (x y : QuadExt F α β) : frob (x + y) = frob x + frob y := by
  apply QuadExt.ext <;> simp [frob, add_fst, add_snd] <;> ring

lemma frob_neg (x : QuadExt F α β) : frob (-x) = -frob x := by
  apply QuadExt.ext <;> simp [frob, neg_fst, neg_snd] <;> ring

lemma frob_sub (x y : QuadExt F α β) : frob (x - y) = frob x - frob y := by
  apply QuadExt.ext <;> simp [frob, sub_fst, sub_snd] <;> ring

lemma frob_mul (x y : QuadExt F α β) : frob (x * y) = frob x * frob y := by
  apply QuadExt.ext <;> simp [frob, mul_fst, mul_snd] <;> ring

lemma mul_frob (x : QuadExt F α β) : x * frob x = ofBase (norm x) := by
  apply QuadExt.ext <;> simp [frob, ofBase, norm, mul_fst, mul_snd] <;> ring

lemma add_frob (x : QuadExt F α β) : x + frob x = ofBase (tr x) := by
  apply QuadExt.ext <;> simp [frob, ofBase, tr, add_fst, add_snd] <;> ring

lemma norm_zero : norm (0 : QuadExt F α β) = 0 := by
  simp [norm, zero_fst, zero_snd]

lemma norm_one : norm (1 : QuadExt F α β) = 1 := by
  simp [norm, one_fst, one_snd]

lemma norm_ofBase (a : F) : norm (ofBase a : QuadExt F α β) = a ^ 2 := by
  simp [norm, ofBase]

lemma norm_frob (x : QuadExt F α β) : norm (frob x) = norm x := by
  simp [norm, frob]; ring

lemma norm_mul (x y : QuadExt F α β) : norm (x * y) = norm x * norm y := by
  simp [norm, mul_fst, mul_snd]; ring

lemma norm_ofBase_mul (a : F) (x : QuadExt F α β) :
    norm (ofBase a * x) = a ^ 2 * norm x := by
  rw [norm_mul, norm_ofBase]

lemma norm_add (x y : QuadExt F α β) :
    norm (x + y) = norm x + tr (x * frob y) + norm y := by
  simp [norm, tr, frob, add_fst, add_snd, mul_fst, mul_snd]; ring

lemma norm_sub (x y : QuadExt F α β) :
    norm (x - y) = norm x - tr (x * frob y) + norm y := by
  simp [norm, tr, frob, sub_fst, sub_snd, mul_fst, mul_snd]; ring

lemma tr_zero : tr (0 : QuadExt F α β) = 0 := by
  simp [tr, zero_fst, zero_snd]

lemma tr_one : tr (1 : QuadExt F α β) = 2 := by
  simp [tr, one_fst, one_snd]

lemma tr_ofBase (a : F) : tr (ofBase a : QuadExt F α β) = 2 * a := by
  simp [tr, ofBase]

lemma tr_add (x y : QuadExt F α β) : tr (x + y) = tr x + tr y := by
  simp [tr, add_fst, add_snd]; ring

lemma tr_neg (x : QuadExt F α β) : tr (-x) = -tr x := by
  simp [tr, neg_fst, neg_snd]; ring

lemma tr_sub (x y : QuadExt F α β) : tr (x - y) = tr x - tr y := by
  simp [tr, sub_fst, sub_snd]; ring

lemma tr_ofBase_mul (a : F) (x : QuadExt F α β) : tr (ofBase a * x) = a * tr x := by
  simp [tr, ofBase, mul_fst, mul_snd]; ring

lemma tr_frob (x : QuadExt F α β) : tr (frob x) = tr x := by
  simp [tr, frob]; ring

lemma tr_mul_frob_comm (x y : QuadExt F α β) : tr (x * frob y) = tr (y * frob x) := by
  rw [← tr_frob (x * frob y), frob_mul, frob_frob, mul_comm]

lemma tr_mul_frob_self (x : QuadExt F α β) : tr (x * frob x) = 2 * norm x := by
  rw [mul_frob, tr_ofBase]

end RingOps

section FieldOps

variable {F : Type*} [Field F] {α β : F}

lemma norm_ne_zero (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0) {x : QuadExt F α β} (hx : x ≠ 0) :
    norm x ≠ 0 := by
  intro h0
  by_cases hb : x.snd = 0
  · have ha : x.fst ≠ 0 := fun ha0 => hx (QuadExt.ext ha0 hb)
    simp [norm, hb] at h0
    exact ha h0
  · have ht := hirr (-x.fst * x.snd⁻¹)
    apply ht
    have heq : (-x.fst * x.snd⁻¹) ^ 2 + α * (-x.fst * x.snd⁻¹) + β = norm x * (x.snd ^ 2)⁻¹ := by
      simp only [norm]
      field_simp [hb]; ring
    rw [heq, h0, zero_mul]

/-- Field structure on `QuadExt F α β` whenever `t^2 + α t + β` has no root in `F`. -/
noncomputable abbrev field (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0) :
    Field (QuadExt F α β) :=
  letI : DecidableEq (QuadExt F α β) := Classical.decEq _
  { (inferInstance : CommRing (QuadExt F α β)) with
    inv := fun x => if x = 0 then 0 else ofBase (norm x)⁻¹ * frob x
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg QuadExt.fst h)⟩
    mul_inv_cancel := fun x hx => by
      simp only [hx, ↓reduceIte]
      have hne : norm x ≠ 0 := norm_ne_zero hirr hx
      calc x * (ofBase (norm x)⁻¹ * frob x)
          = ofBase (norm x)⁻¹ * (x * frob x) := by ring
        _ = ofBase (norm x)⁻¹ * ofBase (norm x) := by rw [mul_frob]
        _ = ofBase ((norm x)⁻¹ * norm x) := (ofBase_mul _ _).symm
        _ = ofBase 1 := by rw [inv_mul_cancel₀ hne]
        _ = 1 := ofBase_one
    inv_zero := by simp
    nnqsmul := _
    qsmul := _ }

end FieldOps

end QuadExt

/-- Every finite field `F` admits an irreducible quadratic `t^2 + α t + β` with `α ≠ 0 ∨ 2 ≠ 0`. -/
lemma exists_quadExt_params {F : Type*} [Field F] [Fintype F] :
    ∃ α β : F, (∀ t : F, t ^ 2 + α * t + β ≠ 0) ∧ (α ≠ 0 ∨ (2 : F) ≠ 0) := by
  classical
  by_cases hev : Even (Fintype.card F)
  · have hneg1 : (-1 : F) = 1 := (even_card_iff_neg_one_eq_one (F := F)).mp hev
    have h11 : (1 : F) + 1 = 0 := by
      have := congrArg (fun x : F => x + 1) hneg1
      simpa using this.symm
    let f : F → F := fun t => t ^ 2 + t
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have h01 : f 0 = f 1 := by simp [f, h11]
      exact zero_ne_one (hinj h01)
    have hnotsurj : ¬ Function.Surjective f := fun hsurj =>
      hnotinj ((Finite.injective_iff_surjective (f := f)).mpr hsurj)
    simp only [Function.Surjective, not_forall] at hnotsurj
    rcases hnotsurj with ⟨ν, hν⟩
    refine ⟨1, -ν, ?_, Or.inl one_ne_zero⟩
    intro t ht
    apply hν ⟨t, ?_⟩
    change t ^ 2 + t = ν
    linear_combination ht
  · have hneg1 : (-1 : F) ≠ 1 := by
      intro h; exact hev ((even_card_iff_neg_one_eq_one (F := F)).mpr h)
    have h2ne : (2 : F) ≠ 0 := by
      intro h2
      apply hneg1
      have h11 : (1 : F) + 1 = 0 := by rw [one_add_one_eq_two]; exact h2
      exact (eq_neg_of_add_eq_zero_left h11).symm
    let f : F → F := fun t => t ^ 2
    have hnotinj : ¬ Function.Injective f := by
      intro hinj
      have h01 : f (-1) = f 1 := by simp [f]
      exact hneg1 (hinj h01)
    have hnotsurj : ¬ Function.Surjective f := fun hsurj =>
      hnotinj ((Finite.injective_iff_surjective (f := f)).mpr hsurj)
    simp only [Function.Surjective, not_forall] at hnotsurj
    rcases hnotsurj with ⟨ν, hν⟩
    refine ⟨0, -ν, ?_, Or.inr h2ne⟩
    intro t ht
    apply hν ⟨t, ?_⟩
    change t ^ 2 = ν
    linear_combination ht

lemma exists_tr_ne_zero {F : Type*} [Field F] {α β : F} (hnd : α ≠ 0 ∨ (2 : F) ≠ 0) :
    ∃ v : QuadExt F α β, QuadExt.tr v ≠ 0 := by
  rcases hnd with hα | h2
  · refine ⟨⟨0, 1⟩, ?_⟩
    simp [QuadExt.tr, hα]
  · refine ⟨1, ?_⟩
    rw [QuadExt.tr_one]
    exact h2

open Classical in
lemma sum_evalAddChar_tr_mul {F : Type*} [Field F] [Fintype F] {α β : F}
    (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0) (hnd : α ≠ 0 ∨ (2 : F) ≠ 0)
    (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1) (u : QuadExt F α β) :
    ∑ y : QuadExt F α β, evalAddChar ψ (QuadExt.tr (u * QuadExt.frob y)) =
      if u = 0 then (Fintype.card (QuadExt F α β) : ℂ) else 0 := by
  classical
  letI : Field (QuadExt F α β) := QuadExt.field hirr
  by_cases hu : u = 0
  · subst hu
    simp [QuadExt.tr_zero, evalAddChar_zero]
  · rw [if_neg hu]
    obtain ⟨v₀, hv₀⟩ := exists_tr_ne_zero (α := α) (β := β) hnd
    have hex : ∃ b : F, evalAddChar ψ b ≠ 1 := by
      by_contra hall; push Not at hall
      apply hψ; apply MonoidHom.ext; intro x
      exact hall (Multiplicative.toAdd x)
    rcases hex with ⟨b, hb⟩
    let y₀ : QuadExt F α β := QuadExt.frob (u⁻¹ * (QuadExt.ofBase (b * (QuadExt.tr v₀)⁻¹) * v₀))
    have hy₀ : QuadExt.tr (u * QuadExt.frob y₀) = b := by
      rw [QuadExt.frob_frob, ← mul_assoc, mul_inv_cancel₀ hu, one_mul,
        QuadExt.tr_ofBase_mul, mul_assoc, inv_mul_cancel₀ hv₀, mul_one]
    have hshift : evalAddChar ψ b *
        ∑ y : QuadExt F α β, evalAddChar ψ (QuadExt.tr (u * QuadExt.frob y)) =
        ∑ y : QuadExt F α β, evalAddChar ψ (QuadExt.tr (u * QuadExt.frob y)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight y₀) _ _ (fun y => ?_)
      change evalAddChar ψ b * evalAddChar ψ (QuadExt.tr (u * QuadExt.frob y)) =
        evalAddChar ψ (QuadExt.tr (u * QuadExt.frob (y + y₀)))
      rw [← evalAddChar_add, QuadExt.frob_add, mul_add, QuadExt.tr_add, hy₀, add_comm]
    have hsub : (evalAddChar ψ b - 1) *
        ∑ y : QuadExt F α β, evalAddChar ψ (QuadExt.tr (u * QuadExt.frob y)) = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hb)

end QuadExt

section KerNorm

variable {F : Type*} [Field F] [Fintype F] {α β : F}

/-- Norm homomorphism `Kˣ →* Fˣ` for `K = QuadExt F α β`. -/
noncomputable def normHom (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0) :
    letI : Field (QuadExt F α β) := QuadExt.field hirr
    (QuadExt F α β)ˣ →* Fˣ :=
  letI : Field (QuadExt F α β) := QuadExt.field hirr
  { toFun := fun u => Units.mk0 (QuadExt.norm u.1) (QuadExt.norm_ne_zero hirr u.ne_zero)
    map_one' := by ext; exact QuadExt.norm_one
    map_mul' := fun x y => by ext; exact QuadExt.norm_mul x.1 y.1 }

/-- Norm-1 subgroup of `Kˣ`. -/
noncomputable def kerNorm (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0) :
    letI : Field (QuadExt F α β) := QuadExt.field hirr
    Subgroup (QuadExt F α β)ˣ :=
  (normHom hirr).ker

lemma frob_eq_self_iff_snd_eq_zero (hnd : α ≠ 0 ∨ (2 : F) ≠ 0) (x : QuadExt F α β) :
    QuadExt.frob x = x ↔ x.snd = 0 := by
  constructor
  · intro h
    have h1 : x.fst - α * x.snd = x.fst := congrArg QuadExt.fst h
    have h2 : -x.snd = x.snd := congrArg QuadExt.snd h
    rcases hnd with hα | h2ne
    · have : α * x.snd = 0 := by linear_combination -h1
      exact (mul_eq_zero.mp this).resolve_left hα
    · have : (2 : F) * x.snd = 0 := by linear_combination -h2
      exact (mul_eq_zero.mp this).resolve_left h2ne
  · intro hsnd
    apply QuadExt.ext <;> simp [QuadExt.frob, hsnd]

lemma frob_eq_inv_of_mem_kerNorm (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0)
    {u : letI := QuadExt.field hirr; (QuadExt F α β)ˣ} (hu : u ∈ kerNorm hirr) :
    letI : Field (QuadExt F α β) := QuadExt.field hirr
    QuadExt.frob u.1 = (u⁻¹ : (QuadExt F α β)ˣ).1 := by
  letI : Field (QuadExt F α β) := QuadExt.field hirr
  have hnorm : QuadExt.norm u.1 = 1 := by
    have := congrArg Units.val hu
    simpa [kerNorm, normHom] using this
  have hmul : u.1 * QuadExt.frob u.1 = 1 := by
    rw [QuadExt.mul_frob, hnorm, QuadExt.ofBase_one]
  calc QuadExt.frob u.1
      = (u⁻¹ : (QuadExt F α β)ˣ).1 * (u.1 * QuadExt.frob u.1) := by
        rw [← mul_assoc]; simp
    _ = (u⁻¹ : (QuadExt F α β)ˣ).1 := by rw [hmul, mul_one]

/-- Hilbert 90: `|kerNorm| = q + 1` and `normHom : Kˣ →* Fˣ` is surjective. -/
lemma card_kerNorm_and_normHom_surj (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0)
    (hnd : α ≠ 0 ∨ (2 : F) ≠ 0) :
    letI : Field (QuadExt F α β) := QuadExt.field hirr
    Nat.card (kerNorm hirr) = Fintype.card F + 1 ∧ Function.Surjective (normHom hirr) := by
  classical
  let : Field (QuadExt F α β) := QuadExt.field hirr
  let K := QuadExt F α β
  -- Frobenius on units `Kˣ →* Kˣ`
  let frobUnit : Kˣ →* Kˣ :=
    { toFun := fun y => Units.mk0 (QuadExt.frob y.1) (fun h0 => by
        have := congrArg QuadExt.frob h0
        rw [QuadExt.frob_frob, QuadExt.frob_zero] at this
        exact y.ne_zero this)
      map_one' := by ext; exact QuadExt.frob_one
      map_mul' := fun x y => by ext; exact QuadExt.frob_mul x.1 y.1 }
  -- Hilbert 90 map `y ↦ y * (frob y)⁻¹ : Kˣ →* kerNorm`
  let hilb : Kˣ →* kerNorm hirr :=
    { toFun := fun y =>
        ⟨y * (frobUnit y)⁻¹, by
          change normHom hirr (y * (frobUnit y)⁻¹) = 1
          rw [map_mul, map_inv]
          have hfn : normHom hirr (frobUnit y) = normHom hirr y := by
            ext; exact QuadExt.norm_frob y.1
          rw [hfn, mul_inv_cancel]⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by
        ext
        change ((x * y) * (frobUnit (x * y))⁻¹ : Kˣ).1 =
          ((x * (frobUnit x)⁻¹) * (y * (frobUnit y)⁻¹) : Kˣ).1
        rw [map_mul, mul_inv_rev]
        simp only [Units.val_mul]
        ring }
  -- Hilbert 90 surjectivity
  have hhilb_surj : Function.Surjective hilb := by
    rintro ⟨u, hu⟩
    have hfrob_u : QuadExt.frob u.1 = (u⁻¹ : Kˣ).1 := frob_eq_inv_of_mem_kerNorm hirr hu
    have hex_w : ∃ w : K, w + u.1 * QuadExt.frob w ≠ 0 := by
      by_cases hu1 : u.1 = -1
      · refine ⟨⟨0, 1⟩, ?_⟩
        intro h0
        rw [hu1] at h0
        have h1 : ((⟨0, 1⟩ : K) + (-1 : K) * QuadExt.frob (⟨0, 1⟩ : K)).fst = 0 :=
          congrArg QuadExt.fst h0
        have h2 : ((⟨0, 1⟩ : K) + (-1 : K) * QuadExt.frob (⟨0, 1⟩ : K)).snd = 0 :=
          congrArg QuadExt.snd h0
        have h1' : α = 0 := by
          change (0 : F) + ((-1 : F) * (0 - α * 1) - β * (-0 : F) * (-1 : F)) = 0 at h1
          linear_combination h1
        have h2' : (2 : F) = 0 := by
          change (1 : F) + ((-1 : F) * (-1 : F) + (-0 : F) * (0 - α * 1) - α * (-0 : F) * (-1 : F)) = 0 at h2
          linear_combination h2
        rcases hnd with hα | h2ne
        · exact hα h1'
        · exact h2ne h2'
      · refine ⟨1, ?_⟩
        rw [QuadExt.frob_one, mul_one]
        intro h0
        exact hu1 (eq_neg_of_add_eq_zero_right h0)
    rcases hex_w with ⟨w, hwne⟩
    let y : Kˣ := Units.mk0 (w + u.1 * QuadExt.frob w) hwne
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply Units.ext
    change (y * (frobUnit y)⁻¹ : Kˣ).1 = u.1
    have hfy : (frobUnit y).1 = (u⁻¹ : Kˣ).1 * y.1 := by
      change QuadExt.frob (w + u.1 * QuadExt.frob w) = (u⁻¹ : Kˣ).1 * (w + u.1 * QuadExt.frob w)
      rw [QuadExt.frob_add, QuadExt.frob_mul, QuadExt.frob_frob, hfrob_u, mul_add, ← mul_assoc]
      have hiu : (u⁻¹ : Kˣ).1 * u.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      rw [hiu, one_mul, add_comm]
    have hmul : y.1 = u.1 * (frobUnit y).1 := by
      rw [hfy, ← mul_assoc]
      have hui : u.1 * (u⁻¹ : Kˣ).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hui, one_mul]
    calc (y * (frobUnit y)⁻¹ : Kˣ).1
        = y.1 * ((frobUnit y)⁻¹ : Kˣ).1 := rfl
      _ = u.1 * ((frobUnit y).1 * ((frobUnit y)⁻¹ : Kˣ).1) := by rw [hmul, mul_assoc]
      _ = u.1 := by
          have : (frobUnit y).1 * ((frobUnit y)⁻¹ : Kˣ).1 = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [this, mul_one]
  -- Kernel of `hilb` has size `q - 1` (bijection with `Fˣ`)
  have hker_card : Nat.card hilb.ker = Fintype.card F - 1 := by
    let e : Fˣ ≃ hilb.ker :=
      { toFun := fun a =>
          ⟨Units.mk0 (QuadExt.ofBase a.1) (fun h0 => a.ne_zero (QuadExt.ofBase_inj h0)), by
            change hilb _ = 1
            apply Subtype.ext; apply Units.ext
            have hf : frobUnit (Units.mk0 (QuadExt.ofBase a.1) (fun h0 => a.ne_zero (QuadExt.ofBase_inj h0))) =
                Units.mk0 (QuadExt.ofBase a.1) (fun h0 => a.ne_zero (QuadExt.ofBase_inj h0)) := by
              ext; exact QuadExt.frob_ofBase a.1
            change (Units.mk0 _ _ * (frobUnit _)⁻¹ : Kˣ).1 = 1
            rw [hf, mul_inv_cancel]; rfl⟩
        invFun := fun ⟨y, hy⟩ =>
          Units.mk0 y.1.fst (fun h0 => by
            have hfy : frobUnit y = y := by
              have h1 : y * (frobUnit y)⁻¹ = 1 := congrArg Subtype.val hy
              exact (mul_inv_eq_one.mp h1).symm
            have hsnd : y.1.snd = 0 :=
              (frob_eq_self_iff_snd_eq_zero hnd y.1).mp (congrArg Units.val hfy)
            exact y.ne_zero (QuadExt.ext h0 hsnd))
        left_inv := fun a => by ext; rfl
        right_inv := fun ⟨y, hy⟩ => by
          apply Subtype.ext; apply Units.ext
          have hfy : frobUnit y = y := by
            have h1 : y * (frobUnit y)⁻¹ = 1 := congrArg Subtype.val hy
            exact (mul_inv_eq_one.mp h1).symm
          have hsnd : y.1.snd = 0 :=
            (frob_eq_self_iff_snd_eq_zero hnd y.1).mp (congrArg Units.val hfy)
          exact QuadExt.ext rfl hsnd.symm }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_units]
  -- Card of `Kˣ` is `q^2 - 1`
  have hK_units : Nat.card Kˣ = (Fintype.card F + 1) * (Fintype.card F - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, card_quadExt]
    have hq : 1 ≤ Fintype.card F := Fintype.card_pos
    have hq2 : 1 ≤ Fintype.card F * Fintype.card F := by nlinarith
    zify [hq, hq2]; ring
  -- First Isomorphism Theorem for `hilb`
  have hkerNorm_card : Nat.card (kerNorm hirr) = Fintype.card F + 1 := by
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective hilb hhilb_surj).toEquiv
    have hmul := Subgroup.card_mul_index hilb.ker
    rw [Subgroup.index, heq, hker_card, hK_units] at hmul
    have hpos : 0 < Fintype.card F - 1 := by
      have := Fintype.one_lt_card (α := F); omega
    nlinarith
  -- Surjectivity of `normHom` from `|kerNorm| = q + 1`
  have hnorm_surj : Function.Surjective (normHom hirr) := by
    have hmul := Subgroup.card_mul_index (normHom hirr).ker
    have hrange := Nat.card_congr (QuotientGroup.quotientKerEquivRange (normHom hirr)).toEquiv
    rw [Subgroup.index, hrange] at hmul
    change Nat.card (kerNorm hirr) * Nat.card (normHom hirr).range = Nat.card Kˣ at hmul
    rw [hkerNorm_card, hK_units] at hmul
    have hpos : 0 < Fintype.card F + 1 := by omega
    have hrcard : Nat.card (normHom hirr).range = Fintype.card F - 1 := by nlinarith
    have htop : (normHom hirr).range = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [hrcard, Nat.card_eq_fintype_card, Fintype.card_units]
    intro r
    have hr : r ∈ (normHom hirr).range := by rw [htop]; trivial
    exact hr
  exact ⟨hkerNorm_card, hnorm_surj⟩

/-- The universal 2D Gauss sum identity: `∑_{x : K} ψ(a * N(x)) = -q` for all `a ≠ 0`
    in EVERY characteristic! -/
lemma sum_evalAddChar_norm (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0)
    (hnd : α ≠ 0 ∨ (2 : F) ≠ 0) (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1) {a : F} (ha : a ≠ 0) :
    ∑ x : QuadExt F α β, evalAddChar ψ (a * QuadExt.norm x) = -(Fintype.card F : ℂ) := by
  classical
  letI : Field (QuadExt F α β) := QuadExt.field hirr
  let K := QuadExt F α β
  obtain ⟨hker_card, hnorm_surj⟩ := card_kerNorm_and_normHom_surj hirr hnd
  -- Split `x = 0` and `x ≠ 0` (i.e. `x ∈ Kˣ`)
  have hsplit : ∑ x : K, evalAddChar ψ (a * QuadExt.norm x) =
      1 + ∑ u : Kˣ, evalAddChar ψ (a * QuadExt.norm u.1) := by
    have h0 : ∑ x : K, evalAddChar ψ (a * QuadExt.norm x) =
        evalAddChar ψ (a * QuadExt.norm (0 : K)) +
          ∑ x ∈ Finset.univ.erase (0 : K), evalAddChar ψ (a * QuadExt.norm x) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : K))).symm
    rw [h0, QuadExt.norm_zero, mul_zero, evalAddChar_zero]
    congr 1
    symm
    refine Finset.sum_nbij (fun u : Kˣ => u.1) (fun u _ => Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩)
      (fun u₁ _ u₂ _ h => Units.ext h) (fun x hx => ?_) (fun _ _ => rfl)
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
    exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
  rw [hsplit]
  -- Group `u : Kˣ` by `normHom u : Fˣ`; each fiber has size `q + 1`
  have hfiber : ∀ r : Fˣ,
      (Finset.univ.filter (fun u : Kˣ => normHom hirr u = r)).card = Fintype.card F + 1 := by
    intro r
    obtain ⟨u₀, hu₀⟩ := hnorm_surj r
    have hbij : (Finset.univ.filter (fun u : Kˣ => normHom hirr u = r)).card =
        Fintype.card (kerNorm hirr) := by
      refine Finset.card_bij (fun u hu => (⟨u * u₀⁻¹, by
          change normHom hirr (u * u₀⁻¹) = 1
          rw [map_mul, map_inv, hu₀, (Finset.mem_filter.mp hu).2, mul_inv_cancel]⟩ : kerNorm hirr))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro u₁ _ u₂ _ h
        have h1 : u₁ * u₀⁻¹ = u₂ * u₀⁻¹ := congrArg Subtype.val h
        exact mul_right_cancel h1
      · intro ⟨k, hk⟩ _
        refine ⟨k * u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · rw [map_mul, show normHom hirr k = 1 from hk, one_mul, hu₀]
        · apply Subtype.ext; simp
    rw [hbij, ← Nat.card_eq_fintype_card, hker_card]
  have hsum_units : ∑ u : Kˣ, evalAddChar ψ (a * QuadExt.norm u.1) =
      ((Fintype.card F + 1 : ℕ) : ℂ) * ∑ r : Fˣ, evalAddChar ψ (a * (r : F)) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := normHom hirr) (t := (Finset.univ : Finset Fˣ))
      (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    have hconst : ∑ u ∈ Finset.univ.filter (fun u : Kˣ => normHom hirr u = r),
        evalAddChar ψ (a * QuadExt.norm u.1) =
        ∑ _u ∈ Finset.univ.filter (fun u : Kˣ => normHom hirr u = r),
          evalAddChar ψ (a * (r : F)) := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      have hr : normHom hirr u = r := (Finset.mem_filter.mp hu).2
      have hval : QuadExt.norm u.1 = (r : F) := congrArg Units.val hr
      rw [hval]
    rw [hconst, Finset.sum_const, hfiber r, nsmul_eq_mul]
  -- Evaluate `∑ r : Fˣ, ψ(a * r) = -1`
  have hsum_Fx : ∑ r : Fˣ, evalAddChar ψ (a * (r : F)) = -1 := by
    have hall := sum_evalAddChar_mul ψ hψ a
    rw [if_neg ha] at hall
    have h0 : ∑ x : F, evalAddChar ψ (a * x) =
        1 + ∑ r : Fˣ, evalAddChar ψ (a * (r : F)) := by
      have he := (Finset.add_sum_erase Finset.univ (fun x : F => evalAddChar ψ (a * x))
        (Finset.mem_univ (0 : F))).symm
      rw [he, mul_zero, evalAddChar_zero]
      congr 1
      symm
      refine Finset.sum_nbij (fun r : Fˣ => (r : F))
        (fun r _ => Finset.mem_erase.mpr ⟨r.ne_zero, Finset.mem_univ _⟩)
        (fun r₁ _ r₂ _ h => Units.ext h) (fun x hx => ?_) (fun _ _ => rfl)
      exact ⟨Units.mk0 x (Finset.mem_erase.mp hx).1, Finset.mem_univ _, rfl⟩
    rw [h0] at hall
    linear_combination hall
  rw [hsum_units, hsum_Fx]
  push_cast
  ring

/-- Existence of a cuspidal character `θ : kerNorm →* ℂ` with `θ(-1) = 1` and `θ² ≠ 1` for `q ≥ 4`. -/
lemma exists_cuspidal_char (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0)
    (hnd : α ≠ 0 ∨ (2 : F) ≠ 0) (hq : 4 ≤ Fintype.card F) :
    letI : Field (QuadExt F α β) := QuadExt.field hirr
    ∃ θ : kerNorm hirr →* ℂ,
      θ ⟨-1, by change normHom hirr (-1) = 1; ext; simp [normHom, QuadExt.norm, QuadExt.neg_fst, QuadExt.neg_snd, QuadExt.one_fst, QuadExt.one_snd]⟩ = 1 ∧
      (∃ u : kerNorm hirr, θ u ^ 2 ≠ 1) ∧
      ∀ u : kerNorm hirr, θ u ≠ 0 := by
  classical
  letI : Field (QuadExt F α β) := QuadExt.field hirr
  let K := QuadExt F α β
  have hker_card := (card_kerNorm_and_normHom_surj hirr hnd).1
  have hcard : Fintype.card (kerNorm hirr) = Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, hker_card]
  let neg1 : kerNorm hirr :=
    ⟨-1, by
      change normHom hirr (-1) = 1
      ext
      simp [normHom, QuadExt.norm, QuadExt.neg_fst, QuadExt.neg_snd, QuadExt.one_fst, QuadExt.one_snd]⟩
  by_cases hev : Even (Fintype.card F)
  · obtain ⟨g, θ, _, hθg, hθne⟩ := exists_cyclic_char (C := kerNorm hirr) 1
    refine ⟨θ, ?_, ⟨g, ?_⟩, hθne⟩
    · have hneg : neg1 = 1 := by
        apply Subtype.ext; apply Units.ext
        have h1 : (-1 : F) = 1 := (even_card_iff_neg_one_eq_one (F := F)).mp hev
        apply QuadExt.ext
        · change (-1 : F) = 1; exact h1
        · change (-0 : F) = 0; simp
      change θ neg1 = 1
      rw [hneg, map_one]
    · intro hsq
      rw [hθg, ← Complex.exp_nat_mul] at hsq
      rw [Complex.exp_eq_one_iff] at hsq
      rcases hsq with ⟨n, hn⟩
      have hmne : (Fintype.card (kerNorm hirr) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hratio : (2 : ℂ) = n * Fintype.card (kerNorm hirr) := by
        have h1 : (2 * Real.pi * Complex.I) * (2 : ℂ) =
            (2 * Real.pi * Complex.I) * (n * Fintype.card (kerNorm hirr)) := by
          have h2 := congrArg (fun z : ℂ => z * Fintype.card (kerNorm hirr)) hn
          have h3 : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / Fintype.card (kerNorm hirr)) *
              Fintype.card (kerNorm hirr) = (2 * Real.pi * Complex.I) * (2 : ℂ) := by
            field_simp [hmne]; ring
          rw [h3] at h2
          convert h2 using 1; ring
        exact mul_left_cancel₀ hpi h1
      have hZ : (2 : ℤ) = n * (Fintype.card (kerNorm hirr) : ℤ) := by exact_mod_cast hratio
      have hge5 : (5 : ℤ) ≤ (Fintype.card (kerNorm hirr) : ℤ) := by omega
      have h1 : n ≤ 0 ∨ 1 ≤ n := by omega
      rcases h1 with hle | hge
      · nlinarith
      · nlinarith
  · -- Odd `q ≥ 5`, so `q + 1 ≥ 6` is even; take `k = 2`.
    have hq5 : 5 ≤ Fintype.card F := by
      have : Fintype.card F % 2 = 1 := by
        rw [Nat.even_iff] at hev; omega
      omega
    obtain ⟨g, θ, hgen, hθg, hθne⟩ := exists_cyclic_char (C := kerNorm hirr) 2
    refine ⟨θ, ?_, ⟨g, ?_⟩, hθne⟩
    · -- `neg1^2 = 1` and `neg1 ≠ 1`, so `neg1 = g^((q+1)/2)` and `θ(neg1) = exp(2πi) = 1`
      obtain ⟨i, hi⟩ := hgen neg1
      have hord : orderOf g = Fintype.card (kerNorm hirr) := by
        rw [orderOf_eq_card_of_forall_mem_zpowers (fun x => by
          obtain ⟨k, hk⟩ := hgen x; exact ⟨k, by simpa using hk⟩)]
        exact Nat.card_eq_fintype_card
      have hsq1 : g ^ (2 * i) = 1 := by
        rw [mul_comm, pow_mul, hi]
        apply Subtype.ext; apply Units.ext; simp [neg1]
      have hdvd : Fintype.card (kerNorm hirr) ∣ 2 * i := by
        rw [← hord]; exact orderOf_dvd_of_pow_eq_one hsq1
      rcases hdvd with ⟨t, ht⟩
      change θ neg1 = 1
      rw [← hi, map_pow, hθg, ← Complex.exp_nat_mul]
      rw [Complex.exp_eq_one_iff]
      refine ⟨t, ?_⟩
      have hmne : (Fintype.card (kerNorm hirr) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have htC : (2 : ℂ) * (i : ℂ) = (Fintype.card (kerNorm hirr) : ℂ) * (t : ℂ) := by
        exact_mod_cast ht
      have h1 : (i : ℂ) * (2 * Real.pi * Complex.I * (2 : ℂ) / (Fintype.card (kerNorm hirr) : ℂ)) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [mul_div_assoc', div_eq_iff hmne]
        linear_combination (2 * Real.pi * Complex.I) * htC
      simpa using h1
    · intro hsq
      rw [hθg, ← Complex.exp_nat_mul] at hsq
      rw [Complex.exp_eq_one_iff] at hsq
      rcases hsq with ⟨n, hn⟩
      have hmne : (Fintype.card (kerNorm hirr) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hratio : (4 : ℂ) = n * Fintype.card (kerNorm hirr) := by
        have h1 : (2 * Real.pi * Complex.I) * (4 : ℂ) =
            (2 * Real.pi * Complex.I) * (n * Fintype.card (kerNorm hirr)) := by
          have h2 := congrArg (fun z : ℂ => z * Fintype.card (kerNorm hirr)) hn
          have h3 : ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I * ((2 : ℕ) : ℂ) / Fintype.card (kerNorm hirr)) *
              Fintype.card (kerNorm hirr) = (2 * Real.pi * Complex.I) * (4 : ℂ) := by
            field_simp [hmne]; ring
          rw [h3] at h2
          convert h2 using 1; ring
        exact mul_left_cancel₀ hpi h1
      have hZ : (4 : ℤ) = n * (Fintype.card (kerNorm hirr) : ℤ) := by exact_mod_cast hratio
      have hge6 : (6 : ℤ) ≤ (Fintype.card (kerNorm hirr) : ℤ) := by omega
      have h1 : n ≤ 0 ∨ 1 ≤ n := by omega
      rcases h1 with hle | hge
      · nlinarith
      · nlinarith

end KerNorm

section Weil2D

variable {F : Type*} [Field F] [Fintype F] {α β : F}

/-- Closed-form 2D Weil representation operator on `K → ℂ` for `K = QuadExt F α β`
    (uniform in all characteristics!). -/
noncomputable def weil2DOp (ψ : Multiplicative F →* ℂ) (g : SL2 F) :
    (QuadExt F α β → ℂ) →ₗ[ℂ] (QuadExt F α β → ℂ) :=
  letI : DecidableEq F := Classical.decEq F
  let a := g.1 0 0
  let b := g.1 0 1
  let c := g.1 1 0
  let d := g.1 1 1
  if c = 0 then
    { toFun := fun f z =>
        evalAddChar ψ (a * b * QuadExt.norm z) * f (QuadExt.ofBase a * z)
      map_add' := fun f₁ f₂ => by ext z; simp [mul_add]
      map_smul' := fun r f => by ext z; simp; ring }
  else
    { toFun := fun f z =>
        -((Fintype.card F : ℂ)⁻¹) *
          ∑ x : QuadExt F α β,
            evalAddChar ψ ((a * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob x) +
              d * QuadExt.norm x) * c⁻¹) * f x
      map_add' := fun f₁ f₂ => by
        ext z; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext z
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun x _ => by ring) }

lemma weil2DOp_one (ψ : Multiplicative F →* ℂ) :
    weil2DOp (α := α) (β := β) ψ (1 : SL2 F) = 1 := by
  apply LinearMap.ext; intro f; funext z
  have hc : (1 : SL2 F).1 1 0 = 0 := rfl
  have ha : (1 : SL2 F).1 0 0 = 1 := rfl
  have hb : (1 : SL2 F).1 0 1 = 0 := rfl
  simp only [weil2DOp, hc, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, ha, hb,
    mul_zero, zero_mul, evalAddChar_zero, one_mul, QuadExt.ofBase_one]
  rfl

lemma weil2DOp_mul (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0) (hnd : α ≠ 0 ∨ (2 : F) ≠ 0)
    (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1) (g₁ g₂ : SL2 F) :
    weil2DOp (α := α) (β := β) ψ (g₁ * g₂) =
      (weil2DOp (α := α) (β := β) ψ g₁).comp (weil2DOp (α := α) (β := β) ψ g₂) := by
  classical
  letI : Field (QuadExt F α β) := QuadExt.field hirr
  let K := QuadExt F α β
  let qC : ℂ := (Fintype.card F : ℂ)
  have hqne : qC ≠ 0 := by dsimp only [qC]; exact_mod_cast Fintype.card_ne_zero (α := F)
  let a₁ := g₁.1 0 0; let b₁ := g₁.1 0 1; let c₁ := g₁.1 1 0; let d₁ := g₁.1 1 1
  let a₂ := g₂.1 0 0; let b₂ := g₂.1 0 1; let c₂ := g₂.1 1 0; let d₂ := g₂.1 1 1
  have hdet₁ : a₁ * d₁ - b₁ * c₁ = 1 := sl2_det_eq g₁
  have hdet₂ : a₂ * d₂ - b₂ * c₂ = 1 := sl2_det_eq g₂
  have hm00 : (g₁ * g₂).1 0 0 = a₁ * a₂ + b₁ * c₂ := by
    change (g₁.1 * g₂.1) 0 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, a₂, c₂]
  have hm01 : (g₁ * g₂).1 0 1 = a₁ * b₂ + b₁ * d₂ := by
    change (g₁.1 * g₂.1) 0 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, a₁, b₁, b₂, d₂]
  have hm10 : (g₁ * g₂).1 1 0 = c₁ * a₂ + d₁ * c₂ := by
    change (g₁.1 * g₂.1) 1 0 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, a₂, c₂]
  have hm11 : (g₁ * g₂).1 1 1 = c₁ * b₂ + d₁ * d₂ := by
    change (g₁.1 * g₂.1) 1 1 = _; simp [Matrix.mul_apply, Fin.sum_univ_two, c₁, d₁, b₂, d₂]
  apply LinearMap.ext; intro f; funext z
  change weil2DOp ψ (g₁ * g₂) f z = weil2DOp ψ g₁ (weil2DOp ψ g₂ f) z
  by_cases hc₁ : c₁ = 0
  · have had₁ : a₁ * d₁ = 1 := by linear_combination hdet₁ + b₁ * hc₁
    have ha₁ : a₁ ≠ 0 := left_ne_zero_of_mul_eq_one had₁
    have hd₁ : d₁ ≠ 0 := right_ne_zero_of_mul_eq_one had₁
    by_cases hc₂ : c₂ = 0
    · have had₂ : a₂ * d₂ = 1 := by linear_combination hdet₂ + b₂ * hc₂
      have hc₃ : (g₁ * g₂).1 1 0 = 0 := by rw [hm10, hc₁, hc₂]; ring
      have hc₁' : g₁.1 1 0 = 0 := hc₁
      have hc₂' : g₂.1 1 0 = 0 := hc₂
      simp only [weil2DOp, hc₁', hc₂', hc₃, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
      change evalAddChar ψ ((g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 * QuadExt.norm z) *
          f (QuadExt.ofBase ((g₁ * g₂).1 0 0) * z) =
        evalAddChar ψ (a₁ * b₁ * QuadExt.norm z) *
          (evalAddChar ψ (a₂ * b₂ * QuadExt.norm (QuadExt.ofBase a₁ * z)) *
            f (QuadExt.ofBase a₂ * (QuadExt.ofBase a₁ * z)))
      rw [hm00, hm01, hc₂, mul_zero, add_zero, ← mul_assoc, ← evalAddChar_add,
        QuadExt.norm_ofBase_mul, ← mul_assoc (QuadExt.ofBase a₂), ← QuadExt.ofBase_mul,
        mul_comm a₂ a₁]
      congr 2
      have hexp : a₁ * a₂ * (a₁ * b₂ + b₁ * d₂) = a₁ * b₁ + a₂ * b₂ * a₁ ^ 2 := by
        linear_combination a₁ * b₁ * had₂
      rw [hexp]; ring
    · have hc₃ : (g₁ * g₂).1 1 0 ≠ 0 := by
        rw [hm10, hc₁, zero_mul, zero_add]; exact mul_ne_zero hd₁ hc₂
      have hc₁' : g₁.1 1 0 = 0 := hc₁
      have hc₂' : g₂.1 1 0 ≠ 0 := hc₂
      simp only [weil2DOp, hc₁', hc₂', hc₃, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
      change -(qC⁻¹) * ∑ x : K,
          evalAddChar ψ (((g₁ * g₂).1 0 0 * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob x) +
            (g₁ * g₂).1 1 1 * QuadExt.norm x) * ((g₁ * g₂).1 1 0)⁻¹) * f x =
        evalAddChar ψ (a₁ * b₁ * QuadExt.norm z) *
          (-(qC⁻¹) * ∑ x : K,
            evalAddChar ψ ((a₂ * QuadExt.norm (QuadExt.ofBase a₁ * z) -
              QuadExt.tr ((QuadExt.ofBase a₁ * z) * QuadExt.frob x) +
              d₂ * QuadExt.norm x) * c₂⁻¹) * f x)
      conv_rhs => rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← mul_assoc, ← evalAddChar_add, hm00, hm10, hm11, hc₁, zero_mul, zero_add, zero_mul,
        zero_add, QuadExt.norm_ofBase_mul, mul_assoc (QuadExt.ofBase a₁), QuadExt.tr_ofBase_mul]
      congr 2
      have hinv : (d₁ * c₂)⁻¹ = a₁ * c₂⁻¹ := by
        field_simp [hd₁, hc₂]; linear_combination -had₁
      rw [hinv]
      have h1 : (a₁ * a₂ + b₁ * c₂) * QuadExt.norm z * (a₁ * c₂⁻¹) =
          a₁ * b₁ * QuadExt.norm z + a₂ * (a₁ ^ 2 * QuadExt.norm z) * c₂⁻¹ := by
        field_simp [hc₂]; ring
      have h2 : d₁ * d₂ * QuadExt.norm x * (a₁ * c₂⁻¹) = d₂ * QuadExt.norm x * c₂⁻¹ := by
        field_simp [hc₂]; linear_combination d₂ * QuadExt.norm x * had₁
      linear_combination h1 + h2
  · by_cases hc₂ : c₂ = 0
    · have had₂ : a₂ * d₂ = 1 := by linear_combination hdet₂ + b₂ * hc₂
      have ha₂ : a₂ ≠ 0 := left_ne_zero_of_mul_eq_one had₂
      have hd₂ : d₂ ≠ 0 := right_ne_zero_of_mul_eq_one had₂
      have hc₃ : (g₁ * g₂).1 1 0 ≠ 0 := by
        rw [hm10, hc₂, mul_zero, add_zero]; exact mul_ne_zero hc₁ ha₂
      have hc₁' : g₁.1 1 0 ≠ 0 := hc₁
      have hc₂' : g₂.1 1 0 = 0 := hc₂
      simp only [weil2DOp, hc₁', hc₂', hc₃, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
      change -(qC⁻¹) * ∑ y : K,
          evalAddChar ψ (((g₁ * g₂).1 0 0 * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob y) +
            (g₁ * g₂).1 1 1 * QuadExt.norm y) * ((g₁ * g₂).1 1 0)⁻¹) * f y =
        -(qC⁻¹) * ∑ x : K,
          evalAddChar ψ ((a₁ * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob x) +
            d₁ * QuadExt.norm x) * c₁⁻¹) *
            (evalAddChar ψ (a₂ * b₂ * QuadExt.norm x) * f (QuadExt.ofBase a₂ * x))
      apply congrArg (-(qC⁻¹) * ·)
      let eMul : K ≃ K :=
        { toFun := fun y => QuadExt.ofBase d₂ * y
          invFun := fun x => QuadExt.ofBase a₂ * x
          left_inv := fun y => by
            dsimp only
            rw [← mul_assoc, ← QuadExt.ofBase_mul, had₂, QuadExt.ofBase_one, one_mul]
          right_inv := fun x => by
            dsimp only
            rw [← mul_assoc, ← QuadExt.ofBase_mul, mul_comm d₂ a₂, had₂, QuadExt.ofBase_one, one_mul] }
      refine Fintype.sum_equiv eMul
        (fun y => evalAddChar ψ (((g₁ * g₂).1 0 0 * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob y) +
          (g₁ * g₂).1 1 1 * QuadExt.norm y) * ((g₁ * g₂).1 1 0)⁻¹) * f y)
        (fun x => evalAddChar ψ ((a₁ * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob x) +
          d₁ * QuadExt.norm x) * c₁⁻¹) *
          (evalAddChar ψ (a₂ * b₂ * QuadExt.norm x) * f (QuadExt.ofBase a₂ * x)))
        (fun y => ?_)
      dsimp only [eMul, Equiv.coe_fn_mk]
      rw [← mul_assoc, ← evalAddChar_add, ← mul_assoc (QuadExt.ofBase a₂), ← QuadExt.ofBase_mul,
        had₂, QuadExt.ofBase_one, one_mul]
      congr 2
      rw [hm00, hm10, hm11, hc₂, mul_zero, add_zero, mul_zero, add_zero,
        QuadExt.frob_mul, QuadExt.frob_ofBase,
        show z * (QuadExt.ofBase d₂ * QuadExt.frob y) = QuadExt.ofBase d₂ * (z * QuadExt.frob y) by ring,
        QuadExt.tr_ofBase_mul, QuadExt.norm_ofBase_mul]
      have hinv : (c₁ * a₂)⁻¹ = d₂ * c₁⁻¹ := by
        field_simp [hc₁, ha₂]; linear_combination -had₂
      rw [hinv]
      have h1 : a₁ * a₂ * QuadExt.norm z * (d₂ * c₁⁻¹) = a₁ * QuadExt.norm z * c₁⁻¹ := by
        field_simp [hc₁]; linear_combination a₁ * QuadExt.norm z * had₂
      have h2 : (c₁ * b₂ + d₁ * d₂) * QuadExt.norm y * (d₂ * c₁⁻¹) =
          d₁ * (d₂ ^ 2 * QuadExt.norm y) * c₁⁻¹ + a₂ * b₂ * (d₂ ^ 2 * QuadExt.norm y) := by
        have hbd : b₂ * d₂ = a₂ * b₂ * d₂ ^ 2 := by linear_combination -b₂ * d₂ * had₂
        calc (c₁ * b₂ + d₁ * d₂) * QuadExt.norm y * (d₂ * c₁⁻¹)
            = b₂ * d₂ * QuadExt.norm y + d₁ * (d₂ ^ 2 * QuadExt.norm y) * c₁⁻¹ := by
                field_simp [hc₁]
          _ = d₁ * (d₂ ^ 2 * QuadExt.norm y) * c₁⁻¹ + a₂ * b₂ * (d₂ ^ 2 * QuadExt.norm y) := by
                rw [hbd]; ring
      linear_combination h1 + h2
    · -- Both `c₁ ≠ 0` and `c₂ ≠ 0`
      let c₃ := c₁ * a₂ + d₁ * c₂
      -- First rewrite RHS as double sum over `x` then `y`
      have hrhs : weil2DOp ψ g₁ (weil2DOp ψ g₂ f) z =
          (qC⁻¹ * qC⁻¹) * ∑ x : K, f x *
            (evalAddChar ψ ((a₁ * c₁⁻¹) * QuadExt.norm z + (d₂ * c₂⁻¹) * QuadExt.norm x) *
              ∑ y : K, evalAddChar ψ ((d₁ * c₁⁻¹ + a₂ * c₂⁻¹) * QuadExt.norm y -
                QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob y))) := by
        have hc₁' : g₁.1 1 0 ≠ 0 := hc₁
        have hc₂' : g₂.1 1 0 ≠ 0 := hc₂
        simp only [weil2DOp, hc₁', hc₂', ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        change -(qC⁻¹) * ∑ y : K,
            evalAddChar ψ ((a₁ * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob y) +
              d₁ * QuadExt.norm y) * c₁⁻¹) *
            (-(qC⁻¹) * ∑ x : K,
              evalAddChar ψ ((a₂ * QuadExt.norm y - QuadExt.tr (y * QuadExt.frob x) +
                d₂ * QuadExt.norm x) * c₂⁻¹) * f x) = _
        have hstep1 : ∑ y : K,
            evalAddChar ψ ((a₁ * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob y) +
              d₁ * QuadExt.norm y) * c₁⁻¹) *
            (-(qC⁻¹) * ∑ x : K,
              evalAddChar ψ ((a₂ * QuadExt.norm y - QuadExt.tr (y * QuadExt.frob x) +
                d₂ * QuadExt.norm x) * c₂⁻¹) * f x) =
            -(qC⁻¹) * ∑ y : K, ∑ x : K,
              f x * (evalAddChar ψ ((a₁ * c₁⁻¹) * QuadExt.norm z + (d₂ * c₂⁻¹) * QuadExt.norm x) *
                evalAddChar ψ ((d₁ * c₁⁻¹ + a₂ * c₂⁻¹) * QuadExt.norm y -
                  QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob y))) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [mul_left_comm, Finset.mul_sum]
          apply congrArg (-(qC⁻¹) * ·)
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [show evalAddChar ψ ((a₁ * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob y) +
                d₁ * QuadExt.norm y) * c₁⁻¹) *
              (evalAddChar ψ ((a₂ * QuadExt.norm y - QuadExt.tr (y * QuadExt.frob x) +
                d₂ * QuadExt.norm x) * c₂⁻¹) * f x) =
              f x * (evalAddChar ψ ((a₁ * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob y) +
                d₁ * QuadExt.norm y) * c₁⁻¹) *
              evalAddChar ψ ((a₂ * QuadExt.norm y - QuadExt.tr (y * QuadExt.frob x) +
                d₂ * QuadExt.norm x) * c₂⁻¹)) by ring]
          congr 1
          rw [← evalAddChar_add, ← evalAddChar_add]
          congr 1
          rw [add_mul (QuadExt.ofBase c₁⁻¹ * z), QuadExt.tr_add, mul_assoc (QuadExt.ofBase c₁⁻¹),
            QuadExt.tr_ofBase_mul, mul_assoc (QuadExt.ofBase c₂⁻¹), QuadExt.tr_ofBase_mul,
            QuadExt.tr_mul_frob_comm x y]
          ring
        rw [hstep1, ← mul_assoc, neg_mul_neg]
        apply congrArg ((qC⁻¹ * qC⁻¹) * ·)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.mul_sum, Finset.mul_sum]
      rw [hrhs]
      by_cases hc₃ : c₃ = 0
      · -- Subcase 4a: `c₃ = 0`
        have hm10' : (g₁ * g₂).1 1 0 = 0 := by rw [hm10]; exact hc₃
        simp only [weil2DOp, hm10', ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        have hκ : d₁ * c₁⁻¹ + a₂ * c₂⁻¹ = 0 := by
          field_simp [hc₁, hc₂]; linear_combination hc₃
        have ha₃_rel : c₁ * (g₁ * g₂).1 0 0 = -c₂ := by
          rw [hm00]
          linear_combination a₁ * hc₃ - c₂ * hdet₁
        have ha₃_eq : (g₁ * g₂).1 0 0 = -c₂ * c₁⁻¹ := by
          field_simp [hc₁]; linear_combination ha₃_rel
        have ha₃d₃ : (g₁ * g₂).1 0 0 * (g₁ * g₂).1 1 1 = 1 := by
          have := sl2_det_eq (g₁ * g₂)
          rw [hm10', mul_zero, sub_zero] at this
          exact this
        have hinner : ∀ x : K,
            ∑ y : K, evalAddChar ψ ((d₁ * c₁⁻¹ + a₂ * c₂⁻¹) * QuadExt.norm y -
              QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob y)) =
            if x = QuadExt.ofBase ((g₁ * g₂).1 0 0) * z then (Fintype.card K : ℂ) else 0 := by
          intro x
          simp_rw [hκ, zero_mul]
          have hneg : ∀ y : K,
              (0 : F) - QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob y) =
                QuadExt.tr ((-(QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x)) * QuadExt.frob y) := by
            intro y
            rw [zero_sub, neg_mul, QuadExt.tr_neg]
          simp_rw [hneg]
          rw [sum_evalAddChar_tr_mul hirr hnd ψ hψ]
          have hiff : -(QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) = 0 ↔
              x = QuadExt.ofBase ((g₁ * g₂).1 0 0) * z := by
            constructor
            · intro h0
              have h1 : QuadExt.ofBase c₂⁻¹ * x = -(QuadExt.ofBase c₁⁻¹ * z) :=
                eq_neg_of_add_eq_zero_right (neg_eq_zero.mp h0)
              have h2 := congrArg (fun u : K => QuadExt.ofBase c₂ * u) h1
              simp only [← mul_assoc, ← QuadExt.ofBase_mul, mul_inv_cancel₀ hc₂,
                QuadExt.ofBase_one, one_mul, mul_neg] at h2
              rw [h2, ha₃_eq, ← neg_mul, ← QuadExt.ofBase_neg]
              congr 2; ring
            · intro hx
              rw [hx, ha₃_eq, ← mul_assoc, ← QuadExt.ofBase_mul]
              have : c₂⁻¹ * (-c₂ * c₁⁻¹) = -c₁⁻¹ := by field_simp [hc₂, hc₁]
              rw [this, QuadExt.ofBase_neg, neg_mul, add_neg_cancel, neg_zero]
          by_cases hx : x = QuadExt.ofBase ((g₁ * g₂).1 0 0) * z
          · rw [if_pos (hiff.mpr hx), if_pos hx]
          · rw [if_neg (fun h => hx (hiff.mp h)), if_neg hx]
        simp_rw [hinner]
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        have hcardK : (Fintype.card K : ℂ) = qC * qC := by
          change (Fintype.card (QuadExt F α β) : ℂ) = _
          rw [card_quadExt]; push_cast; rfl
        rw [hcardK]
        have hcancel : ∀ x y : ℂ, (qC⁻¹ * qC⁻¹) * (x * (y * (qC * qC))) = y * x :=
          fun x y => by field_simp [hqne]
        rw [hcancel]
        congr 2
        rw [QuadExt.norm_ofBase_mul]
        -- Show `a₃ * b₃ = a₁ * c₁⁻¹ + d₂ * c₂⁻¹ * a₃^2`
        have hab₃ : (g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1 =
            a₁ * c₁⁻¹ + d₂ * c₂⁻¹ * ((g₁ * g₂).1 0 0) ^ 2 := by
          have hcb₃ : c₁ * (g₁ * g₂).1 0 1 = a₁ * (g₁ * g₂).1 1 1 - d₂ := by
            rw [hm01, hm11]; linear_combination -d₂ * hdet₁
          have h1 : c₁ * ((g₁ * g₂).1 0 0 * (g₁ * g₂).1 0 1) =
              a₁ - d₂ * (g₁ * g₂).1 0 0 := by
            linear_combination (g₁ * g₂).1 0 0 * hcb₃ + a₁ * ha₃d₃
          field_simp [hc₁, hc₂]
          linear_combination c₂ * h1 - d₂ * (g₁ * g₂).1 0 0 * ha₃_rel
        rw [hab₃]; ring
      · -- Subcase 4b: `c₃ ≠ 0`
        have hm10' : (g₁ * g₂).1 1 0 ≠ 0 := by rw [hm10]; exact hc₃
        simp only [weil2DOp, hm10', ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        let κ : F := d₁ * c₁⁻¹ + a₂ * c₂⁻¹
        have hκ_eq : κ = c₃ * (c₁ * c₂)⁻¹ := by
          dsimp only [κ, c₃]; field_simp [hc₁, hc₂]; ring
        have hκ_ne : κ ≠ 0 := by
          rw [hκ_eq]; exact mul_ne_zero hc₃ (inv_ne_zero (mul_ne_zero hc₁ hc₂))
        have hinner : ∀ x : K,
            ∑ y : K, evalAddChar ψ (κ * QuadExt.norm y -
              QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob y)) =
            (-qC) * evalAddChar ψ (-(κ * QuadExt.norm (QuadExt.ofBase (c₂ * c₃⁻¹) * z +
              QuadExt.ofBase (c₁ * c₃⁻¹) * x))) := by
          intro x
          let w : K := QuadExt.ofBase (c₂ * c₃⁻¹) * z + QuadExt.ofBase (c₁ * c₃⁻¹) * x
          have hκw : QuadExt.ofBase κ * w =
              QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x := by
            dsimp only [w]
            rw [mul_add, ← mul_assoc (QuadExt.ofBase κ), ← mul_assoc (QuadExt.ofBase κ),
              ← QuadExt.ofBase_mul, ← QuadExt.ofBase_mul, hκ_eq]
            have h1 : c₃ * (c₁ * c₂)⁻¹ * (c₂ * c₃⁻¹) = c₁⁻¹ := by field_simp [hc₁, hc₂, hc₃]
            have h2 : c₃ * (c₁ * c₂)⁻¹ * (c₁ * c₃⁻¹) = c₂⁻¹ := by field_simp [hc₁, hc₂, hc₃]
            rw [h1, h2]
          have hcomp : ∀ u : K,
              κ * QuadExt.norm (u + w) -
                QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob (u + w)) =
              κ * QuadExt.norm u + (-(κ * QuadExt.norm w)) := by
            intro u
            rw [← hκw, mul_assoc (QuadExt.ofBase κ), QuadExt.tr_ofBase_mul, QuadExt.frob_add,
              mul_add, QuadExt.tr_add, QuadExt.tr_mul_frob_self, QuadExt.tr_mul_frob_comm w u,
              QuadExt.norm_add]
            ring
          calc ∑ y : K, evalAddChar ψ (κ * QuadExt.norm y -
                QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob y))
              = ∑ u : K, evalAddChar ψ (κ * QuadExt.norm (u + w) -
                QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob (u + w))) :=
                (Fintype.sum_equiv (Equiv.addRight w) _ _ (fun _ => rfl)).symm
            _ = ∑ u : K, (evalAddChar ψ (κ * QuadExt.norm u) *
                  evalAddChar ψ (-(κ * QuadExt.norm w))) := by
                refine Finset.sum_congr rfl (fun u _ => by rw [hcomp u, evalAddChar_add])
            _ = (∑ u : K, evalAddChar ψ (κ * QuadExt.norm u)) *
                  evalAddChar ψ (-(κ * QuadExt.norm w)) := (Finset.sum_mul _ _ _).symm
            _ = (-qC) * evalAddChar ψ (-(κ * QuadExt.norm w)) := by
                rw [sum_evalAddChar_norm hirr hnd ψ hψ hκ_ne]
        change -(qC⁻¹) * ∑ x : K,
            evalAddChar ψ (((g₁ * g₂).1 0 0 * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob x) +
              (g₁ * g₂).1 1 1 * QuadExt.norm x) * ((g₁ * g₂).1 1 0)⁻¹) * f x = _
        have hstep2 : (qC⁻¹ * qC⁻¹) * ∑ x : K, f x *
            (evalAddChar ψ ((a₁ * c₁⁻¹) * QuadExt.norm z + (d₂ * c₂⁻¹) * QuadExt.norm x) *
              ∑ y : K, evalAddChar ψ (κ * QuadExt.norm y -
                QuadExt.tr ((QuadExt.ofBase c₁⁻¹ * z + QuadExt.ofBase c₂⁻¹ * x) * QuadExt.frob y))) =
            -(qC⁻¹) * ∑ x : K,
              evalAddChar ψ (((a₁ * c₁⁻¹) * QuadExt.norm z + (d₂ * c₂⁻¹) * QuadExt.norm x) +
                -(κ * QuadExt.norm (QuadExt.ofBase (c₂ * c₃⁻¹) * z +
                  QuadExt.ofBase (c₁ * c₃⁻¹) * x))) * f x := by
          simp_rw [hinner]
          have hpull : ∑ x : K, f x * (evalAddChar ψ ((a₁ * c₁⁻¹) * QuadExt.norm z +
                (d₂ * c₂⁻¹) * QuadExt.norm x) * ((-qC) * evalAddChar ψ (-(κ * QuadExt.norm
                  (QuadExt.ofBase (c₂ * c₃⁻¹) * z + QuadExt.ofBase (c₁ * c₃⁻¹) * x))))) =
              (-qC) * ∑ x : K, evalAddChar ψ (((a₁ * c₁⁻¹) * QuadExt.norm z +
                (d₂ * c₂⁻¹) * QuadExt.norm x) + -(κ * QuadExt.norm
                  (QuadExt.ofBase (c₂ * c₃⁻¹) * z + QuadExt.ofBase (c₁ * c₃⁻¹) * x))) * f x := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x _ => ?_)
            conv_rhs => rw [evalAddChar_add]
            ring
          rw [hpull]
          field_simp [hqne]
        rw [hstep2]
        congr 1
        refine Finset.sum_congr rfl (fun x _ => ?_)
        congr 2
        have hmul_tr : (QuadExt.ofBase (c₂ * c₃⁻¹) * z) * (QuadExt.ofBase (c₁ * c₃⁻¹) * QuadExt.frob x) =
            QuadExt.ofBase ((c₂ * c₃⁻¹) * (c₁ * c₃⁻¹)) * (z * QuadExt.frob x) := by
          calc (QuadExt.ofBase (c₂ * c₃⁻¹) * z) * (QuadExt.ofBase (c₁ * c₃⁻¹) * QuadExt.frob x)
              = (QuadExt.ofBase (c₂ * c₃⁻¹) * QuadExt.ofBase (c₁ * c₃⁻¹)) * (z * QuadExt.frob x) := by ring
            _ = QuadExt.ofBase ((c₂ * c₃⁻¹) * (c₁ * c₃⁻¹)) * (z * QuadExt.frob x) := by
                rw [← QuadExt.ofBase_mul]
        rw [hm00, hm10, hm11, QuadExt.norm_add, QuadExt.norm_ofBase_mul, QuadExt.norm_ofBase_mul,
          QuadExt.frob_mul, QuadExt.frob_ofBase, hmul_tr, QuadExt.tr_ofBase_mul, hκ_eq]
        change ((a₁ * a₂ + b₁ * c₂) * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob x) +
            (c₁ * b₂ + d₁ * d₂) * QuadExt.norm x) * c₃⁻¹ = _
        have hnz : (a₁ * a₂ + b₁ * c₂) * c₃⁻¹ =
            a₁ * c₁⁻¹ - c₃ * (c₁ * c₂)⁻¹ * ((c₂ * c₃⁻¹) ^ 2) := by
          field_simp [hc₁, hc₂, hc₃]
          linear_combination -c₂ * hdet₁
        have hnx : (c₁ * b₂ + d₁ * d₂) * c₃⁻¹ =
            d₂ * c₂⁻¹ - c₃ * (c₁ * c₂)⁻¹ * ((c₁ * c₃⁻¹) ^ 2) := by
          field_simp [hc₁, hc₂, hc₃]
          linear_combination -c₁ * hdet₂
        have htr_c : c₃ * (c₁ * c₂)⁻¹ * (c₂ * c₃⁻¹ * (c₁ * c₃⁻¹)) = c₃⁻¹ := by
          field_simp [hc₁, hc₂, hc₃]
        linear_combination QuadExt.norm z * hnz + QuadExt.norm x * hnx +
          QuadExt.tr (z * QuadExt.frob x) * htr_c

/-- The 2D Weil representation of `SL(2, F)` on `K → ℂ`. -/
noncomputable def weil2D (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0) (hnd : α ≠ 0 ∨ (2 : F) ≠ 0)
    (ψ : Multiplicative F →* ℂ) (hψ : ψ ≠ 1) :
    Representation ℂ (SL2 F) (QuadExt F α β → ℂ) where
  toFun g := weil2DOp ψ g
  map_one' := weil2DOp_one ψ
  map_mul' g₁ g₂ := weil2DOp_mul hirr hnd ψ hψ g₁ g₂

/-- Trace of the restriction of an endomorphism `T` to `range P` equals `trace (P ∘ T)`
    when `P` is a projection commuting with `T`. -/
lemma trace_restrict_of_proj {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P T : V →ₗ[ℂ] V) (hP2 : ∀ v, P (P v) = P v) (hcomm : ∀ v, P (T v) = T (P v)) :
    LinearMap.trace ℂ (LinearMap.range P)
      (T.restrict (fun v hv => by rcases hv with ⟨x, rfl⟩; exact ⟨T x, hcomm x⟩)) =
      LinearMap.trace ℂ V (P.comp T) := by
  classical
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx1 hx2
      rcases hx1 with ⟨y, rfl⟩
      rw [LinearMap.mem_ker] at hx2
      rw [← hP2 y, hx2]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hP2, sub_self]
  let e : (LinearMap.range P × LinearMap.ker P) ≃ₗ[ℂ] V :=
    Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  let bW := Module.finBasis ℂ (LinearMap.range P)
  let bK := Module.finBasis ℂ (LinearMap.ker P)
  let b := (bW.prod bK).map e
  let TW : LinearMap.range P →ₗ[ℂ] LinearMap.range P :=
    T.restrict (fun v hv => by rcases hv with ⟨x, rfl⟩; exact ⟨T x, hcomm x⟩)
  change LinearMap.trace ℂ (LinearMap.range P) TW = LinearMap.trace ℂ V (P.comp T)
  rw [LinearMap.trace_eq_matrix_trace ℂ bW TW, LinearMap.trace_eq_matrix_trace ℂ b (P.comp T)]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  have hL : ∀ i, LinearMap.toMatrix b b (P.comp T) (Sum.inl i) (Sum.inl i) =
      LinearMap.toMatrix bW bW TW i i := by
    intro i
    simp only [LinearMap.toMatrix_apply]
    have hbi : b (Sum.inl i) = (bW i : V) := by simp [b, e]
    have hPT : (P.comp T) (b (Sum.inl i)) = e (TW (bW i), 0) := by
      rw [hbi]
      rcases (bW i).2 with ⟨y, hy⟩
      change P (T (bW i : V)) = (TW (bW i) : V) + 0
      rw [add_zero, ← hy, hcomm (P y), hP2 y, hy]
      rfl
    rw [hPT]
    have hrepr : b.repr (e (TW (bW i), 0)) = (bW.prod bK).repr (TW (bW i), 0) := by
      simp [b]
    rw [hrepr]
    simp
  have hR : ∀ j, LinearMap.toMatrix b b (P.comp T) (Sum.inr j) (Sum.inr j) = 0 := by
    intro j
    simp only [LinearMap.toMatrix_apply]
    have hbj : b (Sum.inr j) = (bK j : V) := by simp [b, e]
    have hPT : (P.comp T) (b (Sum.inr j)) = 0 := by
      rw [hbj]
      change P (T (bK j : V)) = 0
      rw [hcomm, LinearMap.mem_ker.mp (bK j).2, map_zero]
    rw [hPT, map_zero, Finsupp.zero_apply]
  simp_rw [hL, hR]
  simp

open Classical in
/-- `c = 0` sum of squared moduli of the cuspidal trace on `SL(2, F)`. -/
private lemma cuspidal_part1_sum {F : Type} [Field F] [Fintype F] [Fintype (SL2 F)]
    (hq : 4 ≤ Fintype.card F) (tr : SL2 F → ℂ)
    (htrace_c0 : ∀ g : SL2 F, g.1 1 0 = 0 →
      tr g = if g.1 0 0 ^ 2 = 1 then
        if g.1 0 1 = 0 then ((Fintype.card F : ℂ) - 1) else -1
      else 0) :
    ∑ g ∈ Finset.univ.filter (fun g : SL2 F => g.1 1 0 = 0), tr g * star (tr g) =
      (((Finset.univ.filter (fun a : F => a ^ 2 = 1)).card : ℂ)) *
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) := by
  classical
  let q := Fintype.card F
  let qC : ℂ := (q : ℂ)
  let k0 : ℕ := (Finset.univ.filter (fun a : F => a ^ 2 = 1)).card
  have hbij : ∑ g ∈ Finset.univ.filter (fun g : SL2 F => g.1 1 0 = 0), tr g * star (tr g) =
      ∑ p : Fˣ × F,
        if (p.1 : F) ^ 2 = 1 then
          (if p.2 = 0 then (qC - 1) * (qC - 1) else 1)
        else 0 := by
    refine Finset.sum_bij (fun g hg =>
        (Units.mk0 (g.1 0 0) (fun h0 => by
          have hdet := sl2_det_eq g
          have hc : g.1 1 0 = 0 := (Finset.mem_filter.mp hg).2
          rw [h0, hc] at hdet; simp at hdet), g.1 0 1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro g₁ hg₁ g₂ hg₂ heq
      have hc₁ : g₁.1 1 0 = 0 := (Finset.mem_filter.mp hg₁).2
      have hc₂ : g₂.1 1 0 = 0 := (Finset.mem_filter.mp hg₂).2
      have ha : g₁.1 0 0 = g₂.1 0 0 := congrArg (fun p : Fˣ × F => (p.1 : F)) heq
      have hb : g₁.1 0 1 = g₂.1 0 1 := congrArg Prod.snd heq
      have hd₁ : g₁.1 0 0 * g₁.1 1 1 = 1 := by linear_combination sl2_det_eq g₁ + g₁.1 0 1 * hc₁
      have hd₂ : g₂.1 0 0 * g₂.1 1 1 = 1 := by linear_combination sl2_det_eq g₂ + g₂.1 0 1 * hc₂
      have ha0 : g₁.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hd₁
      have hd : g₁.1 1 1 = g₂.1 1 1 := by
        apply mul_left_cancel₀ ha0; rw [hd₁, ha, hd₂]
      exact sl2_ext ha hb (hc₁.trans hc₂.symm) hd
    · rintro ⟨a, b⟩ _
      let g := mkSL2 (a : F) b 0 ((a⁻¹ : Fˣ) : F) (by simp)
      refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      apply Prod.ext
      · apply Units.ext; rfl
      · rfl
    · intro g hg
      have hc : g.1 1 0 = 0 := (Finset.mem_filter.mp hg).2
      rw [htrace_c0 g hc]
      dsimp only [Units.val_mk0]
      change (if g.1 0 0 ^ 2 = 1 then if g.1 0 1 = 0 then qC - 1 else -1 else 0) *
          star (if g.1 0 0 ^ 2 = 1 then if g.1 0 1 = 0 then qC - 1 else -1 else 0) =
        if g.1 0 0 ^ 2 = 1 then if g.1 0 1 = 0 then (qC - 1) * (qC - 1) else 1 else 0
      by_cases ha2 : g.1 0 0 ^ 2 = 1
      · simp only [ha2, ↓reduceIte]
        by_cases hb : g.1 0 1 = 0
        · simp only [hb, ↓reduceIte]
          have hstar : star (qC - 1) = qC - 1 := by
            simp only [qC, star_sub, Complex.star_def, map_natCast, map_one]
          rw [hstar]
        · simp only [hb, ↓reduceIte]; simp
      · simp only [ha2, ↓reduceIte]; simp
  rw [hbij, Fintype.sum_prod_type]
  have hinner_b : ∀ a : Fˣ,
      (∑ b : F, if (a : F) ^ 2 = 1 then (if b = 0 then (qC - 1) * (qC - 1) else 1) else 0) =
        if (a : F) ^ 2 = 1 then qC * (qC - 1) else 0 := by
    intro a
    by_cases ha2 : (a : F) ^ 2 = 1
    · rw [if_pos ha2]
      simp_rw [if_pos ha2]
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have h1 : (Finset.univ.filter (fun b : F => b = 0)).card = 1 := by
        rw [show Finset.univ.filter (fun b : F => b = 0) = {0} by ext b; simp]; simp
      have h2 : (Finset.univ.filter (fun b : F => ¬ b = 0)).card = q - 1 := by
        have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F))
          (fun b : F => b = 0)
        rw [h1, Finset.card_univ] at this
        omega
      rw [h1, h2]
      have hq1 : 1 ≤ q := by omega
      have hcast : ((q - 1 : ℕ) : ℂ) = qC - 1 := by
        rw [Nat.cast_sub hq1, Nat.cast_one]
      rw [hcast]; ring
    · rw [if_neg ha2]; simp [ha2]
  simp_rw [hinner_b]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_a : (Finset.univ.filter (fun a : Fˣ => (a : F) ^ 2 = 1)).card = k0 := by
    refine Finset.card_bij (fun a _ => (a : F)) (fun a ha => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩) (fun _ _ _ _ h => Units.ext h)
      (fun x hx => ?_)
    have hx2 : x ^ 2 = 1 := (Finset.mem_filter.mp hx).2
    have hx0 : x ≠ 0 := by intro h0; rw [h0] at hx2; simp at hx2
    exact ⟨Units.mk0 x hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2⟩, rfl⟩
  rw [hcard_a]; ring

open Classical in
/-- `c ≠ 0` sum of squared moduli of the cuspidal trace on `SL(2, F)`. -/
private lemma cuspidal_part2_sum {F : Type} [Field F] [Fintype F] [Fintype (SL2 F)]
    {α β : F} (hirr : ∀ t : F, t ^ 2 + α * t + β ≠ 0)
    (hq : 4 ≤ Fintype.card F)
    (θ : letI := QuadExt.field hirr; kerNorm hirr →* ℂ)
    (hcardKN : letI := QuadExt.field hirr;
      Fintype.card (kerNorm hirr) = Fintype.card F + 1)
    (hθneg1 : letI := QuadExt.field hirr;
      θ ⟨-1, by change normHom hirr (-1) = 1; ext; simp [normHom, QuadExt.norm, QuadExt.neg_fst, QuadExt.neg_snd, QuadExt.one_fst, QuadExt.one_snd]⟩ = 1)
    (hθne : letI := QuadExt.field hirr; ∀ u : kerNorm hirr, θ u ≠ 0)
    (hθ_star : letI := QuadExt.field hirr; ∀ u : kerNorm hirr, star (θ u) = (θ u)⁻¹)
    (hsum_θinv2 : letI := QuadExt.field hirr;
      ∑ u : kerNorm hirr, ((θ u)⁻¹) ^ 2 = 0)
    (tr : SL2 F → ℂ)
    (htrace_cne : letI := QuadExt.field hirr;
      ∀ g : SL2 F, g.1 1 0 ≠ 0 →
        tr g = -(∑ u ∈ Finset.univ.filter (fun u : kerNorm hirr => QuadExt.tr u.1.1 = g.1 0 0 + g.1 1 1),
          (θ u)⁻¹)) :
    ∑ g ∈ Finset.univ.filter (fun g : SL2 F => ¬ g.1 1 0 = 0), tr g * star (tr g) =
      ((Fintype.card F : ℂ) + 1 - ((Finset.univ.filter (fun a : F => a ^ 2 = 1)).card : ℂ)) *
        (Fintype.card F : ℂ) * ((Fintype.card F : ℂ) - 1) := by
  classical
  let : Field (QuadExt F α β) := QuadExt.field hirr
  let K := QuadExt F α β
  let q := Fintype.card F
  let qC : ℂ := (q : ℂ)
  let k0 : ℕ := (Finset.univ.filter (fun a : F => a ^ 2 = 1)).card
  have hθ_inv : ∀ u : kerNorm hirr, θ u⁻¹ = (θ u)⁻¹ := fun u => map_inv θ u
  let S : F → ℂ := fun t =>
    ∑ u ∈ Finset.univ.filter (fun u : kerNorm hirr => QuadExt.tr u.1.1 = t), (θ u)⁻¹
  have hfiber_sum : ∑ g ∈ Finset.univ.filter (fun g : SL2 F => ¬ g.1 1 0 = 0), tr g * star (tr g) =
      qC * (qC - 1) * ∑ t : F, S t * star (S t) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : SL2 F => g.1 0 0 + g.1 1 1)
      (t := (Finset.univ : Finset F)) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    have hconst : ∑ g ∈ (Finset.univ.filter (fun g : SL2 F => ¬ g.1 1 0 = 0)).filter
        (fun g : SL2 F => g.1 0 0 + g.1 1 1 = t), tr g * star (tr g) =
        ∑ _g ∈ (Finset.univ.filter (fun g : SL2 F => ¬ g.1 1 0 = 0)).filter
        (fun g : SL2 F => g.1 0 0 + g.1 1 1 = t), S t * star (S t) := by
      refine Finset.sum_congr rfl (fun g hg => ?_)
      have hg1 := Finset.mem_filter.mp hg
      have hc : g.1 1 0 ≠ 0 := (Finset.mem_filter.mp hg1.1).2
      rw [htrace_cne g hc, hg1.2, star_neg, neg_mul_neg]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]
    have hfc : ((Finset.univ.filter (fun g : SL2 F => ¬ g.1 1 0 = 0)).filter
        (fun g : SL2 F => g.1 0 0 + g.1 1 1 = t)).card = q * (q - 1) := by
      have hbij : ((Finset.univ.filter (fun g : SL2 F => ¬ g.1 1 0 = 0)).filter
          (fun g : SL2 F => g.1 0 0 + g.1 1 1 = t)).card = Fintype.card (F × Fˣ) := by
        refine Finset.card_bij (fun g hg =>
            (g.1 0 0, Units.mk0 (g.1 1 0) (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2))
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro g₁ hg₁ g₂ hg₂ heq
          have ht₁ : g₁.1 0 0 + g₁.1 1 1 = t := (Finset.mem_filter.mp hg₁).2
          have ht₂ : g₂.1 0 0 + g₂.1 1 1 = t := (Finset.mem_filter.mp hg₂).2
          have hc₁ : g₁.1 1 0 ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).2
          have ha : g₁.1 0 0 = g₂.1 0 0 := congrArg Prod.fst heq
          have hc : g₁.1 1 0 = g₂.1 1 0 := congrArg (fun p : F × Fˣ => (p.2 : F)) heq
          have hd : g₁.1 1 1 = g₂.1 1 1 := by linear_combination ht₁ - ht₂ - ha
          have hb : g₁.1 0 1 = g₂.1 0 1 := by
            have h1 := sl2_det_eq g₁
            have h2 := sl2_det_eq g₂
            have hsub : (g₁.1 0 1 - g₂.1 0 1) * g₁.1 1 0 = 0 := by
              rw [ha, hc, hd] at h1; rw [hc]; linear_combination h2 - h1
            exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hc₁)
          exact sl2_ext ha hb hc hd
        · rintro ⟨a, c⟩ _
          let d : F := t - a
          let b : F := (a * d - 1) * (c : F)⁻¹
          let g := mkSL2 a b (c : F) d (by dsimp only [b]; field_simp [c.ne_zero]; ring)
          refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.ne_zero⟩,
            by change a + (t - a) = t; ring⟩, ?_⟩
          apply Prod.ext
          · rfl
          · apply Units.ext; rfl
      rw [hbij, Fintype.card_prod, Fintype.card_units]
    rw [hfc]
    have hq1 : 1 ≤ q := by omega
    have hcast : ((q * (q - 1) : ℕ) : ℂ) = qC * (qC - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_one]
    rw [hcast]
  rw [hfiber_sum]
  have hSsum : ∑ t : F, S t * star (S t) = qC + 1 - (k0 : ℂ) := by
    have hexpand : ∑ t : F, S t * star (S t) =
        ∑ u₁ : kerNorm hirr, ∑ u₂ : kerNorm hirr,
          if QuadExt.tr u₁.1.1 = QuadExt.tr u₂.1.1 then (θ u₁)⁻¹ * θ u₂ else 0 := by
      have hstep : ∀ t : F, S t * star (S t) =
          ∑ u₁ : kerNorm hirr, ∑ u₂ : kerNorm hirr,
            if QuadExt.tr u₁.1.1 = t ∧ QuadExt.tr u₂.1.1 = t then (θ u₁)⁻¹ * θ u₂ else 0 := by
        intro t
        dsimp only [S]
        rw [star_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun u₁ _ => ?_)
        by_cases h1 : QuadExt.tr u₁.1.1 = t
        · rw [if_pos h1]
          refine Finset.sum_congr rfl (fun u₂ _ => ?_)
          have hst : star (θ u₂)⁻¹ = θ u₂ := by
            rw [star_inv₀, hθ_star u₂, inv_inv]
          by_cases h2 : QuadExt.tr u₂.1.1 = t <;> simp [h1, h2, hst]
        · rw [if_neg h1]
          symm
          exact Finset.sum_eq_zero (fun u₂ _ => if_neg (fun h => h1 h.1))
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u₂ _ => ?_)
      by_cases heq : QuadExt.tr u₁.1.1 = QuadExt.tr u₂.1.1
      · rw [if_pos heq]
        have hiff : ∀ t : F, (QuadExt.tr u₁.1.1 = t ∧ QuadExt.tr u₂.1.1 = t) ↔ t = QuadExt.tr u₁.1.1 := by
          intro t; rw [heq]; constructor <;> intro h
          · exact h.1.symm
          · exact ⟨h.symm, h.symm⟩
        simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · rw [if_neg heq]
        exact Finset.sum_eq_zero (fun t _ => if_neg (fun h => heq (h.1.trans h.2.symm)))
    rw [hexpand]
    have htr_iff : ∀ u₁ u₂ : kerNorm hirr,
        QuadExt.tr u₁.1.1 = QuadExt.tr u₂.1.1 ↔ u₂ = u₁ ∨ u₂ = u₁⁻¹ := by
      intro u₁ u₂
      have h1 : u₁.1.1 + (u₁.1⁻¹ : Kˣ).1 = QuadExt.ofBase (QuadExt.tr u₁.1.1) := by
        rw [← frob_eq_inv_of_mem_kerNorm hirr u₁.2, QuadExt.add_frob]
      have h2 : u₂.1.1 + (u₂.1⁻¹ : Kˣ).1 = QuadExt.ofBase (QuadExt.tr u₂.1.1) := by
        rw [← frob_eq_inv_of_mem_kerNorm hirr u₂.2, QuadExt.add_frob]
      constructor
      · intro htr
        have hfac : (u₂.1.1 - u₁.1.1) * (u₂.1.1 - (u₁.1⁻¹ : Kˣ).1) = 0 := by
          have hu1i : u₁.1.1 * (u₁.1⁻¹ : Kˣ).1 = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          have hu2i : u₂.1.1 * (u₂.1⁻¹ : Kˣ).1 = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          calc (u₂.1.1 - u₁.1.1) * (u₂.1.1 - (u₁.1⁻¹ : Kˣ).1)
              = u₂.1.1 * u₂.1.1 - (u₁.1.1 + (u₁.1⁻¹ : Kˣ).1) * u₂.1.1 + u₁.1.1 * (u₁.1⁻¹ : Kˣ).1 := by ring
            _ = u₂.1.1 * u₂.1.1 - (u₂.1.1 + (u₂.1⁻¹ : Kˣ).1) * u₂.1.1 + 1 := by
              rw [h1, htr, ← h2, hu1i]
            _ = 1 - u₂.1.1 * (u₂.1⁻¹ : Kˣ).1 := by ring
            _ = 0 := by rw [hu2i, sub_self]
        rcases mul_eq_zero.mp hfac with ha | hb
        · left; exact Subtype.ext (Units.ext (sub_eq_zero.mp ha))
        · right; exact Subtype.ext (Units.ext (sub_eq_zero.mp hb))
      · rintro (rfl | rfl)
        · rfl
        · change QuadExt.tr u₁.1.1 = QuadExt.tr (u₁.1⁻¹ : Kˣ).1
          rw [← frob_eq_inv_of_mem_kerNorm hirr u₁.2, QuadExt.tr_frob]
    have hinner_u2 : ∀ u₁ : kerNorm hirr,
        (∑ u₂ : kerNorm hirr,
          if QuadExt.tr u₁.1.1 = QuadExt.tr u₂.1.1 then (θ u₁)⁻¹ * θ u₂ else 0) =
          1 + (if u₁ = u₁⁻¹ then 0 else ((θ u₁)⁻¹) ^ 2) := by
      intro u₁
      simp_rw [htr_iff u₁]
      by_cases hself : u₁ = u₁⁻¹
      · rw [if_pos hself, add_zero]
        have hor : ∀ u₂ : kerNorm hirr, (u₂ = u₁ ∨ u₂ = u₁⁻¹) ↔ u₂ = u₁ := fun u₂ => by
          rw [← hself, or_self]
        simp only [hor, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_mul_cancel₀ (hθne u₁)]
      · rw [if_neg hself]
        have hsplit : ∑ u₂ : kerNorm hirr,
            (if u₂ = u₁ ∨ u₂ = u₁⁻¹ then (θ u₁)⁻¹ * θ u₂ else 0) =
            (if u₁ = u₁ ∨ u₁ = u₁⁻¹ then (θ u₁)⁻¹ * θ u₁ else 0) +
            (if u₁⁻¹ = u₁ ∨ u₁⁻¹ = u₁⁻¹ then (θ u₁)⁻¹ * θ u₁⁻¹ else 0) := by
          refine Finset.sum_eq_add u₁ u₁⁻¹ hself ?_ ?_ ?_
          · intro u₂ _ ⟨h1, h2⟩; exact if_neg (fun h => h.elim h1 h2)
          · intro h; exact absurd (Finset.mem_univ u₁) h
          · intro h; exact absurd (Finset.mem_univ u₁⁻¹) h
        simp only [true_or, or_true, ↓reduceIte] at hsplit
        rw [hsplit, inv_mul_cancel₀ (hθne u₁), hθ_inv, sq]
    simp_rw [hinner_u2, Finset.sum_add_distrib]
    have hsum1 : (∑ _u₁ : kerNorm hirr, (1 : ℂ)) = qC + 1 := by
      simp only [Finset.sum_const, Finset.card_univ, hcardKN, nsmul_eq_mul, mul_one]
      push_cast; rfl
    rw [hsum1]
    have hsum2 : ∑ u₁ : kerNorm hirr, (if u₁ = u₁⁻¹ then (0 : ℂ) else ((θ u₁)⁻¹) ^ 2) = -(k0 : ℂ) := by
      have hsub : ∑ u₁ : kerNorm hirr, (if u₁ = u₁⁻¹ then (0 : ℂ) else ((θ u₁)⁻¹) ^ 2) =
          (∑ u₁ : kerNorm hirr, ((θ u₁)⁻¹) ^ 2) -
            ∑ u₁ ∈ Finset.univ.filter (fun u : kerNorm hirr => u = u⁻¹), ((θ u₁)⁻¹) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : kerNorm hirr => u = u⁻¹)
          (f := fun u => ((θ u)⁻¹) ^ 2)]
        have hnot : ∑ u₁ : kerNorm hirr, (if u₁ = u₁⁻¹ then (0 : ℂ) else ((θ u₁)⁻¹) ^ 2) =
            ∑ u₁ ∈ Finset.univ.filter (fun u : kerNorm hirr => ¬ u = u⁻¹), ((θ u₁)⁻¹) ^ 2 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun u _ => ?_)
          by_cases h : u = u⁻¹
          · rw [if_pos h, if_neg (not_not.mpr h)]
          · rw [if_neg h, if_pos h]
        rw [hnot]; ring
      rw [hsub, hsum_θinv2, zero_sub]
      have hval1 : ∀ u ∈ Finset.univ.filter (fun u : kerNorm hirr => u = u⁻¹),
          ((θ u)⁻¹) ^ 2 = 1 := by
        intro u hu
        have hinv : u = u⁻¹ := (Finset.mem_filter.mp hu).2
        have hsq : u.1.1 ^ 2 = 1 := by
          have : u.1 * u.1 = 1 := by
            have := congrArg (fun x : kerNorm hirr => u.1 * x.1) hinv
            simpa using this
          have := congrArg Units.val this
          simpa [sq] using this
        have hfac : (u.1.1 - 1) * (u.1.1 + 1) = 0 := by linear_combination hsq
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have hu1 : u = 1 := Subtype.ext (Units.ext (sub_eq_zero.mp h1))
          rw [hu1, map_one]; norm_num
        · have hu1 : u = ⟨-1, by
              change normHom hirr (-1) = 1; ext
              simp [normHom, QuadExt.norm, QuadExt.neg_fst, QuadExt.neg_snd, QuadExt.one_fst, QuadExt.one_snd]⟩ :=
            Subtype.ext (Units.ext (eq_neg_of_add_eq_zero_left h2))
          rw [hu1, hθneg1]; norm_num
      rw [Finset.sum_congr rfl hval1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_inv : (Finset.univ.filter (fun u : kerNorm hirr => u = u⁻¹)).card = k0 := by
        refine Finset.card_bij (fun u _ => u.1.1.fst) ?_ ?_ ?_
        · intro u hu
          have hinv : u = u⁻¹ := (Finset.mem_filter.mp hu).2
          have hsq : u.1.1 ^ 2 = 1 := by
            have := congrArg (fun x : kerNorm hirr => u.1 * x.1) hinv
            have h2 : (u.1 * u.1 : Kˣ) = 1 := by simpa using this
            simpa [sq] using congrArg Units.val h2
          have hfac : (u.1.1 - 1) * (u.1.1 + 1) = 0 := by linear_combination hsq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases mul_eq_zero.mp hfac with h1 | h2
          · have hu1 : u.1.1 = 1 := sub_eq_zero.mp h1
            rw [hu1, QuadExt.one_fst]; ring
          · have hu1 : u.1.1 = -1 := eq_neg_of_add_eq_zero_left h2
            rw [hu1, QuadExt.neg_fst, QuadExt.one_fst]; ring
        · intro u₁ hu₁ u₂ hu₂ heq
          have hsq : ∀ u : kerNorm hirr, u = u⁻¹ → u.1.1 = QuadExt.ofBase u.1.1.fst := by
            intro u hinv
            have h2 : u.1.1 ^ 2 = 1 := by
              have := congrArg (fun x : kerNorm hirr => u.1 * x.1) hinv
              have h3 : (u.1 * u.1 : Kˣ) = 1 := by simpa using this
              simpa [sq] using congrArg Units.val h3
            have hfac : (u.1.1 - 1) * (u.1.1 + 1) = 0 := by linear_combination h2
            rcases mul_eq_zero.mp hfac with h1 | h2
            · rw [sub_eq_zero.mp h1]; rfl
            · rw [eq_neg_of_add_eq_zero_left h2]
              apply QuadExt.ext
              · change (-1 : F) = -1; rfl
              · change (-0 : F) = 0; simp
          apply Subtype.ext; apply Units.ext
          rw [hsq u₁ (Finset.mem_filter.mp hu₁).2, hsq u₂ (Finset.mem_filter.mp hu₂).2, heq]
        · intro a ha
          have ha2 : a ^ 2 = 1 := (Finset.mem_filter.mp ha).2
          have ha0 : a ≠ 0 := by intro h0; rw [h0] at ha2; simp at ha2
          let u : kerNorm hirr :=
            ⟨Units.mk0 (QuadExt.ofBase a) (fun h0 => ha0 (QuadExt.ofBase_inj h0)), by
              change normHom hirr _ = 1; ext; simp [normHom, QuadExt.norm_ofBase, ha2]⟩
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          apply eq_inv_of_mul_eq_one_left
          apply Subtype.ext; apply Units.ext
          change QuadExt.ofBase a * QuadExt.ofBase a = 1
          rw [← QuadExt.ofBase_mul, ← sq, ha2, QuadExt.ofBase_one]
      rw [hcard_inv]
    rw [hsum2]; ring
  rw [hSsum]; ring

/-- Cuspidal representation of `PSL(2, F)` of degree `q - 1` for all `q ≥ 4` (both even and odd `q`). -/
theorem psl2_hasDegree_q_sub_one {F : Type} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) :
    HasDegree (PSL2 F) (Fintype.card F - 1) := by
  classical
  obtain ⟨α, β, hirr, hnd⟩ := exists_quadExt_params (F := F)
  let : Field (QuadExt F α β) := QuadExt.field hirr
  let K := QuadExt F α β
  obtain ⟨ψ, hψne⟩ := exists_nontrivial_addChar (F := F)
  obtain ⟨hker_card, hnorm_surj⟩ := card_kerNorm_and_normHom_surj hirr hnd
  have hcardKN : Fintype.card (kerNorm hirr) = Fintype.card F + 1 := by
    rw [← Nat.card_eq_fintype_card, hker_card]
  obtain ⟨θ, hθneg1, ⟨u₂, hu₂⟩, hθne⟩ := exists_cuspidal_char hirr hnd hq
  have hθnontriv : ∃ u : kerNorm hirr, θ u ≠ 1 := ⟨u₂, fun h => hu₂ (by rw [h]; norm_num)⟩
  let q := Fintype.card F
  let qC : ℂ := (q : ℂ)
  have hqne : qC ≠ 0 := by dsimp only [qC, q]; exact_mod_cast Fintype.card_ne_zero (α := F)
  have hq1ne : (qC + 1 : ℂ) ≠ 0 := by
    dsimp only [qC, q]
    exact_mod_cast (Nat.succ_ne_zero (Fintype.card F))
  -- Useful character properties of `θ`
  have hθ_inv : ∀ u : kerNorm hirr, θ u⁻¹ = (θ u)⁻¹ := fun u => map_inv θ u
  have hθ_star : ∀ u : kerNorm hirr, star (θ u) = (θ u)⁻¹ := by
    intro u
    let m := orderOf u
    have hm : 0 < m := orderOf_pos u
    have hpow : (θ u) ^ m = 1 := by rw [← map_pow, pow_orderOf_eq_one, map_one]
    have hnorm : ‖θ u‖ = 1 := by
      have h1 : ‖θ u‖ ^ m = 1 := by rw [← norm_pow, hpow, norm_one]
      have hnn : 0 ≤ ‖θ u‖ := norm_nonneg _
      exact (pow_eq_one_iff_of_nonneg hnn hm.ne').mp h1
    have hns : Complex.normSq (θ u) = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hmul : star (θ u) * θ u = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, hns]; norm_num
    exact eq_inv_of_mul_eq_one_left hmul
  have hsum_θinv : ∑ u : kerNorm hirr, (θ u)⁻¹ = 0 := by
    rcases hθnontriv with ⟨u₀, hu₀⟩
    have hshift : (θ u₀)⁻¹ * ∑ u : kerNorm hirr, (θ u)⁻¹ = ∑ u : kerNorm hirr, (θ u)⁻¹ := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft u₀) _ _ (fun u => ?_)
      change (θ u₀)⁻¹ * (θ u)⁻¹ = (θ (u₀ * u))⁻¹
      rw [map_mul, mul_inv_rev, mul_comm]
    have hsub : ((θ u₀)⁻¹ - 1) * ∑ u : kerNorm hirr, (θ u)⁻¹ = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (fun h => hu₀ (by
      have := congrArg Inv.inv h; simpa using this)))
  have hsum_θinv2 : ∑ u : kerNorm hirr, ((θ u)⁻¹) ^ 2 = 0 := by
    have hshift : ((θ u₂)⁻¹) ^ 2 * ∑ u : kerNorm hirr, ((θ u)⁻¹) ^ 2 =
        ∑ u : kerNorm hirr, ((θ u)⁻¹) ^ 2 := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft u₂) _ _ (fun u => ?_)
      change ((θ u₂)⁻¹) ^ 2 * ((θ u)⁻¹) ^ 2 = ((θ (u₂ * u))⁻¹) ^ 2
      rw [map_mul, mul_inv_rev]; ring
    have hsub : (((θ u₂)⁻¹) ^ 2 - 1) * ∑ u : kerNorm hirr, ((θ u)⁻¹) ^ 2 = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (fun h => hu₂ (by
      have h1 : (θ u₂ ^ 2)⁻¹ = 1 := by rwa [inv_pow] at h
      have := congrArg Inv.inv h1; simpa using this)))
  -- 2D Weil rep `ω` and projection `Pθ` onto `Vθ`
  let ω := weil2D hirr hnd ψ hψne
  let Pθ : (K → ℂ) →ₗ[ℂ] (K → ℂ) :=
    { toFun := fun f z => (qC + 1)⁻¹ * ∑ u : kerNorm hirr, (θ u)⁻¹ * f (u.1.1 * z)
      map_add' := fun f₁ f₂ => by ext z; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r f => by
        ext z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun u _ => by ring) }
  -- Helper: right action `R_u` commutes with `ω g`
  have hRu_comm : ∀ (g : SL2 F) (u : kerNorm hirr) (f : K → ℂ) (z : K),
      ω g (fun x => f (u.1.1 * x)) z = ω g f (u.1.1 * z) := by
    intro g u f z
    have huN : QuadExt.norm u.1.1 = 1 := congrArg Units.val u.2
    have hufrob : QuadExt.frob u.1.1 = (u.1⁻¹ : Kˣ).1 := frob_eq_inv_of_mem_kerNorm hirr u.2
    change weil2DOp ψ g (fun x => f (u.1.1 * x)) z = weil2DOp ψ g f (u.1.1 * z)
    by_cases hc : g.1 1 0 = 0
    · simp only [weil2DOp, hc, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
      rw [QuadExt.norm_mul, huN, one_mul, show QuadExt.ofBase (g.1 0 0) * (u.1.1 * z) =
        u.1.1 * (QuadExt.ofBase (g.1 0 0) * z) by ring]
    · simp only [weil2DOp, hc, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      let eU : K ≃ K :=
        { toFun := fun x => u.1.1 * x
          invFun := fun y => (u.1⁻¹ : Kˣ).1 * y
          left_inv := fun x => by
            dsimp only
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          right_inv := fun y => by
            dsimp only
            rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
      refine Fintype.sum_equiv eU _ _ (fun x => ?_)
      change evalAddChar ψ ((g.1 0 0 * QuadExt.norm z - QuadExt.tr (z * QuadExt.frob x) +
          g.1 1 1 * QuadExt.norm x) * (g.1 1 0)⁻¹) * f (u.1.1 * x) =
        evalAddChar ψ ((g.1 0 0 * QuadExt.norm (u.1.1 * z) -
          QuadExt.tr ((u.1.1 * z) * QuadExt.frob (u.1.1 * x)) +
          g.1 1 1 * QuadExt.norm (u.1.1 * x)) * (g.1 1 0)⁻¹) * f (u.1.1 * x)
      congr 2
      rw [QuadExt.norm_mul, QuadExt.norm_mul, huN, one_mul, one_mul, QuadExt.frob_mul, hufrob]
      have huu : u.1.1 * (u.1⁻¹ : Kˣ).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have htr_eq : (u.1.1 * z) * ((u.1⁻¹ : Kˣ).1 * QuadExt.frob x) = z * QuadExt.frob x := by
        calc (u.1.1 * z) * ((u.1⁻¹ : Kˣ).1 * QuadExt.frob x)
            = (u.1.1 * (u.1⁻¹ : Kˣ).1) * (z * QuadExt.frob x) := by ring
          _ = z * QuadExt.frob x := by rw [huu, one_mul]
      rw [htr_eq]
  -- `Pθ` commutes with `ω g`
  have hPθ_comm : ∀ (g : SL2 F) (f : K → ℂ), Pθ (ω g f) = ω g (Pθ f) := by
    intro g f
    ext z
    have hlin : ω g (Pθ f) = (qC + 1)⁻¹ • ∑ u : kerNorm hirr,
        (θ u)⁻¹ • ω g (fun x => f (u.1.1 * x)) := by
      have hPf : Pθ f = (qC + 1)⁻¹ • ∑ u : kerNorm hirr, (θ u)⁻¹ • (fun x => f (u.1.1 * x)) := by
        ext x; simp [Pθ, Finset.sum_apply]
      rw [hPf, map_smul, map_sum]
      congr 1; refine Finset.sum_congr rfl (fun u _ => map_smul _ _ _)
    rw [hlin]
    simp only [Pθ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl (fun u _ => by rw [hRu_comm])
  -- `Pθ f` satisfies the `θ`-equivariance law
  have hPθ_equiv : ∀ (f : K → ℂ) (v : kerNorm hirr) (z : K),
      Pθ f (v.1.1 * z) = θ v * Pθ f z := by
    intro f v z
    simp only [Pθ, LinearMap.coe_mk, AddHom.coe_mk]
    have hmul_rhs : θ v * ((qC + 1)⁻¹ * ∑ u : kerNorm hirr, (θ u)⁻¹ * f (u.1.1 * z)) =
        (qC + 1)⁻¹ * ∑ u : kerNorm hirr, θ v * ((θ u)⁻¹ * f (u.1.1 * z)) := by
      rw [← Finset.mul_sum]; ring
    rw [hmul_rhs]
    apply congrArg ((qC + 1)⁻¹ * ·)
    refine Fintype.sum_equiv (Equiv.mulRight v)
      (fun u : kerNorm hirr => (θ u)⁻¹ * f (u.1.1 * (v.1.1 * z)))
      (fun u : kerNorm hirr => θ v * ((θ u)⁻¹ * f (u.1.1 * z))) (fun u => ?_)
    change (θ u)⁻¹ * f (u.1.1 * (v.1.1 * z)) = θ v * ((θ (u * v))⁻¹ * f ((u * v).1.1 * z))
    rw [map_mul, mul_inv_rev, show (u * v).1.1 * z = u.1.1 * (v.1.1 * z) by
      change (u.1.1 * v.1.1) * z = _; ring]
    have hv : θ v * (θ v)⁻¹ = 1 := mul_inv_cancel₀ (hθne v)
    symm
    calc θ v * ((θ v)⁻¹ * (θ u)⁻¹ * f (u.1.1 * (v.1.1 * z)))
        = (θ v * (θ v)⁻¹) * ((θ u)⁻¹ * f (u.1.1 * (v.1.1 * z))) := by ring
      _ = (θ u)⁻¹ * f (u.1.1 * (v.1.1 * z)) := by rw [hv, one_mul]
  -- `Pθ` is idempotent
  have hPθ_idem : ∀ f : K → ℂ, Pθ (Pθ f) = Pθ f := by
    intro f; ext z
    simp only [Pθ, LinearMap.coe_mk, AddHom.coe_mk]
    have hterm : ∀ u : kerNorm hirr,
        (θ u)⁻¹ * ((qC + 1)⁻¹ * ∑ v : kerNorm hirr, (θ v)⁻¹ * f (v.1.1 * (u.1.1 * z))) =
          (qC + 1)⁻¹ * ∑ v : kerNorm hirr, (θ v)⁻¹ * f (v.1.1 * z) := by
      intro u
      have := hPθ_equiv f u z
      simp only [Pθ, LinearMap.coe_mk, AddHom.coe_mk] at this
      rw [this, ← mul_assoc, inv_mul_cancel₀ (hθne u), one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcardKN, nsmul_eq_mul]
    have hcast : ((Fintype.card F + 1 : ℕ) : ℂ) = qC + 1 := by push_cast; rfl
    rw [hcast, ← mul_assoc, inv_mul_cancel₀ hq1ne, one_mul]
  -- Characterization of `range Pθ`: `f ∈ range Pθ ↔ ∀ u z, f (u z) = θ u * f z`
  let Vθ := LinearMap.range Pθ
  have hmem_Vθ : ∀ f : K → ℂ, f ∈ Vθ ↔ ∀ (u : kerNorm hirr) (z : K), f (u.1.1 * z) = θ u * f z := by
    intro f; constructor
    · rintro ⟨g, rfl⟩ u z; exact hPθ_equiv g u z
    · intro hf
      refine ⟨f, ?_⟩; ext z
      simp only [Pθ, LinearMap.coe_mk, AddHom.coe_mk]
      have hterm : ∀ u : kerNorm hirr, (θ u)⁻¹ * f (u.1.1 * z) = f z := fun u => by
        rw [hf u z, ← mul_assoc, inv_mul_cancel₀ (hθne u), one_mul]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcardKN, nsmul_eq_mul]
      have hcast : ((Fintype.card F + 1 : ℕ) : ℂ) = qC + 1 := by push_cast; rfl
      rw [hcast, ← mul_assoc, inv_mul_cancel₀ hq1ne, one_mul]
  have hVθ_zero : ∀ f : Vθ, f.1 0 = 0 := by
    intro f
    rcases hθnontriv with ⟨u₀, hu₀⟩
    have h0 := (hmem_Vθ f.1).mp f.2 u₀ 0
    rw [mul_zero] at h0
    have hsub : (θ u₀ - 1) * f.1 0 = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hu₀)
  -- `Vθ` is `SL2 F`-invariant; define `ρθ`
  have hVθ_inv : ∀ (g : SL2 F) (f : K → ℂ), f ∈ Vθ → ω g f ∈ Vθ := by
    intro g f hf
    rcases hf with ⟨h, rfl⟩
    exact ⟨ω g h, hPθ_comm g h⟩
  let ρθ : Representation ℂ (SL2 F) Vθ := subRep ω Vθ hVθ_inv
  -- Dimension of `Vθ` is `q - 1` via `Vθ ≃ₗ[ℂ] (Fˣ → ℂ)`
  have hrep : ∀ r : Fˣ, ∃ x : Kˣ, normHom hirr x = r := fun r => hnorm_surj r
  let repN : Fˣ → Kˣ := fun r => Classical.choose (hrep r)
  have hrepN : ∀ r : Fˣ, normHom hirr (repN r) = r := fun r => Classical.choose_spec (hrep r)
  let evalF : Vθ →ₗ[ℂ] (Fˣ → ℂ) :=
    { toFun := fun f r => f.1 (repN r).1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heval_bij : Function.Bijective evalF := by
    constructor
    · intro f₁ f₂ h
      apply Subtype.ext; ext z
      by_cases hz : z = 0
      · subst hz; rw [hVθ_zero f₁, hVθ_zero f₂]
      · let zU : Kˣ := Units.mk0 z hz
        let r : Fˣ := normHom hirr zU
        let u : kerNorm hirr := ⟨zU * (repN r)⁻¹, by
          change normHom hirr (zU * (repN r)⁻¹) = 1
          rw [map_mul, map_inv, hrepN r, mul_inv_cancel]⟩
        have hz_eq : z = u.1.1 * (repN r).1 := by
          change zU.1 = ((zU * (repN r)⁻¹) * repN r : Kˣ).1
          simp
        rw [hz_eq, (hmem_Vθ f₁.1).mp f₁.2 u _, (hmem_Vθ f₂.1).mp f₂.2 u _]
        congr 1
        exact congrFun h r
    · intro c
      let f : K → ℂ := fun z =>
        if hz : z = 0 then 0
        else
          let zU : Kˣ := Units.mk0 z hz
          let r : Fˣ := normHom hirr zU
          let u : kerNorm hirr := ⟨zU * (repN r)⁻¹, by
            change normHom hirr (zU * (repN r)⁻¹) = 1
            rw [map_mul, map_inv, hrepN r, mul_inv_cancel]⟩
          θ u * c r
      have hfV : f ∈ Vθ := by
        rw [hmem_Vθ]
        intro v z
        by_cases hz : z = 0
        · subst hz; simp [f]
        · have hvz : v.1.1 * z ≠ 0 := mul_ne_zero v.1.ne_zero hz
          simp only [f, hz, hvz, ↓reduceDIte]
          have hr_eq : normHom hirr (Units.mk0 (v.1.1 * z) hvz) = normHom hirr (Units.mk0 z hz) := by
            have h1 : Units.mk0 (v.1.1 * z) hvz = v.1 * Units.mk0 z hz := by ext; rfl
            rw [h1, map_mul, show normHom hirr v.1 = 1 from v.2, one_mul]
          set r := normHom hirr (Units.mk0 z hz)
          have hu_eq : (⟨Units.mk0 (v.1.1 * z) hvz * (repN (normHom hirr (Units.mk0 (v.1.1 * z) hvz)))⁻¹,
              by change normHom hirr _ = 1; rw [map_mul, map_inv, hrepN, mul_inv_cancel]⟩ : kerNorm hirr) =
              v * ⟨Units.mk0 z hz * (repN r)⁻¹,
              by change normHom hirr _ = 1; rw [map_mul, map_inv, hrepN, mul_inv_cancel]⟩ := by
            apply Subtype.ext; apply Units.ext
            change (v.1.1 * z) * ((repN (normHom hirr (Units.mk0 (v.1.1 * z) hvz)))⁻¹ : Kˣ).1 =
              v.1.1 * (z * ((repN r)⁻¹ : Kˣ).1)
            rw [hr_eq]; ring
          rw [hu_eq, hr_eq, map_mul, mul_assoc]
      refine ⟨⟨f, hfV⟩, ?_⟩
      ext r
      change f (repN r).1 = c r
      have hne : (repN r).1 ≠ 0 := (repN r).ne_zero
      simp only [f, hne, ↓reduceDIte]
      have hr : normHom hirr (Units.mk0 (repN r).1 hne) = r := by
        have h1 : Units.mk0 (repN r).1 hne = repN r := by ext; rfl
        rw [h1, hrepN r]
      have hu : (⟨Units.mk0 (repN r).1 hne * (repN (normHom hirr (Units.mk0 (repN r).1 hne)))⁻¹,
          by change normHom hirr _ = 1; rw [map_mul, map_inv, hrepN, mul_inv_cancel]⟩ : kerNorm hirr) = 1 := by
        apply Subtype.ext; apply Units.ext
        change (repN r).1 * ((repN (normHom hirr (Units.mk0 (repN r).1 hne)))⁻¹ : Kˣ).1 = 1
        rw [hr, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [hu, hr, map_one, one_mul]
  have hdim : Module.finrank ℂ Vθ = Fintype.card F - 1 := by
    rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective evalF heval_bij),
      Module.finrank_pi, Fintype.card_units]
  have : Nontrivial Vθ := by
    rw [← Module.finrank_pos_iff (R := ℂ), hdim]; omega
  -- Center acts trivially on `Vθ`
  have hcenter : ∀ z ∈ Subgroup.center (SL2 F), ρθ z = 1 := by
    intro z hz
    rw [mem_center_SL2_iff] at hz
    rcases hz with rfl | rfl
    · exact map_one ρθ
    · apply LinearMap.ext; rintro ⟨f, hf⟩
      apply Subtype.ext; funext x
      have hc : (negOneSL2 : SL2 F).1 1 0 = 0 := rfl
      have ha : (negOneSL2 : SL2 F).1 0 0 = -1 := rfl
      have hb : (negOneSL2 : SL2 F).1 0 1 = 0 := rfl
      change weil2DOp ψ negOneSL2 f x = f x
      simp only [weil2DOp, hc, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, ha, hb,
        mul_zero, zero_mul, evalAddChar_zero, one_mul]
      let neg1 : kerNorm hirr :=
        ⟨-1, by
          change normHom hirr (-1) = 1
          ext
          simp [normHom, QuadExt.norm, QuadExt.neg_fst, QuadExt.neg_snd, QuadExt.one_fst, QuadExt.one_snd]⟩
      have hof : (QuadExt.ofBase (-1 : F) : K) = neg1.1.1 := by
        apply QuadExt.ext <;> simp [QuadExt.ofBase, neg1, QuadExt.neg_fst, QuadExt.neg_snd,
          QuadExt.one_fst, QuadExt.one_snd]
      rw [hof, (hmem_Vθ f).mp hf neg1 x, hθneg1, one_mul]
  -- Exact trace formula for `ρθ g` via `trace_restrict_of_proj`
  have htrace_eq : ∀ g : SL2 F,
      LinearMap.trace ℂ Vθ (ρθ g) =
        (qC + 1)⁻¹ * ∑ u : kerNorm hirr, (θ u)⁻¹ *
          ∑ z : K, ω g (Pi.single (M := fun _ => ℂ) z 1) (u.1.1 * z) := by
    intro g
    have htr1 := trace_restrict_of_proj Pθ (ω g) hPθ_idem (hPθ_comm g)
    have htr2 : LinearMap.trace ℂ Vθ (ρθ g) = LinearMap.trace ℂ (K → ℂ) (Pθ.comp (ω g)) := htr1
    rw [htr2]
    let b := Pi.basisFun ℂ K
    rw [LinearMap.trace_eq_matrix_trace ℂ b (Pθ.comp (ω g))]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, b, Pi.basisFun_apply,
      Pi.basisFun_repr, LinearMap.comp_apply, Pθ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply congrArg ((qC + 1)⁻¹ * ·)
    refine Finset.sum_congr rfl (fun u _ => by rw [Finset.mul_sum])
  -- Closed-form trace for `c = 0`
  have htrace_c0 : ∀ g : SL2 F, g.1 1 0 = 0 →
      LinearMap.trace ℂ Vθ (ρθ g) =
        if g.1 0 0 ^ 2 = 1 then
          if g.1 0 1 = 0 then (qC - 1) else -1
        else 0 := by
    intro g hc
    rw [htrace_eq g]
    have hdet := sl2_det_eq g
    have had : g.1 0 0 * g.1 1 1 = 1 := by linear_combination hdet + g.1 0 1 * hc
    have ha0 : g.1 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
    have hinner : ∀ u : kerNorm hirr,
        ∑ z : K, ω g (Pi.single (M := fun _ => ℂ) z 1) (u.1.1 * z) =
          if QuadExt.ofBase (g.1 0 0) * u.1.1 = 1 then
            (if g.1 0 1 = 0 then qC * qC else -qC)
          else 1 := by
      intro u
      have hterm : ∀ z : K, ω g (Pi.single (M := fun _ => ℂ) z 1) (u.1.1 * z) =
          if QuadExt.ofBase (g.1 0 0) * u.1.1 * z = z then
            evalAddChar ψ (g.1 0 0 * g.1 0 1 * QuadExt.norm z)
          else 0 := by
        intro z
        change weil2DOp ψ g (Pi.single (M := fun _ => ℂ) z 1) (u.1.1 * z) = _
        simp only [weil2DOp, hc, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        have huN : QuadExt.norm u.1.1 = 1 := congrArg Units.val u.2
        rw [QuadExt.norm_mul, huN, one_mul, ← mul_assoc]
        by_cases h : QuadExt.ofBase (g.1 0 0) * u.1.1 * z = z
        · rw [if_pos h, h, Pi.single_eq_same, mul_one]
        · rw [if_neg h, Pi.single_eq_of_ne h, mul_zero]
      simp_rw [hterm]
      by_cases hau : QuadExt.ofBase (g.1 0 0) * u.1.1 = 1
      · rw [if_pos hau]
        simp only [hau, one_mul, ↓reduceIte]
        by_cases hb : g.1 0 1 = 0
        · rw [if_pos hb]
          simp only [hb, mul_zero, zero_mul, evalAddChar_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_one]
          change (Fintype.card (QuadExt F α β) : ℂ) = qC * qC
          rw [card_quadExt]; push_cast; rfl
        · rw [if_neg hb]
          exact sum_evalAddChar_norm hirr hnd ψ hψne (mul_ne_zero ha0 hb)
      · rw [if_neg hau]
        have honly0 : ∀ z : K, (QuadExt.ofBase (g.1 0 0) * u.1.1 * z = z) ↔ z = 0 := by
          intro z; constructor
          · intro h
            have h1 : (QuadExt.ofBase (g.1 0 0) * u.1.1 - 1) * z = 0 := by linear_combination h
            exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hau)
          · rintro rfl; simp
        simp_rw [honly0]
        rw [Finset.sum_ite_eq' Finset.univ (0 : K)]
        simp [QuadExt.norm_zero, evalAddChar_zero]
    simp_rw [hinner]
    by_cases ha2 : g.1 0 0 ^ 2 = 1
    · rw [if_pos ha2]
      -- Unique `u₀ = ofBase (g 0 0)` in `kerNorm` satisfies `ofBase (g 0 0) * u₀ = 1`
      let u₀ : kerNorm hirr :=
        ⟨Units.mk0 (QuadExt.ofBase (g.1 0 0)) (fun h0 => ha0 (QuadExt.ofBase_inj h0)), by
          change normHom hirr _ = 1; ext; simp [normHom, QuadExt.norm_ofBase, ha2]⟩
      have hθu₀ : θ u₀ = 1 := by
        have hfac : (g.1 0 0 - 1) * (g.1 0 0 + 1) = 0 := by linear_combination ha2
        rcases mul_eq_zero.mp hfac with h1 | h2
        · have ha1 : g.1 0 0 = 1 := sub_eq_zero.mp h1
          have hu1 : u₀ = 1 := by
            apply Subtype.ext; apply Units.ext; change QuadExt.ofBase (g.1 0 0) = 1
            rw [ha1, QuadExt.ofBase_one]
          rw [hu1, map_one]
        · have ha1 : g.1 0 0 = -1 := eq_neg_of_add_eq_zero_left h2
          have hu1 : u₀ = ⟨-1, by
              change normHom hirr (-1) = 1; ext
              simp [normHom, QuadExt.norm, QuadExt.neg_fst, QuadExt.neg_snd, QuadExt.one_fst, QuadExt.one_snd]⟩ := by
            apply Subtype.ext; apply Units.ext; change QuadExt.ofBase (g.1 0 0) = (-1 : K)
            rw [ha1]; apply QuadExt.ext
            · change (-1 : F) = -1; rfl
            · change (0 : F) = -0; simp
          rw [hu1, hθneg1]
      have hiff : ∀ u : kerNorm hirr, QuadExt.ofBase (g.1 0 0) * u.1.1 = 1 ↔ u = u₀ := by
        intro u; constructor
        · intro h
          have h1 : u.1.1 = QuadExt.ofBase (g.1 0 0) := by
            calc u.1.1 = QuadExt.ofBase (g.1 0 0 ^ 2) * u.1.1 := by rw [ha2, QuadExt.ofBase_one, one_mul]
              _ = QuadExt.ofBase (g.1 0 0) * (QuadExt.ofBase (g.1 0 0) * u.1.1) := by
                rw [sq, QuadExt.ofBase_mul, mul_assoc]
              _ = QuadExt.ofBase (g.1 0 0) := by rw [h, mul_one]
          exact Subtype.ext (Units.ext h1)
        · rintro rfl
          change QuadExt.ofBase (g.1 0 0) * QuadExt.ofBase (g.1 0 0) = 1
          rw [← QuadExt.ofBase_mul, ← sq, ha2, QuadExt.ofBase_one]
      simp_rw [hiff]
      let cVal : ℂ := if g.1 0 1 = 0 then qC * qC else -qC
      have hrewrite : ∀ u : kerNorm hirr,
          (θ u)⁻¹ * (if u = u₀ then cVal else (1 : ℂ)) =
            (θ u)⁻¹ + (if u = u₀ then (θ u₀)⁻¹ * (cVal - 1) else 0) := by
        intro u; by_cases hu : u = u₀
        · subst hu; simp; ring
        · simp [hu]
      change (qC + 1)⁻¹ * ∑ u : kerNorm hirr, (θ u)⁻¹ * (if u = u₀ then cVal else (1 : ℂ)) = _
      simp_rw [hrewrite]
      rw [Finset.sum_add_distrib, hsum_θinv, zero_add]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hθu₀, inv_one, one_mul]
      dsimp only [cVal]
      by_cases hb : g.1 0 1 = 0
      · rw [if_pos hb, if_pos hb]
        field_simp [hq1ne]; ring
      · rw [if_neg hb, if_neg hb]
        field_simp [hq1ne]; ring
    · rw [if_neg ha2]
      have hnone : ∀ u : kerNorm hirr, QuadExt.ofBase (g.1 0 0) * u.1.1 ≠ 1 := by
        intro u h
        have hN := congrArg QuadExt.norm h
        have huN : QuadExt.norm u.1.1 = 1 := congrArg Units.val u.2
        rw [QuadExt.norm_mul, QuadExt.norm_ofBase, huN, mul_one, QuadExt.norm_one] at hN
        exact ha2 hN
      have hite : ∀ u : kerNorm hirr,
          (if QuadExt.ofBase (g.1 0 0) * u.1.1 = 1 then
            (if g.1 0 1 = 0 then qC * qC else -qC) else (1 : ℂ)) = 1 :=
        fun u => if_neg (hnone u)
      simp_rw [hite, mul_one]
      rw [hsum_θinv, mul_zero]
  -- Closed-form trace for `c ≠ 0`
  have htrace_cne : ∀ g : SL2 F, g.1 1 0 ≠ 0 →
      LinearMap.trace ℂ Vθ (ρθ g) =
        -(∑ u ∈ Finset.univ.filter (fun u : kerNorm hirr => QuadExt.tr u.1.1 = g.1 0 0 + g.1 1 1),
          (θ u)⁻¹) := by
    intro g hc
    rw [htrace_eq g]
    have hinner : ∀ u : kerNorm hirr,
        ∑ z : K, ω g (Pi.single (M := fun _ => ℂ) z 1) (u.1.1 * z) =
          if QuadExt.tr u.1.1 = g.1 0 0 + g.1 1 1 then -qC else 1 := by
      intro u
      have huN : QuadExt.norm u.1.1 = 1 := congrArg Units.val u.2
      have hterm : ∀ z : K, ω g (Pi.single (M := fun _ => ℂ) z 1) (u.1.1 * z) =
          -(qC⁻¹) * evalAddChar ψ (((g.1 0 0 + g.1 1 1 - QuadExt.tr u.1.1) * (g.1 1 0)⁻¹) *
            QuadExt.norm z) := by
        intro z
        change weil2DOp ψ g (Pi.single (M := fun _ => ℂ) z 1) (u.1.1 * z) = _
        simp only [weil2DOp, hc, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        have hsing : ∑ x : K,
            evalAddChar ψ ((g.1 0 0 * QuadExt.norm (u.1.1 * z) -
              QuadExt.tr ((u.1.1 * z) * QuadExt.frob x) + g.1 1 1 * QuadExt.norm x) * (g.1 1 0)⁻¹) *
              Pi.single (M := fun _ => ℂ) z 1 x =
            evalAddChar ψ ((g.1 0 0 * QuadExt.norm (u.1.1 * z) -
              QuadExt.tr ((u.1.1 * z) * QuadExt.frob z) + g.1 1 1 * QuadExt.norm z) * (g.1 1 0)⁻¹) := by
          rw [Finset.sum_eq_single z]
          · simp
          · intro x _ hxz; simp [Pi.single_eq_of_ne hxz]
          · intro h; exact absurd (Finset.mem_univ z) h
        rw [hsing]
        congr 1
        rw [QuadExt.norm_mul, huN, one_mul, mul_assoc u.1.1, QuadExt.mul_frob, mul_comm u.1.1,
          QuadExt.tr_ofBase_mul]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      by_cases htr : QuadExt.tr u.1.1 = g.1 0 0 + g.1 1 1
      · rw [if_pos htr]
        simp_rw [htr, sub_self, zero_mul]
        simp only [evalAddChar_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        have hcardK : (Fintype.card K : ℂ) = qC * qC := by
          change (Fintype.card (QuadExt F α β) : ℂ) = _; rw [card_quadExt]; push_cast; rfl
        rw [hcardK]; field_simp [hqne]
      · rw [if_neg htr]
        have hne : (g.1 0 0 + g.1 1 1 - QuadExt.tr u.1.1) * (g.1 1 0)⁻¹ ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (Ne.symm htr)) (inv_ne_zero hc)
        rw [sum_evalAddChar_norm hirr hnd ψ hψne hne]
        change -(qC⁻¹) * (-qC) = 1
        field_simp [hqne]
    simp_rw [hinner]
    have hrewrite : ∀ u : kerNorm hirr,
        (θ u)⁻¹ * (if QuadExt.tr u.1.1 = g.1 0 0 + g.1 1 1 then -qC else (1 : ℂ)) =
          (θ u)⁻¹ - (qC + 1) * (if QuadExt.tr u.1.1 = g.1 0 0 + g.1 1 1 then (θ u)⁻¹ else 0) := by
      intro u; by_cases h : QuadExt.tr u.1.1 = g.1 0 0 + g.1 1 1
      · simp [h]; ring
      · simp [h]
    simp_rw [hrewrite, Finset.sum_sub_distrib, hsum_θinv, zero_sub, ← Finset.mul_sum,
      ← Finset.sum_filter]
    field_simp [hq1ne]
  -- Now prove `IsIrred ρθ` via `isIrred_iff_sum_trace_mul_inv`!
  have hfinSL2 : Finite (SL2 F) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_SL2]
    have : 0 < q * (q - 1) * (q + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact this.ne'
  have : Fintype (SL2 F) := Fintype.ofFinite (SL2 F)
  have hirr_ρθ : IsIrred ρθ := by
    rw [isIrred_iff_sum_trace_mul_inv]
    have hsum_star : ∑ g : SL2 F, LinearMap.trace ℂ Vθ (ρθ g) * LinearMap.trace ℂ Vθ (ρθ g⁻¹) =
        ∑ g : SL2 F, LinearMap.trace ℂ Vθ (ρθ g) * star (LinearMap.trace ℂ Vθ (ρθ g)) :=
      Finset.sum_congr rfl (fun g _ => by rw [trace_inv_eq_star ρθ g])
    rw [hsum_star, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun g : SL2 F => g.1 1 0 = 0)]
    have hpart1 := cuspidal_part1_sum hq (fun g => LinearMap.trace ℂ Vθ (ρθ g)) htrace_c0
    have hpart2 := cuspidal_part2_sum hirr hq θ hcardKN hθneg1 hθne hθ_star hsum_θinv2
      (fun g => LinearMap.trace ℂ Vθ (ρθ g)) htrace_cne
    rw [hpart1, hpart2]
    have hcardSL : (Fintype.card (SL2 F) : ℂ) = qC * (qC - 1) * (qC + 1) := by
      rw [← Nat.card_eq_fintype_card, card_SL2]
      have hq1 : 1 ≤ Fintype.card F := by omega
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hq1, Nat.cast_add, Nat.cast_one]
    rw [hcardSL]; ring
  have hpos : 0 < Fintype.card F - 1 := by omega
  exact hasDegree_of_quotient (Subgroup.center (SL2 F)) hpos ρθ hcenter hirr_ρθ hdim

end Weil2D

section PSL2Six

private lemma nat_factorization_eq {n p k m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m)
    (heq : n = p ^ k * m) : n.factorization p = k := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  rw [heq, Nat.factorization_mul (pow_ne_zero k hp.ne_zero) hm0, Finsupp.add_apply,
    hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hm, add_zero]

/-- Helper: checking `HasSylowDegrees (PSL2 F)` for all `q ∈ {4, 5, 7, 8, 9, 17}`. -/
theorem psl2_hasSylowDegrees_of_mem_six {F : Type} [Field F] [Fintype F]
    (hq : Fintype.card F ∈ ({4, 5, 7, 8, 9, 17} : Finset ℕ)) :
    HasSylowDegrees (PSL2 F) := by
  have hcard : Nat.card (PSL2 F) =
      if Even (Fintype.card F) then
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1)
      else
        Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) / 2 := card_PSL2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h4 | h5 | h7 | h8 | h9 | h17
  · -- q = 4: |PSL(2, 4)| = 60 = 2^2 * 3 * 5; Sylow powers: 4 = q, 3 = q-1, 5 = q+1
    have hord : Nat.card (PSL2 F) = 60 := by
      rw [hcard, h4, if_pos ⟨2, by norm_num⟩]
    intro p hp hdvd
    rw [hord] at hdvd ⊢
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hfac : 60 = 2 ^ 2 * 3 * 5 := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h5'
      · rcases hp.dvd_mul.mp h1 with h2' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3'))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5'))
    rcases hp_cases with rfl | rfl | rfl
    · have hf : (60 : ℕ).factorization 2 = 2 :=
        nat_factorization_eq Nat.prime_two (by decide) (by norm_num : 60 = 2 ^ 2 * 15)
      rw [hf]; simpa [h4] using (psl2_hasDegree_q (F := F))
    · have hf : (60 : ℕ).factorization 3 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 60 = 3 ^ 1 * 20)
      rw [hf]; simpa [h4] using (psl2_hasDegree_q_sub_one (F := F) (by omega))
    · have hf : (60 : ℕ).factorization 5 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 60 = 5 ^ 1 * 12)
      rw [hf]
      have hsize : 3 ≤ if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2 := by
        rw [h4, if_pos ⟨2, by norm_num⟩]
      simpa [h4] using (psl2_hasDegree_q_add_one (F := F) hsize)
  · -- q = 5: |PSL(2, 5)| = 60 = 2^2 * 3 * 5; Sylow powers: 4 = q-1, 3 = (q+1)/2, 5 = q
    have hord : Nat.card (PSL2 F) = 60 := by
      rw [hcard, h5, if_neg (by decide)]
    intro p hp hdvd
    rw [hord] at hdvd ⊢
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hfac : 60 = 2 ^ 2 * 3 * 5 := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h5'
      · rcases hp.dvd_mul.mp h1 with h2' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3'))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5'))
    rcases hp_cases with rfl | rfl | rfl
    · have hf : (60 : ℕ).factorization 2 = 2 :=
        nat_factorization_eq Nat.prime_two (by decide) (by norm_num : 60 = 2 ^ 2 * 15)
      rw [hf]; simpa [h5] using (psl2_hasDegree_q_sub_one (F := F) (by omega))
    · have hf : (60 : ℕ).factorization 3 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 60 = 3 ^ 1 * 20)
      rw [hf]; simpa [h5] using (psl2_hasDegree_half_add (F := F) (by omega))
    · have hf : (60 : ℕ).factorization 5 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 60 = 5 ^ 1 * 12)
      rw [hf]; simpa [h5] using (psl2_hasDegree_q (F := F))
  · -- q = 7: |PSL(2, 7)| = 168 = 2^3 * 3 * 7; Sylow powers: 8 = q+1, 3 = (q-1)/2, 7 = q
    have hord : Nat.card (PSL2 F) = 168 := by
      rw [hcard, h7, if_neg (by decide)]
    intro p hp hdvd
    rw [hord] at hdvd ⊢
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 7 := by
      have hfac : 168 = 2 ^ 3 * 3 * 7 := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h7'
      · rcases hp.dvd_mul.mp h1 with h2' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h3'))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7'))
    rcases hp_cases with rfl | rfl | rfl
    · have hf : (168 : ℕ).factorization 2 = 3 :=
        nat_factorization_eq Nat.prime_two (by decide) (by norm_num : 168 = 2 ^ 3 * 21)
      rw [hf]
      have hsize : 3 ≤ if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2 := by
        rw [h7, if_neg (by decide)]
      simpa [h7] using (psl2_hasDegree_q_add_one (F := F) hsize)
    · have hf : (168 : ℕ).factorization 3 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 168 = 3 ^ 1 * 56)
      rw [hf]; simpa [h7] using (psl2_hasDegree_half_sub (F := F) (by omega))
    · have hf : (168 : ℕ).factorization 7 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 168 = 7 ^ 1 * 24)
      rw [hf]; simpa [h7] using (psl2_hasDegree_q (F := F))
  · -- q = 8: |PSL(2, 8)| = 504 = 2^3 * 3^2 * 7; Sylow powers: 8 = q, 9 = q+1, 7 = q-1
    have hord : Nat.card (PSL2 F) = 504 := by
      rw [hcard, h8, if_pos ⟨4, by norm_num⟩]
    intro p hp hdvd
    rw [hord] at hdvd ⊢
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 7 := by
      have hfac : 504 = 2 ^ 3 * 3 ^ 2 * 7 := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h7'
      · rcases hp.dvd_mul.mp h1 with h2' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3')))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h7'))
    rcases hp_cases with rfl | rfl | rfl
    · have hf : (504 : ℕ).factorization 2 = 3 :=
        nat_factorization_eq Nat.prime_two (by decide) (by norm_num : 504 = 2 ^ 3 * 63)
      rw [hf]; simpa [h8] using (psl2_hasDegree_q (F := F))
    · have hf : (504 : ℕ).factorization 3 = 2 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 504 = 3 ^ 2 * 56)
      rw [hf]
      have hsize : 3 ≤ if Even (Fintype.card F) then Fintype.card F - 1 else (Fintype.card F - 1) / 2 := by
        rw [h8, if_pos ⟨4, by norm_num⟩]; norm_num
      simpa [h8] using (psl2_hasDegree_q_add_one (F := F) hsize)
    · have hf : (504 : ℕ).factorization 7 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 504 = 7 ^ 1 * 72)
      rw [hf]; simpa [h8] using (psl2_hasDegree_q_sub_one (F := F) (by omega))
  · -- q = 9: |PSL(2, 9)| = 360 = 2^3 * 3^2 * 5; Sylow powers: 8 = q-1, 9 = q, 5 = (q+1)/2
    have hord : Nat.card (PSL2 F) = 360 := by
      rw [hcard, h9, if_neg (by decide)]
    intro p hp hdvd
    rw [hord] at hdvd ⊢
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hfac : 360 = 2 ^ 3 * 3 ^ 2 * 5 := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h5'
      · rcases hp.dvd_mul.mp h1 with h2' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3')))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5'))
    rcases hp_cases with rfl | rfl | rfl
    · have hf : (360 : ℕ).factorization 2 = 3 :=
        nat_factorization_eq Nat.prime_two (by decide) (by norm_num : 360 = 2 ^ 3 * 45)
      rw [hf]; simpa [h9] using (psl2_hasDegree_q_sub_one (F := F) (by omega))
    · have hf : (360 : ℕ).factorization 3 = 2 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 360 = 3 ^ 2 * 40)
      rw [hf]; simpa [h9] using (psl2_hasDegree_q (F := F))
    · have hf : (360 : ℕ).factorization 5 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 360 = 5 ^ 1 * 72)
      rw [hf]; simpa [h9] using (psl2_hasDegree_half_add (F := F) (by omega))
  · -- q = 17: |PSL(2, 17)| = 2448 = 2^4 * 3^2 * 17; Sylow powers: 16 = q-1, 9 = (q+1)/2, 17 = q
    have hord : Nat.card (PSL2 F) = 2448 := by
      rw [hcard, h17, if_neg (by decide)]
    intro p hp hdvd
    rw [hord] at hdvd ⊢
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 17 := by
      have hfac : 2448 = 2 ^ 4 * 3 ^ 2 * 17 := by norm_num
      rw [hfac] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h17'
      · rcases hp.dvd_mul.mp h1 with h2' | h3'
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h2'))
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow h3')))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h17'))
    rcases hp_cases with rfl | rfl | rfl
    · have hf : (2448 : ℕ).factorization 2 = 4 :=
        nat_factorization_eq Nat.prime_two (by decide) (by norm_num : 2448 = 2 ^ 4 * 153)
      rw [hf]; simpa [h17] using (psl2_hasDegree_q_sub_one (F := F) (by omega))
    · have hf : (2448 : ℕ).factorization 3 = 2 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 2448 = 3 ^ 2 * 272)
      rw [hf]; simpa [h17] using (psl2_hasDegree_half_add (F := F) (by omega))
    · have hf : (2448 : ℕ).factorization 17 = 1 :=
        nat_factorization_eq (by norm_num) (by decide) (by norm_num : 2448 = 17 ^ 1 * 144)
      rw [hf]; simpa [h17] using (psl2_hasDegree_q (F := F))

end PSL2Six

end MO232254

namespace MO232254
open scoped BigOperators Matrix
open OMA.S_mo_232254

section AltIsoHelper

/-- Cardinality of `alternatingGroup (Fin n)` is `n! / 2` for `2 ≤ n`. -/
lemma card_alternatingGroup_fin {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (alternatingGroup (Fin n)) = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simp; omega)
  have hidx := alternatingGroup.index_eq_two (α := Fin n)
  have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
  rw [hidx, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin] at hmul
  omega

/-- Any nontrivial action of `PSL(2, F)` (`|F| ≥ 4`) on `Fin n` with `|PSL(2, F)| = |A_n|`
    yields an isomorphism `PSL(2, F) ≃* A_n` (simplicity forces both injectivity and even sign!). -/
lemma psl2_mulEquiv_alternating {F : Type} [Field F] [Fintype F]
    (hq : 4 ≤ Fintype.card F) {n : ℕ}
    (φ : PSL2 F →* Equiv.Perm (Fin n))
    (hnontriv : ∃ g : PSL2 F, φ g ≠ 1)
    (hcard : Nat.card (PSL2 F) = Nat.card (alternatingGroup (Fin n))) :
    Nonempty (PSL2 F ≃* alternatingGroup (Fin n)) := by
  classical
  have hfinSL : Finite (SL2 F) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [card_SL2]
    have : 0 < Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega
  have hfinPSL : Finite (PSL2 F) := Quotient.finite _
  let qk : SL2 F →* PSL2 F := QuotientGroup.mk' (Subgroup.center (SL2 F))
  let φSL : SL2 F →* Equiv.Perm (Fin n) := φ.comp qk
  -- Step 1: `φ` is injective via simplicity of `PSL(2, F)`
  have hker_ne_top : φSL.ker ≠ ⊤ := by
    rcases hnontriv with ⟨g, hg⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    intro htop
    have hx : x ∈ φSL.ker := by rw [htop]; trivial
    exact hg hx
  have hker_le : φSL.ker ≤ Subgroup.center (SL2 F) :=
    (sl2_normal_le_center_or_eq_top hq φSL.ker).resolve_right hker_ne_top
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro g hg
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    have hx : x ∈ φSL.ker := hg
    exact (QuotientGroup.eq_one_iff x).mpr (hker_le hx)
  -- Step 2: `sign ∘ φ = 1` automatically by simplicity (no index-2 subgroup in `PSL(2, F)`)
  have hsign : ∀ g : PSL2 F, Equiv.Perm.sign (φ g) = 1 := by
    let sgnSL : SL2 F →* ℤˣ := Equiv.Perm.sign.comp φSL
    have hsgn_top : sgnSL.ker = ⊤ := by
      rcases sl2_normal_le_center_or_eq_top hq sgnSL.ker with hle | htop
      · exfalso
        have hmul := Subgroup.card_mul_index sgnSL.ker
        have hrange := Nat.card_congr (QuotientGroup.quotientKerEquivRange sgnSL).toEquiv
        rw [Subgroup.index, hrange] at hmul
        have hker_le2 : Nat.card sgnSL.ker ≤ 2 := by
          have hsub : Nat.card sgnSL.ker ≤ Nat.card (Subgroup.center (SL2 F)) :=
            Nat.card_mono (Set.toFinite _) hle
          rw [card_center_SL2] at hsub
          split_ifs at hsub <;> omega
        have hrg_le2 : Nat.card sgnSL.range ≤ 2 := by
          have hsub : Nat.card sgnSL.range ≤ Nat.card ℤˣ :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
          have hZ2 : Nat.card ℤˣ = 2 := by
            rw [Nat.card_eq_fintype_card]; decide
          omega
        have hSL_ge60 : 60 ≤ Nat.card (SL2 F) := by
          rw [card_SL2]
          have : 4 * 3 * 5 ≤ Fintype.card F * (Fintype.card F - 1) * (Fintype.card F + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul hq (by omega)) (by omega)
          omega
        nlinarith
      · exact htop
    intro g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    have hx : x ∈ sgnSL.ker := by rw [hsgn_top]; trivial
    exact hx
  -- Step 3: Lift `φ` to `ψ : PSL2 F →* alternatingGroup (Fin n)`, bijective by equal cardinality
  let ψ : PSL2 F →* alternatingGroup (Fin n) :=
    { toFun := fun g => ⟨φ g, hsign g⟩
      map_one' := by apply Subtype.ext; exact map_one φ
      map_mul' := fun g₁ g₂ => by apply Subtype.ext; exact map_mul φ g₁ g₂ }
  have hψ_inj : Function.Injective ψ := fun g₁ g₂ h => hφ_inj (congrArg Subtype.val h)
  have hψ_bij : Function.Bijective ψ := by
    have : Fintype (PSL2 F) := Fintype.ofFinite (PSL2 F)
    have hfc : Fintype.card (PSL2 F) = Fintype.card (alternatingGroup (Fin n)) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard]
    exact (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, hfc⟩
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩

end AltIsoHelper

section Alt5

/-- Concrete field of 4 elements: `𝔽_2[t] / (t^2 + t + 1)`. -/
abbrev F4 := QuadExt (ZMod 2) 1 1

lemma hirr_F4 : ∀ t : ZMod 2, t ^ 2 + 1 * t + 1 ≠ 0 := by decide

/-- `PSL(2, 𝔽_4) ≃* A_5`, hence `HasSylowDegrees (alternatingGroup (Fin 5))`. -/
theorem alt5_hasSylowDegrees : HasSylowDegrees (alternatingGroup (Fin 5)) := by
  classical
  let : Field F4 := QuadExt.field hirr_F4
  have hcardF4 : Fintype.card F4 = 4 := by rw [card_quadExt]; decide
  have hsylow : HasSylowDegrees (PSL2 F4) :=
    psl2_hasSylowDegrees_of_mem_six (F := F4) (by simp [hcardF4])
  -- Bijection `Option F4 ≃ Fin 5`
  have hcardOpt : Fintype.card (Option F4) = Fintype.card (Fin 5) := by
    rw [Fintype.card_option, hcardF4, Fintype.card_fin]
  let e5 : Option F4 ≃ Fin 5 := Fintype.equivOfCardEq hcardOpt
  -- Action hom `PSL2 F4 →* Equiv.Perm (Fin 5)` from Möbius action
  let : MulAction (PSL2 F4) (Option F4) := psl2MobiusAction
  let φ : PSL2 F4 →* Equiv.Perm (Fin 5) :=
    { toFun := fun g => e5.permCongr (MulAction.toPermHom (PSL2 F4) (Option F4) g)
      map_one' := by
        rw [map_one]; ext x; simp [Equiv.permCongr_apply]
      map_mul' := fun g₁ g₂ => by
        rw [map_mul]; ext x; simp [Equiv.permCongr_apply] }
  have hnontriv : ∃ g : PSL2 F4, φ g ≠ 1 := by
    refine ⟨QuotientGroup.mk wMat, ?_⟩
    intro h1
    have hact := congrArg (fun σ : Equiv.Perm (Fin 5) => e5.symm (σ (e5 none))) h1
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
      Equiv.symm_apply_apply, MulAction.toPermHom_apply, MulAction.toPerm_apply,
      Equiv.Perm.one_apply] at hact
    have hw : (QuotientGroup.mk wMat : PSL2 F4) • (none : Option F4) = some 0 := by
      change mobiusAct (wMat : SL2 F4) none = some 0
      simp only [mobiusAct, projOfVec, projRep]
      have hv : (wMat : SL2 F4).1 *ᵥ ![1, 0] = ![0, 1] := by
        ext i; fin_cases i <;> simp [wMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp only [hv]; simp
    rw [hw] at hact
    exact Option.some_ne_none 0 hact
  have hcard : Nat.card (PSL2 F4) = Nat.card (alternatingGroup (Fin 5)) := by
    rw [card_PSL2, hcardF4, if_pos ⟨2, by norm_num⟩, card_alternatingGroup_fin (by omega)]
    decide
  obtain ⟨e⟩ := psl2_mulEquiv_alternating (F := F4) (by omega) φ hnontriv hcard
  exact hasSylowDegrees_of_mulEquiv e hsylow

end Alt5

section Alt6

/-- Concrete field of 9 elements: `𝔽_3[t] / (t^2 + 1)`. -/
abbrev F9 := QuadExt (ZMod 3) 0 1

lemma hirr_F9 : ∀ t : ZMod 3, t ^ 2 + 0 * t + 1 ≠ 0 := by decide

/-- Computable inverse on `F9` (since in `ZMod 3`, `u⁻¹ = u` for all nonzero `u`!). -/
def invF9 (x : F9) : F9 := QuadExt.ofBase (QuadExt.norm x) * QuadExt.frob x

lemma invF9_eq_inv :
    letI : Field F9 := QuadExt.field hirr_F9
    ∀ x : F9, x ≠ 0 → invF9 x = x⁻¹ := by
  let : Field F9 := QuadExt.field hirr_F9
  intro x hx
  have hnorm_ne : QuadExt.norm x ≠ 0 := QuadExt.norm_ne_zero hirr_F9 hx
  have hsq : QuadExt.norm x * QuadExt.norm x = 1 := by
    have h : ∀ u : ZMod 3, u ≠ 0 → u * u = 1 := by decide
    exact h _ hnorm_ne
  apply mul_left_cancel₀ hx
  rw [mul_inv_cancel₀ hx]
  unfold invF9
  calc x * (QuadExt.ofBase (QuadExt.norm x) * QuadExt.frob x)
      = QuadExt.ofBase (QuadExt.norm x) * (x * QuadExt.frob x) := by ring
    _ = QuadExt.ofBase (QuadExt.norm x) * QuadExt.ofBase (QuadExt.norm x) := by
        rw [QuadExt.mul_frob]
    _ = QuadExt.ofBase (QuadExt.norm x * QuadExt.norm x) := (QuadExt.ofBase_mul _ _).symm
    _ = 1 := by rw [hsq, QuadExt.ofBase_one]

/-- Computable Möbius transformation on `Option F9`. -/
def mobF9 (a b c d : F9) : Option F9 → Option F9
  | none => if c = 0 then none else some (a * invF9 c)
  | some x =>
    let den := c * x + d
    if den = 0 then none else some ((a * x + b) * invF9 den)

lemma mobF9_eq_mobiusAct :
    letI : Field F9 := QuadExt.field hirr_F9
    ∀ (g : SL2 F9) (p : Option F9),
      mobF9 (g.1 0 0) (g.1 0 1) (g.1 1 0) (g.1 1 1) p = mobiusAct g p := by
  let : Field F9 := QuadExt.field hirr_F9
  intro g p
  cases p with
  | none =>
    simp only [mobF9, mobiusAct, projOfVec, projRep]
    have hv0 : (g.1 *ᵥ ![1, 0]) 0 = g.1 0 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (g.1 *ᵥ ![1, 0]) 1 = g.1 1 0 := by simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [hv0, hv1]
    by_cases hc : g.1 1 0 = 0
    · simp [hc]
    · simp [hc, invF9_eq_inv _ hc]
  | some x =>
    simp only [mobF9, mobiusAct, projOfVec, projRep]
    have hv0 : (g.1 *ᵥ ![x, 1]) 0 = g.1 0 0 * x + g.1 0 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hv1 : (g.1 *ᵥ ![x, 1]) 1 = g.1 1 0 * x + g.1 1 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [hv0, hv1]
    by_cases hden : g.1 1 0 * x + g.1 1 1 = 0
    · simp [hden]
    · simp [hden, invF9_eq_inv _ hden]

/-- Base Petersen graph adjacency relation on `ℙ¹(𝔽_9) = Option F9` (30 directed edges). -/
def petersenR0 : Option F9 → Option F9 → Bool
  | none, some y => decide (y.snd = 0)
  | some x, none => decide (x.snd = 0)
  | some x, some y =>
    (decide (x.snd = 0) && decide (y.snd ≠ 0) && decide (x.fst = y.fst)) ||
    (decide (y.snd = 0) && decide (x.snd ≠ 0) && decide (x.fst = y.fst)) ||
    (decide (x.snd = 1) && decide (y.snd = 2) && decide (x.fst ≠ y.fst)) ||
    (decide (x.snd = 2) && decide (y.snd = 1) && decide (x.fst ≠ y.fst))
  | none, none => false

/-- Left action of matrix with inverse entries `(a, b; c, d)` on binary relations on `Option F9`. -/
def actRelF9 (a b c d : F9) (R : Option F9 → Option F9 → Bool) :
    Option F9 → Option F9 → Bool :=
  fun x y => R (mobF9 a b c d x) (mobF9 a b c d y)

/-- Explicit 6-element Petersen orbit under `PSL(2, 𝔽_9)`. -/
def petersenOrb : Fin 6 → (Option F9 → Option F9 → Bool)
  | 0 => petersenR0
  | 1 => actRelF9 0 1 (-1) 0 petersenR0
  | 2 => actRelF9 1 ⟨0, -1⟩ 0 1 petersenR0
  | 3 => actRelF9 1 (-1) 0 1 (actRelF9 0 1 (-1) 0 petersenR0)
  | 4 => actRelF9 1 ⟨0, -1⟩ 0 1 (actRelF9 1 ⟨0, -1⟩ 0 1 petersenR0)
  | 5 => actRelF9 0 1 (-1) 0 (actRelF9 1 (-1) 0 1 (actRelF9 0 1 (-1) 0 petersenR0))

lemma petersenOrb_injective : Function.Injective petersenOrb := by
  have h : ∀ i j : Fin 6, i ≠ j → ∃ x y : Option F9, petersenOrb i x y ≠ petersenOrb j x y := by
    decide
  intro i j hij
  by_contra hne
  rcases h i j hne with ⟨x, y, hxy⟩
  exact hxy (congrFun (congrFun hij x) y)

lemma petersenOrb_act_S :
    ∀ (k : Fin 6) (x y : Option F9),
      actRelF9 0 1 (-1) 0 (petersenOrb k) x y =
        petersenOrb (![1, 0, 2, 5, 4, 3] k) x y := by decide

lemma petersenOrb_act_T1 :
    ∀ (k : Fin 6) (x y : Option F9),
      actRelF9 1 (-1) 0 1 (petersenOrb k) x y =
        petersenOrb (![0, 3, 2, 5, 4, 1] k) x y := by decide

lemma petersenOrb_act_Ti :
    ∀ (k : Fin 6) (x y : Option F9),
      actRelF9 1 ⟨0, -1⟩ 0 1 (petersenOrb k) x y =
        petersenOrb (![2, 1, 4, 3, 0, 5] k) x y := by decide

/-- `PSL(2, 𝔽_9) ≃* A_6`, hence `HasSylowDegrees (alternatingGroup (Fin 6))`. -/
theorem alt6_hasSylowDegrees : HasSylowDegrees (alternatingGroup (Fin 6)) := by
  classical
  let : Field F9 := QuadExt.field hirr_F9
  have hcardF9 : Fintype.card F9 = 9 := by rw [card_quadExt]; decide
  have hsylow : HasSylowDegrees (PSL2 F9) :=
    psl2_hasSylowDegrees_of_mem_six (F := F9) (by simp [hcardF9])
  -- Left action of `PSL2 F9` on `Rel := Option F9 → Option F9 → Bool`
  let : MulAction (PSL2 F9) (Option F9) := psl2MobiusAction
  let relAct : MulAction (PSL2 F9) (Option F9 → Option F9 → Bool) :=
    { smul := fun g R x y => R (g⁻¹ • x) (g⁻¹ • y)
      one_smul := fun R => by
        ext x y
        change R ((1 : PSL2 F9)⁻¹ • x) ((1 : PSL2 F9)⁻¹ • y) = R x y
        rw [inv_one, one_smul, one_smul]
      mul_smul := fun g₁ g₂ R => by
        ext x y
        change R ((g₁ * g₂)⁻¹ • x) ((g₁ * g₂)⁻¹ • y) = R (g₂⁻¹ • (g₁⁻¹ • x)) (g₂⁻¹ • (g₁⁻¹ • y))
        rw [mul_inv_rev, mul_smul, mul_smul] }
  let : MulAction (PSL2 F9) (Option F9 → Option F9 → Bool) := relAct
  -- Helper: action of `QuotientGroup.mk g` equals `actRelF9` of `g⁻¹`'s entries
  have hact_eq : ∀ (g : SL2 F9) (R : Option F9 → Option F9 → Bool) (x y : Option F9),
      ((QuotientGroup.mk g : PSL2 F9) • R) x y =
        actRelF9 (g⁻¹.1 0 0) (g⁻¹.1 0 1) (g⁻¹.1 1 0) (g⁻¹.1 1 1) R x y := by
    intro g R x y
    change R (mobiusAct g⁻¹ x) (mobiusAct g⁻¹ y) =
      R (mobF9 (g⁻¹.1 0 0) (g⁻¹.1 0 1) (g⁻¹.1 1 0) (g⁻¹.1 1 1) x)
        (mobF9 (g⁻¹.1 0 0) (g⁻¹.1 0 1) (g⁻¹.1 1 0) (g⁻¹.1 1 1) y)
    rw [mobF9_eq_mobiusAct, mobF9_eq_mobiusAct]
  -- Subgroup of `SL2 F9` preserving `Set.range petersenOrb`
  let H : Subgroup (SL2 F9) :=
    { carrier := {g | ∀ k : Fin 6, ∃ k' : Fin 6, (QuotientGroup.mk g : PSL2 F9) • petersenOrb k = petersenOrb k'}
      one_mem' := fun k => ⟨k, by rw [QuotientGroup.mk_one, one_smul]⟩
      mul_mem' := fun {g₁ g₂} h₁ h₂ k => by
        rcases h₂ k with ⟨k₂, hk₂⟩
        rcases h₁ k₂ with ⟨k₁, hk₁⟩
        refine ⟨k₁, ?_⟩
        rw [QuotientGroup.mk_mul, mul_smul, hk₂, hk₁]
      inv_mem' := fun {g} hg => by
        -- `g` induces an injective self-map on `Fin 6`, hence surjective!
        let f : Fin 6 → Fin 6 := fun k => Classical.choose (hg k)
        have hf : ∀ k : Fin 6, (QuotientGroup.mk g : PSL2 F9) • petersenOrb k = petersenOrb (f k) :=
          fun k => Classical.choose_spec (hg k)
        have hfinj : Function.Injective f := by
          intro k₁ k₂ h
          have heq : (QuotientGroup.mk g : PSL2 F9) • petersenOrb k₁ =
              (QuotientGroup.mk g : PSL2 F9) • petersenOrb k₂ := by rw [hf, hf, h]
          have h1 := congrArg (fun R => (QuotientGroup.mk g : PSL2 F9)⁻¹ • R) heq
          simp only [inv_smul_smul] at h1
          exact petersenOrb_injective h1
        have hfsurj : Function.Surjective f := (Finite.injective_iff_surjective).mp hfinj
        intro k
        obtain ⟨k', hk'⟩ := hfsurj k
        refine ⟨k', ?_⟩
        rw [QuotientGroup.mk_inv, ← hk', ← hf k', inv_smul_smul] }
  -- Check the 3 generators `wMat`, `uMat ⟨1, 0⟩`, `uMat ⟨0, 1⟩` lie in `H`
  have hwH : (wMat : SL2 F9) ∈ H := by
    intro k
    refine ⟨![1, 0, 2, 5, 4, 3] k, ?_⟩
    funext x y
    rw [hact_eq, wMat_inv]
    exact petersenOrb_act_S k x y
  have hT1H : uMat (⟨1, 0⟩ : F9) ∈ H := by
    intro k
    refine ⟨![0, 3, 2, 5, 4, 1] k, ?_⟩
    funext x y
    rw [hact_eq, uMat_inv]
    exact petersenOrb_act_T1 k x y
  have hTiH : uMat (⟨0, 1⟩ : F9) ∈ H := by
    intro k
    refine ⟨![2, 1, 4, 3, 0, 5] k, ?_⟩
    funext x y
    rw [hact_eq, uMat_inv]
    have hneg : -(⟨0, 1⟩ : F9) = ⟨0, -1⟩ := by apply QuadExt.ext <;> decide
    change actRelF9 1 (-(⟨0, 1⟩ : F9)) 0 1 (petersenOrb k) x y = _
    rw [hneg]
    exact petersenOrb_act_Ti k x y
  -- All `uMat b` lie in `H` since `F9` is additively generated by `⟨1, 0⟩` and `⟨0, 1⟩`
  have huH : ∀ b : F9, uMat b ∈ H := by
    intro ⟨a, b⟩
    have haH : uMat (⟨a, 0⟩ : F9) ∈ H := by
      have ha3 : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
      rcases ha3 with rfl | rfl | rfl
      · have h0 : (⟨0, 0⟩ : F9) = 0 := rfl
        rw [h0, uMat_zero]; exact H.one_mem
      · exact hT1H
      · have h2 : uMat (⟨2, 0⟩ : F9) = uMat ⟨1, 0⟩ * uMat ⟨1, 0⟩ := by
          rw [uMat_mul]; congr 1
        rw [h2]; exact H.mul_mem hT1H hT1H
    have hbH : uMat (⟨0, b⟩ : F9) ∈ H := by
      have hb3 : b = 0 ∨ b = 1 ∨ b = 2 := by revert b; decide
      rcases hb3 with rfl | rfl | rfl
      · have h0 : (⟨0, 0⟩ : F9) = 0 := rfl
        rw [h0, uMat_zero]; exact H.one_mem
      · exact hTiH
      · have h2 : uMat (⟨0, 2⟩ : F9) = uMat ⟨0, 1⟩ * uMat ⟨0, 1⟩ := by
          rw [uMat_mul]; congr 1
        rw [h2]; exact H.mul_mem hTiH hTiH
    have hab : uMat (⟨a, b⟩ : F9) = uMat ⟨a, 0⟩ * uMat ⟨0, b⟩ := by
      rw [uMat_mul]; congr 1; apply QuadExt.ext <;> simp [QuadExt.add_fst, QuadExt.add_snd]
    rw [hab]; exact H.mul_mem haH hbH
  -- By `sl2_decomp`, `H = ⊤`
  have hallH : ∀ g : SL2 F9, g ∈ H := by
    intro g
    have hcl := sl2_decomp g
    have hle : Subgroup.closure ({wMat} ∪ Set.range (uMat (F := F9))) ≤ H := by
      rw [Subgroup.closure_le]
      rintro x (rfl | ⟨b, rfl⟩)
      · exact hwH
      · exact huH b
    exact hle hcl
  -- Induced `MulAction (PSL2 F9) (Fin 6)` via `petersenOrb`
  have hact_exists : ∀ (g : PSL2 F9) (k : Fin 6), ∃ k' : Fin 6, g • petersenOrb k = petersenOrb k' := by
    intro g k
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective g
    exact hallH x k
  let fin6Act : MulAction (PSL2 F9) (Fin 6) :=
    { smul := fun g k => Classical.choose (hact_exists g k)
      one_smul := fun k => by
        apply petersenOrb_injective
        change petersenOrb (Classical.choose (hact_exists 1 k)) = petersenOrb k
        exact (Classical.choose_spec (hact_exists 1 k)).symm.trans (one_smul (PSL2 F9) (petersenOrb k))
      mul_smul := fun g₁ g₂ k => by
        apply petersenOrb_injective
        change petersenOrb (Classical.choose (hact_exists (g₁ * g₂) k)) =
          petersenOrb (Classical.choose (hact_exists g₁ (Classical.choose (hact_exists g₂ k))))
        have h12 := Classical.choose_spec (hact_exists (g₁ * g₂) k)
        have h2 := Classical.choose_spec (hact_exists g₂ k)
        have h1 := Classical.choose_spec (hact_exists g₁ (Classical.choose (hact_exists g₂ k)))
        exact h12.symm.trans ((mul_smul g₁ g₂ (petersenOrb k)).trans ((congrArg (g₁ • ·) h2).trans h1)) }
  let : MulAction (PSL2 F9) (Fin 6) := fin6Act
  let φ : PSL2 F9 →* Equiv.Perm (Fin 6) := MulAction.toPermHom (PSL2 F9) (Fin 6)
  have hnontriv : ∃ g : PSL2 F9, φ g ≠ 1 := by
    refine ⟨QuotientGroup.mk wMat, ?_⟩
    intro h1
    have h0 : φ (QuotientGroup.mk wMat) 0 = 0 := by rw [h1]; rfl
    have hspec := Classical.choose_spec (hact_exists (QuotientGroup.mk wMat) 0)
    change (QuotientGroup.mk wMat : PSL2 F9) • petersenOrb 0 = petersenOrb (φ (QuotientGroup.mk wMat) 0) at hspec
    rw [h0] at hspec
    have hw0 : (QuotientGroup.mk wMat : PSL2 F9) • petersenOrb 0 = petersenOrb 1 := by
      funext x y; rw [hact_eq, wMat_inv]; exact petersenOrb_act_S 0 x y
    rw [hw0] at hspec
    exact absurd (petersenOrb_injective hspec) (by decide)
  have hcard : Nat.card (PSL2 F9) = Nat.card (alternatingGroup (Fin 6)) := by
    rw [card_PSL2, hcardF9, if_neg (by decide), card_alternatingGroup_fin (by omega)]
    decide
  obtain ⟨e⟩ := psl2_mulEquiv_alternating (F := F9) (by omega) φ hnontriv hcard
  exact hasSylowDegrees_of_mulEquiv e hsylow

end Alt6

end MO232254

theorem OMA.solution : OMA.R_mo_232254_R1.H1 := by
  refine ⟨⟨MO232254.alt5_hasSylowDegrees, MO232254.alt6_hasSylowDegrees⟩, ?_⟩
  intro F _ _ q hq
  exact ⟨MO232254.psl2_sylow_implies_mem_six hq, MO232254.psl2_hasSylowDegrees_of_mem_six⟩
