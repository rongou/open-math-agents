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

section BertrandMinusTwo

private lemma pow_eight_le_two_pow {t : ℕ} (ht : 60 ≤ t) : (t + 1) ^ 8 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 8 ≤ 2 * (k + 1) ^ 8 := by
      have h12 : 12 * (k + 2) ≤ 13 * (k + 1) := by omega
      have hpow : (12 * (k + 2)) ^ 8 ≤ (13 * (k + 1)) ^ 8 := Nat.pow_le_pow_left h12 8
      rw [mul_pow, mul_pow] at hpow
      have hconst : (13 : ℕ) ^ 8 ≤ 2 * 12 ^ 8 := by norm_num
      have h1 : 12 ^ 8 * (k + 2) ^ 8 ≤ 2 * 12 ^ 8 * (k + 1) ^ 8 :=
        hpow.trans (Nat.mul_le_mul_right _ hconst)
      have h12pos : 0 < (12 : ℕ) ^ 8 := by positivity
      exact Nat.le_of_mul_le_mul_left (by nlinarith) h12pos
    calc (k + 1 + 1) ^ 8 = (k + 2) ^ 8 := rfl
      _ ≤ 2 * (k + 1) ^ 8 := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

/-- For every `m ≥ 4`, there is a prime `p` with `m < p < 2 * m - 1`. -/
lemma exists_prime_half_lt_lt_sub_one_even {m : ℕ} (hm : 4 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ m < p ∧ p < 2 * m - 1 := by
  by_cases hsmall : m < 1800
  · by_cases h1 : m < 5
    · exact ⟨5, by norm_num, by omega, by omega⟩
    · by_cases h2 : m < 7
      · exact ⟨7, by norm_num, by omega, by omega⟩
      · by_cases h3 : m < 11
        · exact ⟨11, by norm_num, by omega, by omega⟩
        · by_cases h4 : m < 17
          · exact ⟨17, by norm_num, by omega, by omega⟩
          · by_cases h5 : m < 29
            · exact ⟨29, by norm_num, by omega, by omega⟩
            · by_cases h6 : m < 53
              · exact ⟨53, by norm_num, by omega, by omega⟩
              · by_cases h7 : m < 101
                · exact ⟨101, by norm_num, by omega, by omega⟩
                · by_cases h8 : m < 197
                  · exact ⟨197, by norm_num, by omega, by omega⟩
                  · by_cases h9 : m < 389
                    · exact ⟨389, by norm_num, by omega, by omega⟩
                    · by_cases h10 : m < 773
                      · exact ⟨773, by norm_num, by omega, by omega⟩
                      · by_cases h11 : m < 1543
                        · exact ⟨1543, by norm_num, by omega, by omega⟩
                        · exact ⟨3079, by norm_num, by omega, by omega⟩
  · push Not at hsmall
    by_contra hno
    push Not at hno
    let c := m.centralBinom
    have hc_eq : c = (2 * m).choose m := Nat.centralBinom_eq_two_mul_choose m
    have hc0 : c ≠ 0 := Nat.centralBinom_ne_zero m
    let s := Nat.sqrt (2 * m)
    have hs60 : 60 ≤ s := Nat.le_sqrt.mpr (by omega)
    have hs2 : s * s ≤ 2 * m := Nat.sqrt_le (2 * m)
    have h2mlt : 2 * m < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (2 * m)
    have hpow_le : ∀ p : ℕ, p ^ (c.factorization p) ≤ 2 * m := fun p => by
      rw [hc_eq]
      exact Nat.pow_factorization_choose_le (by omega : 0 < 2 * m)
    let S := c.primeFactors
    let S₁ := S.filter (fun p => p ≤ s)
    let S₂ := S.filter (fun p => s < p ∧ p ≤ 2 * m / 3)
    let S₃ := S.filter (fun p => 2 * m / 3 < p)
    have hprod_c : ∏ p ∈ S, p ^ (c.factorization p) = c := by
      have h := Nat.prod_factorization_pow_eq_self hc0
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    have hsplit : ∏ p ∈ S, p ^ (c.factorization p) =
        (∏ p ∈ S₁, p ^ (c.factorization p)) *
          (∏ p ∈ S₂, p ^ (c.factorization p)) *
          (∏ p ∈ S₃, p ^ (c.factorization p)) := by
      have h1 := (Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ s)
        (fun p => p ^ (c.factorization p))).symm
      have h2 := (Finset.prod_filter_mul_prod_filter_not (S.filter (fun p => ¬ p ≤ s))
        (fun p => p ≤ 2 * m / 3) (fun p => p ^ (c.factorization p))).symm
      rw [h1, h2, ← mul_assoc]
      congr 1
      · congr 1
        refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext p; simp only [S₂, Finset.mem_filter]
        exact ⟨fun ⟨⟨hp, h1⟩, h2⟩ => ⟨hp, by omega, h2⟩,
          fun ⟨hp, h1, h2⟩ => ⟨⟨hp, by omega⟩, h2⟩⟩
      · refine Finset.prod_congr ?_ (fun _ _ => rfl)
        ext p; simp only [S₃, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hp, _⟩, hgt⟩; exact ⟨hp, by omega⟩
        · rintro ⟨hp, hgt⟩
          have hsle : s ≤ 2 * m / 3 := by
            have h60s : 60 * s ≤ 2 * m := by nlinarith
            omega
          exact ⟨⟨hp, by omega⟩, by omega⟩
    have hbound1 : ∏ p ∈ S₁, p ^ (c.factorization p) ≤ (2 * m) ^ s := by
      have hle : ∏ p ∈ S₁, p ^ (c.factorization p) ≤ ∏ _p ∈ S₁, (2 * m) :=
        Finset.prod_le_prod' (fun p _ => hpow_le p)
      rw [Finset.prod_const] at hle
      have hsub : S₁ ⊆ Finset.Icc 1 s := by
        intro p hp
        simp only [S₁, S, Finset.mem_filter, Nat.mem_primeFactors] at hp
        exact Finset.mem_Icc.mpr ⟨hp.1.1.one_le, hp.2⟩
      have hcard : S₁.card ≤ s := by
        have := Finset.card_le_card hsub
        simpa using this
      exact hle.trans (Nat.pow_le_pow_right (by omega) hcard)
    have hbound2 : ∏ p ∈ S₂, p ^ (c.factorization p) ≤ 4 ^ (2 * m / 3) := by
      have hle1 : ∏ p ∈ S₂, p ^ (c.factorization p) ≤ ∏ p ∈ S₂, p := by
        refine Finset.prod_le_prod' (fun p hp => ?_)
        simp only [S₂, S, Finset.mem_filter, Nat.mem_primeFactors] at hp
        have hlt2 : 2 * m < p ^ 2 := by
          have : s + 1 ≤ p := hp.2.1
          nlinarith
        have hv1 : c.factorization p ≤ 1 := by
          by_contra hv2
          push Not at hv2
          have h1 : p ^ 2 ≤ p ^ (c.factorization p) :=
            Nat.pow_le_pow_right hp.1.1.pos hv2
          have h2 := hpow_le p
          omega
        calc p ^ (c.factorization p) ≤ p ^ 1 := Nat.pow_le_pow_right hp.1.1.pos hv1
          _ = p := pow_one p
      have hsub : S₂ ⊆ (Finset.range (2 * m / 3 + 1)).filter Nat.Prime := by
        intro p hp
        simp only [S₂, S, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.1.1⟩
      have hle2 : ∏ p ∈ S₂, p ≤ primorial (2 * m / 3) := by
        rw [primorial]
        exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ =>
          (Finset.mem_filter.mp hp).2.one_le)
      exact (hle1.trans hle2).trans (primorial_le_four_pow (2 * m / 3))
    have hbound3 : ∏ p ∈ S₃, p ^ (c.factorization p) ≤ 2 * m := by
      have hsub : S₃ ⊆ {2 * m - 1} := by
        intro p hp
        simp only [S₃, S, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton] at hp ⊢
        have hprime : p.Prime := hp.1.1
        have hfac_ne : c.factorization p ≠ 0 := by
          intro h0
          have hdvd := hp.1.2.1
          have hpos : 0 < c.factorization p := (hprime.dvd_iff_one_le_factorization hc0).mp hdvd
          omega
        have hple2m : p ≤ 2 * m := by
          have hpos : 1 ≤ c.factorization p := Nat.pos_of_ne_zero hfac_ne
          have h1 : p ^ 1 ≤ p ^ (c.factorization p) := Nat.pow_le_pow_right hprime.pos hpos
          have h2 := hpow_le p
          rw [pow_one] at h1
          omega
        have hgt_m : m < p := by
          by_contra hlem
          push Not at hlem
          have hzero := Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
            (by omega : 2 < m) hlem (by omega : 2 * m < 3 * p)
          exact hfac_ne hzero
        have hge : 2 * m - 1 ≤ p := hno p hprime hgt_m
        have hne2m : p ≠ 2 * m := by
          intro heq
          have hdvd2 : 2 ∣ p := ⟨m, heq⟩
          have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp hdvd2 |>.symm
          omega
        omega
      have hcard : S₃.card ≤ 1 := by
        have := Finset.card_le_card hsub
        simpa using this
      have hle : ∏ p ∈ S₃, p ^ (c.factorization p) ≤ ∏ _p ∈ S₃, (2 * m) :=
        Finset.prod_le_prod' (fun p _ => hpow_le p)
      rw [Finset.prod_const] at hle
      calc ∏ p ∈ S₃, p ^ (c.factorization p) ≤ (2 * m) ^ S₃.card := hle
        _ ≤ (2 * m) ^ 1 := Nat.pow_le_pow_right (by omega) hcard
        _ = 2 * m := pow_one _
    have hc_le : c ≤ (2 * m) ^ s * 4 ^ (2 * m / 3) * (2 * m) := by
      rw [← hprod_c, hsplit]
      exact Nat.mul_le_mul (Nat.mul_le_mul hbound1 hbound2) hbound3
    have h4lt : 4 ^ m < (2 * m) * c := by
      have h1 : 4 ^ m < m * c := Nat.four_pow_lt_mul_centralBinom m (by omega)
      have h2 : m * c ≤ (2 * m) * c := Nat.mul_le_mul_right c (by omega)
      omega
    have h4lt' : 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) < (2 * m) ^ (s + 2) * 4 ^ (2 * m / 3) := by
      have hL : 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) = 4 ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      have hR : (2 * m) * ((2 * m) ^ s * 4 ^ (2 * m / 3) * (2 * m)) =
          (2 * m) ^ (s + 2) * 4 ^ (2 * m / 3) := by
        rw [show s + 2 = s + 1 + 1 by omega, pow_succ, pow_succ]; ring
      calc 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) = 4 ^ m := hL
        _ < (2 * m) * c := h4lt
        _ ≤ (2 * m) * ((2 * m) ^ s * 4 ^ (2 * m / 3) * (2 * m)) := Nat.mul_le_mul_left _ hc_le
        _ = (2 * m) ^ (s + 2) * 4 ^ (2 * m / 3) := hR
    have hmain_lt : 4 ^ (m - 2 * m / 3) < (2 * m) ^ (s + 2) :=
      Nat.lt_of_mul_lt_mul_right h4lt'
    have hpow4_lt : (4 ^ (m - 2 * m / 3)) ^ 4 < ((2 * m) ^ (s + 2)) ^ 4 :=
      Nat.pow_lt_pow_left hmain_lt (by norm_num)
    have hpow4_le : ((2 * m) ^ (s + 2)) ^ 4 ≤ (4 ^ (m - 2 * m / 3)) ^ 4 := by
      have h2m_le : 2 * m ≤ (s + 1) ^ 2 := by rw [sq]; omega
      have h1 : ((2 * m) ^ (s + 2)) ^ 4 ≤ (((s + 1) ^ 2) ^ (s + 2)) ^ 4 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left h2m_le _) 4
      have h2 : (((s + 1) ^ 2) ^ (s + 2)) ^ 4 = ((s + 1) ^ 8) ^ (s + 2) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      have h3 : ((s + 1) ^ 8) ^ (s + 2) ≤ (2 ^ s) ^ (s + 2) :=
        Nat.pow_le_pow_left (pow_eight_le_two_pow hs60) (s + 2)
      have hexp : s * (s + 2) ≤ 8 * (m - 2 * m / 3) := by
        have h3m : m ≤ 3 * (m - 2 * m / 3) := by omega
        have h6s : 6 * s ≤ s * s := by nlinarith
        have h4s2 : 4 * (s * s) ≤ 8 * m := by nlinarith
        nlinarith
      have h4 : (2 ^ s) ^ (s + 2) ≤ 2 ^ (8 * (m - 2 * m / 3)) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by norm_num) hexp
      have h5 : 2 ^ (8 * (m - 2 * m / 3)) = (4 ^ (m - 2 * m / 3)) ^ 4 := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1; ring
      exact h1.trans (h2 ▸ h3.trans (h4.trans h5.le))
    exact lt_irrefl _ (hpow4_lt.trans_le hpow4_le)

/-- For every `n ≥ 7`, there exists a prime `p` with `n / 2 < p < n - 1`. -/
lemma exists_prime_half_lt_lt_sub_one {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n / 2 < p ∧ p < n - 1 := by
  by_cases hev : n % 2 = 0
  · let m := n / 2
    have hm : 4 ≤ m := by omega
    obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_half_lt_lt_sub_one_even hm
    exact ⟨p, hp, hlo, by omega⟩
  · let m := n / 2
    have hm : 3 ≤ m := by omega
    obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hne : p ≠ 2 * m := by
      intro heq
      have hdvd2 : 2 ∣ p := ⟨m, heq⟩
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hdvd2 |>.symm
      omega
    exact ⟨p, hp, hlo, by omega⟩

end BertrandMinusTwo

section AltSylowPrime

lemma two_mul_card_alt {n : ℕ} (hn : 2 ≤ n) :
    2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
  have hsurj : Function.Surjective (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, map_one _⟩
    · refine ⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩
      exact Equiv.Perm.sign_swap (by simp)
  have hker : (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ).ker = alternatingGroup (Fin n) := rfl
  have hmul := Subgroup.card_mul_index (alternatingGroup (Fin n))
  have hidx : (alternatingGroup (Fin n)).index = 2 := by
    rw [Subgroup.index, ← hker]
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (Equiv.Perm.sign : Equiv.Perm (Fin n) →* ℤˣ) hsurj).toEquiv
    rw [heq, Nat.card_eq_fintype_card]
    decide
  rw [hidx, mul_comm, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)),
    Fintype.card_perm, Fintype.card_fin] at hmul
  exact hmul

private lemma factorization_factorial_eq_one {n p : ℕ} (hp : p.Prime)
    (hlo : p ≤ n) (hhi : n < 2 * p) : n.factorial.factorization p = 1 := by
  induction n with
  | zero => have := hp.two_le; omega
  | succ k ih =>
    rw [Nat.factorial_succ]
    have hk1ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hkfne : k.factorial ≠ 0 := Nat.factorial_ne_zero k
    rw [Nat.factorization_mul hk1ne hkfne, Finsupp.add_apply]
    by_cases heq : k + 1 = p
    · rw [heq, hp.factorization_self]
      have hndvd : ¬ p ∣ k.factorial := by
        rw [hp.dvd_factorial]; omega
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
    · have hndvd : ¬ p ∣ (k + 1) := by
        rintro ⟨q, hq⟩
        have hq1 : q = 0 ∨ q = 1 ∨ 2 ≤ q := by omega
        rcases hq1 with rfl | rfl | hq2
        · omega
        · omega
        · nlinarith
      rw [Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
      exact ih (by omega) (by omega)

/-- For every `n ≥ 7`, `|A_n|` has a prime divisor `p` with `1 < p < n - 1` whose Sylow
    `p`-subgroup has exact order `p`. -/
lemma alt_sylow_prime_in_range {n : ℕ} (hn : 7 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (alternatingGroup (Fin n)) ∧
      p ^ ((Nat.card (alternatingGroup (Fin n))).factorization p) = p ∧
      1 < p ∧ p < n - 1 := by
  obtain ⟨p, hp, hlo, hhi⟩ := exists_prime_half_lt_lt_sub_one hn
  have h2m : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := two_mul_card_alt (by omega)
  have hcard_ne : Nat.card (alternatingGroup (Fin n)) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h2m; exact Nat.factorial_ne_zero n h2m.symm
  have hpne2 : p ≠ 2 := by omega
  have hndvd2 : ¬ p ∣ 2 := fun h => hpne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  have hfac_fact : n.factorial.factorization p = 1 :=
    factorization_factorial_eq_one hp (by omega) (by omega)
  have hfac_alt : (Nat.card (alternatingGroup (Fin n))).factorization p = 1 := by
    have h := congrArg (fun x : ℕ => x.factorization p) h2m
    rw [Nat.factorization_mul (by norm_num) hcard_ne, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd2, zero_add, hfac_fact] at h
    exact h
  have hdvd : p ∣ Nat.card (alternatingGroup (Fin n)) := by
    rw [hp.dvd_iff_one_le_factorization hcard_ne, hfac_alt]
  refine ⟨p, hp, hdvd, ?_, hp.one_lt, hhi⟩
  rw [hfac_alt, pow_one]

end AltSylowPrime

end MO232254

namespace MO232254
open scoped BigOperators
open OMA.S_mo_232254

section AltElements

/-- The 3-cycle `(a b c) = swap a b * swap b c` in `alternatingGroup (Fin n)`. -/
def mkAltCycle3 {n : ℕ} (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (_hac : a ≠ c) :
    alternatingGroup (Fin n) :=
  ⟨Equiv.swap a b * Equiv.swap b c, by
    simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc]⟩

lemma mkAltCycle3_apply_a {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n)) a = b := by
  change Equiv.swap a b (Equiv.swap b c a) = b
  rw [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]

lemma mkAltCycle3_apply_b {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n)) b = c := by
  change Equiv.swap a b (Equiv.swap b c b) = c
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]

lemma mkAltCycle3_apply_c {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n)) c = a := by
  change Equiv.swap a b (Equiv.swap b c c) = a
  rw [Equiv.swap_apply_right, Equiv.swap_apply_right]

lemma mkAltCycle3_apply_other {n : ℕ} {a b c x : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c) :
    (mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n)) x = x := by
  change Equiv.swap a b (Equiv.swap b c x) = x
  rw [Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma mkAltCycle3_pow_three {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (mkAltCycle3 a b c hab hbc hac) ^ 3 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change ((mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n))
    ((mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n))
      ((mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n)) x))) = x
  by_cases hxa : x = a
  · subst hxa
    rw [mkAltCycle3_apply_a, mkAltCycle3_apply_b, mkAltCycle3_apply_c]
  · by_cases hxb : x = b
    · subst hxb
      rw [mkAltCycle3_apply_b, mkAltCycle3_apply_c, mkAltCycle3_apply_a]
    · by_cases hxc : x = c
      · subst hxc
        rw [mkAltCycle3_apply_c, mkAltCycle3_apply_a, mkAltCycle3_apply_b]
      · rw [mkAltCycle3_apply_other hab hbc hac hxa hxb hxc,
          mkAltCycle3_apply_other hab hbc hac hxa hxb hxc,
          mkAltCycle3_apply_other hab hbc hac hxa hxb hxc]

lemma mkAltCycle3_ne_one {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    mkAltCycle3 a b c hab hbc hac ≠ 1 := by
  intro h
  have h1 := congrArg (fun g : alternatingGroup (Fin n) => (g : Equiv.Perm (Fin n)) a) h
  rw [mkAltCycle3_apply_a] at h1
  exact hab h1.symm

lemma mkAltCycle3_inv {n : ℕ} {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    (mkAltCycle3 a b c hab hbc hac)⁻¹ = mkAltCycle3 a c b hac hbc.symm hab := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; apply Equiv.ext; intro x
  change (mkAltCycle3 a b c hab hbc hac : Equiv.Perm (Fin n))
    ((mkAltCycle3 a c b hac hbc.symm hab : Equiv.Perm (Fin n)) x) = x
  by_cases hxa : x = a
  · subst hxa; rw [mkAltCycle3_apply_a, mkAltCycle3_apply_c]
  · by_cases hxb : x = b
    · subst hxb; rw [mkAltCycle3_apply_c, mkAltCycle3_apply_a]
    · by_cases hxc : x = c
      · subst hxc; rw [mkAltCycle3_apply_b, mkAltCycle3_apply_b]
      · rw [mkAltCycle3_apply_other hac hbc.symm hab hxa hxc hxb,
          mkAltCycle3_apply_other hab hbc hac hxa hxb hxc]

/-- The double transposition `(a b)(c d)` in `alternatingGroup (Fin n)`. -/
def mkAltDoubleSwap {n : ℕ} (a b c d : Fin n) (hab : a ≠ b) (hcd : c ≠ d) :
    alternatingGroup (Fin n) :=
  ⟨Equiv.swap a b * Equiv.swap c d, by
    simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]⟩

lemma exists_perm_map_two {n : ℕ} {a₁ a₂ b₁ b₂ : Fin n} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂) :
    ∃ σ : Equiv.Perm (Fin n), σ a₁ = b₁ ∧ σ a₂ = b₂ := by
  let σ₁ := Equiv.swap a₁ b₁
  have h1 : σ₁ a₁ = b₁ := Equiv.swap_apply_left a₁ b₁
  have h2ne : σ₁ a₂ ≠ b₁ := by
    intro heq; exact ha (σ₁.injective (h1.trans heq.symm))
  let σ₂ := Equiv.swap (σ₁ a₂) b₂ * σ₁
  refine ⟨σ₂, ?_, ?_⟩
  · change Equiv.swap (σ₁ a₂) b₂ (σ₁ a₁) = b₁
    rw [h1, Equiv.swap_apply_of_ne_of_ne h2ne.symm hb]
  · change Equiv.swap (σ₁ a₂) b₂ (σ₁ a₂) = b₂
    exact Equiv.swap_apply_left _ _

lemma exists_perm_map_three {n : ℕ} {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (hab₁ : a₁ ≠ b₁) (hbc₁ : b₁ ≠ c₁) (hac₁ : a₁ ≠ c₁)
    (hab₂ : a₂ ≠ b₂) (hbc₂ : b₂ ≠ c₂) (hac₂ : a₂ ≠ c₂) :
    ∃ σ : Equiv.Perm (Fin n), σ a₁ = a₂ ∧ σ b₁ = b₂ ∧ σ c₁ = c₂ := by
  obtain ⟨σ₁, ha, hb⟩ := exists_perm_map_two hab₁ hab₂
  have hcne_a : σ₁ c₁ ≠ a₂ := fun h => hac₁ (σ₁.injective (ha.trans h.symm))
  have hcne_b : σ₁ c₁ ≠ b₂ := fun h => hbc₁ (σ₁.injective (hb.trans h.symm))
  let σ₂ := Equiv.swap (σ₁ c₁) c₂ * σ₁
  refine ⟨σ₂, ?_, ?_, ?_⟩
  · change Equiv.swap (σ₁ c₁) c₂ (σ₁ a₁) = a₂
    rw [ha, Equiv.swap_apply_of_ne_of_ne hcne_a.symm hac₂]
  · change Equiv.swap (σ₁ c₁) c₂ (σ₁ b₁) = b₂
    rw [hb, Equiv.swap_apply_of_ne_of_ne hcne_b.symm hbc₂]
  · change Equiv.swap (σ₁ c₁) c₂ (σ₁ c₁) = c₂
    exact Equiv.swap_apply_left _ _

lemma exists_two_ne_two {n : ℕ} (hn : 4 ≤ n) (b₁ b₂ : Fin n) :
    ∃ x y : Fin n, x ≠ y ∧ x ≠ b₁ ∧ x ≠ b₂ ∧ y ≠ b₁ ∧ y ≠ b₂ := by
  let S : Finset (Fin n) := Finset.univ \ {b₁, b₂}
  have hcard : 2 ≤ S.card := by
    have h1 : S.card + (Finset.univ ∩ ({b₁, b₂} : Finset (Fin n))).card =
        (Finset.univ : Finset (Fin n)).card := Finset.card_sdiff_add_card_inter _ _
    have h2 : ({b₁, b₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    have h3 : (Finset.univ ∩ ({b₁, b₂} : Finset (Fin n))).card ≤ ({b₁, b₂} : Finset (Fin n)).card :=
      Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hx hy
  exact ⟨x, y, hxy, hx.1, hx.2, hy.1, hy.2⟩

lemma exists_two_ne_three {n : ℕ} (hn : 5 ≤ n) (b₁ b₂ b₃ : Fin n) :
    ∃ x y : Fin n, x ≠ y ∧ x ≠ b₁ ∧ x ≠ b₂ ∧ x ≠ b₃ ∧ y ≠ b₁ ∧ y ≠ b₂ ∧ y ≠ b₃ := by
  let S : Finset (Fin n) := Finset.univ \ {b₁, b₂, b₃}
  have hcard : 2 ≤ S.card := by
    have h1 : S.card + (Finset.univ ∩ ({b₁, b₂, b₃} : Finset (Fin n))).card =
        (Finset.univ : Finset (Fin n)).card := Finset.card_sdiff_add_card_inter _ _
    have h2 : ({b₁, b₂, b₃} : Finset (Fin n)).card ≤ 3 := by
      calc ({b₁, b₂, b₃} : Finset (Fin n)).card
          ≤ ({b₂, b₃} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
        _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
    have h3 : (Finset.univ ∩ ({b₁, b₂, b₃} : Finset (Fin n))).card ≤
        ({b₁, b₂, b₃} : Finset (Fin n)).card := Finset.card_le_card Finset.inter_subset_right
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  simp only [S, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hx hy
  exact ⟨x, y, hxy, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2⟩

/-- `alternatingGroup (Fin n)` acts 2-transitively on `Fin n` for `n ≥ 4`. -/
lemma isTwoTransitive_alt {n : ℕ} (hn : 4 ≤ n) :
    ∀ a₁ a₂ b₁ b₂ : Fin n, a₁ ≠ a₂ → b₁ ≠ b₂ →
      ∃ g : alternatingGroup (Fin n), g • a₁ = b₁ ∧ g • a₂ = b₂ := by
  intro a₁ a₂ b₁ b₂ ha hb
  obtain ⟨σ, h1, h2⟩ := exists_perm_map_two ha hb
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
  · exact ⟨⟨σ, hpos⟩, h1, h2⟩
  · obtain ⟨x, y, hxy, hxb₁, hxb₂, hyb₁, hyb₂⟩ := exists_two_ne_two hn b₁ b₂
    refine ⟨⟨Equiv.swap x y * σ, by
      simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hxy, hneg]⟩, ?_, ?_⟩
    · change Equiv.swap x y (σ a₁) = b₁
      rw [h1, Equiv.swap_apply_of_ne_of_ne hxb₁.symm hyb₁.symm]
    · change Equiv.swap x y (σ a₂) = b₂
      rw [h2, Equiv.swap_apply_of_ne_of_ne hxb₂.symm hyb₂.symm]

/-- Any two 3-cycles in `alternatingGroup (Fin n)` are conjugate for `n ≥ 5`. -/
lemma conj_mkAltCycle3 {n : ℕ} (hn : 5 ≤ n) {a₁ b₁ c₁ a₂ b₂ c₂ : Fin n}
    (hab₁ : a₁ ≠ b₁) (hbc₁ : b₁ ≠ c₁) (hac₁ : a₁ ≠ c₁)
    (hab₂ : a₂ ≠ b₂) (hbc₂ : b₂ ≠ c₂) (hac₂ : a₂ ≠ c₂) :
    ∃ g : alternatingGroup (Fin n),
      g * mkAltCycle3 a₁ b₁ c₁ hab₁ hbc₁ hac₁ * g⁻¹ =
        mkAltCycle3 a₂ b₂ c₂ hab₂ hbc₂ hac₂ := by
  obtain ⟨σ, ha, hb, hc⟩ := exists_perm_map_three hab₁ hbc₁ hac₁ hab₂ hbc₂ hac₂
  have hmk : ∃ g : alternatingGroup (Fin n),
      (g : Equiv.Perm (Fin n)) a₁ = a₂ ∧
      (g : Equiv.Perm (Fin n)) b₁ = b₂ ∧
      (g : Equiv.Perm (Fin n)) c₁ = c₂ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hpos | hneg
    · exact ⟨⟨σ, hpos⟩, ha, hb, hc⟩
    · obtain ⟨x, y, hxy, hxa, hxb, hxc, hya, hyb, hyc⟩ := exists_two_ne_three hn a₂ b₂ c₂
      refine ⟨⟨Equiv.swap x y * σ, by
        simp [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap hxy, hneg]⟩, ?_, ?_, ?_⟩
      · change Equiv.swap x y (σ a₁) = a₂
        rw [ha, Equiv.swap_apply_of_ne_of_ne hxa.symm hya.symm]
      · change Equiv.swap x y (σ b₁) = b₂
        rw [hb, Equiv.swap_apply_of_ne_of_ne hxb.symm hyb.symm]
      · change Equiv.swap x y (σ c₁) = c₂
        rw [hc, Equiv.swap_apply_of_ne_of_ne hxc.symm hyc.symm]
  rcases hmk with ⟨g, hga, hgb, hgc⟩
  refine ⟨g, ?_⟩
  apply Subtype.ext; apply Equiv.ext; intro x
  change (g : Equiv.Perm (Fin n)) ((mkAltCycle3 a₁ b₁ c₁ hab₁ hbc₁ hac₁ : Equiv.Perm (Fin n))
    ((g : Equiv.Perm (Fin n))⁻¹ x)) = (mkAltCycle3 a₂ b₂ c₂ hab₂ hbc₂ hac₂ : Equiv.Perm (Fin n)) x
  by_cases hxa : x = a₂
  · rw [hxa]
    have hinv : (g : Equiv.Perm (Fin n))⁻¹ a₂ = a₁ := by
      rw [← hga, Equiv.Perm.inv_def]; exact (g : Equiv.Perm (Fin n)).symm_apply_apply a₁
    rw [hinv, mkAltCycle3_apply_a, hgb, mkAltCycle3_apply_a]
  · by_cases hxb : x = b₂
    · rw [hxb]
      have hinv : (g : Equiv.Perm (Fin n))⁻¹ b₂ = b₁ := by
        rw [← hgb, Equiv.Perm.inv_def]; exact (g : Equiv.Perm (Fin n)).symm_apply_apply b₁
      rw [hinv, mkAltCycle3_apply_b, hgc, mkAltCycle3_apply_b]
    · by_cases hxc : x = c₂
      · rw [hxc]
        have hinv : (g : Equiv.Perm (Fin n))⁻¹ c₂ = c₁ := by
          rw [← hgc, Equiv.Perm.inv_def]; exact (g : Equiv.Perm (Fin n)).symm_apply_apply c₁
        rw [hinv, mkAltCycle3_apply_c, hga, mkAltCycle3_apply_c]
      · have h1 : (g : Equiv.Perm (Fin n))⁻¹ x ≠ a₁ := fun h => hxa (by
          have := congrArg (g : Equiv.Perm (Fin n)) h; simpa [hga] using this)
        have h2 : (g : Equiv.Perm (Fin n))⁻¹ x ≠ b₁ := fun h => hxb (by
          have := congrArg (g : Equiv.Perm (Fin n)) h; simpa [hgb] using this)
        have h3 : (g : Equiv.Perm (Fin n))⁻¹ x ≠ c₁ := fun h => hxc (by
          have := congrArg (g : Equiv.Perm (Fin n)) h; simpa [hgc] using this)
        rw [mkAltCycle3_apply_other hab₁ hbc₁ hac₁ h1 h2 h3,
          Equiv.Perm.inv_def, (g : Equiv.Perm (Fin n)).apply_symm_apply x,
          mkAltCycle3_apply_other hab₂ hbc₂ hac₂ hxa hxb hxc]

/-- `alternatingGroup (Fin n)` is simple for all `n ≥ 5`. -/
lemma alt_isSimple {n : ℕ} (hn : 5 ≤ n) : IsSimpleGroup (alternatingGroup (Fin n)) :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hn)

/-- Every nontrivial representation of `alternatingGroup (Fin n)` (`n ≥ 5`) is faithful. -/
lemma rep_faithful_of_nontrivial {n : ℕ} (hn : 5 ≤ n) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin n)) V) (hnontriv : ∃ g, ρ g ≠ 1) :
    ∀ g : alternatingGroup (Fin n), g ≠ 1 → ρ g ≠ 1 := by
  have hsimp := alt_isSimple hn
  rcases hsimp.eq_bot_or_eq_top_of_normal ρ.ker ρ.normal_ker with hbot | htop
  · intro g hg h1
    have hmem : g ∈ ρ.ker := h1
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hg hmem
  · exfalso
    rcases hnontriv with ⟨g, hg⟩
    have hmem : g ∈ ρ.ker := by rw [htop]; trivial
    exact hg hmem

end AltElements

section AltEmbeddings

/-- Extend a permutation of `Fin k` along an embedding `ι : Fin k ↪ Fin n`, fixing the complement. -/
noncomputable def permEmbOfEmb {k n : ℕ} (ι : Fin k ↪ Fin n) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin n) := by
  classical
  exact
    { toFun := fun x => if h : ∃ i : Fin k, ι i = x then ι (σ (Classical.choose h)) else x
      invFun := fun x => if h : ∃ i : Fin k, ι i = x then ι (σ⁻¹ (Classical.choose h)) else x
      left_inv := fun x => by
        by_cases h : ∃ i : Fin k, ι i = x
        · simp only [h, ↓reduceDIte]
          have h2 : ∃ j : Fin k, ι j = ι (σ (Classical.choose h)) := ⟨σ (Classical.choose h), rfl⟩
          simp only [h2, ↓reduceDIte]
          have hch : Classical.choose h2 = σ (Classical.choose h) := ι.injective (Classical.choose_spec h2)
          rw [hch, Equiv.Perm.inv_def, σ.symm_apply_apply, Classical.choose_spec h]
        · simp only [h, ↓reduceDIte]
      right_inv := fun x => by
        by_cases h : ∃ i : Fin k, ι i = x
        · simp only [h, ↓reduceDIte]
          have h2 : ∃ j : Fin k, ι j = ι (σ⁻¹ (Classical.choose h)) := ⟨σ⁻¹ (Classical.choose h), rfl⟩
          simp only [h2, ↓reduceDIte]
          have hch : Classical.choose h2 = σ⁻¹ (Classical.choose h) := ι.injective (Classical.choose_spec h2)
          rw [hch, Equiv.Perm.inv_def, σ.apply_symm_apply, Classical.choose_spec h]
        · simp only [h, ↓reduceDIte] }

lemma permEmbOfEmb_apply_mem {k n : ℕ} (ι : Fin k ↪ Fin n) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    permEmbOfEmb ι σ (ι i) = ι (σ i) := by
  classical
  have h : ∃ j : Fin k, ι j = ι i := ⟨i, rfl⟩
  simp only [permEmbOfEmb, Equiv.coe_fn_mk, h, ↓reduceDIte]
  have hch : Classical.choose h = i := ι.injective (Classical.choose_spec h)
  rw [hch]

lemma permEmbOfEmb_apply_not_mem {k n : ℕ} (ι : Fin k ↪ Fin n) (σ : Equiv.Perm (Fin k)) {x : Fin n}
    (hx : ∀ i : Fin k, ι i ≠ x) : permEmbOfEmb ι σ x = x := by
  classical
  have h : ¬ ∃ i : Fin k, ι i = x := by rintro ⟨i, hi⟩; exact hx i hi
  simp only [permEmbOfEmb, Equiv.coe_fn_mk, h, ↓reduceDIte]

lemma permEmbOfEmb_one {k n : ℕ} (ι : Fin k ↪ Fin n) : permEmbOfEmb ι 1 = 1 := by
  ext x
  by_cases h : ∃ i : Fin k, ι i = x
  · rcases h with ⟨i, rfl⟩; simp [permEmbOfEmb_apply_mem]
  · push Not at h; simp [permEmbOfEmb_apply_not_mem ι 1 h]

lemma permEmbOfEmb_mul {k n : ℕ} (ι : Fin k ↪ Fin n) (σ τ : Equiv.Perm (Fin k)) :
    permEmbOfEmb ι (σ * τ) = permEmbOfEmb ι σ * permEmbOfEmb ι τ := by
  ext x
  by_cases h : ∃ i : Fin k, ι i = x
  · rcases h with ⟨i, rfl⟩
    simp [Equiv.Perm.mul_apply, permEmbOfEmb_apply_mem]
  · push Not at h
    simp [Equiv.Perm.mul_apply, permEmbOfEmb_apply_not_mem ι _ h]

lemma permEmbOfEmb_swap {k n : ℕ} (ι : Fin k ↪ Fin n) (i j : Fin k) :
    permEmbOfEmb ι (Equiv.swap i j) = Equiv.swap (ι i) (ι j) := by
  ext x
  by_cases h : ∃ r : Fin k, ι r = x
  · rcases h with ⟨r, rfl⟩
    rw [permEmbOfEmb_apply_mem]
    by_cases hri : r = i
    · subst hri; simp
    · by_cases hrj : r = j
      · subst hrj; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hri hrj,
          Equiv.swap_apply_of_ne_of_ne (fun heq => hri (ι.injective heq))
            (fun heq => hrj (ι.injective heq))]
  · push Not at h
    rw [permEmbOfEmb_apply_not_mem ι _ h,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm (h i)) (Ne.symm (h j))]

lemma sign_permEmbOfEmb {k n : ℕ} (ι : Fin k ↪ Fin n) (σ : Equiv.Perm (Fin k)) :
    Equiv.Perm.sign (permEmbOfEmb ι σ) = Equiv.Perm.sign σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [permEmbOfEmb_one, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [permEmbOfEmb_mul, permEmbOfEmb_swap, map_mul, map_mul,
      Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap (fun h => hxy (ι.injective h)), ih]

/-- Embedding `alternatingGroup (Fin k) →* alternatingGroup (Fin n)` along `ι : Fin k ↪ Fin n`. -/
noncomputable def altEmbOfEmb {k n : ℕ} (ι : Fin k ↪ Fin n) :
    alternatingGroup (Fin k) →* alternatingGroup (Fin n) where
  toFun g := ⟨permEmbOfEmb ι g.1, by
    rw [Equiv.Perm.mem_alternatingGroup, sign_permEmbOfEmb]
    exact g.2⟩
  map_one' := Subtype.ext (permEmbOfEmb_one ι)
  map_mul' g₁ g₂ := Subtype.ext (permEmbOfEmb_mul ι g₁.1 g₂.1)

lemma altEmbOfEmb_injective {k n : ℕ} (ι : Fin k ↪ Fin n) :
    Function.Injective (altEmbOfEmb ι) := by
  intro g₁ g₂ h
  apply Subtype.ext; apply Equiv.ext; intro i
  have h1 := congrArg (fun g : alternatingGroup (Fin n) => (g : Equiv.Perm (Fin n)) (ι i)) h
  change permEmbOfEmb ι g₁.1 (ι i) = permEmbOfEmb ι g₂.1 (ι i) at h1
  rw [permEmbOfEmb_apply_mem, permEmbOfEmb_apply_mem] at h1
  exact ι.injective h1

lemma altEmbOfEmb_apply_mem {k n : ℕ} (ι : Fin k ↪ Fin n) (g : alternatingGroup (Fin k)) (i : Fin k) :
    (altEmbOfEmb ι g : Equiv.Perm (Fin n)) (ι i) = ι ((g : Equiv.Perm (Fin k)) i) :=
  permEmbOfEmb_apply_mem ι g.1 i

lemma altEmbOfEmb_apply_not_mem {k n : ℕ} (ι : Fin k ↪ Fin n) (g : alternatingGroup (Fin k))
    {x : Fin n} (hx : ∀ i : Fin k, ι i ≠ x) :
    (altEmbOfEmb ι g : Equiv.Perm (Fin n)) x = x :=
  permEmbOfEmb_apply_not_mem ι g.1 hx

lemma altEmbOfEmb_mkAltCycle3 {k n : ℕ} (ι : Fin k ↪ Fin n) {a b c : Fin k}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    altEmbOfEmb ι (mkAltCycle3 a b c hab hbc hac) =
      mkAltCycle3 (ι a) (ι b) (ι c) (fun h => hab (ι.injective h))
        (fun h => hbc (ι.injective h)) (fun h => hac (ι.injective h)) := by
  apply Subtype.ext
  change permEmbOfEmb ι (Equiv.swap a b * Equiv.swap b c) =
    Equiv.swap (ι a) (ι b) * Equiv.swap (ι b) (ι c)
  rw [permEmbOfEmb_mul, permEmbOfEmb_swap, permEmbOfEmb_swap]

lemma altEmbOfEmb_comm_of_disjoint {k₁ k₂ n : ℕ} (ι₁ : Fin k₁ ↪ Fin n) (ι₂ : Fin k₂ ↪ Fin n)
    (hdisj : ∀ i j, ι₁ i ≠ ι₂ j) (g₁ : alternatingGroup (Fin k₁)) (g₂ : alternatingGroup (Fin k₂)) :
    altEmbOfEmb ι₁ g₁ * altEmbOfEmb ι₂ g₂ = altEmbOfEmb ι₂ g₂ * altEmbOfEmb ι₁ g₁ := by
  apply Subtype.ext; apply Equiv.ext; intro x
  change (altEmbOfEmb ι₁ g₁ : Equiv.Perm (Fin n)) ((altEmbOfEmb ι₂ g₂ : Equiv.Perm (Fin n)) x) =
    (altEmbOfEmb ι₂ g₂ : Equiv.Perm (Fin n)) ((altEmbOfEmb ι₁ g₁ : Equiv.Perm (Fin n)) x)
  by_cases h1 : ∃ i : Fin k₁, ι₁ i = x
  · rcases h1 with ⟨i, rfl⟩
    rw [altEmbOfEmb_apply_not_mem ι₂ g₂ (fun j => (hdisj i j).symm),
      altEmbOfEmb_apply_mem ι₁,
      altEmbOfEmb_apply_not_mem ι₂ g₂ (fun j => (hdisj _ j).symm)]
  · by_cases h2 : ∃ j : Fin k₂, ι₂ j = x
    · rcases h2 with ⟨j, rfl⟩
      rw [altEmbOfEmb_apply_mem ι₂,
        altEmbOfEmb_apply_not_mem ι₁ g₁ (fun i => hdisj i _),
        altEmbOfEmb_apply_not_mem ι₁ g₁ (fun i => hdisj i j),
        altEmbOfEmb_apply_mem ι₂]
    · push Not at h1 h2
      rw [altEmbOfEmb_apply_not_mem ι₂ g₂ h2, altEmbOfEmb_apply_not_mem ι₁ g₁ h1,
        altEmbOfEmb_apply_not_mem ι₂ g₂ h2]

/-- Standard embedding `A_n →* A_{n+1}` fixing `Fin.last n`. -/
noncomputable def altEmb (n : ℕ) : alternatingGroup (Fin n) →* alternatingGroup (Fin (n + 1)) :=
  altEmbOfEmb Fin.castSuccEmb

lemma altEmb_fixes_last {n : ℕ} (g : alternatingGroup (Fin n)) :
    (altEmb n g : Equiv.Perm (Fin (n + 1))) (Fin.last n) = Fin.last n :=
  altEmbOfEmb_apply_not_mem Fin.castSuccEmb g (fun i => Fin.castSucc_ne_last i)

lemma mem_range_altEmb_iff {n : ℕ} (g : alternatingGroup (Fin (n + 1))) :
    g ∈ (altEmb n).range ↔ (g : Equiv.Perm (Fin (n + 1))) (Fin.last n) = Fin.last n := by
  constructor
  · rintro ⟨h, rfl⟩; exact altEmb_fixes_last h
  · intro hfix
    have hlt : ∀ i : Fin n, ((g : Equiv.Perm (Fin (n + 1))) i.castSucc : ℕ) < n := by
      intro i
      have hne : (g : Equiv.Perm (Fin (n + 1))) i.castSucc ≠ Fin.last n := by
        intro heq
        have := (g : Equiv.Perm (Fin (n + 1))).injective (heq.trans hfix.symm)
        exact Fin.castSucc_ne_last i this
      have hle : ((g : Equiv.Perm (Fin (n + 1))) i.castSucc : ℕ) < n + 1 :=
        ((g : Equiv.Perm (Fin (n + 1))) i.castSucc).isLt
      have hneN : ((g : Equiv.Perm (Fin (n + 1))) i.castSucc : ℕ) ≠ n :=
        fun h => hne (Fin.ext h)
      omega
    have hfix_inv : (g : Equiv.Perm (Fin (n + 1)))⁻¹ (Fin.last n) = Fin.last n := by
      have := congrArg (fun x => (g : Equiv.Perm (Fin (n + 1)))⁻¹ x) hfix
      simpa using this.symm
    have hlt_inv : ∀ i : Fin n, ((g : Equiv.Perm (Fin (n + 1)))⁻¹ i.castSucc : ℕ) < n := by
      intro i
      have hne : (g : Equiv.Perm (Fin (n + 1)))⁻¹ i.castSucc ≠ Fin.last n := by
        intro heq
        have := (g : Equiv.Perm (Fin (n + 1)))⁻¹.injective (heq.trans hfix_inv.symm)
        exact Fin.castSucc_ne_last i this
      have hle : ((g : Equiv.Perm (Fin (n + 1)))⁻¹ i.castSucc : ℕ) < n + 1 :=
        ((g : Equiv.Perm (Fin (n + 1)))⁻¹ i.castSucc).isLt
      have hneN : ((g : Equiv.Perm (Fin (n + 1)))⁻¹ i.castSucc : ℕ) ≠ n :=
        fun h => hne (Fin.ext h)
      omega
    let σ : Equiv.Perm (Fin n) :=
      { toFun := fun i => ⟨((g : Equiv.Perm (Fin (n + 1))) i.castSucc : ℕ), hlt i⟩
        invFun := fun i => ⟨((g : Equiv.Perm (Fin (n + 1)))⁻¹ i.castSucc : ℕ), hlt_inv i⟩
        left_inv := fun i => by
          apply Fin.ext
          change (((g : Equiv.Perm (Fin (n + 1)))⁻¹ ((g : Equiv.Perm (Fin (n + 1))) i.castSucc)) : ℕ) = i
          simp
        right_inv := fun i => by
          apply Fin.ext
          change (((g : Equiv.Perm (Fin (n + 1))) ((g : Equiv.Perm (Fin (n + 1)))⁻¹ i.castSucc)) : ℕ) = i
          simp }
    have hperm : permEmbOfEmb Fin.castSuccEmb σ = g.1 := by
      apply Equiv.ext; intro x
      refine Fin.lastCases ?_ ?_ x
      · rw [permEmbOfEmb_apply_not_mem Fin.castSuccEmb σ (fun i => Fin.castSucc_ne_last i), hfix]
      · intro i
        change permEmbOfEmb Fin.castSuccEmb σ (Fin.castSuccEmb i) = _
        rw [permEmbOfEmb_apply_mem]
        apply Fin.ext; rfl
    have hsign : Equiv.Perm.sign σ = 1 := by
      rw [← sign_permEmbOfEmb Fin.castSuccEmb σ, hperm]
      exact g.2
    exact ⟨⟨σ, hsign⟩, Subtype.ext hperm⟩

end AltEmbeddings

section ThreeCycleMultiplicity

/-- Primitive cube root of unity `ω3 = exp(2πi/3)`. -/
noncomputable def ω3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

lemma ω3_pow_three : ω3 ^ 3 = 1 := by
  simp only [ω3, ← Complex.exp_nat_mul]
  have : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [this, Complex.exp_two_pi_mul_I]

lemma ω3_ne_one : ω3 ≠ 1 := by
  intro h
  rw [ω3, Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hIm := congrArg Complex.im hk
  have hL : Complex.im (2 * Real.pi * Complex.I / 3) = 2 * Real.pi / 3 := by
    have : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; simp
  have hR : Complex.im ((k : ℂ) * (2 * Real.pi * Complex.I)) = (k : ℝ) * (2 * Real.pi) := by
    have : (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]; simp
  rw [hL, hR] at hIm
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk3 : (3 : ℝ) * (k : ℝ) = 1 := by nlinarith
  have hkZ : (3 : ℤ) * k = 1 := by exact_mod_cast hk3
  omega

lemma one_add_ω3_add_ω3_sq : 1 + ω3 + ω3 ^ 2 = 0 := by
  have hfac : (ω3 - 1) * (1 + ω3 + ω3 ^ 2) = 0 := by
    have : (ω3 - 1) * (1 + ω3 + ω3 ^ 2) = ω3 ^ 3 - 1 := by ring
    rw [this, ω3_pow_three, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ω3_ne_one)

/-- Multiplicity of eigenvalue `ω3` of `ρ c`. -/
noncomputable def m3Of {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (c : G) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (ρ c - ω3 • LinearMap.id))

/-- If `c^3 = 1` and `s * c * s⁻¹ = c⁻¹`, then the `ω3` and `ω3^2` eigenspaces have equal
    dimension `m = m3Of ρ c`, `finrank V = dim(ker(ρ c - 1)) + 2 * m`, `tr(ρ c) = dim V - 3 * m`,
    and `m = 0 ↔ ρ c = 1`. -/
lemma m3Of_decomp {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (c : G) (hc3 : c ^ 3 = 1) (hconj : ∃ s : G, s * c * s⁻¹ = c⁻¹) :
    Module.finrank ℂ (LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id)) = m3Of ρ c ∧
    Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) + 2 * m3Of ρ c = Module.finrank ℂ V ∧
    LinearMap.trace ℂ V (ρ c) = (Module.finrank ℂ V : ℂ) - 3 * (m3Of ρ c : ℂ) ∧
    (m3Of ρ c = 0 ↔ ρ c = 1) := by
  have hT3 : (ρ c) ^ 3 = 1 := by rw [← map_pow, hc3, map_one]
  have hdec := trace_pow_eq_one_decomp (ρ c) (by norm_num : 0 < 3) hT3
  dsimp only at hdec
  have hζ : Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) = ω3 := by
    simp [ω3]
  have hker_congr : ∀ {A B : V →ₗ[ℂ] V}, A = B →
      Module.finrank ℂ (LinearMap.ker A) = Module.finrank ℂ (LinearMap.ker B) := by
    intro A B h; subst h; rfl
  have hk0 : Module.finrank ℂ (LinearMap.ker (ρ c - Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) ^ 0 • LinearMap.id)) =
      Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) :=
    hker_congr (by rw [pow_zero, one_smul])
  have hk1 : Module.finrank ℂ (LinearMap.ker (ρ c - Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) ^ 1 • LinearMap.id)) =
      m3Of ρ c :=
    hker_congr (by rw [hζ, pow_one])
  have hk2 : Module.finrank ℂ (LinearMap.ker (ρ c - Complex.exp (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) ^ 2 • LinearMap.id)) =
      Module.finrank ℂ (LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id)) :=
    hker_congr (by rw [hζ])
  have hdec1 := hdec.1
  have hdec2 := hdec.2.1
  rw [Fin.sum_univ_three] at hdec1 hdec2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hdec1 hdec2
  have hdim_sum : Module.finrank ℂ V =
      Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) +
      m3Of ρ c +
      Module.finrank ℂ (LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id)) := by
    rw [hdec1, hk0, hk1, hk2]
  have htr_sum : LinearMap.trace ℂ V (ρ c) =
      (Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) : ℂ) +
      (m3Of ρ c : ℂ) * ω3 +
      (Module.finrank ℂ (LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id)) : ℂ) * ω3 ^ 2 := by
    rw [hdec2, hk0, hk1, hk2, hζ, pow_zero, pow_one, mul_one]
  -- `s` intertwines `ker(ρ c - ω3)` and `ker(ρ c - ω3^2)`
  rcases hconj with ⟨s, hs⟩
  have hcs_inv : c⁻¹ = c ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', hc3]
  have hsc : s * c = c ^ 2 * s := by
    rw [← hcs_inv, ← hs]; group
  have hs_map : ∀ v : V, v ∈ LinearMap.ker (ρ c - ω3 • LinearMap.id) →
      ρ s v ∈ LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    have hsc' : c * s = s * c ^ 2 := by
      have h1 : s⁻¹ * (s * c) * s⁻¹ = s⁻¹ * (c ^ 2 * s) * s⁻¹ := congrArg (fun x => s⁻¹ * x * s⁻¹) hsc
      have h2 : c * s⁻¹ = s⁻¹ * c ^ 2 := by simpa [mul_assoc] using h1
      have h3 : (s * c ^ 2) = c * s := by
        have := congrArg (fun x => s * x * s) h2
        -- Instead directly from `s * c * s⁻¹ = c⁻¹`: `c⁻¹ * s = s * c` → `c * s = s * c⁻¹ = s * c^2`
        have h4 : c⁻¹ * s = s * c := by
          have := congrArg (fun x => x * s) hs
          simpa [mul_assoc] using this.symm
        have h5 : c * (c⁻¹ * s) = c * (s * c) := congrArg (c * ·) h4
        have h6 : s = c * s * c := by simpa [mul_assoc] using h5
        calc s * c ^ 2 = (c * s * c) * c ^ 2 := by rw [← h6]
          _ = c * s * c ^ 3 := by group
          _ = c * s := by rw [hc3, mul_one]
      exact h3.symm
    calc ρ c (ρ s v) = ρ (c * s) v := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (s * c ^ 2) v := by rw [hsc']
      _ = ρ s (ρ c (ρ c v)) := by rw [map_mul, sq, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      _ = ρ s (ρ c (ω3 • v)) := by rw [hv]
      _ = ρ s ((ω3 ^ 2) • v) := by rw [map_smul, hv, smul_smul, sq]
      _ = (ω3 ^ 2) • ρ s v := map_smul _ _ _
  have hsinv_map : ∀ v : V, v ∈ LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id) →
      ρ s⁻¹ v ∈ LinearMap.ker (ρ c - ω3 • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    have hcs : c * s⁻¹ = s⁻¹ * c ^ 2 := by
      calc c * s⁻¹ = s⁻¹ * (s * c * s⁻¹) := by group
        _ = s⁻¹ * c⁻¹ := by rw [hs]
        _ = s⁻¹ * c ^ 2 := by rw [hcs_inv]
    calc ρ c (ρ s⁻¹ v) = ρ (c * s⁻¹) v := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (s⁻¹ * c ^ 2) v := by rw [hcs]
      _ = ρ s⁻¹ (ρ c (ρ c v)) := by rw [map_mul, sq, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      _ = ρ s⁻¹ ((ω3 ^ 2 * ω3 ^ 2) • v) := by rw [hv, map_smul, hv, smul_smul]
      _ = ρ s⁻¹ (ω3 • v) := by
          have : ω3 ^ 2 * ω3 ^ 2 = ω3 := by
            calc ω3 ^ 2 * ω3 ^ 2 = ω3 ^ 3 * ω3 := by ring
              _ = ω3 := by rw [ω3_pow_three, one_mul]
          rw [this]
      _ = ω3 • ρ s⁻¹ v := map_smul _ _ _
  let eEig : LinearMap.ker (ρ c - ω3 • LinearMap.id) ≃ₗ[ℂ]
      LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id) :=
    { toFun := fun v => ⟨ρ s v.1, hs_map v.1 v.2⟩
      map_add' := fun u v => Subtype.ext (map_add _ _ _)
      map_smul' := fun r v => Subtype.ext (map_smul _ _ _)
      invFun := fun v => ⟨ρ s⁻¹ v.1, hsinv_map v.1 v.2⟩
      left_inv := fun v => by
        apply Subtype.ext
        change ρ s⁻¹ (ρ s v.1) = v.1
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      right_inv := fun v => by
        apply Subtype.ext
        change ρ s (ρ s⁻¹ v.1) = v.1
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] }
  have heq_m : Module.finrank ℂ (LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id)) = m3Of ρ c :=
    (LinearEquiv.finrank_eq eEig).symm
  have hdim_eq : Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) + 2 * m3Of ρ c =
      Module.finrank ℂ V := by
    rw [heq_m] at hdim_sum; omega
  have htr_eq : LinearMap.trace ℂ V (ρ c) = (Module.finrank ℂ V : ℂ) - 3 * (m3Of ρ c : ℂ) := by
    rw [htr_sum, heq_m]
    have hdimC : (Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) : ℂ) =
        (Module.finrank ℂ V : ℂ) - 2 * (m3Of ρ c : ℂ) := by
      have : (Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) : ℂ) + 2 * (m3Of ρ c : ℂ) =
          (Module.finrank ℂ V : ℂ) := by exact_mod_cast hdim_eq
      linear_combination this
    rw [hdimC]
    linear_combination (m3Of ρ c : ℂ) * one_add_ω3_add_ω3_sq
  have hzero_iff : m3Of ρ c = 0 ↔ ρ c = 1 := by
    constructor
    · intro hm0
      have hker_dim : Module.finrank ℂ (LinearMap.ker (ρ c - LinearMap.id)) = Module.finrank ℂ V := by
        omega
      have htop : LinearMap.ker (ρ c - LinearMap.id) = ⊤ :=
        Submodule.eq_top_of_finrank_eq hker_dim
      ext v
      have hv : v ∈ LinearMap.ker (ρ c - LinearMap.id) := by rw [htop]; trivial
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv
      exact hv
    · intro h1
      have hker_bot : LinearMap.ker (ρ c - ω3 • LinearMap.id) = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, h1, Module.End.one_apply,
          LinearMap.smul_apply, LinearMap.id_apply] at hv
        have hsub : (1 - ω3) • v = 0 := by rw [sub_smul, one_smul]; exact hv
        exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ω3_ne_one.symm)
      simp [m3Of, hker_bot]
  exact ⟨heq_m, hdim_eq, htr_eq, hzero_iff⟩

lemma m3Of_eq_of_conj {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {c₁ c₂ s : G} (hs : s * c₁ * s⁻¹ = c₂) :
    m3Of ρ c₁ = m3Of ρ c₂ := by
  have hmap1 : ∀ v : V, v ∈ LinearMap.ker (ρ c₁ - ω3 • LinearMap.id) →
      ρ s v ∈ LinearMap.ker (ρ c₂ - ω3 • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    have hmul : c₂ * s = s * c₁ := by rw [← hs]; group
    calc ρ c₂ (ρ s v) = ρ (c₂ * s) v := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (s * c₁) v := by rw [hmul]
      _ = ρ s (ρ c₁ v) := by rw [map_mul, Module.End.mul_apply]
      _ = ω3 • ρ s v := by rw [hv, map_smul]
  have hmap2 : ∀ v : V, v ∈ LinearMap.ker (ρ c₂ - ω3 • LinearMap.id) →
      ρ s⁻¹ v ∈ LinearMap.ker (ρ c₁ - ω3 • LinearMap.id) := by
    intro v hv
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hv ⊢
    have hmul : c₁ * s⁻¹ = s⁻¹ * c₂ := by rw [← hs]; group
    calc ρ c₁ (ρ s⁻¹ v) = ρ (c₁ * s⁻¹) v := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (s⁻¹ * c₂) v := by rw [hmul]
      _ = ρ s⁻¹ (ρ c₂ v) := by rw [map_mul, Module.End.mul_apply]
      _ = ω3 • ρ s⁻¹ v := by rw [hv, map_smul]
  let e : LinearMap.ker (ρ c₁ - ω3 • LinearMap.id) ≃ₗ[ℂ]
      LinearMap.ker (ρ c₂ - ω3 • LinearMap.id) :=
    { toFun := fun v => ⟨ρ s v.1, hmap1 v.1 v.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
      invFun := fun v => ⟨ρ s⁻¹ v.1, hmap2 v.1 v.2⟩
      left_inv := fun v => Subtype.ext (by
        change ρ s⁻¹ (ρ s v.1) = v.1
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])
      right_inv := fun v => Subtype.ext (by
        change ρ s (ρ s⁻¹ v.1) = v.1
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]) }
  exact LinearEquiv.finrank_eq e

lemma m3Of_add_of_isCompl {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (c : G)
    (W W' : Submodule ℂ V) (hcompl : IsCompl W W')
    (hW : ∀ (g : G) (v : V), v ∈ W → ρ g v ∈ W)
    (hW' : ∀ (g : G) (v : V), v ∈ W' → ρ g v ∈ W') :
    m3Of (subRep ρ W hW) c + m3Of (subRep ρ W' hW') c = m3Of ρ c := by
  let e := Submodule.prodEquivOfIsCompl W W' hcompl
  let K1 := LinearMap.ker (subRep ρ W hW c - ω3 • LinearMap.id)
  let K2 := LinearMap.ker (subRep ρ W' hW' c - ω3 • LinearMap.id)
  let K := LinearMap.ker (ρ c - ω3 • LinearMap.id)
  let Φ : (K1 × K2) ≃ₗ[ℂ] K :=
    { toFun := fun p => ⟨(p.1.1 : V) + (p.2.1 : V), by
        have h1 : ρ c p.1.1 = ω3 • (p.1.1 : V) := by
          have := p.1.2
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero] at this
          exact congrArg Subtype.val this
        have h2 : ρ c p.2.1 = ω3 • (p.2.1 : V) := by
          have := p.2.2
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero] at this
          exact congrArg Subtype.val this
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          map_add, h1, h2, smul_add, sub_self]⟩
      map_add' := fun p q => Subtype.ext (by
        change ((p.1.1 : V) + (q.1.1 : V)) + ((p.2.1 : V) + (q.2.1 : V)) =
          ((p.1.1 : V) + (p.2.1 : V)) + ((q.1.1 : V) + (q.2.1 : V))
        abel)
      map_smul' := fun r p => Subtype.ext (by
        change r • (p.1.1 : V) + r • (p.2.1 : V) = r • ((p.1.1 : V) + (p.2.1 : V))
        rw [smul_add])
      invFun := fun v =>
        let p := e.symm v.1
        have hp : (p.1 : V) + (p.2 : V) = v.1 := e.apply_symm_apply v.1
        have hv : ρ c v.1 = ω3 • v.1 := by
          have := v.2
          rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero] at this
        have hdiff : (ρ c p.1 - ω3 • (p.1 : V)) + (ρ c p.2 - ω3 • (p.2 : V)) = 0 := by
          calc (ρ c p.1 - ω3 • (p.1 : V)) + (ρ c p.2 - ω3 • (p.2 : V))
              = ρ c ((p.1 : V) + (p.2 : V)) - ω3 • ((p.1 : V) + (p.2 : V)) := by
                  rw [map_add, smul_add]; abel
            _ = ρ c v.1 - ω3 • v.1 := by rw [hp]
            _ = 0 := by rw [hv, sub_self]
        have h1mem : ρ c p.1 - ω3 • (p.1 : V) ∈ W :=
          W.sub_mem (hW c p.1 p.1.2) (W.smul_mem ω3 p.1.2)
        have h2mem : ρ c p.2 - ω3 • (p.2 : V) ∈ W' :=
          W'.sub_mem (hW' c p.2 p.2.2) (W'.smul_mem ω3 p.2.2)
        have h1eq : ρ c p.1 - ω3 • (p.1 : V) = 0 := by
          have hmem' : ρ c p.1 - ω3 • (p.1 : V) ∈ W' := by
            have : ρ c p.1 - ω3 • (p.1 : V) = -(ρ c p.2 - ω3 • (p.2 : V)) :=
              eq_neg_of_add_eq_zero_left hdiff
            rw [this]; exact W'.neg_mem h2mem
          exact Submodule.disjoint_def.mp hcompl.disjoint _ h1mem hmem'
        have h2eq : ρ c p.2 - ω3 • (p.2 : V) = 0 := by
          rw [h1eq, zero_add] at hdiff; exact hdiff
        (⟨p.1, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
            exact Subtype.ext h1eq⟩,
         ⟨p.2, by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
            exact Subtype.ext h2eq⟩)
      left_inv := fun p => by
        apply Prod.ext <;> apply Subtype.ext <;> apply Subtype.ext
        · have heq : e.symm ((p.1.1 : V) + (p.2.1 : V)) = (p.1.1, p.2.1) := by
            apply e.injective; simp [e]
          exact congrArg (fun q : W × W' => (q.1 : V)) heq
        · have heq : e.symm ((p.1.1 : V) + (p.2.1 : V)) = (p.1.1, p.2.1) := by
            apply e.injective; simp [e]
          exact congrArg (fun q : W × W' => (q.2 : V)) heq
      right_inv := fun v => by
        apply Subtype.ext
        have := e.apply_symm_apply v.1
        simpa [e] using this }
  have hfr := LinearEquiv.finrank_eq Φ
  rw [Module.finrank_prod] at hfr
  exact hfr

end ThreeCycleMultiplicity

section ConjClassSize

open Classical in
/-- Orbit-stabilizer for conjugacy classes in a finite group. -/
lemma card_conjClass_mul_centralizer {G : Type*} [Group G] [Fintype G] (g : G) :
    (Finset.univ.filter (fun x : G => ∃ h : G, h * g * h⁻¹ = x)).card *
      (Finset.univ.filter (fun h : G => h * g * h⁻¹ = g)).card = Fintype.card G := by
  let C := Finset.univ.filter (fun x : G => ∃ h : G, h * g * h⁻¹ = x)
  let Z := Finset.univ.filter (fun h : G => h * g * h⁻¹ = g)
  have hmaps : ∀ h ∈ (Finset.univ : Finset G), h * g * h⁻¹ ∈ C := fun h _ =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, rfl⟩⟩
  have hsum : ∑ x ∈ C, (Finset.univ.filter (fun h : G => h * g * h⁻¹ = x)).card =
      Fintype.card G := by
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    simpa using h.symm
  have hconst : ∀ x ∈ C, (Finset.univ.filter (fun h : G => h * g * h⁻¹ = x)).card = Z.card := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨h₀, rfl⟩
    refine Finset.card_bij (fun h _ => h₀⁻¹ * h) ?_ ?_ ?_
    · intro h hh
      have heq : h * g * h⁻¹ = h₀ * g * h₀⁻¹ := (Finset.mem_filter.mp hh).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      calc (h₀⁻¹ * h) * g * (h₀⁻¹ * h)⁻¹ = h₀⁻¹ * (h * g * h⁻¹) * h₀ := by group
        _ = h₀⁻¹ * (h₀ * g * h₀⁻¹) * h₀ := by rw [heq]
        _ = g := by group
    · intro h₁ _ h₂ _ heq; exact mul_left_cancel heq
    · intro z hz
      have hzeq : z * g * z⁻¹ = g := (Finset.mem_filter.mp hz).2
      refine ⟨h₀ * z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      calc (h₀ * z) * g * (h₀ * z)⁻¹ = h₀ * (z * g * z⁻¹) * h₀⁻¹ := by group
        _ = h₀ * g * h₀⁻¹ := by rw [hzeq]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hsum
  exact hsum

end ConjClassSize

end MO232254

namespace MO232254
open scoped BigOperators
open OMA.S_mo_232254

section WeightConjugation

/-- If `s ∈ G` normalizes `ι : A →* G` via `s * ι a * s⁻¹ = ι (φ a)`, then `ρ s` maps
    the `χ`-weight space of `A` isomorphically onto the `χ ∘ φ⁻¹`-weight space. -/
lemma weightSpace_ne_bot_of_conj {G A V : Type*} [Group G] [CommGroup A]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (ι : A →* G)
    (s : G) (φ : A ≃* A) (hconj : ∀ a : A, s * ι a * s⁻¹ = ι (φ a))
    (χ : A →* ℂ) (hne : weightSpace (ρ.comp ι) χ ≠ ⊥) :
    weightSpace (ρ.comp ι) (χ.comp φ.symm.toMonoidHom) ≠ ⊥ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  intro hbot
  have hmem : ρ s v ∈ weightSpace (ρ.comp ι) (χ.comp φ.symm.toMonoidHom) := by
    intro a
    have hcomm : ι a * s = s * ι (φ.symm a) := by
      have h1 := hconj (φ.symm a)
      rw [φ.apply_symm_apply] at h1
      calc ι a * s = (s * ι (φ.symm a) * s⁻¹) * s := by rw [h1]
        _ = s * ι (φ.symm a) := by group
    change ρ (ι a) (ρ s v) = χ (φ.symm a) • ρ s v
    calc ρ (ι a) (ρ s v) = ρ (ι a * s) v := by rw [← Module.End.mul_apply, ← map_mul]
      _ = ρ (s * ι (φ.symm a)) v := by rw [hcomm]
      _ = ρ s (ρ (ι (φ.symm a)) v) := by rw [map_mul, Module.End.mul_apply]
      _ = ρ s (χ (φ.symm a) • v) := by
          have hva : ρ (ι (φ.symm a)) v = χ (φ.symm a) • v := hv (φ.symm a)
          rw [hva]
      _ = χ (φ.symm a) • ρ s v := map_smul _ _ _
  rw [hbot, Submodule.mem_bot] at hmem
  have hv' : v = 0 := by
    have h1 := congrArg (ρ s⁻¹) hmem
    rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
      Module.End.one_apply] at h1
    exact h1
  exact hv0 hv'

private lemma one_le_finrank_of_ne_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {W : Submodule ℂ V} (hW : W ≠ ⊥) :
    1 ≤ Module.finrank ℂ W := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have : Nontrivial W := ⟨⟨⟨v, hv⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos_iff.mpr this

open Classical in
private noncomputable def conjClassFinset {G : Type*} [Group G] [Fintype G] (g : G) : Finset G :=
  Finset.univ.filter (fun x : G => ∃ h : G, h * g * h⁻¹ = x)

open Classical in
private noncomputable def centFinset {G : Type*} [Group G] [Fintype G] (g : G) : Finset G :=
  Finset.univ.filter (fun h : G => h * g * h⁻¹ = g)

private lemma mem_conjClassFinset {G : Type*} [Group G] [Fintype G] {g x : G} :
    x ∈ conjClassFinset g ↔ ∃ h : G, h * g * h⁻¹ = x := by
  classical simp [conjClassFinset]

private lemma mem_centFinset {G : Type*} [Group G] [Fintype G] {g h : G} :
    h ∈ centFinset g ↔ h * g * h⁻¹ = g := by
  classical simp [centFinset]

private lemma card_conjClassFinset_mul_cent {G : Type*} [Group G] [Fintype G] (g : G) :
    (conjClassFinset g).card * (centFinset g).card = Fintype.card G :=
  card_conjClass_mul_centralizer g

end WeightConjugation

section Alt5MinDeg

private abbrev V4Type := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)

private def v4D1 : alternatingGroup (Fin 5) :=
  mkAltDoubleSwap 0 1 2 3 (by decide) (by decide)

private def v4D2 : alternatingGroup (Fin 5) :=
  mkAltDoubleSwap 0 2 1 3 (by decide) (by decide)

private def v4Hom : V4Type →* alternatingGroup (Fin 5) where
  toFun p :=
    (if Multiplicative.toAdd p.1 = 0 then 1 else v4D1) *
    (if Multiplicative.toAdd p.2 = 0 then 1 else v4D2)
  map_one' := by decide
  map_mul' a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    revert a1 a2 b1 b2; decide

private def v4Aut : V4Type ≃* V4Type where
  toFun p := (Multiplicative.ofAdd (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2), p.1)
  invFun p := (p.2, Multiplicative.ofAdd (Multiplicative.toAdd p.1 + Multiplicative.toAdd p.2))
  left_inv p := by rcases p with ⟨a, b⟩; revert a b; decide
  right_inv p := by rcases p with ⟨a, b⟩; revert a b; decide
  map_mul' a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    revert a1 a2 b1 b2; decide

private def c012_5 : alternatingGroup (Fin 5) :=
  mkAltCycle3 0 1 2 (by decide) (by decide) (by decide)

private lemma v4_conj : ∀ a : V4Type, c012_5 * v4Hom a * c012_5⁻¹ = v4Hom (v4Aut a) := by
  rintro ⟨a, b⟩; revert a b; decide

/-- Every nontrivial finite-dimensional complex representation of `A_5` has dimension at least `3`. -/
theorem alt5_min_deg {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 5)) V) (hnontriv : ∃ g, ρ g ≠ 1) :
    3 ≤ Module.finrank ℂ V := by
  classical
  have hfaith := rep_faithful_of_nontrivial (by norm_num) ρ hnontriv
  have hV4_nt : ∃ a : V4Type, (ρ.comp v4Hom) a ≠ 1 := by
    refine ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), ?_⟩
    exact hfaith _ (by decide)
  obtain ⟨χ, hχne, hχw⟩ := exists_nontrivial_weightSpace (ρ.comp v4Hom) hV4_nt
  let χ₁ : V4Type →* ℂ := χ.comp v4Aut.symm.toMonoidHom
  let χ₂ : V4Type →* ℂ := χ₁.comp v4Aut.symm.toMonoidHom
  have hχ₁w : weightSpace (ρ.comp v4Hom) χ₁ ≠ ⊥ :=
    weightSpace_ne_bot_of_conj ρ v4Hom c012_5 v4Aut v4_conj χ hχw
  have hχ₂w : weightSpace (ρ.comp v4Hom) χ₂ ≠ ⊥ :=
    weightSpace_ne_bot_of_conj ρ v4Hom c012_5 v4Aut v4_conj χ₁ hχ₁w
  let e1 : V4Type := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
  let e2 : V4Type := (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
  have he12 : e1 * e2 = (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by decide
  have hpair_ne : χ e1 ≠ 1 ∨ χ e2 ≠ 1 := by
    by_contra hall; push Not at hall
    apply hχne; apply MonoidHom.ext; rintro ⟨a, b⟩
    have ha : a = Multiplicative.ofAdd 0 ∨ a = Multiplicative.ofAdd 1 := by
      revert a; decide
    have hb : b = Multiplicative.ofAdd 0 ∨ b = Multiplicative.ofAdd 1 := by
      revert b; decide
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact map_one χ
    · exact hall.2
    · exact hall.1
    · rw [← he12, map_mul, hall.1, hall.2, mul_one]; rfl
  have hχ1_e1 : χ₁ e1 = χ e2 := by
    change χ (v4Aut.symm e1) = χ e2; congr 1
  have hχ1_e2 : χ₁ e2 = χ e1 * χ e2 := by
    change χ (v4Aut.symm e2) = χ e1 * χ e2
    rw [show v4Aut.symm e2 = e1 * e2 by decide, map_mul]
  have hχ2_e1 : χ₂ e1 = χ e1 * χ e2 := by
    change χ₁ (v4Aut.symm e1) = χ e1 * χ e2
    rw [show v4Aut.symm e1 = e2 by decide, hχ1_e2]
  have hχ2_e2 : χ₂ e2 = χ e1 := by
    change χ₁ (v4Aut.symm e2) = χ e1
    have h1 : v4Aut.symm (v4Aut.symm e2) = e1 := by decide
    change χ (v4Aut.symm (v4Aut.symm e2)) = χ e1
    rw [h1]
  have hne01 : χ ≠ χ₁ := by
    intro h
    have h1 : χ e1 = χ e2 := by rw [← hχ1_e1, ← h]
    have h2 : χ e2 = χ e1 * χ e2 := by rw [← hχ1_e2, ← h]
    have h2ne : χ e2 ≠ 0 := by
      intro h0; have : χ (e2 * e2) = 0 := by rw [map_mul, h0, mul_zero]
      rw [show e2 * e2 = 1 by decide, map_one] at this; exact one_ne_zero this
    have hx1 : χ e1 = 1 := mul_right_cancel₀ h2ne (by rw [one_mul, ← h2])
    rcases hpair_ne with h' | h'
    · exact h' hx1
    · exact h' (h1.symm.trans hx1)
  have hne02 : χ ≠ χ₂ := by
    intro h
    have h1 : χ e1 = χ e1 * χ e2 := by rw [← hχ2_e1, ← h]
    have h2 : χ e2 = χ e1 := by rw [← hχ2_e2, ← h]
    have h1ne : χ e1 ≠ 0 := by
      intro h0; have : χ (e1 * e1) = 0 := by rw [map_mul, h0, mul_zero]
      rw [show e1 * e1 = 1 by decide, map_one] at this; exact one_ne_zero this
    have hy1 : χ e2 = 1 := mul_left_cancel₀ h1ne (by rw [mul_one, ← h1])
    rcases hpair_ne with h' | h'
    · exact h' (h2.symm.trans hy1)
    · exact h' hy1
  have hne12 : χ₁ ≠ χ₂ := by
    intro h
    have h1 : χ e2 = χ e1 * χ e2 := by
      calc χ e2 = χ₁ e1 := hχ1_e1.symm
        _ = χ₂ e1 := by rw [h]
        _ = χ e1 * χ e2 := hχ2_e1
    have h2 : χ e1 * χ e2 = χ e1 := by
      calc χ e1 * χ e2 = χ₁ e2 := hχ1_e2.symm
        _ = χ₂ e2 := by rw [h]
        _ = χ e1 := hχ2_e2
    have h2ne : χ e2 ≠ 0 := by
      intro h0; have : χ (e2 * e2) = 0 := by rw [map_mul, h0, mul_zero]
      rw [show e2 * e2 = 1 by decide, map_one] at this; exact one_ne_zero this
    have hx1 : χ e1 = 1 := mul_right_cancel₀ h2ne (by rw [one_mul, ← h1])
    have hy1 : χ e2 = 1 := by rw [hx1, one_mul] at h2; exact h2
    rcases hpair_ne with h' | h'
    · exact h' hx1
    · exact h' hy1
  let S : Finset (V4Type →* ℂ) := {χ, χ₁, χ₂}
  have hle := sum_finrank_weightSpace_le (ρ.comp v4Hom) S
  have hpos0 : 1 ≤ Module.finrank ℂ (weightSpace (ρ.comp v4Hom) χ) :=
    one_le_finrank_of_ne_bot hχw
  have hpos1 : 1 ≤ Module.finrank ℂ (weightSpace (ρ.comp v4Hom) χ₁) :=
    one_le_finrank_of_ne_bot hχ₁w
  have hpos2 : 1 ≤ Module.finrank ℂ (weightSpace (ρ.comp v4Hom) χ₂) :=
    one_le_finrank_of_ne_bot hχ₂w
  have hsum : ∑ ψ ∈ S, Module.finrank ℂ (weightSpace (ρ.comp v4Hom) ψ) =
      Module.finrank ℂ (weightSpace (ρ.comp v4Hom) χ) +
      Module.finrank ℂ (weightSpace (ρ.comp v4Hom) χ₁) +
      Module.finrank ℂ (weightSpace (ρ.comp v4Hom) χ₂) := by
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02, hne12,
      or_self, not_false_eq_true, Finset.sum_singleton]
    omega
  omega

end Alt5MinDeg

section Alt6MinDeg

private abbrev E9Type := Multiplicative (ZMod 3) × Multiplicative (ZMod 3)

private def c1_6 : alternatingGroup (Fin 6) :=
  mkAltCycle3 0 1 2 (by decide) (by decide) (by decide)

private def c2_6 : alternatingGroup (Fin 6) :=
  mkAltCycle3 3 4 5 (by decide) (by decide) (by decide)

private def e9Hom : E9Type →* alternatingGroup (Fin 6) where
  toFun p := c1_6 ^ (Multiplicative.toAdd p.1).val * c2_6 ^ (Multiplicative.toAdd p.2).val
  map_one' := by decide
  map_mul' a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    revert a1 a2 b1 b2; decide

private def e9Aut : E9Type ≃* E9Type where
  toFun p := (Multiplicative.ofAdd (-Multiplicative.toAdd p.2), p.1)
  invFun p := (p.2, Multiplicative.ofAdd (-Multiplicative.toAdd p.1))
  left_inv p := by rcases p with ⟨a, b⟩; revert a b; decide
  right_inv p := by rcases p with ⟨a, b⟩; revert a b; decide
  map_mul' a b := by
    rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
    revert a1 a2 b1 b2; decide

/-- `(0 3 1 4)(2 5) ∈ A_6` of order 4 normalizing `E = ⟨c1_6, c2_6⟩`. -/
private def s2_6 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 3 * Equiv.swap 3 1 * Equiv.swap 1 4 * Equiv.swap 2 5, by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [map_mul, Equiv.Perm.sign_swap (show (0 : Fin 6) ≠ 3 by decide),
      Equiv.Perm.sign_swap (show (3 : Fin 6) ≠ 1 by decide),
      Equiv.Perm.sign_swap (show (1 : Fin 6) ≠ 4 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 6) ≠ 5 by decide)]
    decide⟩

private lemma e9_conj : ∀ a : E9Type, s2_6 * e9Hom a * s2_6⁻¹ = e9Hom (e9Aut a) := by
  rintro ⟨a, b⟩; revert a b; decide

/-- Every nontrivial finite-dimensional complex representation of `A_6` has dimension at least `4`. -/
theorem alt6_min_deg_four {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 6)) V) (hnontriv : ∃ g, ρ g ≠ 1) :
    4 ≤ Module.finrank ℂ V := by
  classical
  have hfaith := rep_faithful_of_nontrivial (by norm_num) ρ hnontriv
  have hE_nt : ∃ a : E9Type, (ρ.comp e9Hom) a ≠ 1 := by
    refine ⟨(Multiplicative.ofAdd 1, Multiplicative.ofAdd 0), ?_⟩
    exact hfaith _ (by decide)
  obtain ⟨χ, hχne, hχw⟩ := exists_nontrivial_weightSpace (ρ.comp e9Hom) hE_nt
  let χ₁ : E9Type →* ℂ := χ.comp e9Aut.symm.toMonoidHom
  let χ₂ : E9Type →* ℂ := χ₁.comp e9Aut.symm.toMonoidHom
  let χ₃ : E9Type →* ℂ := χ₂.comp e9Aut.symm.toMonoidHom
  have hχ₁w : weightSpace (ρ.comp e9Hom) χ₁ ≠ ⊥ :=
    weightSpace_ne_bot_of_conj ρ e9Hom s2_6 e9Aut e9_conj χ hχw
  have hχ₂w : weightSpace (ρ.comp e9Hom) χ₂ ≠ ⊥ :=
    weightSpace_ne_bot_of_conj ρ e9Hom s2_6 e9Aut e9_conj χ₁ hχ₁w
  have hχ₃w : weightSpace (ρ.comp e9Hom) χ₃ ≠ ⊥ :=
    weightSpace_ne_bot_of_conj ρ e9Hom s2_6 e9Aut e9_conj χ₂ hχ₂w
  let e1 : E9Type := (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
  let e2 : E9Type := (Multiplicative.ofAdd 0, Multiplicative.ofAdd 1)
  have hu3 : χ e1 ^ 3 = 1 := by rw [← map_pow, show e1 ^ 3 = 1 by decide, map_one]
  have hv3 : χ e2 ^ 3 = 1 := by rw [← map_pow, show e2 ^ 3 = 1 by decide, map_one]
  have hne1 : χ e1 ≠ 1 ∨ χ e2 ≠ 1 := by
    by_contra hall; push Not at hall
    apply hχne; apply MonoidHom.ext; rintro ⟨a, b⟩
    have hgen : (a, b) = e1 ^ (Multiplicative.toAdd a).val * e2 ^ (Multiplicative.toAdd b).val := by
      revert a b; decide
    rw [hgen, map_mul, map_pow, map_pow, hall.1, hall.2, one_pow, one_pow, mul_one]; rfl
  have hsq_eq : ∀ z : ℂ, z ^ 3 = 1 → z ^ 2 = z → z = 1 := fun z hz3 hz2 => by
    have hne0 : z ≠ 0 := by intro h0; rw [h0] at hz3; norm_num at hz3
    have : z ^ 2 * z = z * z := congrArg (· * z) hz2
    rw [show z ^ 2 * z = z ^ 3 by ring, hz3, ← sq, hz2] at this
    exact this.symm
  have hinv_eq : ∀ z : ℂ, z ^ 3 = 1 → z ^ 2 = 1 → z = 1 := fun z hz3 hz2 => by
    have : z ^ 3 = z ^ 2 * z := by ring
    rw [hz3, hz2, one_mul] at this; exact this.symm
  have hχ1_e1 : χ₁ e1 = χ e2 ^ 2 := by
    change χ (e9Aut.symm e1) = χ e2 ^ 2
    rw [show e9Aut.symm e1 = e2 ^ 2 by decide, map_pow]
  have hχ1_e2 : χ₁ e2 = χ e1 := by
    change χ (e9Aut.symm e2) = χ e1
    rw [show e9Aut.symm e2 = e1 by decide]
  have hχ2_e1 : χ₂ e1 = χ e1 ^ 2 := by
    change χ (e9Aut.symm (e9Aut.symm e1)) = χ e1 ^ 2
    rw [show e9Aut.symm (e9Aut.symm e1) = e1 ^ 2 by decide, map_pow]
  have hχ2_e2 : χ₂ e2 = χ e2 ^ 2 := by
    change χ (e9Aut.symm (e9Aut.symm e2)) = χ e2 ^ 2
    rw [show e9Aut.symm (e9Aut.symm e2) = e2 ^ 2 by decide, map_pow]
  have hχ3_e1 : χ₃ e1 = χ e2 := by
    change χ (e9Aut.symm (e9Aut.symm (e9Aut.symm e1))) = χ e2
    rw [show e9Aut.symm (e9Aut.symm (e9Aut.symm e1)) = e2 by decide]
  have hχ3_e2 : χ₃ e2 = χ e1 ^ 2 := by
    change χ (e9Aut.symm (e9Aut.symm (e9Aut.symm e2))) = χ e1 ^ 2
    rw [show e9Aut.symm (e9Aut.symm (e9Aut.symm e2)) = e1 ^ 2 by decide, map_pow]
  have hnot_eq : ∀ (a b : ℂ), a ^ 3 = 1 → b ^ 3 = 1 → (a ≠ 1 ∨ b ≠ 1) →
      ¬ (a = b ^ 2 ∧ b = a) := by
    intro a b ha3 hb3 hne ⟨h1, h2⟩
    have hb2 : b ^ 2 = b := by rw [← h1, h2]
    have hb1 : b = 1 := hsq_eq b hb3 hb2
    rcases hne with h | h
    · exact h (h2.symm.trans hb1)
    · exact h hb1
  have hne01 : χ ≠ χ₁ := fun h => hnot_eq (χ e1) (χ e2) hu3 hv3 hne1
    ⟨by rw [← hχ1_e1, ← h], by rw [← hχ1_e2, ← h]⟩
  have hne02 : χ ≠ χ₂ := by
    intro h
    have h1 : χ e1 = 1 := hsq_eq _ hu3 (by rw [← hχ2_e1, ← h])
    have h2 : χ e2 = 1 := hsq_eq _ hv3 (by rw [← hχ2_e2, ← h])
    exact hne1.elim (fun h' => h' h1) (fun h' => h' h2)
  have hne03 : χ ≠ χ₃ := by
    intro h
    have h1 : χ e1 = χ e2 := by rw [← hχ3_e1, ← h]
    have h2 : χ e2 = χ e1 ^ 2 := by rw [← hχ3_e2, ← h]
    have : χ e1 ^ 2 = χ e1 := by rw [← h2, h1]
    have ha1 : χ e1 = 1 := hsq_eq _ hu3 this
    exact hne1.elim (fun h' => h' ha1) (fun h' => h' (h1.symm.trans ha1))
  have hne12 : χ₁ ≠ χ₂ := by
    intro h
    have h1 : χ e2 ^ 2 = χ e1 ^ 2 := by rw [← hχ1_e1, h, hχ2_e1]
    have h2 : χ e1 = χ e2 ^ 2 := by rw [← hχ1_e2, h, hχ2_e2]
    have : χ e1 ^ 2 = χ e1 := by rw [← h1, h2]
    have ha1 : χ e1 = 1 := hsq_eq _ hu3 this
    have hb1 : χ e2 = 1 := hinv_eq _ hv3 (by rw [← h2, ha1])
    exact hne1.elim (fun h' => h' ha1) (fun h' => h' hb1)
  have hne13 : χ₁ ≠ χ₃ := by
    intro h
    have h1 : χ e2 ^ 2 = χ e2 := by
      calc χ e2 ^ 2 = χ₁ e1 := hχ1_e1.symm
        _ = χ₃ e1 := by rw [h]
        _ = χ e2 := hχ3_e1
    have h2 : χ e1 = χ e1 ^ 2 := by
      calc χ e1 = χ₁ e2 := hχ1_e2.symm
        _ = χ₃ e2 := by rw [h]
        _ = χ e1 ^ 2 := hχ3_e2
    have ha1 : χ e1 = 1 := hsq_eq _ hu3 h2.symm
    have hb1 : χ e2 = 1 := hsq_eq _ hv3 h1
    exact hne1.elim (fun h' => h' ha1) (fun h' => h' hb1)
  have hne23 : χ₂ ≠ χ₃ := by
    intro h
    have h1 : χ e1 ^ 2 = χ e2 := by rw [← hχ2_e1, h, hχ3_e1]
    have h2 : χ e2 ^ 2 = χ e1 ^ 2 := by rw [← hχ2_e2, h, hχ3_e2]
    have hb1 : χ e2 = 1 := hsq_eq _ hv3 (h2.trans h1)
    have ha1 : χ e1 = 1 := hinv_eq _ hu3 (h1.trans hb1)
    exact hne1.elim (fun h' => h' ha1) (fun h' => h' hb1)
  let S : Finset (E9Type →* ℂ) := {χ, χ₁, χ₂, χ₃}
  have hle := sum_finrank_weightSpace_le (ρ.comp e9Hom) S
  have hp0 : 1 ≤ Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ) :=
    one_le_finrank_of_ne_bot hχw
  have hp1 : 1 ≤ Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ₁) :=
    one_le_finrank_of_ne_bot hχ₁w
  have hp2 : 1 ≤ Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ₂) :=
    one_le_finrank_of_ne_bot hχ₂w
  have hp3 : 1 ≤ Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ₃) :=
    one_le_finrank_of_ne_bot hχ₃w
  have hsum : ∑ ψ ∈ S, Module.finrank ℂ (weightSpace (ρ.comp e9Hom) ψ) =
      Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ) +
      Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ₁) +
      Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ₂) +
      Module.finrank ℂ (weightSpace (ρ.comp e9Hom) χ₃) := by
    simp only [S, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hne01, hne02, hne03,
      hne12, hne13, hne23, or_self, not_false_eq_true, Finset.sum_singleton]
    omega
  omega

private def f5_6 : alternatingGroup (Fin 6) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4, by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [map_mul, Equiv.Perm.sign_swap (show (0 : Fin 6) ≠ 1 by decide),
      Equiv.Perm.sign_swap (show (1 : Fin 6) ≠ 2 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 6) ≠ 3 by decide),
      Equiv.Perm.sign_swap (show (3 : Fin 6) ≠ 4 by decide)]
    decide⟩

private def inv5_6 : alternatingGroup (Fin 6) :=
  mkAltDoubleSwap 1 4 2 3 (by decide) (by decide)

private def odd5_6 : Equiv.Perm (Fin 6) :=
  Equiv.swap 1 2 * Equiv.swap 2 4 * Equiv.swap 4 3

private lemma f5_6_apply : ∀ x : Fin 6, f5_6.1 x = ![1, 2, 3, 4, 0, 5] x := by
  intro x; fin_cases x <;> decide

private lemma c1_6_apply : ∀ x : Fin 6, c1_6.1 x = ![1, 2, 0, 3, 4, 5] x := by
  intro x; fin_cases x <;> decide

private lemma c2_6_apply : ∀ x : Fin 6, c2_6.1 x = ![0, 1, 2, 4, 5, 3] x := by
  intro x; fin_cases x <;> decide

private lemma inv5_6_apply : ∀ x : Fin 6, inv5_6.1 x = ![0, 4, 3, 2, 1, 5] x := by
  intro x; fin_cases x <;> decide

private lemma card_A6 : Fintype.card (alternatingGroup (Fin 6)) = 360 := by
  have h := two_mul_card_alt (n := 6) (by norm_num)
  rw [Nat.card_eq_fintype_card] at h
  have hf : Nat.factorial 6 = 720 := by decide
  rw [hf] at h
  omega

private lemma f5_6_pow : f5_6 ^ 5 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro x
  simp only [Subgroup.coe_pow, Subgroup.coe_one, Equiv.Perm.coe_pow, Equiv.Perm.coe_one, id_eq]
  fin_cases x <;> simp [Function.iterate_succ_apply', f5_6_apply]

private lemma f5_6_sq_cube : (f5_6 ^ 2) ^ 3 = f5_6 := by
  rw [← pow_mul, show 2 * 3 = 5 + 1 from rfl, pow_add, f5_6_pow, one_mul, pow_one]

private lemma f5_6_conj_inv : inv5_6 * f5_6 * inv5_6⁻¹ = f5_6⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul, inv_eq_of_mul_eq_one_right (show f5_6 * f5_6 ^ 4 = 1 by rw [← pow_succ', f5_6_pow])]
  apply Subtype.ext; apply Equiv.ext; intro x
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, Equiv.Perm.coe_mul, Equiv.Perm.coe_pow,
    Function.comp_apply]
  fin_cases x <;> simp [Function.iterate_succ_apply', f5_6_apply, inv5_6_apply]

private lemma f5_6_ne_one : f5_6 ≠ 1 := by
  intro h; have := congrArg (fun g : alternatingGroup (Fin 6) => g.1 0) h
  rw [f5_6_apply] at this; exact absurd this (by decide)

private lemma c1_6_ne_one : c1_6 ≠ 1 := by
  intro h; have := congrArg (fun g : alternatingGroup (Fin 6) => g.1 0) h
  rw [c1_6_apply] at this; exact absurd this (by decide)

private lemma c12_6_ne_one : c1_6 * c2_6 ≠ 1 := by
  intro h; have := congrArg (fun g : alternatingGroup (Fin 6) => g.1 0) h
  simp only [Subgroup.coe_mul, Equiv.Perm.coe_mul, Function.comp_apply, c2_6_apply, c1_6_apply] at this
  exact absurd this (by decide)

private lemma z3_val_1 : (1 : ZMod 3).val = 1 := rfl
private lemma z3_val_2 : (2 : ZMod 3).val = 2 := rfl

private lemma card_conj_f5_6 : (conjClassFinset f5_6).card = 72 := by
  have hmul := card_conjClassFinset_mul_cent f5_6
  rw [card_A6] at hmul
  have hcent : (centFinset f5_6).card = 5 := by
    have hcard5 : (Finset.univ.filter (fun y : Fin 6 => y ≠ 5)).card = 5 := by decide
    rw [← hcard5]
    refine Finset.card_bij (fun h _ => (h : Equiv.Perm (Fin 6)) 0) ?_ ?_ ?_
    · intro h hh
      have hcomm : (h : Equiv.Perm (Fin 6)) * f5_6.1 = f5_6.1 * (h : Equiv.Perm (Fin 6)) := by
        have h1 : h * f5_6 = f5_6 * h := by
          have := mem_centFinset.mp hh
          calc h * f5_6 = (h * f5_6 * h⁻¹) * h := by group
            _ = f5_6 * h := by rw [this]
        exact congrArg Subtype.val h1
      have hfix5 : (h : Equiv.Perm (Fin 6)) 5 = 5 := by
        have hstep : f5_6.1 ((h : Equiv.Perm (Fin 6)) 5) = (h : Equiv.Perm (Fin 6)) 5 := by
          have h1 := congrArg (fun σ : Equiv.Perm (Fin 6) => σ 5) hcomm
          change (h : Equiv.Perm (Fin 6)) (f5_6.1 5) = f5_6.1 ((h : Equiv.Perm (Fin 6)) 5) at h1
          have hf5 : f5_6.1 5 = 5 := by rw [f5_6_apply]; rfl
          rw [hf5] at h1; exact h1.symm
        generalize (h : Equiv.Perm (Fin 6)) 5 = y at hstep
        rw [f5_6_apply] at hstep
        fin_cases y <;> first | rfl | exact absurd hstep (by decide)
      have hne5 : (h : Equiv.Perm (Fin 6)) 0 ≠ 5 := by
        intro heq; have := (h : Equiv.Perm (Fin 6)).injective (heq.trans hfix5.symm); exact absurd this (by decide)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne5⟩
    · intro h₁ hh₁ h₂ hh₂ heq
      have hcomm1 : ∀ x : Fin 6, (h₁ : Equiv.Perm (Fin 6)) (f5_6.1 x) = f5_6.1 ((h₁ : Equiv.Perm (Fin 6)) x) := by
        intro x
        have h1 : h₁ * f5_6 = f5_6 * h₁ := by
          have := mem_centFinset.mp hh₁; calc h₁ * f5_6 = (h₁ * f5_6 * h₁⁻¹) * h₁ := by group
            _ = f5_6 * h₁ := by rw [this]
        exact congrArg (fun g : alternatingGroup (Fin 6) => (g : Equiv.Perm (Fin 6)) x) h1
      have hcomm2 : ∀ x : Fin 6, (h₂ : Equiv.Perm (Fin 6)) (f5_6.1 x) = f5_6.1 ((h₂ : Equiv.Perm (Fin 6)) x) := by
        intro x
        have h1 : h₂ * f5_6 = f5_6 * h₂ := by
          have := mem_centFinset.mp hh₂; calc h₂ * f5_6 = (h₂ * f5_6 * h₂⁻¹) * h₂ := by group
            _ = f5_6 * h₂ := by rw [this]
        exact congrArg (fun g : alternatingGroup (Fin 6) => (g : Equiv.Perm (Fin 6)) x) h1
      have h0 : (h₁ : Equiv.Perm (Fin 6)) 0 = (h₂ : Equiv.Perm (Fin 6)) 0 := heq
      have h1 : (h₁ : Equiv.Perm (Fin 6)) 1 = (h₂ : Equiv.Perm (Fin 6)) 1 := by
        rw [show (1 : Fin 6) = f5_6.1 0 by rw [f5_6_apply]; rfl, hcomm1, hcomm2, h0]
      have h2 : (h₁ : Equiv.Perm (Fin 6)) 2 = (h₂ : Equiv.Perm (Fin 6)) 2 := by
        rw [show (2 : Fin 6) = f5_6.1 1 by rw [f5_6_apply]; rfl, hcomm1, hcomm2, h1]
      have h3 : (h₁ : Equiv.Perm (Fin 6)) 3 = (h₂ : Equiv.Perm (Fin 6)) 3 := by
        rw [show (3 : Fin 6) = f5_6.1 2 by rw [f5_6_apply]; rfl, hcomm1, hcomm2, h2]
      have h4 : (h₁ : Equiv.Perm (Fin 6)) 4 = (h₂ : Equiv.Perm (Fin 6)) 4 := by
        rw [show (4 : Fin 6) = f5_6.1 3 by rw [f5_6_apply]; rfl, hcomm1, hcomm2, h3]
      have h5 : (h₁ : Equiv.Perm (Fin 6)) 5 = (h₂ : Equiv.Perm (Fin 6)) 5 := by
        have h5a : (h₁ : Equiv.Perm (Fin 6)) 5 = 5 := by
          have hs : f5_6.1 ((h₁ : Equiv.Perm (Fin 6)) 5) = (h₁ : Equiv.Perm (Fin 6)) 5 := by
            rw [← hcomm1, show f5_6.1 5 = 5 by rw [f5_6_apply]; rfl]
          generalize (h₁ : Equiv.Perm (Fin 6)) 5 = y at hs
          rw [f5_6_apply] at hs
          fin_cases y <;> first | rfl | exact absurd hs (by decide)
        have h5b : (h₂ : Equiv.Perm (Fin 6)) 5 = 5 := by
          have hs : f5_6.1 ((h₂ : Equiv.Perm (Fin 6)) 5) = (h₂ : Equiv.Perm (Fin 6)) 5 := by
            rw [← hcomm2, show f5_6.1 5 = 5 by rw [f5_6_apply]; rfl]
          generalize (h₂ : Equiv.Perm (Fin 6)) 5 = y at hs
          rw [f5_6_apply] at hs
          fin_cases y <;> first | rfl | exact absurd hs (by decide)
        rw [h5a, h5b]
      apply Subtype.ext; apply Equiv.ext; intro x
      fin_cases x <;> assumption
    · intro y hy
      have hne5 : y ≠ 5 := (Finset.mem_filter.mp hy).2
      have hcomm_pow : ∀ k : ℕ, f5_6 ^ k * f5_6 * (f5_6 ^ k)⁻¹ = f5_6 := fun k => by
        rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
      fin_cases y
      · exact ⟨1, mem_centFinset.mpr (by group), rfl⟩
      · exact ⟨f5_6 ^ 1, mem_centFinset.mpr (hcomm_pow 1), by simp [f5_6_apply]⟩
      · exact ⟨f5_6 ^ 2, mem_centFinset.mpr (hcomm_pow 2), by
          simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', f5_6_apply]⟩
      · exact ⟨f5_6 ^ 3, mem_centFinset.mpr (hcomm_pow 3), by
          simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', f5_6_apply]⟩
      · exact ⟨f5_6 ^ 4, mem_centFinset.mpr (hcomm_pow 4), by
          simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', f5_6_apply]⟩
      · exact absurd rfl hne5
  rw [hcent] at hmul; omega

private lemma card_conj_f5_6_sq : (conjClassFinset (f5_6 ^ 2)).card = 72 := by
  have hmul := card_conjClassFinset_mul_cent (f5_6 ^ 2)
  rw [card_A6] at hmul
  have hcent_eq : centFinset (f5_6 ^ 2) = centFinset f5_6 := by
    ext h; simp only [mem_centFinset]
    constructor
    · intro h2
      have h3 : h * (f5_6 ^ 2) ^ 3 * h⁻¹ = (f5_6 ^ 2) ^ 3 := by
        calc h * (f5_6 ^ 2) ^ 3 * h⁻¹ = (h * (f5_6 ^ 2) * h⁻¹) ^ 3 := by rw [conj_pow]
          _ = (f5_6 ^ 2) ^ 3 := by rw [h2]
      rwa [f5_6_sq_cube] at h3
    · intro h1
      calc h * f5_6 ^ 2 * h⁻¹ = (h * f5_6 * h⁻¹) ^ 2 := by rw [conj_pow]
        _ = f5_6 ^ 2 := by rw [h1]
  have h1 := card_conjClassFinset_mul_cent f5_6
  rw [card_A6, card_conj_f5_6] at h1
  have hc5 : (centFinset f5_6).card = 5 := by omega
  rw [hcent_eq, hc5] at hmul
  omega

private lemma disjoint_f5_6_sq :
    ¬ ∃ h : alternatingGroup (Fin 6), h * f5_6 * h⁻¹ = f5_6 ^ 2 := by
  rintro ⟨h, hh⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 6), σ = odd5_6⁻¹ * h.1 := ⟨_, rfl⟩
  have hodd_app : ∀ x : Fin 6, odd5_6 x = ![0, 2, 4, 1, 3, 5] x := by
    intro x; fin_cases x <;> decide
  have hcomm : σ * f5_6.1 = f5_6.1 * σ := by
    have hodd : odd5_6 * f5_6.1 * odd5_6⁻¹ = (f5_6 ^ 2).1 := by
      rw [mul_inv_eq_iff_eq_mul]
      apply Equiv.ext; intro x
      simp only [Equiv.Perm.coe_mul, Subgroup.coe_pow, Equiv.Perm.coe_pow, Function.comp_apply]
      fin_cases x <;> simp [hodd_app, Function.iterate_succ_apply', f5_6_apply]
    have hh' : h.1 * f5_6.1 * h.1⁻¹ = (f5_6 ^ 2).1 := congrArg Subtype.val hh
    rw [hσ]
    calc odd5_6⁻¹ * h.1 * f5_6.1 = odd5_6⁻¹ * (h.1 * f5_6.1 * h.1⁻¹) * h.1 := by group
      _ = odd5_6⁻¹ * (odd5_6 * f5_6.1 * odd5_6⁻¹) * h.1 := by rw [hh', ← hodd]
      _ = f5_6.1 * (odd5_6⁻¹ * h.1) := by group
  have hstep : ∀ x : Fin 6, σ (f5_6.1 x) = f5_6.1 (σ x) := fun x =>
    congrArg (fun τ : Equiv.Perm (Fin 6) => τ x) hcomm
  have hfix5 : σ 5 = 5 := by
    have hs : f5_6.1 (σ 5) = σ 5 := by rw [← hstep, show f5_6.1 5 = 5 by rw [f5_6_apply]; rfl]
    generalize σ 5 = y at hs
    rw [f5_6_apply] at hs
    fin_cases y <;> first | rfl | exact absurd hs (by decide)
  have hpow : ∃ k : Fin 5, σ = (f5_6 ^ k.val).1 := by
    have hne5 : σ 0 ≠ 5 := fun heq => absurd (σ.injective (heq.trans hfix5.symm)) (by decide)
    have hdet : ∀ (k : Fin 5), σ 0 = (f5_6 ^ k.val).1 0 → σ = (f5_6 ^ k.val).1 := by
      intro k hk0
      have hc2 : ∀ x : Fin 6, (f5_6 ^ k.val).1 (f5_6.1 x) = f5_6.1 ((f5_6 ^ k.val).1 x) := by
        intro x
        have : (f5_6 ^ k.val) * f5_6 = f5_6 * (f5_6 ^ k.val) := by rw [← pow_succ, ← pow_succ']
        exact congrArg (fun g : alternatingGroup (Fin 6) => (g : Equiv.Perm (Fin 6)) x) this
      have h1 : σ 1 = (f5_6 ^ k.val).1 1 := by
        rw [show (1 : Fin 6) = f5_6.1 0 by rw [f5_6_apply]; rfl, hstep, hc2, hk0]
      have h2 : σ 2 = (f5_6 ^ k.val).1 2 := by
        rw [show (2 : Fin 6) = f5_6.1 1 by rw [f5_6_apply]; rfl, hstep, hc2, h1]
      have h3 : σ 3 = (f5_6 ^ k.val).1 3 := by
        rw [show (3 : Fin 6) = f5_6.1 2 by rw [f5_6_apply]; rfl, hstep, hc2, h2]
      have h4 : σ 4 = (f5_6 ^ k.val).1 4 := by
        rw [show (4 : Fin 6) = f5_6.1 3 by rw [f5_6_apply]; rfl, hstep, hc2, h3]
      have h5 : σ 5 = (f5_6 ^ k.val).1 5 := by
        rw [hfix5]; fin_cases k <;> simp [Equiv.Perm.coe_pow,
          Function.iterate_succ_apply', f5_6_apply]
      apply Equiv.ext; intro x; fin_cases x <;> assumption
    generalize hy : σ 0 = y at hne5 ⊢
    fin_cases y
    · exact ⟨0, hdet 0 (by rw [hy]; rfl)⟩
    · exact ⟨1, hdet 1 (by rw [hy]; simp [f5_6_apply])⟩
    · exact ⟨2, hdet 2 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', f5_6_apply])⟩
    · exact ⟨3, hdet 3 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', f5_6_apply])⟩
    · exact ⟨4, hdet 4 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', f5_6_apply])⟩
    · exact absurd rfl hne5
  rcases hpow with ⟨k, hk⟩
  have hsign1 : Equiv.Perm.sign σ = 1 := by rw [hk]; exact Equiv.Perm.mem_alternatingGroup.mp (f5_6 ^ k.val).2
  have hh2 : Equiv.Perm.sign h.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp h.2
  have hsign2 : Equiv.Perm.sign σ = -1 := by
    rw [hσ, map_mul, map_inv, hh2, mul_one]
    have hodd_sgn : Equiv.Perm.sign odd5_6 = -1 := by
      simp only [odd5_6, map_mul,
        Equiv.Perm.sign_swap (show (1 : Fin 6) ≠ 2 by decide),
        Equiv.Perm.sign_swap (show (2 : Fin 6) ≠ 4 by decide),
        Equiv.Perm.sign_swap (show (4 : Fin 6) ≠ 3 by decide)]
      decide
    rw [hodd_sgn]; decide
  rw [hsign2] at hsign1
  exact absurd hsign1 (by decide)

private lemma card_conj_c1_6 : (conjClassFinset c1_6).card = 40 := by
  have hmul := card_conjClassFinset_mul_cent c1_6
  rw [card_A6] at hmul
  have hcent : (centFinset c1_6).card = 9 := by
    have heq : centFinset c1_6 = Finset.univ.image e9Hom := by
      ext h; simp only [mem_centFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hh
        have hstep : ∀ x : Fin 6, h.1 (c1_6.1 x) = c1_6.1 (h.1 x) := by
          intro x
          have h1 : h * c1_6 = c1_6 * h := by
            calc h * c1_6 = (h * c1_6 * h⁻¹) * h := by group
              _ = c1_6 * h := by rw [hh]
          exact congrArg (fun g : alternatingGroup (Fin 6) => (g : Equiv.Perm (Fin 6)) x) h1
        have h0lt : h.1 0 = 0 ∨ h.1 0 = 1 ∨ h.1 0 = 2 := by
          have hne : c1_6.1 (h.1 0) ≠ h.1 0 := by
            rw [← hstep]; intro heq
            exact absurd (h.1.injective heq) (by rw [c1_6_apply]; decide)
          generalize h.1 0 = y at hne
          rw [c1_6_apply] at hne
          fin_cases y <;> simp at hne ⊢
        let a : ZMod 3 := if h.1 0 = 0 then 0 else if h.1 0 = 1 then 1 else 2
        let k : alternatingGroup (Fin 6) := (c1_6 ^ a.val)⁻¹ * h
        have hk012 : k.1 0 = 0 ∧ k.1 1 = 1 ∧ k.1 2 = 2 := by
          have ha0 : h.1 0 = (c1_6 ^ a.val).1 0 := by
            rcases h0lt with h0 | h0 | h0 <;> simp [a, h0, z3_val_1, z3_val_2, Equiv.Perm.coe_pow,
              Function.iterate_succ_apply', c1_6_apply]
          have ha1 : h.1 1 = (c1_6 ^ a.val).1 1 := by
            rw [show (1 : Fin 6) = c1_6.1 0 by rw [c1_6_apply]; rfl, hstep, ha0]
            rcases h0lt with h0 | h0 | h0 <;> simp [a, h0, z3_val_1, z3_val_2, Equiv.Perm.coe_pow,
              Function.iterate_succ_apply', c1_6_apply]
          have ha2 : h.1 2 = (c1_6 ^ a.val).1 2 := by
            rw [show (2 : Fin 6) = c1_6.1 1 by rw [c1_6_apply]; rfl, hstep, ha1]
            rcases h0lt with h0 | h0 | h0 <;> simp [a, h0, z3_val_1, z3_val_2, Equiv.Perm.coe_pow,
              Function.iterate_succ_apply', c1_6_apply]
          refine ⟨?_, ?_, ?_⟩
          · change ((c1_6 ^ a.val)⁻¹.1) (h.1 0) = 0; rw [ha0]; exact (c1_6 ^ a.val).1.symm_apply_apply 0
          · change ((c1_6 ^ a.val)⁻¹.1) (h.1 1) = 1; rw [ha1]; exact (c1_6 ^ a.val).1.symm_apply_apply 1
          · change ((c1_6 ^ a.val)⁻¹.1) (h.1 2) = 2; rw [ha2]; exact (c1_6 ^ a.val).1.symm_apply_apply 2
        have hk3 : k.1 3 = 3 ∨ k.1 3 = 4 ∨ k.1 3 = 5 := by
          have hne0 : k.1 3 ≠ 0 := fun heq => absurd (k.1.injective (heq.trans hk012.1.symm)) (by decide)
          have hne1 : k.1 3 ≠ 1 := fun heq => absurd (k.1.injective (heq.trans hk012.2.1.symm)) (by decide)
          have hne2 : k.1 3 ≠ 2 := fun heq => absurd (k.1.injective (heq.trans hk012.2.2.symm)) (by decide)
          generalize k.1 3 = y at hne0 hne1 hne2
          fin_cases y <;> first | exact absurd rfl hne0 | exact absurd rfl hne1 | exact absurd rfl hne2 | simp
        have hk_eq : ∃ b : ZMod 3, k = c2_6 ^ b.val := by
          have h_check : ∀ (b : ZMod 3), k.1 3 = (c2_6 ^ b.val).1 3 → k = c2_6 ^ b.val := by
            intro b hb3
            let r : alternatingGroup (Fin 6) := (c2_6 ^ b.val)⁻¹ * k
            have hc2_fix : ∀ (b : ZMod 3) (i : Fin 6), i = 0 ∨ i = 1 ∨ i = 2 → (c2_6 ^ b.val).1 i = i := by
              intro b i hi
              have hb3' : b = 0 ∨ b = 1 ∨ b = 2 := by revert b; decide
              rcases hb3' with rfl | rfl | rfl <;> rcases hi with rfl | rfl | rfl <;>
                simp [z3_val_1, z3_val_2, Equiv.Perm.coe_pow, Function.iterate_succ_apply', c2_6_apply]
            have hr0 : r.1 0 = 0 := by
              change ((c2_6 ^ b.val)⁻¹.1) (k.1 0) = 0
              conv_lhs => rw [hk012.1, ← hc2_fix b 0 (Or.inl rfl)]
              exact (c2_6 ^ b.val).1.symm_apply_apply 0
            have hr1 : r.1 1 = 1 := by
              change ((c2_6 ^ b.val)⁻¹.1) (k.1 1) = 1
              conv_lhs => rw [hk012.2.1, ← hc2_fix b 1 (Or.inr (Or.inl rfl))]
              exact (c2_6 ^ b.val).1.symm_apply_apply 1
            have hr2 : r.1 2 = 2 := by
              change ((c2_6 ^ b.val)⁻¹.1) (k.1 2) = 2
              conv_lhs => rw [hk012.2.2, ← hc2_fix b 2 (Or.inr (Or.inr rfl))]
              exact (c2_6 ^ b.val).1.symm_apply_apply 2
            have hr3 : r.1 3 = 3 := by
              change ((c2_6 ^ b.val)⁻¹.1) (k.1 3) = 3; rw [hb3]; exact (c2_6 ^ b.val).1.symm_apply_apply 3
            have hr4 : r.1 4 = 4 ∨ r.1 4 = 5 := by
              have n0 : r.1 4 ≠ 0 := fun e => absurd (r.1.injective (e.trans hr0.symm)) (by decide)
              have n1 : r.1 4 ≠ 1 := fun e => absurd (r.1.injective (e.trans hr1.symm)) (by decide)
              have n2 : r.1 4 ≠ 2 := fun e => absurd (r.1.injective (e.trans hr2.symm)) (by decide)
              have n3 : r.1 4 ≠ 3 := fun e => absurd (r.1.injective (e.trans hr3.symm)) (by decide)
              generalize r.1 4 = y at n0 n1 n2 n3
              fin_cases y <;> first | exact absurd rfl n0 | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd rfl n3 | simp
            have hr5 : r.1 5 = 4 ∨ r.1 5 = 5 := by
              have n0 : r.1 5 ≠ 0 := fun e => absurd (r.1.injective (e.trans hr0.symm)) (by decide)
              have n1 : r.1 5 ≠ 1 := fun e => absurd (r.1.injective (e.trans hr1.symm)) (by decide)
              have n2 : r.1 5 ≠ 2 := fun e => absurd (r.1.injective (e.trans hr2.symm)) (by decide)
              have n3 : r.1 5 ≠ 3 := fun e => absurd (r.1.injective (e.trans hr3.symm)) (by decide)
              generalize r.1 5 = y at n0 n1 n2 n3
              fin_cases y <;> first | exact absurd rfl n0 | exact absurd rfl n1 | exact absurd rfl n2 | exact absurd rfl n3 | simp
            have hr1' : r = 1 := by
              rcases hr4 with h4 | h4
              · have h5 : r.1 5 = 5 := hr5.resolve_left (fun e => absurd (r.1.injective (e.trans h4.symm)) (by decide))
                apply Subtype.ext; apply Equiv.ext; intro x; fin_cases x <;> assumption
              · exfalso
                have h5 : r.1 5 = 4 := hr5.resolve_right (fun e => absurd (r.1.injective (e.trans h4.symm)) (by decide))
                have hsw : r.1 = Equiv.swap 4 5 := by
                  apply Equiv.ext; intro x
                  fin_cases x
                  · exact hr0.trans (by decide)
                  · exact hr1.trans (by decide)
                  · exact hr2.trans (by decide)
                  · exact hr3.trans (by decide)
                  · exact h4.trans (by decide)
                  · exact h5.trans (by decide)
                have hsg : Equiv.Perm.sign r.1 = -1 := by
                  rw [hsw, Equiv.Perm.sign_swap (show (4 : Fin 6) ≠ 5 by decide)]
                have hsg1 : Equiv.Perm.sign r.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp r.2
                rw [hsg] at hsg1; exact absurd hsg1 (by decide)
            calc k = c2_6 ^ b.val * r := by simp [r]
              _ = c2_6 ^ b.val := by rw [hr1', mul_one]
          rcases hk3 with h3 | h3 | h3
          · exact ⟨0, h_check 0 (by rw [h3]; rfl)⟩
          · exact ⟨1, h_check 1 (by rw [h3]; simp [z3_val_1, c2_6_apply])⟩
          · exact ⟨2, h_check 2 (by rw [h3]; simp [z3_val_2, Equiv.Perm.coe_pow,
              Function.iterate_succ_apply', c2_6_apply])⟩
        rcases hk_eq with ⟨b, hb⟩
        refine ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b), ?_⟩
        change c1_6 ^ a.val * c2_6 ^ b.val = h
        rw [← hb]; simp [k]
      · rintro ⟨p, rfl⟩
        have hc1 : c1_6 = e9Hom (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) := by
          simp [e9Hom, z3_val_1]
        rw [hc1, ← map_mul, ← map_inv, ← map_mul, mul_comm p, mul_assoc, mul_inv_cancel, mul_one]
    rw [heq, Finset.card_image_of_injective]
    · decide
    · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h; revert a1 a2 b1 b2 h; decide
  rw [hcent] at hmul; omega

private lemma card_conj_c12_6 : (conjClassFinset (c1_6 * c2_6)).card = 40 := by
  have hmul := card_conjClassFinset_mul_cent (c1_6 * c2_6)
  rw [card_A6] at hmul
  have hcent : (centFinset (c1_6 * c2_6)).card = 9 := by
    have heq : centFinset (c1_6 * c2_6) = Finset.univ.image e9Hom := by
      let c12 : Equiv.Perm (Fin 6) := (c1_6 * c2_6).1
      have hc12_app : ∀ x : Fin 6, c12 x = ![1, 2, 0, 4, 5, 3] x := by
        intro x; fin_cases x <;> simp [c12, Subgroup.coe_mul, Equiv.Perm.coe_mul, c1_6_apply, c2_6_apply]
      have hc12_e9 : c1_6 * c2_6 = e9Hom (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) := by
        simp [e9Hom, z3_val_1]
      have hcomm_e9 : ∀ (σ : Equiv.Perm (Fin 6)),
          (∀ x : Fin 6, σ (c12 x) = c12 (σ x)) →
          (σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2) →
          ∃ p : E9Type, (e9Hom p).1 = σ := by
        intro σ hstep h0lt
        have h1eq : σ 1 = c12 (σ 0) := by rw [show (1 : Fin 6) = c12 0 by rw [hc12_app]; rfl, hstep]
        have h2eq : σ 2 = c12 (σ 1) := by rw [show (2 : Fin 6) = c12 1 by rw [hc12_app]; rfl, hstep]
        have h4eq : σ 4 = c12 (σ 3) := by rw [show (4 : Fin 6) = c12 3 by rw [hc12_app]; rfl, hstep]
        have h5eq : σ 5 = c12 (σ 4) := by rw [show (5 : Fin 6) = c12 4 by rw [hc12_app]; rfl, hstep]
        have h3lt : σ 3 = 3 ∨ σ 3 = 4 ∨ σ 3 = 5 := by
          have h012 : {σ 0, σ 1, σ 2} = ({0, 1, 2} : Finset (Fin 6)) := by
            rcases h0lt with h0 | h0 | h0 <;> rw [h2eq, h1eq, h0] <;>
              simp [hc12_app] <;> decide
          have hne : σ 3 ≠ 0 ∧ σ 3 ≠ 1 ∧ σ 3 ≠ 2 := by
            have hnotmem : σ 3 ∉ ({σ 0, σ 1, σ 2} : Finset (Fin 6)) := by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun e => absurd (σ.injective e) (by decide),
                fun e => absurd (σ.injective e) (by decide),
                fun e => absurd (σ.injective e) (by decide)⟩
            rw [h012] at hnotmem
            simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hnotmem
          generalize σ 3 = y at hne
          fin_cases y <;> first | exact absurd rfl hne.1 | exact absurd rfl hne.2.1 | exact absurd rfl hne.2.2 | simp
        let a : ZMod 3 := if σ 0 = 0 then 0 else if σ 0 = 1 then 1 else 2
        let b : ZMod 3 := if σ 3 = 3 then 0 else if σ 3 = 4 then 1 else 2
        refine ⟨(Multiplicative.ofAdd a, Multiplicative.ofAdd b), ?_⟩
        apply Equiv.ext; intro x
        have hp_app : (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 0 = σ 0 ∧
            (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 3 = σ 3 := by
          constructor
          · rcases h0lt with h0 | h0 | h0 <;> rcases h3lt with h3 | h3 | h3 <;>
              simp [a, b, h0, h3, e9Hom, z3_val_1, z3_val_2, Subgroup.coe_mul, Equiv.Perm.coe_mul,
                Equiv.Perm.coe_pow, Function.iterate_succ_apply', c1_6_apply, c2_6_apply]
          · rcases h0lt with h0 | h0 | h0 <;> rcases h3lt with h3 | h3 | h3 <;>
              simp [a, b, h0, h3, e9Hom, z3_val_1, z3_val_2, Subgroup.coe_mul, Equiv.Perm.coe_mul,
                Equiv.Perm.coe_pow, Function.iterate_succ_apply', c1_6_apply, c2_6_apply]
        have hp_comm : ∀ y : Fin 6, (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 (c12 y) =
            c12 ((e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 y) := by
          intro y
          have h1 : e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b) * (c1_6 * c2_6) =
              (c1_6 * c2_6) * e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b) := by
            rw [hc12_e9, ← map_mul, mul_comm, map_mul]
          exact congrArg (fun g : alternatingGroup (Fin 6) => g.1 y) h1
        have hp1 : (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 1 = σ 1 := by
          calc (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 1
              = (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 (c12 0) := by
                  rw [show (1 : Fin 6) = c12 0 by rw [hc12_app]; rfl]
            _ = c12 ((e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 0) := hp_comm 0
            _ = c12 (σ 0) := by rw [hp_app.1]
            _ = σ 1 := h1eq.symm
        have hp2 : (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 2 = σ 2 := by
          calc (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 2
              = (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 (c12 1) := by
                  rw [show (2 : Fin 6) = c12 1 by rw [hc12_app]; rfl]
            _ = c12 ((e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 1) := hp_comm 1
            _ = c12 (σ 1) := by rw [hp1]
            _ = σ 2 := h2eq.symm
        have hp4 : (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 4 = σ 4 := by
          calc (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 4
              = (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 (c12 3) := by
                  rw [show (4 : Fin 6) = c12 3 by rw [hc12_app]; rfl]
            _ = c12 ((e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 3) := hp_comm 3
            _ = c12 (σ 3) := by rw [hp_app.2]
            _ = σ 4 := h4eq.symm
        have hp5 : (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 5 = σ 5 := by
          calc (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 5
              = (e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 (c12 4) := by
                  rw [show (5 : Fin 6) = c12 4 by rw [hc12_app]; rfl]
            _ = c12 ((e9Hom (Multiplicative.ofAdd a, Multiplicative.ofAdd b)).1 4) := hp_comm 4
            _ = c12 (σ 4) := by rw [hp4]
            _ = σ 5 := h5eq.symm
        fin_cases x
        · exact hp_app.1
        · exact hp1
        · exact hp2
        · exact hp_app.2
        · exact hp4
        · exact hp5
      ext h; simp only [mem_centFinset, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hh
        have hstep : ∀ x : Fin 6, h.1 (c12 x) = c12 (h.1 x) := by
          intro x
          have h1 : h * (c1_6 * c2_6) = (c1_6 * c2_6) * h := by
            calc h * (c1_6 * c2_6) = (h * (c1_6 * c2_6) * h⁻¹) * h := by group
              _ = (c1_6 * c2_6) * h := by rw [hh]
          exact congrArg (fun g : alternatingGroup (Fin 6) => (g : Equiv.Perm (Fin 6)) x) h1
        by_cases h0lt : h.1 0 = 0 ∨ h.1 0 = 1 ∨ h.1 0 = 2
        · rcases hcomm_e9 h.1 hstep h0lt with ⟨p, hp⟩
          exact ⟨p, Subtype.ext hp⟩
        · exfalso
          let sw : Equiv.Perm (Fin 6) := Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5
          have hsw_app : ∀ x : Fin 6, sw x = ![3, 4, 5, 0, 1, 2] x := by
            intro x; fin_cases x <;> decide
          have hsw_comm : ∀ x : Fin 6, sw (c12 x) = c12 (sw x) := by
            intro x; fin_cases x <;> simp [hsw_app, hc12_app]
          have h0gt : (sw * h.1) 0 = 0 ∨ (sw * h.1) 0 = 1 ∨ (sw * h.1) 0 = 2 := by
            change sw (h.1 0) = 0 ∨ sw (h.1 0) = 1 ∨ sw (h.1 0) = 2
            generalize h.1 0 = y at h0lt
            fin_cases y <;> simp [hsw_app] at h0lt ⊢
          have hstep' : ∀ x : Fin 6, (sw * h.1) (c12 x) = c12 ((sw * h.1) x) := fun x => by
            change sw (h.1 (c12 x)) = c12 (sw (h.1 x))
            rw [hstep, hsw_comm]
          rcases hcomm_e9 (sw * h.1) hstep' h0gt with ⟨p, hp⟩
          have hs1 : Equiv.Perm.sign (sw * h.1) = 1 := by
            rw [← hp]; exact Equiv.Perm.mem_alternatingGroup.mp (e9Hom p).2
          have hh2 : Equiv.Perm.sign h.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp h.2
          have hs2 : Equiv.Perm.sign (sw * h.1) = -1 := by
            simp only [sw, map_mul, hh2, mul_one,
              Equiv.Perm.sign_swap (show (0 : Fin 6) ≠ 3 by decide),
              Equiv.Perm.sign_swap (show (1 : Fin 6) ≠ 4 by decide),
              Equiv.Perm.sign_swap (show (2 : Fin 6) ≠ 5 by decide)]
            decide
          rw [hs2] at hs1; exact absurd hs1 (by decide)
      · rintro ⟨p, rfl⟩
        rw [hc12_e9, ← map_mul, ← map_inv, ← map_mul, mul_comm p, mul_assoc, mul_inv_cancel, mul_one]
    rw [heq, Finset.card_image_of_injective]
    · decide
    · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h; revert a1 a2 b1 b2 h; decide
  rw [hcent] at hmul; omega

/-- Every nontrivial irreducible finite-dimensional complex representation of `A_6` has
    dimension at least `5`. -/
theorem alt6_min_deg {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 6)) V) (hirr : IsIrred ρ)
    (hnontriv : ∃ g, ρ g ≠ 1) :
    5 ≤ Module.finrank ℂ V := by
  classical
  have hge4 := alt6_min_deg_four ρ hnontriv
  by_contra hlt
  have hdim : Module.finrank ℂ V = 4 := by omega
  have : Nontrivial V := by rw [← Module.finrank_pos_iff (R := ℂ), hdim]; omega
  have hfaith := rep_faithful_of_nontrivial (by norm_num) ρ hnontriv
  have htr_conj : ∀ g h : alternatingGroup (Fin 6),
      LinearMap.trace ℂ V (ρ (h * g * h⁻¹)) = LinearMap.trace ℂ V (ρ g) := by
    intro g h
    rw [ρ.map_mul, LinearMap.trace_mul_comm, ← ρ.map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  -- Step 1: Analyze 5-cycles `f5_6` and `f5_6 ^ 2`: both must have trace `-1`!
  let C5a := conjClassFinset f5_6
  let C5b := conjClassFinset (f5_6 ^ 2)
  have hC5a_card : C5a.card = 72 := card_conj_f5_6
  have hC5b_card : C5b.card = 72 := card_conj_f5_6_sq
  have hC5_disj : Disjoint C5a C5b := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rcases mem_conjClassFinset.mp hxa with ⟨h₁, rfl⟩
    rcases mem_conjClassFinset.mp hxb with ⟨h₂, h2⟩
    apply disjoint_f5_6_sq
    refine ⟨h₂⁻¹ * h₁, ?_⟩
    calc (h₂⁻¹ * h₁) * f5_6 * (h₂⁻¹ * h₁)⁻¹ = h₂⁻¹ * (h₁ * f5_6 * h₁⁻¹) * h₂ := by group
      _ = h₂⁻¹ * (h₂ * f5_6 ^ 2 * h₂⁻¹) * h₂ := by rw [h2]
      _ = f5_6 ^ 2 := by group
  have htr_f5 : LinearMap.trace ℂ V (ρ f5_6) = -1 ∧ LinearMap.trace ℂ V (ρ (f5_6 ^ 2)) = -1 := by
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (5 : ℕ))
    have hζ5 : ζ ^ 5 = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((5 : ℕ) : ℂ)) = 2 * Real.pi * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_two_pi_mul_I]
    have hζne1 : ζ ≠ 1 := by
      intro h; dsimp only [ζ] at h; rw [Complex.exp_eq_one_iff] at h
      rcases h with ⟨k, hk⟩
      have hIm := congrArg Complex.im hk
      have hL : Complex.im (2 * Real.pi * Complex.I / ((5 : ℕ) : ℂ)) = 2 * Real.pi / 5 := by
        have : 2 * Real.pi * Complex.I / ((5 : ℕ) : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]; simp
      have hR : Complex.im ((k : ℂ) * (2 * Real.pi * Complex.I)) = (k : ℝ) * (2 * Real.pi) := by
        have : (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this]; simp
      rw [hL, hR] at hIm
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hk5 : (5 : ℝ) * (k : ℝ) = 1 := by nlinarith
      have hkZ : (5 : ℤ) * k = 1 := by exact_mod_cast hk5
      omega
    have hcyc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
      have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
        have : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = ζ ^ 5 - 1 := by ring
        rw [this, hζ5, sub_self]
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζne1)
    have hζ_star : star ζ = ζ ^ 4 := by
      have hnorm : ‖ζ‖ = 1 := by
        have : 2 * Real.pi * Complex.I / ((5 : ℕ) : ℂ) = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [show ζ = Complex.exp (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) from congrArg Complex.exp this]
        exact Complex.norm_exp_ofReal_mul_I _
      have hns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
      have hmul : star ζ * ζ = 1 := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, hns]; norm_num
      calc star ζ = star ζ * ζ ^ 5 := by rw [hζ5, mul_one]
        _ = (star ζ * ζ) * ζ ^ 4 := by ring
        _ = ζ ^ 4 := by rw [hmul, one_mul]
    have hT5 : (ρ f5_6) ^ 5 = 1 := by rw [← map_pow, f5_6_pow, map_one]
    have hdec := trace_pow_eq_one_decomp (ρ f5_6) (by norm_num : 0 < 5) hT5
    dsimp only at hdec
    let m : Fin 5 → ℕ := fun j => Module.finrank ℂ (LinearMap.ker (ρ f5_6 - (ζ ^ (j : ℕ)) • LinearMap.id))
    -- `inv5_6 * f5_6 * inv5_6⁻¹ = f5_6⁻¹ = f5_6 ^ 4` intertwines `m j` with `m (-j)`
    have hconj_m : ∀ j k : Fin 5, (j.val + k.val) % 5 = 0 → m j = m k := by
      intro j k hjk
      have hmul : f5_6 * inv5_6 = inv5_6 * f5_6 ^ 4 := by
        have h1 : f5_6⁻¹ = f5_6 ^ 4 := by apply inv_eq_of_mul_eq_one_right; rw [← pow_succ', f5_6_pow]
        have h2 : inv5_6 * f5_6 = f5_6⁻¹ * inv5_6 := by
          have := congrArg (· * inv5_6) f5_6_conj_inv; simpa [mul_assoc] using this
        have h3 : f5_6 * inv5_6 = inv5_6 * f5_6⁻¹ := by
          have hinv2 : inv5_6⁻¹ = inv5_6 := by decide
          calc f5_6 * inv5_6 = inv5_6 * (inv5_6⁻¹ * f5_6 * inv5_6) := by group
            _ = inv5_6 * (inv5_6 * f5_6 * inv5_6⁻¹) := by rw [hinv2]
            _ = inv5_6 * f5_6⁻¹ := by rw [f5_6_conj_inv]
        rw [h3, h1]
      have hζpow : (ζ ^ j.val) ^ 4 = ζ ^ k.val := by
        rw [← pow_mul]
        have hd : 5 ∣ (4 * j.val + j.val) := ⟨j.val, by ring⟩
        have hmod : (j.val * 4) % 5 = k.val := by omega
        have hdiv := Nat.div_add_mod (j.val * 4) 5
        rw [← hdiv, pow_add, pow_mul, hζ5, one_pow, one_mul, hmod]
      have hζpow' : (ζ ^ k.val) ^ 4 = ζ ^ j.val := by
        rw [← pow_mul]
        have hmod : (k.val * 4) % 5 = j.val := by omega
        have hdiv := Nat.div_add_mod (k.val * 4) 5
        rw [← hdiv, pow_add, pow_mul, hζ5, one_pow, one_mul, hmod]
      have hTpow : ∀ (r : ℕ) (lam : ℂ) (v : V), ρ f5_6 v = lam • v → (ρ f5_6 ^ r) v = lam ^ r • v := by
        intro r lam v hv
        induction r with
        | zero => simp
        | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, mul_comm, ← pow_succ']
      have hinv2 : inv5_6⁻¹ = inv5_6 := by decide
      let e : LinearMap.ker (ρ f5_6 - (ζ ^ j.val) • LinearMap.id) ≃ₗ[ℂ]
          LinearMap.ker (ρ f5_6 - (ζ ^ k.val) • LinearMap.id) :=
        { toFun := fun v => ⟨ρ inv5_6 v.1, by
            have hv : ρ f5_6 v.1 = (ζ ^ j.val) • v.1 := by
              have := v.2; rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
                LinearMap.id_apply, sub_eq_zero] at this
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              sub_eq_zero]
            calc ρ f5_6 (ρ inv5_6 v.1) = ρ (f5_6 * inv5_6) v.1 := by rw [← Module.End.mul_apply, ← map_mul]
              _ = ρ (inv5_6 * f5_6 ^ 4) v.1 := by rw [hmul]
              _ = ρ inv5_6 ((ρ f5_6 ^ 4) v.1) := by rw [map_mul, map_pow, Module.End.mul_apply]
              _ = ρ inv5_6 (((ζ ^ j.val) ^ 4) • v.1) := by rw [hTpow 4 _ v.1 hv]
              _ = (ζ ^ k.val) • ρ inv5_6 v.1 := by rw [hζpow, map_smul]⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
          invFun := fun v => ⟨ρ inv5_6 v.1, by
            have hv : ρ f5_6 v.1 = (ζ ^ k.val) • v.1 := by
              have := v.2; rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
                LinearMap.id_apply, sub_eq_zero] at this
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
              sub_eq_zero]
            calc ρ f5_6 (ρ inv5_6 v.1) = ρ (f5_6 * inv5_6) v.1 := by rw [← Module.End.mul_apply, ← map_mul]
              _ = ρ (inv5_6 * f5_6 ^ 4) v.1 := by rw [hmul]
              _ = ρ inv5_6 ((ρ f5_6 ^ 4) v.1) := by rw [map_mul, map_pow, Module.End.mul_apply]
              _ = ρ inv5_6 (((ζ ^ k.val) ^ 4) • v.1) := by rw [hTpow 4 _ v.1 hv]
              _ = (ζ ^ j.val) • ρ inv5_6 v.1 := by rw [hζpow', map_smul]⟩
          left_inv := fun v => Subtype.ext (by
            change ρ inv5_6 (ρ inv5_6 v.1) = v.1
            rw [← Module.End.mul_apply, ← map_mul, show inv5_6 * inv5_6 = 1 by decide,
              map_one, Module.End.one_apply])
          right_inv := fun v => Subtype.ext (by
            change ρ inv5_6 (ρ inv5_6 v.1) = v.1
            rw [← Module.End.mul_apply, ← map_mul, show inv5_6 * inv5_6 = 1 by decide,
              map_one, Module.End.one_apply]) }
      exact LinearEquiv.finrank_eq e
    have hm14 : m 1 = m 4 := hconj_m 1 4 (by decide)
    have hm23 : m 2 = m 3 := hconj_m 2 3 (by decide)
    have hsum_m : m 0 + 2 * m 1 + 2 * m 2 = 4 := by
      have h1 := hdec.1
      rw [hdim, Fin.sum_univ_five] at h1
      change 4 = m 0 + m 1 + m 2 + m 3 + m 4 at h1
      omega
    have hm0_lt4 : m 0 ≠ 4 := by
      intro h4
      have htop : LinearMap.ker (ρ f5_6 - (ζ ^ (0 : ℕ)) • LinearMap.id) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [hdim]; exact h4)
      have h1 : ρ f5_6 = 1 := by
        ext v
        have hv : v ∈ LinearMap.ker (ρ f5_6 - (ζ ^ (0 : ℕ)) • LinearMap.id) := by rw [htop]; trivial
        rw [LinearMap.mem_ker, LinearMap.sub_apply, pow_zero, one_smul, LinearMap.id_apply,
          sub_eq_zero] at hv
        exact hv
      exact hfaith f5_6 f5_6_ne_one h1
    -- Compute `tr(f5_6)` and `tr(f5_6 ^ 2)` in terms of `u = ζ + ζ^4`, `v = ζ^2 + ζ^3`
    let u : ℂ := ζ + ζ ^ 4
    let v : ℂ := ζ ^ 2 + ζ ^ 3
    have huv_add : u + v = -1 := by linear_combination hcyc
    have huv_mul : u * v = -1 := by
      have h1 : u * v = ζ ^ 3 + ζ ^ 4 + ζ ^ 5 * ζ + ζ ^ 5 * ζ ^ 2 := by ring
      rw [h1, hζ5, one_mul, one_mul]
      linear_combination hcyc
    have hu_star : star u = u := by
      simp only [u, star_add, star_pow, hζ_star]
      have h1 : (ζ ^ 4) ^ 4 = ζ := by
        calc (ζ ^ 4) ^ 4 = (ζ ^ 5) ^ 3 * ζ := by ring
          _ = ζ := by rw [hζ5, one_pow, one_mul]
      rw [h1, add_comm]
    have hv_star : star v = v := by
      have h1 : u + v = -1 := huv_add
      have h2 := congrArg star h1
      rw [star_add, hu_star, star_neg, star_one] at h2
      linear_combination h2 - h1
    have htr1 : LinearMap.trace ℂ V (ρ f5_6) = (m 0 : ℂ) + (m 1 : ℂ) * u + (m 2 : ℂ) * v := by
      have h1 := hdec.2.1
      rw [Fin.sum_univ_five] at h1
      change LinearMap.trace ℂ V (ρ f5_6) =
        (m 0 : ℂ) * ζ ^ 0 + (m 1 : ℂ) * ζ ^ 1 + (m 2 : ℂ) * ζ ^ 2 + (m 3 : ℂ) * ζ ^ 3 +
          (m 4 : ℂ) * ζ ^ 4 at h1
      rw [h1, ← hm14, ← hm23, pow_zero, mul_one, pow_one]
      dsimp only [u, v]; ring
    -- Also decompose `ρ(f5_6 ^ 2)` directly via `trace_pow_eq_one_decomp`
    have htr2 : LinearMap.trace ℂ V (ρ (f5_6 ^ 2)) = (m 0 : ℂ) + (m 1 : ℂ) * v + (m 2 : ℂ) * u := by
      have hT5_2 : (ρ (f5_6 ^ 2)) ^ 5 = 1 := by rw [← map_pow, ← pow_mul, mul_comm, pow_mul, f5_6_pow, one_pow, map_one]
      have hdec2 := trace_pow_eq_one_decomp (ρ (f5_6 ^ 2)) (by norm_num : 0 < 5) hT5_2
      dsimp only at hdec2
      have hker2 : ∀ j k : Fin 5, (2 * j.val) % 5 = k.val →
          LinearMap.ker (ρ (f5_6 ^ 2) - (ζ ^ k.val) • LinearMap.id) =
            LinearMap.ker (ρ f5_6 - (ζ ^ j.val) • LinearMap.id) := by
        intro j k hjk
        have hζ2 : (ζ ^ j.val) ^ 2 = ζ ^ k.val := by
          rw [← pow_mul, mul_comm]
          have hdiv := Nat.div_add_mod (2 * j.val) 5
          rw [← hdiv, pow_add, pow_mul, hζ5, one_pow, one_mul, hjk]
        have hζ3 : (ζ ^ k.val) ^ 3 = ζ ^ j.val := by
          rw [← hζ2, ← pow_mul, ← pow_mul]
          have : j.val * (2 * 3) = 5 * j.val + j.val := by ring
          rw [this, pow_add, pow_mul, hζ5, one_pow, one_mul]
        ext w
        simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        constructor
        · intro hw
          have h3 : (ρ (f5_6 ^ 2) ^ 3) w = (ζ ^ k.val) ^ 3 • w := by
            have h2w : ρ (f5_6 ^ 2) (ρ (f5_6 ^ 2) w) = (ζ ^ k.val) ^ 2 • w := by
              rw [hw, map_smul, hw, smul_smul, sq]
            calc (ρ (f5_6 ^ 2) ^ 3) w = ρ (f5_6 ^ 2) (ρ (f5_6 ^ 2) (ρ (f5_6 ^ 2) w)) := by
                  simp [pow_succ, Module.End.mul_apply]
              _ = ρ (f5_6 ^ 2) ((ζ ^ k.val) ^ 2 • w) := by rw [h2w]
              _ = (ζ ^ k.val) ^ 3 • w := by rw [map_smul, hw, smul_smul]; congr 1
          have hp6 : (f5_6 ^ 2) ^ 3 = f5_6 := f5_6_sq_cube
          rw [← map_pow, hp6, hζ3] at h3
          exact h3
        · intro hw
          rw [map_pow, sq, Module.End.mul_apply, hw, map_smul, hw, smul_smul, ← sq, hζ2]
      have hk_eq : ∀ j k : Fin 5, (2 * j.val) % 5 = k.val →
          Module.finrank ℂ (LinearMap.ker (ρ (f5_6 ^ 2) - (ζ ^ k.val) • LinearMap.id)) = m j := by
        intro j k hjk; rw [hker2 j k hjk]
      have hk0 := hk_eq 0 0 (by decide)
      have hk1 := hk_eq 3 1 (by decide)
      have hk2 := hk_eq 1 2 (by decide)
      have hk3 := hk_eq 4 3 (by decide)
      have hk4 := hk_eq 2 4 (by decide)
      have h1 := hdec2.2.1
      rw [Fin.sum_univ_five] at h1
      change LinearMap.trace ℂ V (ρ (f5_6 ^ 2)) =
        (Module.finrank ℂ (LinearMap.ker (ρ (f5_6 ^ 2) - (ζ ^ ((0 : Fin 5) : ℕ)) • LinearMap.id)) : ℂ) * ζ ^ 0 +
        (Module.finrank ℂ (LinearMap.ker (ρ (f5_6 ^ 2) - (ζ ^ ((1 : Fin 5) : ℕ)) • LinearMap.id)) : ℂ) * ζ ^ 1 +
        (Module.finrank ℂ (LinearMap.ker (ρ (f5_6 ^ 2) - (ζ ^ ((2 : Fin 5) : ℕ)) • LinearMap.id)) : ℂ) * ζ ^ 2 +
        (Module.finrank ℂ (LinearMap.ker (ρ (f5_6 ^ 2) - (ζ ^ ((3 : Fin 5) : ℕ)) • LinearMap.id)) : ℂ) * ζ ^ 3 +
        (Module.finrank ℂ (LinearMap.ker (ρ (f5_6 ^ 2) - (ζ ^ ((4 : Fin 5) : ℕ)) • LinearMap.id)) : ℂ) * ζ ^ 4 at h1
      rw [hk0, hk1, hk2, hk3, hk4, ← hm14, ← hm23, pow_zero, mul_one, pow_one] at h1
      rw [h1]; dsimp only [u, v]; ring
    -- `L^2` bound over `C5a ∪ C5b` (`72` elements each): `72 * (‖tr(f5)‖^2 + ‖tr(f5^2)‖^2) ≤ 360`
    have hL2_5 : 72 * (‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2) ≤ 360 := by
      have hle := sum_norm_sq_trace_le_card ρ hirr (C5a ∪ C5b)
      rw [card_A6] at hle
      rw [Finset.sum_union hC5_disj] at hle
      have hSa : ∑ g ∈ C5a, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 72 * ‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 := by
        have hc : ∀ g ∈ C5a, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = ‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 := by
          intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hC5a_card, nsmul_eq_mul]; norm_num
      have hSb : ∑ g ∈ C5b, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 72 * ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 := by
        have hc : ∀ g ∈ C5b, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 := by
          intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj]
        rw [Finset.sum_congr rfl hc, Finset.sum_const, hC5b_card, nsmul_eq_mul]; norm_num
      rw [hSa, hSb] at hle; push_cast at hle; linarith
    have hnorm_real : ∀ z : ℂ, star z = z → ((‖z‖ : ℂ)) ^ 2 = z ^ 2 := fun z hz => by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
        ← Complex.star_def, hz, sq]
    -- Case split on `(m 0, m 1, m 2)` with `m 0 + 2*m 1 + 2*m 2 = 4` and `m 0 ≠ 4`
    have hcases : (m 0 = 0 ∧ m 1 = 1 ∧ m 2 = 1) ∨ (m 0 = 2 ∧ m 1 = 1 ∧ m 2 = 0) ∨
        (m 0 = 2 ∧ m 1 = 0 ∧ m 2 = 1) ∨ (m 0 = 0 ∧ m 1 = 2 ∧ m 2 = 0) ∨
        (m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 2) := by omega
    rcases hcases with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · rw [htr1, htr2, h0, h1, h2]; simp only [Nat.cast_zero, Nat.cast_one, zero_add, one_mul]
      exact ⟨huv_add, by rw [add_comm]; exact huv_add⟩
    · exfalso
      have hC : ((‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 : ℝ) : ℂ) = 7 := by
        push_cast
        rw [hnorm_real (LinearMap.trace ℂ V (ρ f5_6)) (by rw [htr1, h0, h1, h2]; simp [hu_star]),
          hnorm_real (LinearMap.trace ℂ V (ρ (f5_6 ^ 2))) (by rw [htr2, h0, h1, h2]; simp [hv_star]),
          htr1, htr2, h0, h1, h2]
        simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
        linear_combination (u + v + 3) * huv_add - 2 * huv_mul
      have hR : ‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 = 7 := by
        exact_mod_cast hC
      linarith
    · exfalso
      have hC : ((‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 : ℝ) : ℂ) = 7 := by
        push_cast
        rw [hnorm_real (LinearMap.trace ℂ V (ρ f5_6)) (by rw [htr1, h0, h1, h2]; simp [hv_star]),
          hnorm_real (LinearMap.trace ℂ V (ρ (f5_6 ^ 2))) (by rw [htr2, h0, h1, h2]; simp [hu_star]),
          htr1, htr2, h0, h1, h2]
        simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
        linear_combination (u + v + 3) * huv_add - 2 * huv_mul
      have hR : ‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 = 7 := by
        exact_mod_cast hC
      linarith
    · exfalso
      have hC : ((‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 : ℝ) : ℂ) = 12 := by
        push_cast
        rw [hnorm_real (LinearMap.trace ℂ V (ρ f5_6)) (by rw [htr1, h0, h1, h2]; simp [hu_star]),
          hnorm_real (LinearMap.trace ℂ V (ρ (f5_6 ^ 2))) (by rw [htr2, h0, h1, h2]; simp [hv_star]),
          htr1, htr2, h0, h1, h2]
        simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, zero_add, add_zero]
        linear_combination 4 * (u + v - 1) * huv_add - 8 * huv_mul
      have hR : ‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 = 12 := by
        exact_mod_cast hC
      linarith
    · exfalso
      have hC : ((‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 : ℝ) : ℂ) = 12 := by
        push_cast
        rw [hnorm_real (LinearMap.trace ℂ V (ρ f5_6)) (by rw [htr1, h0, h1, h2]; simp [hv_star]),
          hnorm_real (LinearMap.trace ℂ V (ρ (f5_6 ^ 2))) (by rw [htr2, h0, h1, h2]; simp [hu_star]),
          htr1, htr2, h0, h1, h2]
        simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, zero_add, add_zero]
        linear_combination 4 * (u + v - 1) * huv_add - 8 * huv_mul
      have hR : ‖LinearMap.trace ℂ V (ρ f5_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (f5_6 ^ 2))‖ ^ 2 = 12 := by
        exact_mod_cast hC
      linarith
  -- Step 2: Evaluate traces `t1 = tr(c1_6)` and `t2 = tr(c1_6 * c2_6)` via `E = range e9Hom`
  have hc1_conj : ∃ s : alternatingGroup (Fin 6), s * c1_6 * s⁻¹ = c1_6⁻¹ :=
    ⟨mkAltDoubleSwap 0 1 3 4 (by decide) (by decide), by decide⟩
  have hc12_conj : ∃ s : alternatingGroup (Fin 6), s * (c1_6 * c2_6) * s⁻¹ = (c1_6 * c2_6)⁻¹ :=
    ⟨mkAltDoubleSwap 0 1 3 4 (by decide) (by decide), by decide⟩
  have hd1 := m3Of_decomp ρ c1_6 (by decide) hc1_conj
  have hd2 := m3Of_decomp ρ (c1_6 * c2_6) (by decide) hc12_conj
  have hm1_pos : 1 ≤ m3Of ρ c1_6 := by
    by_contra h0; exact hfaith c1_6 c1_6_ne_one (hd1.2.2.2.mp (by omega))
  have hm2_pos : 1 ≤ m3Of ρ (c1_6 * c2_6) := by
    by_contra h0; exact hfaith (c1_6 * c2_6) c12_6_ne_one (hd2.2.2.2.mp (by omega))
  have hm1_le2 : m3Of ρ c1_6 ≤ 2 := by omega
  have hm2_le2 : m3Of ρ (c1_6 * c2_6) ≤ 2 := by omega
  have hEsum := sum_trace_eq_card_mul_finrank_fixed (ρ.comp e9Hom)
  have hE_eval : ∑ p : E9Type, LinearMap.trace ℂ V (ρ (e9Hom p)) =
      4 + 4 * LinearMap.trace ℂ V (ρ c1_6) + 4 * LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) := by
    have htr_id : LinearMap.trace ℂ V (ρ 1) = 4 := by
      rw [map_one, show (1 : V →ₗ[ℂ] V) = LinearMap.id from rfl, LinearMap.trace_id, hdim]; norm_num
    have htr_c1_2 : LinearMap.trace ℂ V (ρ (c1_6 ^ 2)) = LinearMap.trace ℂ V (ρ c1_6) := by
      have h : (mkAltDoubleSwap 0 1 3 4 (by decide) (by decide)) * c1_6 *
          (mkAltDoubleSwap 0 1 3 4 (by decide) (by decide))⁻¹ = c1_6 ^ 2 := by decide
      rw [← h, htr_conj]
    have htr_c2 : LinearMap.trace ℂ V (ρ c2_6) = LinearMap.trace ℂ V (ρ c1_6) := by
      have h := e9_conj (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)
      have hL : e9Hom (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0) = c1_6 := by
        simp [e9Hom, z3_val_1]
      have hR : e9Hom (e9Aut (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0)) = c2_6 := by
        simp [e9Hom, e9Aut, z3_val_1]
      rw [hL, hR] at h; rw [← h, htr_conj]
    have htr_c2_2 : LinearMap.trace ℂ V (ρ (c2_6 ^ 2)) = LinearMap.trace ℂ V (ρ c1_6) := by
      have h := e9_conj (Multiplicative.ofAdd 2, Multiplicative.ofAdd 0)
      have hL : e9Hom (Multiplicative.ofAdd 2, Multiplicative.ofAdd 0) = c1_6 ^ 2 := by
        simp [e9Hom, z3_val_2]
      have hR : e9Hom (e9Aut (Multiplicative.ofAdd 2, Multiplicative.ofAdd 0)) = c2_6 ^ 2 := by
        simp [e9Hom, e9Aut, z3_val_2]
      rw [hL, hR] at h; rw [← h, htr_conj, htr_c1_2]
    have htr_12b : LinearMap.trace ℂ V (ρ (c1_6 ^ 2 * c2_6)) = LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) := by
      have h := e9_conj (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)
      have hL : e9Hom (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = c1_6 * c2_6 := by
        simp [e9Hom, z3_val_1]
      have hR : e9Hom (e9Aut (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)) = c1_6 ^ 2 * c2_6 := by
        have hneg : -(1 : ZMod 3) = 2 := by decide
        simp [e9Hom, e9Aut, hneg, z3_val_1, z3_val_2]
      rw [hL, hR] at h; rw [← h, htr_conj]
    have htr_12c : LinearMap.trace ℂ V (ρ (c1_6 ^ 2 * c2_6 ^ 2)) = LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) := by
      have h := e9_conj (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)
      have hL : e9Hom (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1) = c1_6 ^ 2 * c2_6 := by
        simp [e9Hom, z3_val_1, z3_val_2]
      have hR : e9Hom (e9Aut (Multiplicative.ofAdd 2, Multiplicative.ofAdd 1)) = c1_6 ^ 2 * c2_6 ^ 2 := by
        have hneg : -(1 : ZMod 3) = 2 := by decide
        simp [e9Hom, e9Aut, hneg, z3_val_2]
      rw [hL, hR] at h; rw [← h, htr_conj, htr_12b]
    have htr_12a : LinearMap.trace ℂ V (ρ (c1_6 * c2_6 ^ 2)) = LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) := by
      have h := e9_conj (Multiplicative.ofAdd 2, Multiplicative.ofAdd 2)
      have hL : e9Hom (Multiplicative.ofAdd 2, Multiplicative.ofAdd 2) = c1_6 ^ 2 * c2_6 ^ 2 := by
        simp [e9Hom, z3_val_2]
      have hR : e9Hom (e9Aut (Multiplicative.ofAdd 2, Multiplicative.ofAdd 2)) = c1_6 * c2_6 ^ 2 := by
        have hneg : -(2 : ZMod 3) = 1 := by decide
        simp [e9Hom, e9Aut, hneg, z3_val_1, z3_val_2]
      rw [hL, hR] at h; rw [← h, htr_conj, htr_12c]
    rw [Fintype.sum_prod_type]
    have hZ3 : ∀ f : Multiplicative (ZMod 3) → ℂ,
        ∑ x : Multiplicative (ZMod 3), f x =
          f (Multiplicative.ofAdd 0) + f (Multiplicative.ofAdd 1) + f (Multiplicative.ofAdd 2) := by
      intro f
      have hfin : (Finset.univ : Finset (Multiplicative (ZMod 3))) =
          {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2} := by decide
      rw [hfin, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    simp only [hZ3, e9Hom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ZMod.val_zero,
      z3_val_1, z3_val_2]
    simp only [pow_zero, pow_one, one_mul, mul_one, htr_id, htr_c1_2, htr_c2, htr_c2_2,
      htr_12a, htr_12b, htr_12c]
    ring
  have hcardE9 : Fintype.card E9Type = 9 := by decide
  change ∑ p : E9Type, LinearMap.trace ℂ V (ρ (e9Hom p)) = _ at hEsum
  rw [hE_eval, hcardE9] at hEsum
  have ht1_val : LinearMap.trace ℂ V (ρ c1_6) = (4 : ℂ) - 3 * (m3Of ρ c1_6 : ℂ) := by
    rw [hd1.2.2.1, hdim]; norm_num
  have ht2_val : LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) = (4 : ℂ) - 3 * (m3Of ρ (c1_6 * c2_6) : ℂ) := by
    rw [hd2.2.2.1, hdim]; norm_num
  have hm_sum : m3Of ρ c1_6 + m3Of ρ (c1_6 * c2_6) = 3 := by
    rw [ht1_val, ht2_val] at hEsum
    have hZ : (36 : ℤ) - 12 * ((m3Of ρ c1_6 : ℤ) + (m3Of ρ (c1_6 * c2_6) : ℤ)) =
        9 * (Module.finrank ℂ (fixedSubmodule (ρ.comp e9Hom)) : ℤ) := by
      have hC : ((36 - 12 * ((m3Of ρ c1_6 : ℤ) + (m3Of ρ (c1_6 * c2_6) : ℤ)) : ℤ) : ℂ) =
          ((9 * (Module.finrank ℂ (fixedSubmodule (ρ.comp e9Hom)) : ℤ) : ℤ) : ℂ) := by
        push_cast; linear_combination hEsum
      exact_mod_cast hC
    omega
  have ht_sum : LinearMap.trace ℂ V (ρ c1_6) + LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) = -1 := by
    rw [ht1_val, ht2_val]
    have hC : ((m3Of ρ c1_6 : ℂ) + (m3Of ρ (c1_6 * c2_6) : ℂ)) = 3 := by exact_mod_cast hm_sum
    linear_combination -3 * hC
  have ht_sq_sum : ‖LinearMap.trace ℂ V (ρ c1_6)‖ ^ 2 + ‖LinearMap.trace ℂ V (ρ (c1_6 * c2_6))‖ ^ 2 = 5 := by
    have h12 : (m3Of ρ c1_6 = 1 ∧ m3Of ρ (c1_6 * c2_6) = 2) ∨
        (m3Of ρ c1_6 = 2 ∧ m3Of ρ (c1_6 * c2_6) = 1) := by omega
    rcases h12 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ht1_val, ht2_val, ha, hb]; norm_num
    · rw [ht1_val, ht2_val, ha, hb]; norm_num
  -- Step 3: `L^2` saturation on `U = {1} ∪ C3 ∪ C33 ∪ C5a ∪ C5b` forces `tr(g) = 0` outside `U`!
  let C3 := conjClassFinset c1_6
  let C33 := conjClassFinset (c1_6 * c2_6)
  have hfix_conj : ∀ (g h : alternatingGroup (Fin 6)),
      (Finset.univ.filter (fun a : Fin 6 => (h * g * h⁻¹ : alternatingGroup (Fin 6)).1 a = a)).card =
      (Finset.univ.filter (fun a : Fin 6 => g.1 a = a)).card := by
    intro g h
    refine Finset.card_bij (fun a _ => h.1⁻¹ a) ?_ ?_ ?_
    · intro a ha
      have hfix := (Finset.mem_filter.mp ha).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change h.1 (g.1 (h.1⁻¹ a)) = a at hfix
      have := congrArg (fun x => h.1⁻¹ x) hfix; simpa using this
    · intro a₁ _ a₂ _ heq; exact h.1⁻¹.injective heq
    · intro b hb
      have hfix := (Finset.mem_filter.mp hb).2
      refine ⟨h.1 b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
      change h.1 (g.1 (h.1⁻¹ (h.1 b))) = h.1 b; simp [hfix]
  have hfix_1 : (Finset.univ.filter (fun a : Fin 6 => (1 : alternatingGroup (Fin 6)).1 a = a)).card = 6 := by decide
  have hfix_c1 : (Finset.univ.filter (fun a : Fin 6 => c1_6.1 a = a)).card = 3 := by decide
  have hfix_c12 : (Finset.univ.filter (fun a : Fin 6 => (c1_6 * c2_6).1 a = a)).card = 0 := by decide
  have hfix_f5 : (Finset.univ.filter (fun a : Fin 6 => f5_6.1 a = a)).card = 1 := by decide
  have hfix_f52 : (Finset.univ.filter (fun a : Fin 6 => (f5_6 ^ 2).1 a = a)).card = 1 := by decide
  have hdisj_by_fix : ∀ (g₁ g₂ : alternatingGroup (Fin 6)),
      (Finset.univ.filter (fun a : Fin 6 => g₁.1 a = a)).card ≠
      (Finset.univ.filter (fun a : Fin 6 => g₂.1 a = a)).card →
      Disjoint (conjClassFinset g₁) (conjClassFinset g₂) := by
    intro g₁ g₂ hne
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases mem_conjClassFinset.mp h1 with ⟨u₁, rfl⟩
    rcases mem_conjClassFinset.mp h2 with ⟨u₂, hu2⟩
    have hc1 := hfix_conj g₁ u₁
    have hc2 := hfix_conj g₂ u₂
    rw [hu2] at hc2
    exact hne (hc1.symm.trans hc2)
  have h1_not_C3 : (1 : alternatingGroup (Fin 6)) ∉ C3 := by
    intro h; rcases mem_conjClassFinset.mp h with ⟨u, hu⟩
    have := hfix_conj c1_6 u; rw [hu, hfix_1, hfix_c1] at this; omega
  have h1_not_C33 : (1 : alternatingGroup (Fin 6)) ∉ C33 := by
    intro h; rcases mem_conjClassFinset.mp h with ⟨u, hu⟩
    have := hfix_conj (c1_6 * c2_6) u; rw [hu, hfix_1, hfix_c12] at this; omega
  have h1_not_C5a : (1 : alternatingGroup (Fin 6)) ∉ C5a := by
    intro h; rcases mem_conjClassFinset.mp h with ⟨u, hu⟩
    have := hfix_conj f5_6 u; rw [hu, hfix_1, hfix_f5] at this; omega
  have h1_not_C5b : (1 : alternatingGroup (Fin 6)) ∉ C5b := by
    intro h; rcases mem_conjClassFinset.mp h with ⟨u, hu⟩
    have := hfix_conj (f5_6 ^ 2) u; rw [hu, hfix_1, hfix_f52] at this; omega
  have hd_3_33 : Disjoint C3 C33 := hdisj_by_fix c1_6 (c1_6 * c2_6) (by rw [hfix_c1, hfix_c12]; omega)
  have hd_3_5a : Disjoint C3 C5a := hdisj_by_fix c1_6 f5_6 (by rw [hfix_c1, hfix_f5]; omega)
  have hd_3_5b : Disjoint C3 C5b := hdisj_by_fix c1_6 (f5_6 ^ 2) (by rw [hfix_c1, hfix_f52]; omega)
  have hd_33_5a : Disjoint C33 C5a := hdisj_by_fix (c1_6 * c2_6) f5_6 (by rw [hfix_c12, hfix_f5]; omega)
  have hd_33_5b : Disjoint C33 C5b := hdisj_by_fix (c1_6 * c2_6) (f5_6 ^ 2) (by rw [hfix_c12, hfix_f52]; omega)
  let U : Finset (alternatingGroup (Fin 6)) := insert 1 (C3 ∪ C33 ∪ C5a ∪ C5b)
  have h1_not_rest : (1 : alternatingGroup (Fin 6)) ∉ C3 ∪ C33 ∪ C5a ∪ C5b := by
    simp [h1_not_C3, h1_not_C33, h1_not_C5a, h1_not_C5b]
  have hsum_U_norm : ∑ g ∈ U, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 360 := by
    simp only [U, Finset.sum_insert h1_not_rest]
    rw [Finset.sum_union (by simp [Finset.disjoint_union_left, hd_3_5b, hd_33_5b, hC5_disj]),
      Finset.sum_union (by simp [Finset.disjoint_union_left, hd_3_5a, hd_33_5a]),
      Finset.sum_union hd_3_33]
    have h1v : ‖LinearMap.trace ℂ V (ρ 1)‖ ^ 2 = 16 := by
      rw [map_one, show (1 : V →ₗ[ℂ] V) = LinearMap.id from rfl, LinearMap.trace_id, hdim]; norm_num
    have h3v : ∑ g ∈ C3, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 40 * ‖LinearMap.trace ℂ V (ρ c1_6)‖ ^ 2 := by
      have hc : ∀ g ∈ C3, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = ‖LinearMap.trace ℂ V (ρ c1_6)‖ ^ 2 := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, show C3.card = 40 from card_conj_c1_6, nsmul_eq_mul]; norm_num
    have h33v : ∑ g ∈ C33, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 40 * ‖LinearMap.trace ℂ V (ρ (c1_6 * c2_6))‖ ^ 2 := by
      have hc : ∀ g ∈ C33, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = ‖LinearMap.trace ℂ V (ρ (c1_6 * c2_6))‖ ^ 2 := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, show C33.card = 40 from card_conj_c12_6, nsmul_eq_mul]; norm_num
    have h5av : ∑ g ∈ C5a, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 72 := by
      have hc : ∀ g ∈ C5a, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 1 := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj, htr_f5.1]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hC5a_card, nsmul_eq_mul]; norm_num
    have h5bv : ∑ g ∈ C5b, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 72 := by
      have hc : ∀ g ∈ C5b, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 1 := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj, htr_f5.2]; norm_num
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hC5b_card, nsmul_eq_mul]; norm_num
    rw [h1v, h3v, h33v, h5av, h5bv]
    linarith
  have houtside_zero : ∀ g : alternatingGroup (Fin 6), g ∉ U → LinearMap.trace ℂ V (ρ g) = 0 := by
    have hall : ∑ g : alternatingGroup (Fin 6), ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 360 := by
      have hC := (isIrred_iff_sum_trace_mul_inv ρ).mp hirr
      have hC' : ((∑ g : alternatingGroup (Fin 6), ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 : ℝ) : ℂ) = 360 := by
        rw [Complex.ofReal_sum, ← show (Fintype.card (alternatingGroup (Fin 6)) : ℂ) = 360 by
          rw [card_A6]; norm_num, ← hC]
        exact Finset.sum_congr rfl (fun g _ => (trace_mul_inv_eq_norm_sq ρ g).symm)
      exact_mod_cast hC'
    have hsdiff : ∑ g ∈ Finset.univ \ U, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 0 := by
      have hadd := Finset.sum_sdiff (Finset.subset_univ U) (f := fun g => ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2)
      rw [hsum_U_norm, hall] at hadd
      linarith
    intro g hg
    have hmem : g ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g, hg⟩
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hsdiff g hmem
    have hn0 : ‖LinearMap.trace ℂ V (ρ g)‖ = 0 := sq_eq_zero_iff.mp h0
    exact norm_eq_zero.mp hn0
  -- Step 4: Contradict `∑_{g ∈ A_6} tr(ρ g) = 0`!
  have hsum_zero := sum_trace_eq_zero_of_nontrivial_irred ρ hirr hnontriv
  have hsum_eq : ∑ g : alternatingGroup (Fin 6), LinearMap.trace ℂ V (ρ g) = -180 := by
    have hadd := Finset.sum_sdiff (Finset.subset_univ U) (f := fun g => LinearMap.trace ℂ V (ρ g))
    have hrest : ∑ g ∈ Finset.univ \ U, LinearMap.trace ℂ V (ρ g) = 0 :=
      Finset.sum_eq_zero (fun g hg => houtside_zero g (Finset.mem_sdiff.mp hg).2)
    rw [hrest, zero_add] at hadd
    rw [← hadd]
    simp only [U, Finset.sum_insert h1_not_rest]
    rw [Finset.sum_union (by simp [Finset.disjoint_union_left, hd_3_5b, hd_33_5b, hC5_disj]),
      Finset.sum_union (by simp [Finset.disjoint_union_left, hd_3_5a, hd_33_5a]),
      Finset.sum_union hd_3_33]
    have h1v : LinearMap.trace ℂ V (ρ 1) = 4 := by
      rw [map_one, show (1 : V →ₗ[ℂ] V) = LinearMap.id from rfl, LinearMap.trace_id, hdim]; norm_num
    have h3v : ∑ g ∈ C3, LinearMap.trace ℂ V (ρ g) = 40 * LinearMap.trace ℂ V (ρ c1_6) := by
      have hc : ∀ g ∈ C3, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (ρ c1_6) := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, show C3.card = 40 from card_conj_c1_6, nsmul_eq_mul]; norm_num
    have h33v : ∑ g ∈ C33, LinearMap.trace ℂ V (ρ g) = 40 * LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) := by
      have hc : ∀ g ∈ C33, LinearMap.trace ℂ V (ρ g) = LinearMap.trace ℂ V (ρ (c1_6 * c2_6)) := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, show C33.card = 40 from card_conj_c12_6, nsmul_eq_mul]; norm_num
    have h5av : ∑ g ∈ C5a, LinearMap.trace ℂ V (ρ g) = -72 := by
      have hc : ∀ g ∈ C5a, LinearMap.trace ℂ V (ρ g) = -1 := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj, htr_f5.1]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hC5a_card, nsmul_eq_mul]; norm_num
    have h5bv : ∑ g ∈ C5b, LinearMap.trace ℂ V (ρ g) = -72 := by
      have hc : ∀ g ∈ C5b, LinearMap.trace ℂ V (ρ g) = -1 := by
        intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj, htr_f5.2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, hC5b_card, nsmul_eq_mul]; norm_num
    rw [h1v, h3v, h33v, h5av, h5bv]
    linear_combination 40 * ht_sum
  rw [hsum_eq] at hsum_zero
  norm_num at hsum_zero

end Alt6MinDeg

section Alt7MinDeg

private def c7_7 : alternatingGroup (Fin 7) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4 *
    Equiv.swap 4 5 * Equiv.swap 5 6, by
    rw [Equiv.Perm.mem_alternatingGroup]
    simp only [map_mul, Equiv.Perm.sign_swap (show (0 : Fin 7) ≠ 1 by decide),
      Equiv.Perm.sign_swap (show (1 : Fin 7) ≠ 2 by decide),
      Equiv.Perm.sign_swap (show (2 : Fin 7) ≠ 3 by decide),
      Equiv.Perm.sign_swap (show (3 : Fin 7) ≠ 4 by decide),
      Equiv.Perm.sign_swap (show (4 : Fin 7) ≠ 5 by decide),
      Equiv.Perm.sign_swap (show (5 : Fin 7) ≠ 6 by decide)]
    decide⟩

private def sq7_7 : alternatingGroup (Fin 7) :=
  mkAltCycle3 1 2 4 (by decide) (by decide) (by decide) *
  mkAltCycle3 3 6 5 (by decide) (by decide) (by decide)

private def odd7_7 : Equiv.Perm (Fin 7) :=
  Equiv.swap 1 6 * Equiv.swap 2 5 * Equiv.swap 3 4

private lemma c7_7_apply : ∀ x : Fin 7, c7_7.1 x = ![1, 2, 3, 4, 5, 6, 0] x := by
  intro x; fin_cases x <;> decide

private lemma sq7_7_apply : ∀ x : Fin 7, sq7_7.1 x = ![0, 2, 4, 6, 1, 3, 5] x := by
  intro x; fin_cases x <;> decide

private lemma card_A7 : Fintype.card (alternatingGroup (Fin 7)) = 2520 := by
  have h := two_mul_card_alt (n := 7) (by norm_num)
  rw [Nat.card_eq_fintype_card] at h
  have hf : Nat.factorial 7 = 5040 := by decide
  rw [hf] at h
  omega

private lemma c7_7_pow : c7_7 ^ 7 = 1 := by
  apply Subtype.ext; apply Equiv.ext; intro x
  simp only [Subgroup.coe_pow, Subgroup.coe_one, Equiv.Perm.coe_pow, Equiv.Perm.coe_one, id_eq]
  fin_cases x <;> simp [Function.iterate_succ_apply', c7_7_apply]

private lemma c7_7_ne_one : c7_7 ≠ 1 := by
  intro h; have := congrArg (fun g : alternatingGroup (Fin 7) => g.1 0) h
  rw [c7_7_apply] at this; exact absurd this (by decide)

private lemma c7_7_conj_sq : sq7_7 * c7_7 * sq7_7⁻¹ = c7_7 ^ 2 := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext; apply Equiv.ext; intro x
  simp only [Subgroup.coe_mul, Subgroup.coe_pow, Equiv.Perm.coe_mul, Equiv.Perm.coe_pow,
    Function.comp_apply]
  fin_cases x <;> simp [Function.iterate_succ_apply', c7_7_apply, sq7_7_apply]

private lemma card_conj_c7_7 : (conjClassFinset c7_7).card = 360 := by
  have hmul := card_conjClassFinset_mul_cent c7_7
  rw [card_A7] at hmul
  have hcent : (centFinset c7_7).card = 7 := by
    trans (Finset.univ : Finset (Fin 7)).card
    · refine Finset.card_bij (fun h _ => (h : Equiv.Perm (Fin 7)) 0)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro h₁ hh₁ h₂ hh₂ heq
        have hcomm : ∀ (h : alternatingGroup (Fin 7)), h * c7_7 * h⁻¹ = c7_7 →
            ∀ x : Fin 7, h.1 (c7_7.1 x) = c7_7.1 (h.1 x) := by
          intro h hh x
          have h1 : h * c7_7 = c7_7 * h := by
            calc h * c7_7 = (h * c7_7 * h⁻¹) * h := by group
              _ = c7_7 * h := by rw [hh]
          exact congrArg (fun g : alternatingGroup (Fin 7) => (g : Equiv.Perm (Fin 7)) x) h1
        have hc1 := hcomm h₁ (mem_centFinset.mp hh₁)
        have hc2 := hcomm h₂ (mem_centFinset.mp hh₂)
        have h0 : h₁.1 0 = h₂.1 0 := heq
        have h1 : h₁.1 1 = h₂.1 1 := by rw [show (1 : Fin 7) = c7_7.1 0 by rw [c7_7_apply]; rfl, hc1, hc2, h0]
        have h2 : h₁.1 2 = h₂.1 2 := by rw [show (2 : Fin 7) = c7_7.1 1 by rw [c7_7_apply]; rfl, hc1, hc2, h1]
        have h3 : h₁.1 3 = h₂.1 3 := by rw [show (3 : Fin 7) = c7_7.1 2 by rw [c7_7_apply]; rfl, hc1, hc2, h2]
        have h4 : h₁.1 4 = h₂.1 4 := by rw [show (4 : Fin 7) = c7_7.1 3 by rw [c7_7_apply]; rfl, hc1, hc2, h3]
        have h5 : h₁.1 5 = h₂.1 5 := by rw [show (5 : Fin 7) = c7_7.1 4 by rw [c7_7_apply]; rfl, hc1, hc2, h4]
        have h6 : h₁.1 6 = h₂.1 6 := by rw [show (6 : Fin 7) = c7_7.1 5 by rw [c7_7_apply]; rfl, hc1, hc2, h5]
        apply Subtype.ext; apply Equiv.ext; intro x; fin_cases x <;> assumption
      · intro y _
        have hcomm_pow : ∀ k : ℕ, c7_7 ^ k * c7_7 * (c7_7 ^ k)⁻¹ = c7_7 := fun k => by
          rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]
        fin_cases y
        · exact ⟨1, mem_centFinset.mpr (by group), rfl⟩
        · exact ⟨c7_7 ^ 1, mem_centFinset.mpr (hcomm_pow 1), by simp [c7_7_apply]⟩
        · exact ⟨c7_7 ^ 2, mem_centFinset.mpr (hcomm_pow 2), by
            simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', c7_7_apply]⟩
        · exact ⟨c7_7 ^ 3, mem_centFinset.mpr (hcomm_pow 3), by
            simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', c7_7_apply]⟩
        · exact ⟨c7_7 ^ 4, mem_centFinset.mpr (hcomm_pow 4), by
            simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', c7_7_apply]⟩
        · exact ⟨c7_7 ^ 5, mem_centFinset.mpr (hcomm_pow 5), by
            simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', c7_7_apply]⟩
        · exact ⟨c7_7 ^ 6, mem_centFinset.mpr (hcomm_pow 6), by
            simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', c7_7_apply]⟩
    · decide
  rw [hcent] at hmul; omega

private lemma card_conj_c7_7_inv : (conjClassFinset c7_7⁻¹).card = 360 := by
  have hmul := card_conjClassFinset_mul_cent c7_7⁻¹
  rw [card_A7] at hmul
  have hcent_eq : centFinset c7_7⁻¹ = centFinset c7_7 := by
    ext h; simp only [mem_centFinset]
    constructor
    · intro h1
      have := congrArg Inv.inv h1; simpa [mul_assoc] using this
    · intro h1
      have := congrArg Inv.inv h1; simpa [mul_assoc] using this
  have h1 := card_conjClassFinset_mul_cent c7_7
  rw [card_A7, card_conj_c7_7] at h1
  have hc7 : (centFinset c7_7).card = 7 := by omega
  rw [hcent_eq, hc7] at hmul
  omega

private lemma disjoint_c7_7_inv :
    ¬ ∃ h : alternatingGroup (Fin 7), h * c7_7 * h⁻¹ = c7_7⁻¹ := by
  rintro ⟨h, hh⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 7), σ = odd7_7⁻¹ * h.1 := ⟨_, rfl⟩
  have hodd_app : ∀ x : Fin 7, odd7_7 x = ![0, 6, 5, 4, 3, 2, 1] x := by
    intro x; fin_cases x <;> decide
  have hc7inv : c7_7⁻¹ = c7_7 ^ 6 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', c7_7_pow])
  have hcomm : σ * c7_7.1 = c7_7.1 * σ := by
    have hodd : odd7_7 * c7_7.1 * odd7_7⁻¹ = c7_7⁻¹.1 := by
      rw [hc7inv, mul_inv_eq_iff_eq_mul]
      apply Equiv.ext; intro x
      simp only [Equiv.Perm.coe_mul, Subgroup.coe_pow, Equiv.Perm.coe_pow, Function.comp_apply]
      fin_cases x <;> simp [hodd_app, Function.iterate_succ_apply', c7_7_apply]
    have hh' : h.1 * c7_7.1 * h.1⁻¹ = c7_7⁻¹.1 := congrArg Subtype.val hh
    rw [hσ]
    calc odd7_7⁻¹ * h.1 * c7_7.1 = odd7_7⁻¹ * (h.1 * c7_7.1 * h.1⁻¹) * h.1 := by group
      _ = odd7_7⁻¹ * (odd7_7 * c7_7.1 * odd7_7⁻¹) * h.1 := by rw [hh', ← hodd]
      _ = c7_7.1 * (odd7_7⁻¹ * h.1) := by group
  have hstep : ∀ x : Fin 7, σ (c7_7.1 x) = c7_7.1 (σ x) := fun x =>
    congrArg (fun τ : Equiv.Perm (Fin 7) => τ x) hcomm
  have hpow : ∃ k : Fin 7, σ = (c7_7 ^ k.val).1 := by
    have hdet : ∀ (k : Fin 7), σ 0 = (c7_7 ^ k.val).1 0 → σ = (c7_7 ^ k.val).1 := by
      intro k hk0
      have hc2 : ∀ x : Fin 7, (c7_7 ^ k.val).1 (c7_7.1 x) = c7_7.1 ((c7_7 ^ k.val).1 x) := by
        intro x
        have : (c7_7 ^ k.val) * c7_7 = c7_7 * (c7_7 ^ k.val) := by rw [← pow_succ, ← pow_succ']
        exact congrArg (fun g : alternatingGroup (Fin 7) => (g : Equiv.Perm (Fin 7)) x) this
      have h1 : σ 1 = (c7_7 ^ k.val).1 1 := by rw [show (1 : Fin 7) = c7_7.1 0 by rw [c7_7_apply]; rfl, hstep, hc2, hk0]
      have h2 : σ 2 = (c7_7 ^ k.val).1 2 := by rw [show (2 : Fin 7) = c7_7.1 1 by rw [c7_7_apply]; rfl, hstep, hc2, h1]
      have h3 : σ 3 = (c7_7 ^ k.val).1 3 := by rw [show (3 : Fin 7) = c7_7.1 2 by rw [c7_7_apply]; rfl, hstep, hc2, h2]
      have h4 : σ 4 = (c7_7 ^ k.val).1 4 := by rw [show (4 : Fin 7) = c7_7.1 3 by rw [c7_7_apply]; rfl, hstep, hc2, h3]
      have h5 : σ 5 = (c7_7 ^ k.val).1 5 := by rw [show (5 : Fin 7) = c7_7.1 4 by rw [c7_7_apply]; rfl, hstep, hc2, h4]
      have h6 : σ 6 = (c7_7 ^ k.val).1 6 := by rw [show (6 : Fin 7) = c7_7.1 5 by rw [c7_7_apply]; rfl, hstep, hc2, h5]
      apply Equiv.ext; intro x; fin_cases x <;> assumption
    generalize hy : σ 0 = y
    fin_cases y
    · exact ⟨0, hdet 0 (by rw [hy]; rfl)⟩
    · exact ⟨1, hdet 1 (by rw [hy]; simp [c7_7_apply])⟩
    · exact ⟨2, hdet 2 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', c7_7_apply])⟩
    · exact ⟨3, hdet 3 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', c7_7_apply])⟩
    · exact ⟨4, hdet 4 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', c7_7_apply])⟩
    · exact ⟨5, hdet 5 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', c7_7_apply])⟩
    · exact ⟨6, hdet 6 (by rw [hy]; simp [Equiv.Perm.coe_pow,
        Function.iterate_succ_apply', c7_7_apply])⟩
  rcases hpow with ⟨k, hk⟩
  have hsign1 : Equiv.Perm.sign σ = 1 := by rw [hk]; exact Equiv.Perm.mem_alternatingGroup.mp (c7_7 ^ k.val).2
  have hh2 : Equiv.Perm.sign h.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp h.2
  have hsign2 : Equiv.Perm.sign σ = -1 := by
    rw [hσ, map_mul, map_inv, hh2, mul_one]
    have hodd_sgn : Equiv.Perm.sign odd7_7 = -1 := by
      simp only [odd7_7, map_mul,
        Equiv.Perm.sign_swap (show (1 : Fin 7) ≠ 6 by decide),
        Equiv.Perm.sign_swap (show (2 : Fin 7) ≠ 5 by decide),
        Equiv.Perm.sign_swap (show (3 : Fin 7) ≠ 4 by decide)]
      decide
    rw [hodd_sgn]; decide
  rw [hsign2] at hsign1; exact absurd hsign1 (by decide)

/-- Every nontrivial irreducible finite-dimensional complex representation of `A_7` has
    dimension at least `6`. -/
theorem alt7_min_deg {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin 7)) V) (hirr : IsIrred ρ)
    (hnontriv : ∃ g, ρ g ≠ 1) :
    6 ≤ Module.finrank ℂ V := by
  classical
  have hfaith := rep_faithful_of_nontrivial (by norm_num) ρ hnontriv
  -- Restrict to `A_6`: contains a nontrivial irreducible `A_6`-submodule of dim ≥ 5
  have h6_nt : ∃ g : alternatingGroup (Fin 6), (ρ.comp (altEmb 6)) g ≠ 1 := by
    refine ⟨c1_6, hfaith _ (fun h => c1_6_ne_one (altEmbOfEmb_injective _ (h.trans (map_one _).symm)))⟩
  obtain ⟨W, hW, _, hWirr, hWnt⟩ := exists_nontrivial_irred_sub (ρ.comp (altEmb 6)) h6_nt
  have hWge5 : 5 ≤ Module.finrank ℂ W := alt6_min_deg (subRep (ρ.comp (altEmb 6)) W hW) hWirr hWnt
  have hge5 : 5 ≤ Module.finrank ℂ V := hWge5.trans (Submodule.finrank_le W)
  by_contra hlt
  have hdim : Module.finrank ℂ V = 5 := by omega
  have : Nontrivial V := by rw [← Module.finrank_pos_iff (R := ℂ), hdim]; omega
  -- Decompose `ρ c7_7` into 7th-root-of-unity eigenspaces
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (7 : ℕ))
  have hζ7 : ζ ^ 7 = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    have : ((7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / ((7 : ℕ) : ℂ)) = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have hζne1 : ζ ≠ 1 := by
    intro h; dsimp only [ζ] at h; rw [Complex.exp_eq_one_iff] at h
    rcases h with ⟨k, hk⟩
    have hIm := congrArg Complex.im hk
    have hL : Complex.im (2 * Real.pi * Complex.I / ((7 : ℕ) : ℂ)) = 2 * Real.pi / 7 := by
      have : 2 * Real.pi * Complex.I / ((7 : ℕ) : ℂ) = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    have hR : Complex.im ((k : ℂ) * (2 * Real.pi * Complex.I)) = (k : ℝ) * (2 * Real.pi) := by
      have : (k : ℂ) * (2 * Real.pi * Complex.I) = (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this]; simp
    rw [hL, hR] at hIm
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hk7 : (7 : ℝ) * (k : ℝ) = 1 := by nlinarith
    have hkZ : (7 : ℤ) * k = 1 := by exact_mod_cast hk7
    omega
  have hcyc : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6 = 0 := by
    have hfac : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = 0 := by
      have : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 + ζ ^ 5 + ζ ^ 6) = ζ ^ 7 - 1 := by ring
      rw [this, hζ7, sub_self]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hζne1)
  have hζ_star : star ζ = ζ ^ 6 := by
    have hnorm : ‖ζ‖ = 1 := by
      have : 2 * Real.pi * Complex.I / ((7 : ℕ) : ℂ) = ((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [show ζ = Complex.exp (((2 * Real.pi / 7 : ℝ) : ℂ) * Complex.I) from congrArg Complex.exp this]
      exact Complex.norm_exp_ofReal_mul_I _
    have hns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hnorm]; norm_num
    have hmul : star ζ * ζ = 1 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, hns]; norm_num
    calc star ζ = star ζ * ζ ^ 7 := by rw [hζ7, mul_one]
      _ = (star ζ * ζ) * ζ ^ 6 := by ring
      _ = ζ ^ 6 := by rw [hmul, one_mul]
  have hT7 : (ρ c7_7) ^ 7 = 1 := by rw [← map_pow, c7_7_pow, map_one]
  have hdec := trace_pow_eq_one_decomp (ρ c7_7) (by norm_num : 0 < 7) hT7
  dsimp only at hdec
  let m : Fin 7 → ℕ := fun j => Module.finrank ℂ (LinearMap.ker (ρ c7_7 - (ζ ^ (j : ℕ)) • LinearMap.id))
  -- `sq7_7 * c7_7 * sq7_7⁻¹ = c7_7 ^ 2` gives `m j = m (4j mod 7)`
  have hconj_m : ∀ j k : Fin 7, (4 * j.val) % 7 = k.val → m j = m k := by
    intro j k hjk
    have hmul1 : c7_7 * sq7_7 = sq7_7 * c7_7 ^ 4 := by
      have hsq : sq7_7 * c7_7 = c7_7 ^ 2 * sq7_7 := by
        have := congrArg (· * sq7_7) c7_7_conj_sq; simpa [mul_assoc] using this
      have hsq4 : sq7_7 * c7_7 ^ 4 = c7_7 ^ 8 * sq7_7 := by
        calc sq7_7 * c7_7 ^ 4 = (sq7_7 * c7_7 ^ 4 * sq7_7⁻¹) * sq7_7 := by group
          _ = (sq7_7 * c7_7 * sq7_7⁻¹) ^ 4 * sq7_7 := by rw [conj_pow]
          _ = (c7_7 ^ 2) ^ 4 * sq7_7 := by rw [c7_7_conj_sq]
          _ = c7_7 ^ 8 * sq7_7 := by rw [← pow_mul]
      rw [show c7_7 ^ 8 = c7_7 by rw [show 8 = 7 + 1 from rfl, pow_add, c7_7_pow, one_mul, pow_one]] at hsq4
      exact hsq4.symm
    have hmul2 : c7_7 * sq7_7⁻¹ = sq7_7⁻¹ * c7_7 ^ 2 := by
      have hsq : sq7_7 * c7_7 = c7_7 ^ 2 * sq7_7 := by
        have := congrArg (· * sq7_7) c7_7_conj_sq; simpa [mul_assoc] using this
      calc c7_7 * sq7_7⁻¹ = sq7_7⁻¹ * (sq7_7 * c7_7) * sq7_7⁻¹ := by group
        _ = sq7_7⁻¹ * (c7_7 ^ 2 * sq7_7) * sq7_7⁻¹ := by rw [hsq]
        _ = sq7_7⁻¹ * c7_7 ^ 2 := by group
    have hζ1 : (ζ ^ j.val) ^ 4 = ζ ^ k.val := by
      rw [← pow_mul, mul_comm]
      have hdiv := Nat.div_add_mod (4 * j.val) 7
      rw [← hdiv, pow_add, pow_mul, hζ7, one_pow, one_mul, hjk]
    have hζ2 : (ζ ^ k.val) ^ 2 = ζ ^ j.val := by
      rw [← pow_mul, mul_comm]
      have hmod : (2 * k.val) % 7 = j.val := by omega
      have hdiv := Nat.div_add_mod (2 * k.val) 7
      rw [← hdiv, pow_add, pow_mul, hζ7, one_pow, one_mul, hmod]
    have hTpow : ∀ (r : ℕ) (lam : ℂ) (v : V), ρ c7_7 v = lam • v → (ρ c7_7 ^ r) v = lam ^ r • v := by
      intro r lam v hv
      induction r with
      | zero => simp
      | succ r ih => rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv, smul_smul, mul_comm, ← pow_succ']
    let e : LinearMap.ker (ρ c7_7 - (ζ ^ j.val) • LinearMap.id) ≃ₗ[ℂ]
        LinearMap.ker (ρ c7_7 - (ζ ^ k.val) • LinearMap.id) :=
      { toFun := fun v => ⟨ρ sq7_7 v.1, by
          have hv : ρ c7_7 v.1 = (ζ ^ j.val) • v.1 := by
            have := v.2; rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at this
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero]
          calc ρ c7_7 (ρ sq7_7 v.1) = ρ (c7_7 * sq7_7) v.1 := by rw [← Module.End.mul_apply, ← map_mul]
            _ = ρ (sq7_7 * c7_7 ^ 4) v.1 := by rw [hmul1]
            _ = ρ sq7_7 ((ρ c7_7 ^ 4) v.1) := by rw [map_mul, map_pow, Module.End.mul_apply]
            _ = ρ sq7_7 (((ζ ^ j.val) ^ 4) • v.1) := by rw [hTpow 4 _ v.1 hv]
            _ = (ζ ^ k.val) • ρ sq7_7 v.1 := by rw [hζ1, map_smul]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        invFun := fun v => ⟨ρ sq7_7⁻¹ v.1, by
          have hv : ρ c7_7 v.1 = (ζ ^ k.val) • v.1 := by
            have := v.2; rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at this
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero]
          calc ρ c7_7 (ρ sq7_7⁻¹ v.1) = ρ (c7_7 * sq7_7⁻¹) v.1 := by rw [← Module.End.mul_apply, ← map_mul]
            _ = ρ (sq7_7⁻¹ * c7_7 ^ 2) v.1 := by rw [hmul2]
            _ = ρ sq7_7⁻¹ ((ρ c7_7 ^ 2) v.1) := by rw [map_mul, map_pow, Module.End.mul_apply]
            _ = ρ sq7_7⁻¹ (((ζ ^ k.val) ^ 2) • v.1) := by rw [hTpow 2 _ v.1 hv]
            _ = (ζ ^ j.val) • ρ sq7_7⁻¹ v.1 := by rw [hζ2, map_smul]⟩
        left_inv := fun v => Subtype.ext (by
          change ρ sq7_7⁻¹ (ρ sq7_7 v.1) = v.1
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply])
        right_inv := fun v => Subtype.ext (by
          change ρ sq7_7 (ρ sq7_7⁻¹ v.1) = v.1
          rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]) }
    exact LinearEquiv.finrank_eq e
  have hm14 : m 1 = m 4 := hconj_m 1 4 (by decide)
  have hm42 : m 4 = m 2 := hconj_m 4 2 (by decide)
  have hm35 : m 3 = m 5 := hconj_m 3 5 (by decide)
  have hm56 : m 5 = m 6 := hconj_m 5 6 (by decide)
  have hsum_m : m 0 + 3 * m 1 + 3 * m 3 = 5 := by
    have h1 := hdec.1
    rw [hdim, Fin.sum_univ_seven] at h1
    change 5 = m 0 + m 1 + m 2 + m 3 + m 4 + m 5 + m 6 at h1
    omega
  have hm0_ne5 : m 0 ≠ 5 := by
    intro h5
    have htop : LinearMap.ker (ρ c7_7 - (ζ ^ (0 : ℕ)) • LinearMap.id) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [hdim]; exact h5)
    have h1 : ρ c7_7 = 1 := by
      ext v
      have hv : v ∈ LinearMap.ker (ρ c7_7 - (ζ ^ (0 : ℕ)) • LinearMap.id) := by rw [htop]; trivial
      rw [LinearMap.mem_ker, LinearMap.sub_apply, pow_zero, one_smul, LinearMap.id_apply,
        sub_eq_zero] at hv
      exact hv
    exact hfaith c7_7 c7_7_ne_one h1
  let α : ℂ := ζ + ζ ^ 2 + ζ ^ 4
  let β : ℂ := ζ ^ 3 + ζ ^ 5 + ζ ^ 6
  have hαβ_add : α + β = -1 := by linear_combination hcyc
  have hαβ_mul : α * β = 2 := by
    have h1 : α * β = 3 * ζ ^ 7 + ζ ^ 4 + ζ ^ 6 + ζ ^ 5 + ζ ^ 7 * ζ + ζ ^ 7 * ζ ^ 2 + ζ ^ 7 * ζ ^ 3 := by ring
    rw [h1, hζ7]; linear_combination hcyc
  have hα_star : star α = β := by
    simp only [α, β, star_add, star_pow, hζ_star]
    have h12 : (ζ ^ 6) ^ 2 = ζ ^ 5 := by
      calc (ζ ^ 6) ^ 2 = ζ ^ 7 * ζ ^ 5 := by ring
        _ = ζ ^ 5 := by rw [hζ7, one_mul]
    have h24 : (ζ ^ 6) ^ 4 = ζ ^ 3 := by
      calc (ζ ^ 6) ^ 4 = (ζ ^ 7) ^ 3 * ζ ^ 3 := by ring
        _ = ζ ^ 3 := by rw [hζ7, one_pow, one_mul]
    rw [h12, h24]; ring
  have hβ_star : star β = α := by rw [← hα_star, star_star]
  have htr_val : LinearMap.trace ℂ V (ρ c7_7) = (m 0 : ℂ) + (m 1 : ℂ) * α + (m 3 : ℂ) * β := by
    have h1 := hdec.2.1
    rw [Fin.sum_univ_seven] at h1
    change LinearMap.trace ℂ V (ρ c7_7) =
      (m 0 : ℂ) * ζ ^ 0 + (m 1 : ℂ) * ζ ^ 1 + (m 2 : ℂ) * ζ ^ 2 + (m 3 : ℂ) * ζ ^ 3 +
        (m 4 : ℂ) * ζ ^ 4 + (m 5 : ℂ) * ζ ^ 5 + (m 6 : ℂ) * ζ ^ 6 at h1
    rw [h1, ← hm42, ← hm14, ← hm56, ← hm35, pow_zero, mul_one, pow_one]
    dsimp only [α, β]; ring
  have hnorm_c7 : ‖LinearMap.trace ℂ V (ρ c7_7)‖ ^ 2 = 4 := by
    have hcases : (m 0 = 2 ∧ m 1 = 1 ∧ m 3 = 0) ∨ (m 0 = 2 ∧ m 1 = 0 ∧ m 3 = 1) := by omega
    have hC : ((‖LinearMap.trace ℂ V (ρ c7_7)‖ ^ 2 : ℝ) : ℂ) = 4 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def, htr_val]
      rcases hcases with ⟨h0, h1, h3⟩ | ⟨h0, h1, h3⟩
      · rw [h0, h1, h3]; simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_mul,
          zero_mul, add_zero, star_add, hα_star]
        have hst2 : star (2 : ℂ) = 2 := by simp
        rw [hst2]; linear_combination 2 * hαβ_add + hαβ_mul
      · rw [h0, h1, h3]; simp only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, one_mul,
          zero_mul, add_zero, star_add, hβ_star]
        have hst2 : star (2 : ℂ) = 2 := by simp
        rw [hst2]; linear_combination 2 * hαβ_add + hαβ_mul
    exact_mod_cast hC
  have hnorm_c7_inv : ‖LinearMap.trace ℂ V (ρ c7_7⁻¹)‖ ^ 2 = 4 := by
    rw [trace_inv_eq_star, norm_star, hnorm_c7]
  -- `L^2` bound on `{1} ∪ Class(c7_7) ∪ Class(c7_7⁻¹)` gives `25 + 360*4 + 360*4 = 2905 > 2520`!
  let C7a := conjClassFinset c7_7
  let C7b := conjClassFinset c7_7⁻¹
  have hdisj_ab : Disjoint C7a C7b := by
    rw [Finset.disjoint_left]
    intro x ha hb
    rcases mem_conjClassFinset.mp ha with ⟨h₁, rfl⟩
    rcases mem_conjClassFinset.mp hb with ⟨h₂, h2⟩
    apply disjoint_c7_7_inv
    refine ⟨h₂⁻¹ * h₁, ?_⟩
    calc (h₂⁻¹ * h₁) * c7_7 * (h₂⁻¹ * h₁)⁻¹ = h₂⁻¹ * (h₁ * c7_7 * h₁⁻¹) * h₂ := by group
      _ = h₂⁻¹ * (h₂ * c7_7⁻¹ * h₂⁻¹) * h₂ := by rw [h2]
      _ = c7_7⁻¹ := by group
  have h1_not_a : (1 : alternatingGroup (Fin 7)) ∉ C7a := by
    intro h; rcases mem_conjClassFinset.mp h with ⟨u, hu⟩
    have : c7_7 = 1 := by calc c7_7 = u⁻¹ * (u * c7_7 * u⁻¹) * u := by group
      _ = u⁻¹ * 1 * u := by rw [hu]
      _ = 1 := by group
    exact c7_7_ne_one this
  have h1_not_b : (1 : alternatingGroup (Fin 7)) ∉ C7b := by
    intro h; rcases mem_conjClassFinset.mp h with ⟨u, hu⟩
    have : c7_7⁻¹ = 1 := by calc c7_7⁻¹ = u⁻¹ * (u * c7_7⁻¹ * u⁻¹) * u := by group
      _ = u⁻¹ * 1 * u := by rw [hu]
      _ = 1 := by group
    exact c7_7_ne_one (inv_eq_one.mp this)
  have htr_conj : ∀ g h : alternatingGroup (Fin 7),
      LinearMap.trace ℂ V (ρ (h * g * h⁻¹)) = LinearMap.trace ℂ V (ρ g) := by
    intro g h
    rw [ρ.map_mul, LinearMap.trace_mul_comm, ← ρ.map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hle := sum_norm_sq_trace_le_card ρ hirr (insert 1 (C7a ∪ C7b))
  rw [card_A7, Finset.sum_insert (by simp [h1_not_a, h1_not_b]), Finset.sum_union hdisj_ab] at hle
  have h1v : ‖LinearMap.trace ℂ V (ρ 1)‖ ^ 2 = 25 := by
    rw [map_one, show (1 : V →ₗ[ℂ] V) = LinearMap.id from rfl, LinearMap.trace_id, hdim]; norm_num
  have hav : ∑ g ∈ C7a, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 360 * 4 := by
    have hc : ∀ g ∈ C7a, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 4 := by
      intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj, hnorm_c7]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, show C7a.card = 360 from card_conj_c7_7, nsmul_eq_mul]; norm_num
  have hbv : ∑ g ∈ C7b, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 360 * 4 := by
    have hc : ∀ g ∈ C7b, ‖LinearMap.trace ℂ V (ρ g)‖ ^ 2 = 4 := by
      intro g hg; rcases mem_conjClassFinset.mp hg with ⟨h, rfl⟩; rw [htr_conj, hnorm_c7_inv]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, show C7b.card = 360 from card_conj_c7_7_inv, nsmul_eq_mul]; norm_num
  rw [h1v, hav, hbv] at hle
  norm_num at hle

end Alt7MinDeg

end MO232254

namespace MO232254
open scoped BigOperators
open OMA.S_mo_232254

section StdRepNoExtend

set_option maxHeartbeats 800000 in
/-- For `n ≥ 6`, the `(n-1)`-dimensional standard representation of `A_n` cannot extend to a
    representation of `A_{n+1}` with `m3Of ρ (0 1 2) = 1`. -/
theorem alt_stdRep_no_extend {n : ℕ} (hn : 6 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin (n + 1))) V)
    (hm1 : m3Of ρ (mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by simp) (by simp) (by simp)) = 1)
    (heq : ∃ e : stdHyperplane (Fin n) ≃ₗ[ℂ] V,
      ∀ (g : alternatingGroup (Fin n)) (x : stdHyperplane (Fin n)),
        e (stdRep (alternatingGroup (Fin n)) (Fin n) g x) = ρ (altEmb n g) (e x)) :
    False := by
  classical
  rcases heq with ⟨e, he⟩
  -- Transport `ρ` to `W := stdHyperplane (Fin n)` via `e`
  let W := stdHyperplane (Fin n)
  let σ : Representation ℂ (alternatingGroup (Fin (n + 1))) W :=
    { toFun := fun g => (e.symm.toLinearMap.comp (ρ g)).comp e.toLinearMap
      map_one' := by ext x; simp
      map_mul' := fun g₁ g₂ => by ext x; simp [Module.End.mul_apply] }
  have hσ_emb : ∀ (g : alternatingGroup (Fin n)) (x : W),
      σ (altEmb n g) x = stdRep (alternatingGroup (Fin n)) (Fin n) g x := by
    intro g x
    change e.symm (ρ (altEmb n g) (e x)) = _
    rw [← he g x, LinearEquiv.symm_apply_apply]
  have hm3_σ : ∀ c : alternatingGroup (Fin (n + 1)), m3Of σ c = m3Of ρ c := by
    intro c
    let φ : LinearMap.ker (σ c - ω3 • LinearMap.id) ≃ₗ[ℂ]
        LinearMap.ker (ρ c - ω3 • LinearMap.id) :=
      { toFun := fun v => ⟨e v.1, by
          have hv : σ c v.1 = ω3 • v.1 := by
            have := v.2; rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at this
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero]
          have h1 : e (σ c v.1) = ρ c (e v.1) := by
            change e (e.symm (ρ c (e v.1))) = _; exact e.apply_symm_apply _
          rw [← h1, hv, map_smul]⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _)
        invFun := fun v => ⟨e.symm v.1, by
          have hv : ρ c v.1 = ω3 • v.1 := by
            have := v.2; rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
              LinearMap.id_apply, sub_eq_zero] at this
          rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            sub_eq_zero]
          change e.symm (ρ c (e (e.symm v.1))) = ω3 • e.symm v.1
          rw [e.apply_symm_apply, hv, map_smul]⟩
        left_inv := fun v => Subtype.ext (e.symm_apply_apply v.1)
        right_inv := fun v => Subtype.ext (e.apply_symm_apply v.1) }
    exact LinearEquiv.finrank_eq φ
  -- Special indices in `Fin n` and `Fin (n + 1)`
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let in3 : Fin n := ⟨n - 3, by omega⟩
  let in2 : Fin n := ⟨n - 2, by omega⟩
  let in1 : Fin n := ⟨n - 1, by omega⟩
  let jn2 : Fin (n + 1) := ⟨n - 2, by omega⟩
  let jn1 : Fin (n + 1) := ⟨n - 1, by omega⟩
  let jn : Fin (n + 1) := ⟨n, by omega⟩
  -- Key 3-cycle `c = (n-2, n-1, n) ∈ A_{n+1}`
  let c : alternatingGroup (Fin (n + 1)) :=
    mkAltCycle3 jn2 jn1 jn (by simp [jn2, jn1, Fin.ext_iff]; omega)
      (by simp [jn1, jn, Fin.ext_iff]; omega) (by simp [jn2, jn, Fin.ext_iff]; omega)
  have hc3 : c ^ 3 = 1 := mkAltCycle3_pow_three _ _ _
  have hcm1 : m3Of σ c = 1 := by
    obtain ⟨s, hs⟩ := conj_mkAltCycle3 (n := n + 1) (by omega)
      (a₁ := ⟨0, by omega⟩) (b₁ := ⟨1, by omega⟩) (c₁ := ⟨2, by omega⟩)
      (a₂ := jn2) (b₂ := jn1) (c₂ := jn)
      (by simp) (by simp) (by simp)
      (by simp [jn2, jn1, Fin.ext_iff]; omega)
      (by simp [jn1, jn, Fin.ext_iff]; omega)
      (by simp [jn2, jn, Fin.ext_iff]; omega)
    rw [← m3Of_eq_of_conj σ hs, hm3_σ, hm1]
  have hc_conj_inv : ∃ s : alternatingGroup (Fin (n + 1)), s * c * s⁻¹ = c⁻¹ := by
    rw [mkAltCycle3_inv]
    exact conj_mkAltCycle3 (by omega) _ _ _ _ _ _
  have hc_dec := m3Of_decomp σ c hc3 hc_conj_inv
  -- Embedding `K = A_{n-2} →* A_n →* A_{n+1}` acting on `{0, ..., n-3}`
  let ιK : Fin (n - 2) ↪ Fin n :=
    ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let embKn : alternatingGroup (Fin (n - 2)) →* alternatingGroup (Fin n) := altEmbOfEmb ιK
  let embK : alternatingGroup (Fin (n - 2)) →* alternatingGroup (Fin (n + 1)) :=
    (altEmb n).comp embKn
  have hKc_comm : ∀ k : alternatingGroup (Fin (n - 2)), embK k * c = c * embK k := by
    intro k
    have hfix : ∀ x : Fin (n + 1), x = jn2 ∨ x = jn1 ∨ x = jn →
        (embK k : Equiv.Perm (Fin (n + 1))) x = x := by
      intro x hx
      rcases hx with rfl | rfl | rfl
      · change permEmbOfEmb Fin.castSuccEmb (embKn k).1 (Fin.castSuccEmb in2) = jn2
        rw [permEmbOfEmb_apply_mem]
        apply Fin.ext
        change ((permEmbOfEmb ιK k.1 in2) : ℕ) = n - 2
        rw [permEmbOfEmb_apply_not_mem ιK k.1 (fun i h => by
          have h1 := congrArg Fin.val h; change i.val = n - 2 at h1; omega)]
      · change permEmbOfEmb Fin.castSuccEmb (embKn k).1 (Fin.castSuccEmb in1) = jn1
        rw [permEmbOfEmb_apply_mem]
        apply Fin.ext
        change ((permEmbOfEmb ιK k.1 in1) : ℕ) = n - 1
        rw [permEmbOfEmb_apply_not_mem ιK k.1 (fun i h => by
          have h1 := congrArg Fin.val h; change i.val = n - 1 at h1; omega)]
      · exact altEmb_fixes_last (embKn k)
    apply Subtype.ext; apply Equiv.ext; intro x
    change (embK k : Equiv.Perm (Fin (n + 1))) (c.1 x) = c.1 ((embK k : Equiv.Perm (Fin (n + 1))) x)
    by_cases hx1 : x = jn2
    · rw [hx1, hfix jn2 (Or.inl rfl), mkAltCycle3_apply_a, hfix jn1 (Or.inr (Or.inl rfl))]
    · by_cases hx2 : x = jn1
      · rw [hx2, hfix jn1 (Or.inr (Or.inl rfl)), mkAltCycle3_apply_b, hfix jn (Or.inr (Or.inr rfl))]
      · by_cases hx3 : x = jn
        · rw [hx3, hfix jn (Or.inr (Or.inr rfl)), mkAltCycle3_apply_c, hfix jn2 (Or.inl rfl)]
        · rw [mkAltCycle3_apply_other _ _ _ hx1 hx2 hx3]
          have hne1 : (embK k : Equiv.Perm (Fin (n + 1))) x ≠ jn2 := fun h =>
            hx1 ((embK k : Equiv.Perm (Fin (n + 1))).injective (h.trans (hfix jn2 (Or.inl rfl)).symm))
          have hne2 : (embK k : Equiv.Perm (Fin (n + 1))) x ≠ jn1 := fun h =>
            hx2 ((embK k : Equiv.Perm (Fin (n + 1))).injective (h.trans (hfix jn1 (Or.inr (Or.inl rfl))).symm))
          have hne3 : (embK k : Equiv.Perm (Fin (n + 1))) x ≠ jn := fun h =>
            hx3 ((embK k : Equiv.Perm (Fin (n + 1))).injective (h.trans (hfix jn (Or.inr (Or.inr rfl))).symm))
          rw [mkAltCycle3_apply_other _ _ _ hne1 hne2 hne3]
  -- Submodules `U₀` (supported on `{0, ..., n-3}`) and `F₀` (fixed by `K`)
  let U₀ : Submodule ℂ W :=
    { carrier := {v : W | v.1 in2 = 0 ∧ v.1 in1 = 0}
      add_mem' := fun ha hb => ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
      zero_mem' := ⟨rfl, rfl⟩
      smul_mem' := fun r v hv => ⟨by simp [hv.1], by simp [hv.2]⟩ }
  let F₀ : Submodule ℂ W := fixedSubmodule (σ.comp embK)
  -- Helper: coordinates of `stdRep g x`
  have hstd_coord : ∀ (g : alternatingGroup (Fin n)) (x : W) (i : Fin n),
      (stdRep (alternatingGroup (Fin n)) (Fin n) g x).1 i = x.1 (g⁻¹.1 i) := fun _ _ _ => rfl
  -- `embKn k` fixes `in2` and `in1`
  have hembKn_fix : ∀ (k : alternatingGroup (Fin (n - 2))),
      (embKn k).1 in2 = in2 ∧ (embKn k).1 in1 = in1 := fun k =>
    ⟨altEmbOfEmb_apply_not_mem ιK k (fun i h => by
        have h1 := congrArg Fin.val h; change i.val = n - 2 at h1; omega),
     altEmbOfEmb_apply_not_mem ιK k (fun i h => by
        have h1 := congrArg Fin.val h; change i.val = n - 1 at h1; omega)⟩
  have hU₀_inv : ∀ (k : alternatingGroup (Fin (n - 2))) (v : W), v ∈ U₀ → (σ.comp embK) k v ∈ U₀ := by
    intro k v hv
    change (σ (altEmb n (embKn k)) v).1 in2 = 0 ∧ (σ (altEmb n (embKn k)) v).1 in1 = 0
    rw [hσ_emb, hstd_coord, hstd_coord]
    have hinv : (embKn k)⁻¹ = embKn k⁻¹ := (map_inv embKn k).symm
    rw [hinv, (hembKn_fix k⁻¹).1, (hembKn_fix k⁻¹).2]
    exact hv
  -- `U₀` is isomorphic as an `A_{n-2}`-module to `stdHyperplane (Fin (n - 2))`
  let eU₀ : stdHyperplane (Fin (n - 2)) ≃ₗ[ℂ] U₀ :=
    { toFun := fun x =>
        ⟨⟨fun j => if h : j.val < n - 2 then x.1 ⟨j.val, h⟩ else 0, by
            change ∑ j : Fin n, (if h : j.val < n - 2 then x.1 ⟨j.val, h⟩ else 0) = 0
            have hsum : (∑ j : Fin n, if h : j.val < n - 2 then x.1 ⟨j.val, h⟩ else 0) =
                ∑ i : Fin (n - 2), x.1 i := by
              have hfilt : (∑ j : Fin n, if h : j.val < n - 2 then x.1 ⟨j.val, h⟩ else 0) =
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 2),
                    if h : j.val < n - 2 then x.1 ⟨j.val, h⟩ else 0 := by
                symm; apply Finset.sum_subset (Finset.filter_subset _ _)
                intro j _ hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
                exact dif_neg hj
              rw [hfilt]; symm
              refine Finset.sum_bij (fun i _ => ιK i) ?_ ?_ ?_ ?_
              · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
              · intro i₁ _ i₂ _ h; exact ιK.injective h
              · intro j hj
                have hlt : j.val < n - 2 := (Finset.mem_filter.mp hj).2
                exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
              · intro i _
                have hi : (ιK i).val < n - 2 := i.isLt
                rw [dif_pos hi]; rfl
            rw [hsum]; exact x.2⟩,
          ⟨by dsimp; rw [dif_neg (by dsimp [in2]; omega)],
           by dsimp; rw [dif_neg (by dsimp [in1]; omega)]⟩⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (funext fun j => by
        dsimp; split_ifs <;> simp))
      map_smul' := fun r x => Subtype.ext (Subtype.ext (funext fun j => by
        dsimp; split_ifs <;> simp))
      invFun := fun v =>
        ⟨fun i => v.1.1 (ιK i), by
          change ∑ i : Fin (n - 2), v.1.1 (ιK i) = 0
          have hsum : (∑ j : Fin n, v.1.1 j) = ∑ i : Fin (n - 2), v.1.1 (ιK i) := by
            have hfilt : (∑ j : Fin n, v.1.1 j) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n - 2), v.1.1 j := by
              symm; apply Finset.sum_subset (Finset.filter_subset _ _)
              intro j _ hj
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
              have hj2 : j = in2 ∨ j = in1 := by
                have := j.isLt; rcases (show j.val = n - 2 ∨ j.val = n - 1 by omega) with h | h
                · exact Or.inl (Fin.ext h)
                · exact Or.inr (Fin.ext h)
              rcases hj2 with rfl | rfl
              · exact v.2.1
              · exact v.2.2
            rw [hfilt]
            symm
            refine Finset.sum_bij (fun i _ => ιK i) ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩
            · intro i₁ _ i₂ _ h; exact ιK.injective h
            · intro j hj
              have hlt : j.val < n - 2 := (Finset.mem_filter.mp hj).2
              exact ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro i _; rfl
          rw [← hsum]; exact v.1.2⟩
      left_inv := fun x => Subtype.ext (funext fun i => by
        dsimp
        have hi : (ιK i).val < n - 2 := i.isLt
        rw [dif_pos hi]; rfl)
      right_inv := fun v => Subtype.ext (Subtype.ext (funext fun j => by
        dsimp
        split_ifs with hlt
        · rfl
        · have hj2 : j = in2 ∨ j = in1 := by
            have := j.isLt; rcases (show j.val = n - 2 ∨ j.val = n - 1 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases hj2 with rfl | rfl
          · exact v.2.1.symm
          · exact v.2.2.symm)) }
  have heU₀_eq : ∀ (k : alternatingGroup (Fin (n - 2))) (x : stdHyperplane (Fin (n - 2))),
      eU₀ (stdRep (alternatingGroup (Fin (n - 2))) (Fin (n - 2)) k x) =
        subRep (σ.comp embK) U₀ hU₀_inv k (eU₀ x) := by
    intro k x
    apply Subtype.ext; apply Subtype.ext; funext j
    change (if h : j.val < n - 2 then x.1 (k⁻¹.1 ⟨j.val, h⟩) else 0) =
      (σ (altEmb n (embKn k)) (eU₀ x).1).1 j
    rw [hσ_emb, hstd_coord]
    have hinv : (embKn k)⁻¹ = embKn k⁻¹ := (map_inv embKn k).symm
    rw [hinv]
    by_cases hlt : j.val < n - 2
    · have hj : j = ιK ⟨j.val, hlt⟩ := Fin.ext rfl
      rw [dif_pos hlt]
      conv_rhs => rw [hj]
      rw [altEmbOfEmb_apply_mem ιK k⁻¹]
      have hlt2 : (ιK (k⁻¹.1 ⟨j.val, hlt⟩)).val < n - 2 := (k⁻¹.1 ⟨j.val, hlt⟩).isLt
      change x.1 (k⁻¹.1 ⟨j.val, hlt⟩) =
        if h : (ιK (k⁻¹.1 ⟨j.val, hlt⟩)).val < n - 2 then x.1 ⟨_, h⟩ else 0
      rw [dif_pos hlt2]; rfl
    · have hnot : ∀ i : Fin (n - 2), ιK i ≠ j := fun i h => hlt (by
        have h1 := congrArg Fin.val h; change i.val = j.val at h1; omega)
      rw [dif_neg hlt, altEmbOfEmb_apply_not_mem ιK k⁻¹ hnot]
      change (0 : ℂ) = if h : j.val < n - 2 then x.1 ⟨j.val, h⟩ else 0
      rw [dif_neg hlt]
  have hU₀_irred : IsIrred (G := alternatingGroup (Fin (n - 2))) (V := U₀)
      (subRep (σ.comp embK) U₀ hU₀_inv) := by
    have hstd_irr := isIrred_stdRep_of_two_transitive (G := alternatingGroup (Fin (n - 2)))
      (α := Fin (n - 2)) (by rw [Fintype.card_fin]; omega) (isTwoTransitive_alt (by omega))
    intro S hS
    let S' : Submodule ℂ (stdHyperplane (Fin (n - 2))) := S.comap eU₀.toLinearMap
    have hS'_inv : ∀ (k : alternatingGroup (Fin (n - 2))) (x : stdHyperplane (Fin (n - 2))),
        x ∈ S' → stdRep (alternatingGroup (Fin (n - 2))) (Fin (n - 2)) k x ∈ S' := by
      intro k x hx
      change eU₀ (stdRep _ _ k x) ∈ S
      rw [heU₀_eq]; exact hS k (eU₀ x) hx
    rcases hstd_irr S' hS'_inv with hbot | htop
    · left; rw [Submodule.eq_bot_iff]; intro v hv
      have : eU₀.symm v ∈ S' := by change eU₀ (eU₀.symm v) ∈ S; rwa [eU₀.apply_symm_apply]
      rw [hbot, Submodule.mem_bot] at this
      have h0 := congrArg eU₀ this
      rw [eU₀.apply_symm_apply, eU₀.map_zero] at h0
      exact h0
    · right; rw [Submodule.eq_top_iff']; intro v
      have : eU₀.symm v ∈ S' := by rw [htop]; trivial
      change eU₀ (eU₀.symm v) ∈ S at this; rwa [eU₀.apply_symm_apply] at this
  have hU₀_dim : Module.finrank ℂ U₀ = n - 3 := by
    rw [← LinearEquiv.finrank_eq eU₀, finrank_stdHyperplane (by rw [Fintype.card_fin]; omega),
      Fintype.card_fin]
    omega
  -- Explicit basis vectors `u₁, u₂ ∈ F₀`
  let q : ℂ := ((n - 2 : ℕ) : ℂ)
  have hq_ne : q ≠ 0 := by dsimp only [q]; exact_mod_cast (show n - 2 ≠ 0 by omega)
  let u₁ : W := ⟨fun j => if j = in2 then 1 else if j = in1 then -1 else 0, by
    change ∑ j : Fin n, (if j = in2 then (1 : ℂ) else if j = in1 then -1 else 0) = 0
    have hne : in2 ≠ in1 := by simp [in2, in1, Fin.ext_iff]; omega
    have hsplit : ∀ j : Fin n, (if j = in2 then (1 : ℂ) else if j = in1 then -1 else 0) =
        (if j = in2 then 1 else 0) + (if j = in1 then -1 else 0) := fun j => by
      by_cases h1 : j = in2
      · subst h1; simp [hne]
      · simp [h1]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring⟩
  let u₂ : W := ⟨fun j => if j = in2 ∨ j = in1 then q else -2, by
    change ∑ j : Fin n, (if j = in2 ∨ j = in1 then q else -2) = 0
    have hne : in2 ≠ in1 := by simp [in2, in1, Fin.ext_iff]; omega
    have hsplit : ∀ j : Fin n, (if j = in2 ∨ j = in1 then q else (-2 : ℂ)) =
        (-2 : ℂ) + (if j = in2 then q + 2 else 0) + (if j = in1 then q + 2 else 0) := fun j => by
      by_cases h1 : j = in2
      · subst h1; simp [hne]
      · by_cases h2 : j = in1
        · subst h2; simp [h1]
        · simp [h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, nsmul_eq_mul]
    have hq_eq : q = (n : ℂ) - 2 := by
      dsimp only [q]; rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
    rw [hq_eq]; ring⟩
  have hu₁_F₀ : u₁ ∈ F₀ := by
    intro k
    apply Subtype.ext; funext j
    change (σ (altEmb n (embKn k)) u₁).1 j = u₁.1 j
    rw [hσ_emb, hstd_coord, ← map_inv]
    have hfix := hembKn_fix k⁻¹
    by_cases h2 : j = in2
    · rw [h2, hfix.1]
    · by_cases h1 : j = in1
      · rw [h1, hfix.2]
      · have hne2 : (embKn k⁻¹).1 j ≠ in2 := fun h => h2 ((embKn k⁻¹).1.injective (h.trans hfix.1.symm))
        have hne1 : (embKn k⁻¹).1 j ≠ in1 := fun h => h1 ((embKn k⁻¹).1.injective (h.trans hfix.2.symm))
        simp only [u₁, h2, h1, hne2, hne1, ↓reduceIte]
  have hu₂_F₀ : u₂ ∈ F₀ := by
    intro k
    apply Subtype.ext; funext j
    change (σ (altEmb n (embKn k)) u₂).1 j = u₂.1 j
    rw [hσ_emb, hstd_coord, ← map_inv]
    have hfix := hembKn_fix k⁻¹
    by_cases h2 : j = in2
    · rw [h2, hfix.1]
    · by_cases h1 : j = in1
      · rw [h1, hfix.2]
      · have hne2 : (embKn k⁻¹).1 j ≠ in2 := fun h => h2 ((embKn k⁻¹).1.injective (h.trans hfix.1.symm))
        have hne1 : (embKn k⁻¹).1 j ≠ in1 := fun h => h1 ((embKn k⁻¹).1.injective (h.trans hfix.2.symm))
        simp only [u₂, h2, h1, hne2, hne1, or_self, ↓reduceIte]
  have hu₁_in2 : u₁.1 in2 = 1 := by simp [u₁]
  have hu₁_in1 : u₁.1 in1 = -1 := by
    have hne : in1 ≠ in2 := by simp [in2, in1, Fin.ext_iff]; omega
    simp [u₁, hne]
  have hu₂_in2 : u₂.1 in2 = q := by simp [u₂]
  have hu₂_in1 : u₂.1 in1 = q := by simp [u₂]
  have hu₁_lt : ∀ j : Fin n, j.val < n - 2 → u₁.1 j = 0 := fun j hj => by
    have h2 : j ≠ in2 := by intro h; rw [h] at hj; dsimp [in2] at hj; omega
    have h1 : j ≠ in1 := by intro h; rw [h] at hj; dsimp [in1] at hj; omega
    simp [u₁, h2, h1]
  have hu₂_lt : ∀ j : Fin n, j.val < n - 2 → u₂.1 j = -2 := fun j hj => by
    have h2 : j ≠ in2 := by intro h; rw [h] at hj; dsimp [in2] at hj; omega
    have h1 : j ≠ in1 := by intro h; rw [h] at hj; dsimp [in1] at hj; omega
    simp [u₂, h2, h1]
  -- Explicit projection `v = v_U + α • u₁ + β • u₂` for every `v : W`
  have hdecomp_W : ∀ v : W,
      v - ((v.1 in2 - v.1 in1) / 2) • u₁ - ((v.1 in2 + v.1 in1) / (2 * q)) • u₂ ∈ U₀ := by
    intro v
    constructor
    · change v.1 in2 - ((v.1 in2 - v.1 in1) / 2) * u₁.1 in2 -
        ((v.1 in2 + v.1 in1) / (2 * q)) * u₂.1 in2 = 0
      rw [hu₁_in2, hu₂_in2]; field_simp [hq_ne]; ring
    · change v.1 in1 - ((v.1 in2 - v.1 in1) / 2) * u₁.1 in1 -
        ((v.1 in2 + v.1 in1) / (2 * q)) * u₂.1 in1 = 0
      rw [hu₁_in1, hu₂_in1]; field_simp [hq_ne]; ring
  -- `U₀ ⊓ F₀ = ⊥` (since `U₀` is irreducible and `K` acts nontrivially on `U₀`)
  have hU₀F₀_bot : U₀ ⊓ F₀ = ⊥ := by
    let S : Submodule ℂ U₀ := F₀.comap U₀.subtype
    have hS_inv : ∀ (k : alternatingGroup (Fin (n - 2))) (v : U₀),
        v ∈ S → subRep (σ.comp embK) U₀ hU₀_inv k v ∈ S := by
      intro k v hv
      change (σ.comp embK) k v.1 ∈ F₀
      have hkv : (σ.comp embK) k v.1 = v.1 := hv k
      rw [hkv]; exact hv
    have hS_ne_top : S ≠ ⊤ := by
      intro htop
      -- `v_test = e_0 - e_1 ∈ U₀` is NOT fixed by `(0 1 2) ∈ K`
      let k0 : alternatingGroup (Fin (n - 2)) :=
        mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
      let vt : W := ⟨fun j => if j = i0 then 1 else if j = i1 then -1 else 0, by
        change ∑ j : Fin n, (if j = i0 then (1 : ℂ) else if j = i1 then -1 else 0) = 0
        have hne : i0 ≠ i1 := by simp [i0, i1]
        have hsplit : ∀ j : Fin n, (if j = i0 then (1 : ℂ) else if j = i1 then -1 else 0) =
            (if j = i0 then 1 else 0) + (if j = i1 then -1 else 0) := fun j => by
          by_cases h1 : j = i0
          · subst h1; simp [hne]
          · simp [h1]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring⟩
      have hvt_U : vt ∈ U₀ := by
        have h02 : in2 ≠ i0 := fun h => by have := congrArg Fin.val h; change n - 2 = 0 at this; omega
        have h12 : in2 ≠ i1 := fun h => by have := congrArg Fin.val h; change n - 2 = 1 at this; omega
        have h01 : in1 ≠ i0 := fun h => by have := congrArg Fin.val h; change n - 1 = 0 at this; omega
        have h11 : in1 ≠ i1 := fun h => by have := congrArg Fin.val h; change n - 1 = 1 at this; omega
        exact ⟨by simp [vt, h02, h12], by simp [vt, h01, h11]⟩
      have hvt_F : vt ∈ F₀ := by
        have : (⟨vt, hvt_U⟩ : U₀) ∈ S := by rw [htop]; trivial
        exact this
      have hfix := congrArg (fun x : W => x.1 i2) (hvt_F k0)
      change (σ (altEmb n (embKn k0)) vt).1 i2 = vt.1 i2 at hfix
      rw [hσ_emb, hstd_coord, ← map_inv] at hfix
      have hi2 : i2 = ιK ⟨2, by omega⟩ := Fin.ext rfl
      have hk0inv : (embKn k0⁻¹).1 i2 = i1 := by
        rw [hi2, altEmbOfEmb_apply_mem ιK k0⁻¹]
        have h1 : k0⁻¹ = mkAltCycle3 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩
            (by simp) (by simp) (by simp) := mkAltCycle3_inv _ _ _
        rw [h1, mkAltCycle3_apply_b]
        rfl
      rw [hk0inv] at hfix
      have hL : vt.1 i1 = -1 := by simp [vt, i0, i1]
      have hR : vt.1 i2 = 0 := by simp [vt, i0, i1, i2]
      rw [hL, hR] at hfix
      norm_num at hfix
    have hS_bot : S = ⊥ := (hU₀_irred S hS_inv).resolve_right hS_ne_top
    rw [Submodule.eq_bot_iff]; intro v ⟨hvU, hvF⟩
    have : (⟨v, hvU⟩ : U₀) ∈ S := hvF
    rw [hS_bot, Submodule.mem_bot] at this
    exact congrArg Subtype.val this
  have hF₀_span : ∀ v ∈ F₀, v = ((v.1 in2 - v.1 in1) / 2) • u₁ + ((v.1 in2 + v.1 in1) / (2 * q)) • u₂ := by
    intro v hv
    have hmemU := hdecomp_W v
    have hmemF : v - ((v.1 in2 - v.1 in1) / 2) • u₁ - ((v.1 in2 + v.1 in1) / (2 * q)) • u₂ ∈ F₀ :=
      F₀.sub_mem (F₀.sub_mem hv (F₀.smul_mem _ hu₁_F₀)) (F₀.smul_mem _ hu₂_F₀)
    have h0 : v - ((v.1 in2 - v.1 in1) / 2) • u₁ - ((v.1 in2 + v.1 in1) / (2 * q)) • u₂ = 0 := by
      have hmem : v - ((v.1 in2 - v.1 in1) / 2) • u₁ - ((v.1 in2 + v.1 in1) / (2 * q)) • u₂ ∈ U₀ ⊓ F₀ :=
        ⟨hmemU, hmemF⟩
      rwa [hU₀F₀_bot, Submodule.mem_bot] at hmem
    have : v = ((v.1 in2 - v.1 in1) / 2) • u₁ + ((v.1 in2 + v.1 in1) / (2 * q)) • u₂ := by
      rw [sub_sub, sub_eq_zero] at h0; exact h0
    exact this
  -- `σ c` preserves `F₀` and `U₀`
  have hc_pres_F₀ : ∀ v ∈ F₀, σ c v ∈ F₀ := by
    intro v hv k
    change σ (embK k) (σ c v) = σ c v
    have hkv : σ (embK k) v = v := hv k
    rw [← Module.End.mul_apply, ← map_mul, hKc_comm k, map_mul, Module.End.mul_apply, hkv]
  have hc_pres_U₀ : ∀ v ∈ U₀, σ c v ∈ U₀ := by
    let Φ : U₀ →ₗ[ℂ] W :=
      { toFun := fun v =>
          (((σ c v.1).1 in2 - (σ c v.1).1 in1) / 2) • u₁ +
          (((σ c v.1).1 in2 + (σ c v.1).1 in1) / (2 * q)) • u₂
        map_add' := fun x y => by
          simp only [Submodule.coe_add, map_add, Submodule.coe_add, Pi.add_apply]
          rw [show (((σ c x.1).1 in2 + (σ c y.1).1 in2 - ((σ c x.1).1 in1 + (σ c y.1).1 in1)) / 2) =
            ((σ c x.1).1 in2 - (σ c x.1).1 in1) / 2 + ((σ c y.1).1 in2 - (σ c y.1).1 in1) / 2 by ring,
            show (((σ c x.1).1 in2 + (σ c y.1).1 in2 + ((σ c x.1).1 in1 + (σ c y.1).1 in1)) / (2 * q)) =
            ((σ c x.1).1 in2 + (σ c x.1).1 in1) / (2 * q) + ((σ c y.1).1 in2 + (σ c y.1).1 in1) / (2 * q) by ring,
            add_smul, add_smul]
          abel
        map_smul' := fun r x => by
          simp only [SetLike.val_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [show (r * (σ c x.1).1 in2 - r * (σ c x.1).1 in1) / 2 =
            r * (((σ c x.1).1 in2 - (σ c x.1).1 in1) / 2) by ring,
            show (r * (σ c x.1).1 in2 + r * (σ c x.1).1 in1) / (2 * q) =
            r * (((σ c x.1).1 in2 + (σ c x.1).1 in1) / (2 * q)) by ring,
            smul_add, smul_smul, smul_smul] }
    have hΦ_K : ∀ (k : alternatingGroup (Fin (n - 2))) (v : U₀),
        Φ (subRep (σ.comp embK) U₀ hU₀_inv k v) = Φ v := by
      intro k v
      have h1 : (σ c ((σ (embK k)) v.1)) = σ (embK k) (σ c v.1) := by
        rw [← Module.End.mul_apply, ← map_mul, ← hKc_comm k, map_mul, Module.End.mul_apply]
      have h2 : (σ c ((σ (embK k)) v.1)).1 in2 = (σ c v.1).1 in2 ∧
          (σ c ((σ (embK k)) v.1)).1 in1 = (σ c v.1).1 in1 := by
        rw [h1]
        change (σ (altEmb n (embKn k)) (σ c v.1)).1 in2 = _ ∧
          (σ (altEmb n (embKn k)) (σ c v.1)).1 in1 = _
        rw [hσ_emb, hstd_coord, hstd_coord, ← map_inv, (hembKn_fix k⁻¹).1, (hembKn_fix k⁻¹).2]
        exact ⟨rfl, rfl⟩
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, subRep]
      change (((σ c (σ (embK k) v.1)).1 in2 - (σ c (σ (embK k) v.1)).1 in1) / 2) • u₁ +
        (((σ c (σ (embK k) v.1)).1 in2 + (σ c (σ (embK k) v.1)).1 in1) / (2 * q)) • u₂ = _
      rw [h2.1, h2.2]
    have hker_inv : ∀ (k : alternatingGroup (Fin (n - 2))) (v : U₀),
        v ∈ LinearMap.ker Φ → subRep (σ.comp embK) U₀ hU₀_inv k v ∈ LinearMap.ker Φ := by
      intro k v hv; rw [LinearMap.mem_ker] at hv ⊢; rw [hΦ_K, hv]
    have hker_ne_bot : LinearMap.ker Φ ≠ ⊥ := by
      intro hbot
      let k0 : alternatingGroup (Fin (n - 2)) :=
        mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
      -- Pick any `v ∈ U₀` not fixed by `k0`
      let vt : W := ⟨fun j => if j = i0 then 1 else if j = i1 then -1 else 0, by
        change ∑ j : Fin n, (if j = i0 then (1 : ℂ) else if j = i1 then -1 else 0) = 0
        have hne : i0 ≠ i1 := by simp [i0, i1]
        have hsplit : ∀ j : Fin n, (if j = i0 then (1 : ℂ) else if j = i1 then -1 else 0) =
            (if j = i0 then 1 else 0) + (if j = i1 then -1 else 0) := fun j => by
          by_cases h1 : j = i0
          · subst h1; simp [hne]
          · simp [h1]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring⟩
      have hvt_U : vt ∈ U₀ := by
        have h02 : in2 ≠ i0 := fun h => by have := congrArg Fin.val h; change n - 2 = 0 at this; omega
        have h12 : in2 ≠ i1 := fun h => by have := congrArg Fin.val h; change n - 2 = 1 at this; omega
        have h01 : in1 ≠ i0 := fun h => by have := congrArg Fin.val h; change n - 1 = 0 at this; omega
        have h11 : in1 ≠ i1 := fun h => by have := congrArg Fin.val h; change n - 1 = 1 at this; omega
        exact ⟨by simp [vt, h02, h12], by simp [vt, h01, h11]⟩
      let v₀ : U₀ := ⟨vt, hvt_U⟩
      have hdiff_ker : subRep (σ.comp embK) U₀ hU₀_inv k0 v₀ - v₀ ∈ LinearMap.ker Φ := by
        rw [LinearMap.mem_ker]
        have hsub_eq : (subRep (σ.comp embK) U₀ hU₀_inv k0 v₀ - v₀ : U₀) =
            subRep (σ.comp embK) U₀ hU₀_inv k0 v₀ + (-1 : ℂ) • v₀ := by
          apply Subtype.ext; apply Subtype.ext; funext j
          change (σ (embK k0) vt).1 j - vt.1 j = (σ (embK k0) vt).1 j + (-1 : ℂ) * vt.1 j
          ring
        rw [hsub_eq, Φ.map_add, Φ.map_smul, hΦ_K, neg_one_smul, add_neg_cancel]
      rw [hbot, Submodule.mem_bot] at hdiff_ker
      have hdiff_val : σ (altEmb n (embKn k0)) vt - vt = 0 := congrArg (fun x : U₀ => x.1) hdiff_ker
      have hfix := congrArg (fun x : W => x.1 i2) (sub_eq_zero.mp hdiff_val)
      rw [hσ_emb, hstd_coord, ← map_inv] at hfix
      have hi2 : i2 = ιK ⟨2, by omega⟩ := Fin.ext rfl
      have hk0inv : (embKn k0⁻¹).1 i2 = i1 := by
        rw [hi2, altEmbOfEmb_apply_mem ιK k0⁻¹]
        have h1 : k0⁻¹ = mkAltCycle3 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩
            (by simp) (by simp) (by simp) := mkAltCycle3_inv _ _ _
        rw [h1, mkAltCycle3_apply_b]; rfl
      rw [hk0inv] at hfix
      have hL : vt.1 i1 = -1 := by simp [vt, i0, i1]
      have hR : vt.1 i2 = 0 := by simp [vt, i0, i1, i2]
      rw [hL, hR] at hfix; norm_num at hfix
    have hker_top : LinearMap.ker Φ = ⊤ := (hU₀_irred _ hker_inv).resolve_left hker_ne_bot
    intro v hv
    have hΦ0 : Φ ⟨v, hv⟩ = 0 := by
      have : (⟨v, hv⟩ : U₀) ∈ LinearMap.ker Φ := by rw [hker_top]; trivial
      exact this
    have hmem := hdecomp_W (σ c v)
    change σ c v - (((σ c v).1 in2 - (σ c v).1 in1) / 2) • u₁ -
      (((σ c v).1 in2 + (σ c v).1 in1) / (2 * q)) • u₂ ∈ U₀ at hmem
    have hsub0 : (((σ c v).1 in2 - (σ c v).1 in1) / 2) • u₁ +
        (((σ c v).1 in2 + (σ c v).1 in1) / (2 * q)) • u₂ = 0 := hΦ0
    rwa [sub_sub, hsub0, sub_zero] at hmem
  -- By Schur's lemma, `σ c` acts on `U₀` as a scalar `lam`, and `m3Of σ c = 1 < 3 ≤ dim U₀` forces `lam = 1`!
  have hc_id_U₀ : ∀ v ∈ U₀, σ c v = v := by
    let Tc : U₀ →ₗ[ℂ] U₀ :=
      { toFun := fun v => ⟨σ c v.1, hc_pres_U₀ v.1 v.2⟩
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    let Tc' : stdHyperplane (Fin (n - 2)) →ₗ[ℂ] stdHyperplane (Fin (n - 2)) :=
      eU₀.symm.toLinearMap.comp (Tc.comp eU₀.toLinearMap)
    have hstd_irr := isIrred_stdRep_of_two_transitive (G := alternatingGroup (Fin (n - 2)))
      (α := Fin (n - 2)) (by rw [Fintype.card_fin]; omega) (isTwoTransitive_alt (by omega))
    have : Nontrivial (stdHyperplane (Fin (n - 2))) := by
      rw [← Module.finrank_pos_iff (R := ℂ), finrank_stdHyperplane (by rw [Fintype.card_fin]; omega),
        Fintype.card_fin]
      omega
    obtain ⟨lam, hlam⟩ := schur_eq_smul (stdRep (alternatingGroup (Fin (n - 2))) (Fin (n - 2)))
      hstd_irr Tc' (fun k => by
        apply LinearMap.ext; intro x
        have hcomm : Tc (subRep (σ.comp embK) U₀ hU₀_inv k (eU₀ x)) =
            subRep (σ.comp embK) U₀ hU₀_inv k (Tc (eU₀ x)) := by
          apply Subtype.ext
          change σ c (σ (embK k) (eU₀ x).1) = σ (embK k) (σ c (eU₀ x).1)
          rw [← Module.End.mul_apply, ← map_mul, ← hKc_comm k, map_mul, Module.End.mul_apply]
        have hL : stdRep (alternatingGroup (Fin (n - 2))) (Fin (n - 2)) k (Tc' x) =
            eU₀.symm (subRep (σ.comp embK) U₀ hU₀_inv k (Tc (eU₀ x))) := by
          apply eU₀.injective
          rw [eU₀.apply_symm_apply, heU₀_eq]
          dsimp only [Tc', LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [eU₀.apply_symm_apply]
        have hR : Tc' (stdRep (alternatingGroup (Fin (n - 2))) (Fin (n - 2)) k x) =
            eU₀.symm (Tc (subRep (σ.comp embK) U₀ hU₀_inv k (eU₀ x))) := by
          dsimp only [Tc', LinearMap.comp_apply, LinearEquiv.coe_coe]
          rw [heU₀_eq]
        change stdRep (alternatingGroup (Fin (n - 2))) (Fin (n - 2)) k (Tc' x) =
          Tc' (stdRep (alternatingGroup (Fin (n - 2))) (Fin (n - 2)) k x)
        rw [hL, hR, hcomm])
    have hc_lam : ∀ v ∈ U₀, σ c v = lam • v := by
      intro v hv
      have h1 := congrArg (fun T : stdHyperplane (Fin (n - 2)) →ₗ[ℂ] stdHyperplane (Fin (n - 2)) =>
        (eU₀ (T (eU₀.symm ⟨v, hv⟩))).1) hlam
      have hL : (eU₀ (Tc' (eU₀.symm ⟨v, hv⟩))).1 = σ c v := by
        dsimp only [Tc', LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [eU₀.apply_symm_apply, eU₀.apply_symm_apply]
        rfl
      have hR : (eU₀ ((lam • LinearMap.id (R := ℂ)) (eU₀.symm ⟨v, hv⟩))).1 = lam • v := by
        change (eU₀ (lam • eU₀.symm ⟨v, hv⟩)).1 = lam • v
        have hsm : eU₀ (lam • eU₀.symm ⟨v, hv⟩) = lam • eU₀ (eU₀.symm ⟨v, hv⟩) :=
          eU₀.map_smul' lam (eU₀.symm ⟨v, hv⟩)
        rw [hsm, eU₀.apply_symm_apply]
        rfl
      exact hL.symm.trans (h1.trans hR)
    have : Nontrivial U₀ := by rw [← Module.finrank_pos_iff (R := ℂ), hU₀_dim]; omega
    have hlam3 : lam ^ 3 = 1 := by
      obtain ⟨v, hv0⟩ := exists_ne (0 : U₀)
      have h3 : (σ c ^ 3) v.1 = v.1 := by rw [← map_pow, hc3, map_one, Module.End.one_apply]
      have h3' : (σ c ^ 3) v.1 = (lam ^ 3) • v.1 := by
        have h2 : σ c (σ c v.1) = (lam * lam) • v.1 := by
          rw [hc_lam v.1 v.2, map_smul, hc_lam v.1 v.2, smul_smul]
        calc (σ c ^ 3) v.1 = σ c (σ c (σ c v.1)) := by simp [pow_succ, Module.End.mul_apply]
          _ = σ c ((lam * lam) • v.1) := by rw [h2]
          _ = (lam ^ 3) • v.1 := by rw [map_smul, hc_lam v.1 v.2, smul_smul]; ring_nf
      rw [h3'] at h3
      have hne_fun : v.1.1 ≠ 0 := fun h => hv0 (Subtype.ext (Subtype.ext h))
      obtain ⟨j, hj⟩ : ∃ j : Fin n, v.1.1 j ≠ 0 := by
        by_contra hall; push Not at hall; exact hne_fun (funext hall)
      have hcoord : lam ^ 3 * v.1.1 j = 1 * v.1.1 j := by
        have := congrArg (fun x : W => x.1 j) h3
        simpa [one_mul] using this
      exact mul_right_cancel₀ hj hcoord
    have hlam_cases : lam = 1 ∨ lam = ω3 ∨ lam = ω3 ^ 2 := by
      have hfac : (lam - 1) * (lam - ω3) * (lam - ω3 ^ 2) = 0 := by
        have h1 : (lam - 1) * (lam - ω3) * (lam - ω3 ^ 2) =
            (lam ^ 3 - 1) - (1 + ω3 + ω3 ^ 2) * (lam ^ 2 - lam) + (ω3 ^ 3 - 1) * lam - (ω3 ^ 3 - 1) := by
          ring
        rw [h1, hlam3, one_add_ω3_add_ω3_sq, ω3_pow_three]; ring
      rcases mul_eq_zero.mp hfac with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
      · exact Or.inr (Or.inr (sub_eq_zero.mp h3))
    rcases hlam_cases with hlam1 | hlamω | hlamω2
    · intro v hv; rw [hc_lam v hv, hlam1, one_smul]
    · exfalso
      have hle : U₀ ≤ LinearMap.ker (σ c - ω3 • LinearMap.id) := fun v hv => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          hc_lam v hv, hlamω, sub_self]
      have hfr := Submodule.finrank_mono hle
      rw [hU₀_dim] at hfr
      change n - 3 ≤ m3Of σ c at hfr
      omega
    · exfalso
      have hle : U₀ ≤ LinearMap.ker (σ c - (ω3 ^ 2) • LinearMap.id) := fun v hv => by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          hc_lam v hv, hlamω2, sub_self]
      have hfr := Submodule.finrank_mono hle
      rw [hU₀_dim, hc_dec.1, hcm1] at hfr
      omega
  -- Hence `ker(σ c - 1) = U₀`, so `σ c⁻¹ w = -w - σ c w` for all `w ∈ F₀`!
  have hker1_eq_U₀ : LinearMap.ker (σ c - LinearMap.id) = U₀ := by
    have hle : U₀ ≤ LinearMap.ker (σ c - LinearMap.id) := fun v hv => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, hc_id_U₀ v hv, sub_self]
    have hdimW : Module.finrank ℂ W = n - 1 := by
      rw [finrank_stdHyperplane (by rw [Fintype.card_fin]; omega), Fintype.card_fin]
    have hfr_eq : Module.finrank ℂ U₀ = Module.finrank ℂ (LinearMap.ker (σ c - LinearMap.id)) := by
      have := hc_dec.2.1; rw [hcm1, hdimW] at this; rw [hU₀_dim]; omega
    exact (Submodule.eq_of_le_of_finrank_eq hle hfr_eq).symm
  have hc_inv_F₀ : ∀ w ∈ F₀, σ c⁻¹ w = -w - σ c w := by
    intro w hw
    have hcinv_sq : c⁻¹ = c ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc3])
    have hsum_ker : w + σ c w + σ c⁻¹ w ∈ LinearMap.ker (σ c - LinearMap.id) := by
      have h1 : σ c (σ c w) = σ c⁻¹ w := by
        rw [hcinv_sq, map_pow, sq, Module.End.mul_apply]
      have h2 : σ c (σ c⁻¹ w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
        map_add, map_add, h1, h2]
      abel
    have hsum_F₀ : w + σ c w + σ c⁻¹ w ∈ F₀ := by
      rw [hcinv_sq, map_pow, sq, Module.End.mul_apply]
      exact F₀.add_mem (F₀.add_mem hw (hc_pres_F₀ w hw)) (hc_pres_F₀ _ (hc_pres_F₀ w hw))
    have h0 : w + σ c w + σ c⁻¹ w = 0 := by
      rw [hker1_eq_U₀] at hsum_ker
      have : w + σ c w + σ c⁻¹ w ∈ U₀ ⊓ F₀ := ⟨hsum_ker, hsum_F₀⟩
      rwa [hU₀F₀_bot, Submodule.mem_bot] at this
    calc σ c⁻¹ w = (w + σ c w + σ c⁻¹ w) - w - σ c w := by abel
      _ = -w - σ c w := by rw [h0]; abel
  -- Write `σ c u₁ = a • u₁ + c₀ • u₂` and `σ c u₂ = b • u₁ + d • u₂`
  let a : ℂ := ((σ c u₁).1 in2 - (σ c u₁).1 in1) / 2
  let c₀ : ℂ := ((σ c u₁).1 in2 + (σ c u₁).1 in1) / (2 * q)
  let b : ℂ := ((σ c u₂).1 in2 - (σ c u₂).1 in1) / 2
  let d : ℂ := ((σ c u₂).1 in2 + (σ c u₂).1 in1) / (2 * q)
  have hcu₁ : σ c u₁ = a • u₁ + c₀ • u₂ := hF₀_span _ (hc_pres_F₀ u₁ hu₁_F₀)
  have hcu₂ : σ c u₂ = b • u₁ + d • u₂ := hF₀_span _ (hc_pres_F₀ u₂ hu₂_F₀)
  -- Linear independence of `u₁, u₂`
  have hu_linind : ∀ x y : ℂ, x • u₁ + y • u₂ = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have h2 := congrArg (fun v : W => v.1 in2) hxy
    have h1 := congrArg (fun v : W => v.1 in1) hxy
    change x * u₁.1 in2 + y * u₂.1 in2 = 0 at h2
    change x * u₁.1 in1 + y * u₂.1 in1 = 0 at h1
    rw [hu₁_in2, hu₂_in2] at h2
    rw [hu₁_in1, hu₂_in1] at h1
    have hy0 : y = 0 := by
      have : 2 * q * y = 0 := by linear_combination h2 + h1
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero two_ne_zero hq_ne)
    have hx0 : x = 0 := by rw [hy0] at h2; linear_combination h2
    exact ⟨hx0, hy0⟩
  -- Step 1: `τ = (0 1)(n-2 n-1) ∈ A_n` conjugates `c ↦ c⁻¹`, giving `a = -1/2` and `d = -1/2`
  let τ₀ : alternatingGroup (Fin n) :=
    mkAltDoubleSwap i0 i1 in2 in1 (by simp [i0, i1]) (by simp [in2, in1, Fin.ext_iff]; omega)
  let τ : alternatingGroup (Fin (n + 1)) := altEmb n τ₀
  have hτ_inv : τ⁻¹ = τ := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul]; convert map_one (altEmb n)
    apply Subtype.ext; apply Equiv.ext; intro x
    change Equiv.swap i0 i1 (Equiv.swap in2 in1 (Equiv.swap i0 i1 (Equiv.swap in2 in1 x))) = x
    have hcomm_sw : ∀ y : Fin n, Equiv.swap in2 in1 (Equiv.swap i0 i1 y) =
        Equiv.swap i0 i1 (Equiv.swap in2 in1 y) := by
      have h02 : i0 ≠ in2 := fun h => by have := congrArg Fin.val h; change 0 = n - 2 at this; omega
      have h01' : i0 ≠ in1 := fun h => by have := congrArg Fin.val h; change 0 = n - 1 at this; omega
      have h12 : i1 ≠ in2 := fun h => by have := congrArg Fin.val h; change 1 = n - 2 at this; omega
      have h11' : i1 ≠ in1 := fun h => by have := congrArg Fin.val h; change 1 = n - 1 at this; omega
      intro y
      by_cases h0 : y = i0
      · subst h0
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h12 h11',
          Equiv.swap_apply_of_ne_of_ne h02 h01', Equiv.swap_apply_left]
      · by_cases h1 : y = i1
        · subst h1
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h02 h01',
            Equiv.swap_apply_of_ne_of_ne h12 h11', Equiv.swap_apply_right]
        · by_cases h2 : y = in2
          · subst h2
            rw [Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h01'.symm h11'.symm]
          · by_cases h3 : y = in1
            · subst h3
              rw [Equiv.swap_apply_of_ne_of_ne h01'.symm h11'.symm, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h2 h3,
                Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [hcomm_sw, Equiv.swap_apply_self, Equiv.swap_apply_self]
  have hτ_u₁ : σ τ u₁ = -u₁ := by
    rw [hσ_emb]; apply Subtype.ext; funext j; rw [hstd_coord]
    have hτ0inv : τ₀⁻¹ = τ₀ := altEmbOfEmb_injective Fin.castSuccEmb (by
      change altEmb n τ₀⁻¹ = altEmb n τ₀; rw [map_inv]; exact hτ_inv)
    rw [hτ0inv]
    change u₁.1 (Equiv.swap i0 i1 (Equiv.swap in2 in1 j)) = -u₁.1 j
    by_cases h2 : j = in2
    · subst h2
      have hne0 : in1 ≠ i0 := by simp [in1, i0, Fin.ext_iff]; omega
      have hne1 : in1 ≠ i1 := by simp [in1, i1, Fin.ext_iff]; omega
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne0 hne1, hu₁_in1, hu₁_in2]
    · by_cases h1 : j = in1
      · subst h1
        have hne0 : in2 ≠ i0 := by simp [in2, i0, Fin.ext_iff]; omega
        have hne1 : in2 ≠ i1 := by simp [in2, i1, Fin.ext_iff]; omega
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne0 hne1, hu₁_in2, hu₁_in1]; ring
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
        have hjlt : j.val < n - 2 := by
          have := j.isLt; have h2' : j.val ≠ n - 2 := fun h => h2 (Fin.ext h)
          have h1' : j.val ≠ n - 1 := fun h => h1 (Fin.ext h); omega
        have hswlt : (Equiv.swap i0 i1 j).val < n - 2 := by
          by_cases h0 : j = i0
          · rw [h0, Equiv.swap_apply_left]; dsimp [i1]; omega
          · by_cases h1' : j = i1
            · rw [h1', Equiv.swap_apply_right]; dsimp [i0]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1']; exact hjlt
        rw [hu₁_lt _ hswlt, hu₁_lt _ hjlt, neg_zero]
  have hτ_u₂ : σ τ u₂ = u₂ := by
    rw [hσ_emb]; apply Subtype.ext; funext j; rw [hstd_coord]
    have hτ0inv : τ₀⁻¹ = τ₀ := altEmbOfEmb_injective Fin.castSuccEmb (by
      change altEmb n τ₀⁻¹ = altEmb n τ₀; rw [map_inv]; exact hτ_inv)
    rw [hτ0inv]
    change u₂.1 (Equiv.swap i0 i1 (Equiv.swap in2 in1 j)) = u₂.1 j
    by_cases h2 : j = in2
    · subst h2
      have hne0 : in1 ≠ i0 := by simp [in1, i0, Fin.ext_iff]; omega
      have hne1 : in1 ≠ i1 := by simp [in1, i1, Fin.ext_iff]; omega
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hne0 hne1, hu₂_in1, hu₂_in2]
    · by_cases h1 : j = in1
      · subst h1
        have hne0 : in2 ≠ i0 := by simp [in2, i0, Fin.ext_iff]; omega
        have hne1 : in2 ≠ i1 := by simp [in2, i1, Fin.ext_iff]; omega
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hne0 hne1, hu₂_in2, hu₂_in1]
      · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
        have hjlt : j.val < n - 2 := by
          have := j.isLt; have h2' : j.val ≠ n - 2 := fun h => h2 (Fin.ext h)
          have h1' : j.val ≠ n - 1 := fun h => h1 (Fin.ext h); omega
        have hswlt : (Equiv.swap i0 i1 j).val < n - 2 := by
          by_cases h0 : j = i0
          · rw [h0, Equiv.swap_apply_left]; dsimp [i1]; omega
          · by_cases h1' : j = i1
            · rw [h1', Equiv.swap_apply_right]; dsimp [i0]; omega
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1']; exact hjlt
        rw [hu₂_lt _ hswlt, hu₂_lt _ hjlt]
  have hτ_conj_c : τ * c * τ⁻¹ = c⁻¹ := by
    rw [hτ_inv, mkAltCycle3_inv]
    have hτ_jn2 : τ.1 jn2 = jn1 := by
      change permEmbOfEmb Fin.castSuccEmb τ₀.1 (Fin.castSuccEmb in2) = Fin.castSuccEmb in1
      rw [permEmbOfEmb_apply_mem]; congr 1
      change Equiv.swap i0 i1 (Equiv.swap in2 in1 in2) = in1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp [in1, i0, Fin.ext_iff]; omega)
        (by simp [in1, i1, Fin.ext_iff]; omega)]
    have hτ_jn1 : τ.1 jn1 = jn2 := by
      change permEmbOfEmb Fin.castSuccEmb τ₀.1 (Fin.castSuccEmb in1) = Fin.castSuccEmb in2
      rw [permEmbOfEmb_apply_mem]; congr 1
      change Equiv.swap i0 i1 (Equiv.swap in2 in1 in1) = in2
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp [in2, i0, Fin.ext_iff]; omega)
        (by simp [in2, i1, Fin.ext_iff]; omega)]
    have hτ_jn : τ.1 jn = jn := altEmb_fixes_last τ₀
    apply Subtype.ext; apply Equiv.ext; intro x
    change τ.1 (c.1 (τ.1 x)) = (mkAltCycle3 jn2 jn jn1 _ _ _).1 x
    by_cases h1 : x = jn2
    · rw [h1, hτ_jn2, mkAltCycle3_apply_b, hτ_jn, mkAltCycle3_apply_a]
    · by_cases h2 : x = jn1
      · rw [h2, hτ_jn1, mkAltCycle3_apply_a, hτ_jn1, mkAltCycle3_apply_c]
      · by_cases h3 : x = jn
        · rw [h3, hτ_jn, mkAltCycle3_apply_c, hτ_jn2, mkAltCycle3_apply_b]
        · have hne1 : τ.1 x ≠ jn2 := fun h => h2 (τ.1.injective (h.trans hτ_jn1.symm))
          have hne2 : τ.1 x ≠ jn1 := fun h => h1 (τ.1.injective (h.trans hτ_jn2.symm))
          have hne3 : τ.1 x ≠ jn := fun h => h3 (τ.1.injective (h.trans hτ_jn.symm))
          rw [mkAltCycle3_apply_other _ _ _ hne1 hne2 hne3,
            mkAltCycle3_apply_other _ _ _ h1 h3 h2]
          have hττ : τ * τ = 1 := by calc τ * τ = τ⁻¹ * τ := by rw [hτ_inv]
            _ = 1 := inv_mul_cancel τ
          exact show (τ * τ).1 x = x by rw [hττ]; rfl
  have ha_eq : a = -(1 / 2 : ℂ) := by
    have h1 : σ c⁻¹ u₁ = -(1 + a) • u₁ + (-c₀) • u₂ := by
      rw [hc_inv_F₀ u₁ hu₁_F₀, hcu₁]; module
    have h2 : σ c⁻¹ u₁ = a • u₁ + (-c₀) • u₂ := by
      rw [← hτ_conj_c, hτ_inv, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        hτ_u₁, map_neg, hcu₁, map_neg, map_add, map_smul, map_smul, hτ_u₁, hτ_u₂]
      module
    have hdiff : (-(1 + a) - a) • u₁ + (0 : ℂ) • u₂ = 0 := by
      have : (-(1 + a) • u₁ + (-c₀) • u₂) - (a • u₁ + (-c₀) • u₂) = 0 := by
        rw [← h1, ← h2, sub_self]
      convert this using 1; module
    have ha0 := (hu_linind _ _ hdiff).1
    linear_combination -ha0 / 2
  have hd_eq : d = -(1 / 2 : ℂ) := by
    have h1 : σ c⁻¹ u₂ = (-b) • u₁ + (-(1 + d)) • u₂ := by
      rw [hc_inv_F₀ u₂ hu₂_F₀, hcu₂]; module
    have h2 : σ c⁻¹ u₂ = (-b) • u₁ + d • u₂ := by
      rw [← hτ_conj_c, hτ_inv, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
        hτ_u₂, hcu₂, map_add, map_smul, map_smul, hτ_u₁, hτ_u₂]
      module
    have hdiff : (0 : ℂ) • u₁ + (-(1 + d) - d) • u₂ = 0 := by
      have : ((-b) • u₁ + (-(1 + d)) • u₂) - ((-b) • u₁ + d • u₂) = 0 := by
        rw [← h1, ← h2, sub_self]
      convert this using 1; module
    have hd0 := (hu_linind _ _ hdiff).2
    linear_combination -hd0 / 2
  -- Helper formula for `R v := σ c v - v` on arbitrary `v : W`
  have hR_apply : ∀ v : W,
      σ c v = v +
        (((v.1 in2 - v.1 in1) / 2) * (a - 1) + ((v.1 in2 + v.1 in1) / (2 * q)) * b) • u₁ +
        (((v.1 in2 - v.1 in1) / 2) * c₀ + ((v.1 in2 + v.1 in1) / (2 * q)) * (d - 1)) • u₂ := by
    intro v
    let α := (v.1 in2 - v.1 in1) / 2
    let β := (v.1 in2 + v.1 in1) / (2 * q)
    let vU := v - α • u₁ - β • u₂
    have hvU : vU ∈ U₀ := hdecomp_W v
    have hv_eq : v = vU + α • u₁ + β • u₂ := by dsimp only [vU]; abel
    calc σ c v = σ c (vU + α • u₁ + β • u₂) := by rw [hv_eq]
      _ = σ c vU + α • σ c u₁ + β • σ c u₂ := by simp only [map_add, map_smul]
      _ = vU + α • (a • u₁ + c₀ • u₂) + β • (b • u₁ + d • u₂) := by
            rw [hc_id_U₀ vU hvU, hcu₁, hcu₂]
      _ = v + (α * (a - 1) + β * b) • u₁ + (α * c₀ + β * (d - 1)) • u₂ := by
            dsimp only [vU]; module
  -- Step 2: `p = (0 1)(n-3 n-2) ∈ A_n` satisfies `p c p⁻¹ = (n-3 n-1 n-2) * c`, determining `b, c₀`
  let p₀ : alternatingGroup (Fin n) :=
    mkAltDoubleSwap i0 i1 in3 in2 (by simp [i0, i1]) (by simp [in3, in2, Fin.ext_iff]; omega)
  let p : alternatingGroup (Fin (n + 1)) := altEmb n p₀
  let r₀ : alternatingGroup (Fin n) :=
    mkAltCycle3 in3 in1 in2 (by simp [in3, in1, Fin.ext_iff]; omega)
      (by simp [in1, in2, Fin.ext_iff]; omega) (by simp [in3, in2, Fin.ext_iff]; omega)
  let r : alternatingGroup (Fin (n + 1)) := altEmb n r₀
  have hp_inv : p⁻¹ = p := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul]; convert map_one (altEmb n)
    apply Subtype.ext; apply Equiv.ext; intro x
    change Equiv.swap i0 i1 (Equiv.swap in3 in2 (Equiv.swap i0 i1 (Equiv.swap in3 in2 x))) = x
    have hcomm_sw : ∀ y : Fin n, Equiv.swap in3 in2 (Equiv.swap i0 i1 y) =
        Equiv.swap i0 i1 (Equiv.swap in3 in2 y) := by
      have h03 : i0 ≠ in3 := fun h => by have := congrArg Fin.val h; change 0 = n - 3 at this; omega
      have h02 : i0 ≠ in2 := fun h => by have := congrArg Fin.val h; change 0 = n - 2 at this; omega
      have h13 : i1 ≠ in3 := fun h => by have := congrArg Fin.val h; change 1 = n - 3 at this; omega
      have h12 : i1 ≠ in2 := fun h => by have := congrArg Fin.val h; change 1 = n - 2 at this; omega
      intro y
      by_cases h0 : y = i0
      · subst h0
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h13 h12,
          Equiv.swap_apply_of_ne_of_ne h03 h02, Equiv.swap_apply_left]
      · by_cases h1 : y = i1
        · subst h1
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h03 h02,
            Equiv.swap_apply_of_ne_of_ne h13 h12, Equiv.swap_apply_right]
        · by_cases h2 : y = in3
          · subst h2
            rw [Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
          · by_cases h3 : y = in2
            · subst h3
              rw [Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]
            · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h2 h3,
                Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [hcomm_sw, Equiv.swap_apply_self, Equiv.swap_apply_self]
  have hp_rel : p * c * p⁻¹ = r * c := by
    rw [hp_inv]
    let jn3 : Fin (n + 1) := ⟨n - 3, by omega⟩
    have hp_jn3 : p.1 jn3 = jn2 := by
      change permEmbOfEmb Fin.castSuccEmb p₀.1 (Fin.castSuccEmb in3) = Fin.castSuccEmb in2
      rw [permEmbOfEmb_apply_mem]; congr 1
      change Equiv.swap i0 i1 (Equiv.swap in3 in2 in3) = in2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp [in2, i0, Fin.ext_iff]; omega)
        (by simp [in2, i1, Fin.ext_iff]; omega)]
    have hp_jn2 : p.1 jn2 = jn3 := by
      change permEmbOfEmb Fin.castSuccEmb p₀.1 (Fin.castSuccEmb in2) = Fin.castSuccEmb in3
      rw [permEmbOfEmb_apply_mem]; congr 1
      change Equiv.swap i0 i1 (Equiv.swap in3 in2 in2) = in3
      rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp [in3, i0, Fin.ext_iff]; omega)
        (by simp [in3, i1, Fin.ext_iff]; omega)]
    have hp_jn1 : p.1 jn1 = jn1 := by
      change permEmbOfEmb Fin.castSuccEmb p₀.1 (Fin.castSuccEmb in1) = Fin.castSuccEmb in1
      rw [permEmbOfEmb_apply_mem]; congr 1
      change Equiv.swap i0 i1 (Equiv.swap in3 in2 in1) = in1
      have hinner : Equiv.swap in3 in2 in1 = in1 :=
        Equiv.swap_apply_of_ne_of_ne (by simp [in1, in3, Fin.ext_iff]; omega)
          (by simp [in1, in2, Fin.ext_iff]; omega)
      rw [hinner, Equiv.swap_apply_of_ne_of_ne (by simp [in1, i0, Fin.ext_iff]; omega)
        (by simp [in1, i1, Fin.ext_iff]; omega)]
    have hp_jn : p.1 jn = jn := altEmb_fixes_last p₀
    have hr_jn3 : r.1 jn3 = jn1 := by
      change permEmbOfEmb Fin.castSuccEmb r₀.1 (Fin.castSuccEmb in3) = Fin.castSuccEmb in1
      rw [permEmbOfEmb_apply_mem]; congr 1; exact mkAltCycle3_apply_a _ _ _
    have hr_jn1 : r.1 jn1 = jn2 := by
      change permEmbOfEmb Fin.castSuccEmb r₀.1 (Fin.castSuccEmb in1) = Fin.castSuccEmb in2
      rw [permEmbOfEmb_apply_mem]; congr 1; exact mkAltCycle3_apply_b _ _ _
    have hr_jn2 : r.1 jn2 = jn3 := by
      change permEmbOfEmb Fin.castSuccEmb r₀.1 (Fin.castSuccEmb in2) = Fin.castSuccEmb in3
      rw [permEmbOfEmb_apply_mem]; congr 1; exact mkAltCycle3_apply_c _ _ _
    have hr_jn : r.1 jn = jn := altEmb_fixes_last r₀
    apply Subtype.ext; apply Equiv.ext; intro x
    change p.1 (c.1 (p.1 x)) = r.1 (c.1 x)
    by_cases h3 : x = jn3
    · rw [h3, hp_jn3, mkAltCycle3_apply_a, hp_jn1,
        mkAltCycle3_apply_other _ _ _ (by simp [jn3, jn2, Fin.ext_iff]; omega)
          (by simp [jn3, jn1, Fin.ext_iff]; omega) (by simp [jn3, jn, Fin.ext_iff]; omega), hr_jn3]
    · by_cases h2 : x = jn2
      · rw [h2, hp_jn2,
          mkAltCycle3_apply_other _ _ _ (by simp [jn3, jn2, Fin.ext_iff]; omega)
            (by simp [jn3, jn1, Fin.ext_iff]; omega) (by simp [jn3, jn, Fin.ext_iff]; omega),
          hp_jn3, mkAltCycle3_apply_a, hr_jn1]
      · by_cases h1 : x = jn1
        · rw [h1, hp_jn1, mkAltCycle3_apply_b, hp_jn, hr_jn]
        · by_cases h0 : x = jn
          · rw [h0, hp_jn, mkAltCycle3_apply_c, hp_jn2, hr_jn2]
          · have hne2 : p.1 x ≠ jn2 := fun h => h3 (p.1.injective (h.trans hp_jn3.symm))
            have hne1 : p.1 x ≠ jn1 := fun h => h1 (p.1.injective (h.trans hp_jn1.symm))
            have hne0 : p.1 x ≠ jn := fun h => h0 (p.1.injective (h.trans hp_jn.symm))
            rw [mkAltCycle3_apply_other _ _ _ hne2 hne1 hne0,
              mkAltCycle3_apply_other _ _ _ h2 h1 h0]
            have hpp : p * p = 1 := by calc p * p = p⁻¹ * p := by rw [hp_inv]
              _ = 1 := inv_mul_cancel p
            have hp2 : (p * p).1 x = x := by rw [hpp]; rfl
            have hr_fix : r.1 x = x := by
              have hxlt : x.val < n := by
                have := x.isLt; have : x.val ≠ n := fun h => h0 (Fin.ext h); omega
              let x' : Fin n := ⟨x.val, hxlt⟩
              have hxe : x = Fin.castSuccEmb x' := Fin.ext rfl
              rw [hxe]; change permEmbOfEmb Fin.castSuccEmb r₀.1 (Fin.castSuccEmb x') = _
              rw [permEmbOfEmb_apply_mem]; congr 1
              exact mkAltCycle3_apply_other _ _ _
                (fun h => h3 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
                (fun h => h1 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
                (fun h => h2 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
            change (p * p).1 x = r.1 x
            rw [hp2, hr_fix]
  -- Evaluate `p c p⁻¹ = r c` on `v_p = e_0 - e_{n-3} ∈ U₀`
  let vp : W := ⟨fun j => if j = i0 then 1 else if j = in3 then -1 else 0, by
    change ∑ j : Fin n, (if j = i0 then (1 : ℂ) else if j = in3 then -1 else 0) = 0
    have hne : i0 ≠ in3 := by simp [i0, in3, Fin.ext_iff]; omega
    have hsplit : ∀ j : Fin n, (if j = i0 then (1 : ℂ) else if j = in3 then -1 else 0) =
        (if j = i0 then 1 else 0) + (if j = in3 then -1 else 0) := fun j => by
      by_cases h1 : j = i0
      · subst h1; simp [hne]
      · simp [h1]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring⟩
  have hvp_U : vp ∈ U₀ := by
    have h20 : in2 ≠ i0 := fun h => by have := congrArg Fin.val h; change n - 2 = 0 at this; omega
    have h23 : in2 ≠ in3 := fun h => by have := congrArg Fin.val h; change n - 2 = n - 3 at this; omega
    have h10 : in1 ≠ i0 := fun h => by have := congrArg Fin.val h; change n - 1 = 0 at this; omega
    have h13 : in1 ≠ in3 := fun h => by have := congrArg Fin.val h; change n - 1 = n - 3 at this; omega
    exact ⟨by simp [vp, h20, h23], by simp [vp, h10, h13]⟩
  have hp0_inv : p₀⁻¹ = p₀ := altEmbOfEmb_injective Fin.castSuccEmb (by
    change altEmb n p₀⁻¹ = altEmb n p₀; rw [map_inv]; exact hp_inv)
  have hp0_in3 : p₀.1 in3 = in2 := by
    change Equiv.swap i0 i1 (Equiv.swap in3 in2 in3) = in2
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp [in2, i0, Fin.ext_iff]; omega)
      (by simp [in2, i1, Fin.ext_iff]; omega)]
  have hp0_in2 : p₀.1 in2 = in3 := by
    change Equiv.swap i0 i1 (Equiv.swap in3 in2 in2) = in3
    rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp [in3, i0, Fin.ext_iff]; omega)
      (by simp [in3, i1, Fin.ext_iff]; omega)]
  have hp0_in1 : p₀.1 in1 = in1 := by
    change Equiv.swap i0 i1 (Equiv.swap in3 in2 in1) = in1
    have hinner : Equiv.swap in3 in2 in1 = in1 :=
      Equiv.swap_apply_of_ne_of_ne (by simp [in1, in3, Fin.ext_iff]; omega)
        (by simp [in1, in2, Fin.ext_iff]; omega)
    rw [hinner, Equiv.swap_apply_of_ne_of_ne (by simp [in1, i0, Fin.ext_iff]; omega)
      (by simp [in1, i1, Fin.ext_iff]; omega)]
  have hvp_eq : σ p (σ c (σ p vp)) = σ r vp := by
    have h1 := congrArg (fun T : W →ₗ[ℂ] W => T vp) (congrArg σ hp_rel)
    simp only [hp_inv, map_mul, Module.End.mul_apply] at h1
    rw [hc_id_U₀ vp hvp_U] at h1
    exact h1
  let wp : W := σ p vp
  have hwp_in2 : wp.1 in2 = -1 := by
    change (σ (altEmb n p₀) vp).1 in2 = -1
    rw [hσ_emb, hstd_coord, hp0_inv, hp0_in2]
    simp [vp, i0, in3, Fin.ext_iff]; omega
  have hwp_in1 : wp.1 in1 = 0 := by
    change (σ (altEmb n p₀) vp).1 in1 = 0
    rw [hσ_emb, hstd_coord, hp0_inv, hp0_in1]
    exact hvp_U.2
  have heq_in1 : b / (2 * q) - q * c₀ / 2 = -1 := by
    have h1 := congrArg (fun x : W => x.1 in1) hvp_eq
    change (σ (altEmb n p₀) (σ c wp)).1 in1 = (σ (altEmb n r₀) vp).1 in1 at h1
    rw [hσ_emb, hstd_coord, hp0_inv, hp0_in1, hσ_emb, hstd_coord] at h1
    have hr0_inv_in1 : r₀⁻¹.1 in1 = in3 := by
      have : r₀⁻¹ = mkAltCycle3 in3 in2 in1 (by simp [in3, in2, Fin.ext_iff]; omega)
          (by simp [in2, in1, Fin.ext_iff]; omega) (by simp [in3, in1, Fin.ext_iff]; omega) :=
        mkAltCycle3_inv _ _ _
      rw [this]; exact mkAltCycle3_apply_c _ _ _
    rw [hr0_inv_in1] at h1
    have hR_val : vp.1 in3 = -1 := by simp [vp, i0, in3, Fin.ext_iff]; omega
    rw [hR_val, hR_apply wp] at h1
    change wp.1 in1 +
      (((wp.1 in2 - wp.1 in1) / 2) * (a - 1) + ((wp.1 in2 + wp.1 in1) / (2 * q)) * b) * u₁.1 in1 +
      (((wp.1 in2 - wp.1 in1) / 2) * c₀ + ((wp.1 in2 + wp.1 in1) / (2 * q)) * (d - 1)) * u₂.1 in1 = -1 at h1
    rw [hwp_in2, hwp_in1, hu₁_in1, hu₂_in1, ha_eq, hd_eq] at h1
    field_simp [hq_ne] at h1
    have hbc : b - q ^ 2 * c₀ = -2 * q := by linear_combination h1 / 2
    calc b / (2 * q) - q * c₀ / 2 = (b - q ^ 2 * c₀) / (2 * q) := by field_simp [hq_ne]
      _ = (-2 * q) / (2 * q) := by rw [hbc]
      _ = -1 := by field_simp [hq_ne]
  have heq_in3 : -b / (2 * q) - q * c₀ / 2 = -(1 / 2 : ℂ) := by
    have h1 := congrArg (fun x : W => x.1 in3) hvp_eq
    change (σ (altEmb n p₀) (σ c wp)).1 in3 = (σ (altEmb n r₀) vp).1 in3 at h1
    rw [hσ_emb, hstd_coord, hp0_inv, hp0_in3, hσ_emb, hstd_coord] at h1
    have hr0_inv_in3 : r₀⁻¹.1 in3 = in2 := by
      have : r₀⁻¹ = mkAltCycle3 in3 in2 in1 (by simp [in3, in2, Fin.ext_iff]; omega)
          (by simp [in2, in1, Fin.ext_iff]; omega) (by simp [in3, in1, Fin.ext_iff]; omega) :=
        mkAltCycle3_inv _ _ _
      rw [this]; exact mkAltCycle3_apply_a _ _ _
    rw [hr0_inv_in3] at h1
    have hR_val : vp.1 in2 = 0 := hvp_U.1
    rw [hR_val, hR_apply wp] at h1
    change wp.1 in2 +
      (((wp.1 in2 - wp.1 in1) / 2) * (a - 1) + ((wp.1 in2 + wp.1 in1) / (2 * q)) * b) * u₁.1 in2 +
      (((wp.1 in2 - wp.1 in1) / 2) * c₀ + ((wp.1 in2 + wp.1 in1) / (2 * q)) * (d - 1)) * u₂.1 in2 = 0 at h1
    rw [hwp_in2, hwp_in1, hu₁_in2, hu₂_in2, ha_eq, hd_eq] at h1
    field_simp [hq_ne] at h1
    have hbc : -b - q ^ 2 * c₀ = -q := by linear_combination h1 / 2
    calc -b / (2 * q) - q * c₀ / 2 = (-b - q ^ 2 * c₀) / (2 * q) := by field_simp [hq_ne]
      _ = (-q) / (2 * q) := by rw [hbc]
      _ = -(1 / 2 : ℂ) := by field_simp [hq_ne]
  have hb_eq : b = -(q / 2) := by
    have h1 : b / q = -(1 / 2 : ℂ) := by linear_combination heq_in1 - heq_in3
    field_simp [hq_ne] at h1 ⊢
    linear_combination h1
  have hc₀_eq : c₀ = 3 / (2 * q) := by
    have h1 : -(q * c₀) = -(3 / 2 : ℂ) := by linear_combination heq_in1 + heq_in3
    field_simp [hq_ne] at h1 ⊢
    linear_combination -h1
  -- Step 3: `g = (0, n-2, n-1) ∈ A_n` satisfies `(c * g)^2 = 1`, contradicting `((σ c ∘ σ g)^2 u₁)(0) = -1 - 3/q ≠ 0`!
  let g₀ : alternatingGroup (Fin n) :=
    mkAltCycle3 i0 in2 in1 (by simp [i0, in2, Fin.ext_iff]; omega)
      (by simp [in2, in1, Fin.ext_iff]; omega) (by simp [i0, in1, Fin.ext_iff]; omega)
  let g : alternatingGroup (Fin (n + 1)) := altEmb n g₀
  have hcg_sq : (c * g) ^ 2 = 1 := by
    let j0 : Fin (n + 1) := ⟨0, by omega⟩
    have hg_j0 : g.1 j0 = jn2 := by
      change permEmbOfEmb Fin.castSuccEmb g₀.1 (Fin.castSuccEmb i0) = Fin.castSuccEmb in2
      rw [permEmbOfEmb_apply_mem]; congr 1; exact mkAltCycle3_apply_a _ _ _
    have hg_jn2 : g.1 jn2 = jn1 := by
      change permEmbOfEmb Fin.castSuccEmb g₀.1 (Fin.castSuccEmb in2) = Fin.castSuccEmb in1
      rw [permEmbOfEmb_apply_mem]; congr 1; exact mkAltCycle3_apply_b _ _ _
    have hg_jn1 : g.1 jn1 = j0 := by
      change permEmbOfEmb Fin.castSuccEmb g₀.1 (Fin.castSuccEmb in1) = Fin.castSuccEmb i0
      rw [permEmbOfEmb_apply_mem]; congr 1; exact mkAltCycle3_apply_c _ _ _
    have hg_jn : g.1 jn = jn := altEmb_fixes_last g₀
    have hcg_j0 : (c * g).1 j0 = jn1 := by
      change c.1 (g.1 j0) = jn1; rw [hg_j0]; exact mkAltCycle3_apply_a _ _ _
    have hcg_jn1 : (c * g).1 jn1 = j0 := by
      change c.1 (g.1 jn1) = j0; rw [hg_jn1]
      exact mkAltCycle3_apply_other _ _ _ (by simp [j0, jn2, Fin.ext_iff]; omega)
        (by simp [j0, jn1, Fin.ext_iff]; omega) (by simp [j0, jn, Fin.ext_iff]; omega)
    have hcg_jn2 : (c * g).1 jn2 = jn := by
      change c.1 (g.1 jn2) = jn; rw [hg_jn2]; exact mkAltCycle3_apply_b _ _ _
    have hcg_jn : (c * g).1 jn = jn2 := by
      change c.1 (g.1 jn) = jn2; rw [hg_jn]; exact mkAltCycle3_apply_c _ _ _
    apply Subtype.ext; apply Equiv.ext; intro x
    change (c * g).1 ((c * g).1 x) = x
    by_cases h0 : x = j0
    · rw [h0, hcg_j0, hcg_jn1]
    · by_cases h1 : x = jn1
      · rw [h1, hcg_jn1, hcg_j0]
      · by_cases h2 : x = jn2
        · rw [h2, hcg_jn2, hcg_jn]
        · by_cases h3 : x = jn
          · rw [h3, hcg_jn, hcg_jn2]
          · have hgx : g.1 x = x := by
              have hxlt : x.val < n := by
                have := x.isLt; have : x.val ≠ n := fun h => h3 (Fin.ext h); omega
              let x' : Fin n := ⟨x.val, hxlt⟩
              have hxe : x = Fin.castSuccEmb x' := Fin.ext rfl
              rw [hxe]; change permEmbOfEmb Fin.castSuccEmb g₀.1 (Fin.castSuccEmb x') = _
              rw [permEmbOfEmb_apply_mem]; congr 1
              exact mkAltCycle3_apply_other _ _ _
                (fun h => h0 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
                (fun h => h2 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
                (fun h => h1 (Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)))
            have hcgx : (c * g).1 x = x := by
              change c.1 (g.1 x) = x; rw [hgx]
              exact mkAltCycle3_apply_other _ _ _ h2 h1 h3
            rw [hcgx, hcgx]
  have hg0_inv : g₀⁻¹ = mkAltCycle3 i0 in1 in2 (by simp [i0, in1, Fin.ext_iff]; omega)
      (by simp [in1, in2, Fin.ext_iff]; omega) (by simp [i0, in2, Fin.ext_iff]; omega) :=
    mkAltCycle3_inv _ _ _
  have hg0_inv_0 : g₀⁻¹.1 i0 = in1 := by rw [hg0_inv]; exact mkAltCycle3_apply_a _ _ _
  have hg0_inv_in1 : g₀⁻¹.1 in1 = in2 := by rw [hg0_inv]; exact mkAltCycle3_apply_b _ _ _
  have hg0_inv_in2 : g₀⁻¹.1 in2 = i0 := by rw [hg0_inv]; exact mkAltCycle3_apply_c _ _ _
  have hu₁_i0 : u₁.1 i0 = 0 := hu₁_lt i0 (by dsimp [i0]; omega)
  have hu₂_i0 : u₂.1 i0 = -2 := hu₂_lt i0 (by dsimp [i0]; omega)
  let w0 : W := σ g u₁
  have hw0_0 : w0.1 i0 = -1 := by
    change (σ (altEmb n g₀) u₁).1 i0 = -1
    rw [hσ_emb, hstd_coord, hg0_inv_0, hu₁_in1]
  have hw0_in2 : w0.1 in2 = 0 := by
    change (σ (altEmb n g₀) u₁).1 in2 = 0
    rw [hσ_emb, hstd_coord, hg0_inv_in2, hu₁_i0]
  have hw0_in1 : w0.1 in1 = 1 := by
    change (σ (altEmb n g₀) u₁).1 in1 = 1
    rw [hσ_emb, hstd_coord, hg0_inv_in1, hu₁_in2]
  let w1 : W := σ c w0
  have hw1_0 : w1.1 i0 = -1 + 3 / q := by
    change (σ c w0).1 i0 = -1 + 3 / q
    rw [hR_apply w0]
    change w0.1 i0 +
      (((w0.1 in2 - w0.1 in1) / 2) * (a - 1) + ((w0.1 in2 + w0.1 in1) / (2 * q)) * b) * u₁.1 i0 +
      (((w0.1 in2 - w0.1 in1) / 2) * c₀ + ((w0.1 in2 + w0.1 in1) / (2 * q)) * (d - 1)) * u₂.1 i0 = _
    rw [hw0_0, hw0_in2, hw0_in1, hu₁_i0, hu₂_i0, ha_eq, hb_eq, hc₀_eq, hd_eq]
    field_simp [hq_ne]; ring
  have hw1_in2 : w1.1 in2 = -1 := by
    change (σ c w0).1 in2 = -1
    rw [hR_apply w0]
    change w0.1 in2 +
      (((w0.1 in2 - w0.1 in1) / 2) * (a - 1) + ((w0.1 in2 + w0.1 in1) / (2 * q)) * b) * u₁.1 in2 +
      (((w0.1 in2 - w0.1 in1) / 2) * c₀ + ((w0.1 in2 + w0.1 in1) / (2 * q)) * (d - 1)) * u₂.1 in2 = _
    rw [hw0_in2, hw0_in1, hu₁_in2, hu₂_in2, ha_eq, hb_eq, hc₀_eq, hd_eq]
    field_simp [hq_ne]; ring
  have hw1_in1 : w1.1 in1 = -1 := by
    change (σ c w0).1 in1 = -1
    rw [hR_apply w0]
    change w0.1 in1 +
      (((w0.1 in2 - w0.1 in1) / 2) * (a - 1) + ((w0.1 in2 + w0.1 in1) / (2 * q)) * b) * u₁.1 in1 +
      (((w0.1 in2 - w0.1 in1) / 2) * c₀ + ((w0.1 in2 + w0.1 in1) / (2 * q)) * (d - 1)) * u₂.1 in1 = _
    rw [hw0_in2, hw0_in1, hu₁_in1, hu₂_in1, ha_eq, hb_eq, hc₀_eq, hd_eq]
    field_simp [hq_ne]; ring
  let w2 : W := σ g w1
  have hw2_0 : w2.1 i0 = -1 := by
    change (σ (altEmb n g₀) w1).1 i0 = -1
    rw [hσ_emb, hstd_coord, hg0_inv_0, hw1_in1]
  have hw2_in2 : w2.1 in2 = -1 + 3 / q := by
    change (σ (altEmb n g₀) w1).1 in2 = -1 + 3 / q
    rw [hσ_emb, hstd_coord, hg0_inv_in2, hw1_0]
  have hw2_in1 : w2.1 in1 = -1 := by
    change (σ (altEmb n g₀) w1).1 in1 = -1
    rw [hσ_emb, hstd_coord, hg0_inv_in1, hw1_in2]
  have hw3_eq_u₁ : σ c w2 = u₁ := by
    have h1 := congrArg (fun T : W →ₗ[ℂ] W => T u₁) (congrArg σ hcg_sq)
    simp only [sq, map_mul, map_one, Module.End.mul_apply, Module.End.one_apply] at h1
    exact h1
  have hfinal := congrArg (fun x : W => x.1 i0) hw3_eq_u₁
  rw [hR_apply w2] at hfinal
  change w2.1 i0 +
    (((w2.1 in2 - w2.1 in1) / 2) * (a - 1) + ((w2.1 in2 + w2.1 in1) / (2 * q)) * b) * u₁.1 i0 +
    (((w2.1 in2 - w2.1 in1) / 2) * c₀ + ((w2.1 in2 + w2.1 in1) / (2 * q)) * (d - 1)) * u₂.1 i0 = u₁.1 i0 at hfinal
  rw [hw2_0, hw2_in2, hw2_in1, hu₁_i0, hu₂_i0, ha_eq, hb_eq, hc₀_eq, hd_eq] at hfinal
  have hq3 : q + 3 = 0 := by
    field_simp [hq_ne] at hfinal
    have hmul0 : q * (q + 3) = 0 := by linear_combination -hfinal / 4
    exact (mul_eq_zero.mp hmul0).resolve_left hq_ne
  have hnat : ((n - 2 + 3 : ℕ) : ℂ) = 0 := by
    push_cast; exact hq3
  have hnat0 : n - 2 + 3 = 0 := by exact_mod_cast hnat
  omega

end StdRepNoExtend

section AltMEqOneAndMinDeg

private def c012_5' : alternatingGroup (Fin 5) :=
  mkAltCycle3 0 1 2 (by decide) (by decide) (by decide)

private lemma c012_5'_apply : ∀ x : Fin 5, c012_5'.1 x = ![1, 2, 0, 3, 4] x := by
  intro x; fin_cases x <;> decide

private lemma card_A5 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by
  have h := two_mul_card_alt (n := 5) (by norm_num)
  rw [Nat.card_eq_fintype_card] at h
  have hf : Nat.factorial 5 = 120 := by decide
  rw [hf] at h; omega

private lemma filter_card_eq_of_pred {α : Type*} [Fintype α] {p : α → Prop}
    (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ Finset.univ).card = (@Finset.filter α p d₂ Finset.univ).card := by
  congr 1; ext x; simp

open Classical in
private lemma card_conj_c012_5 :
    (Finset.univ.filter (fun x : alternatingGroup (Fin 5) => ∃ h, h * c012_5' * h⁻¹ = x)).card = 20 := by
  have hmul := card_conjClass_mul_centralizer c012_5'
  rw [card_A5] at hmul
  have hcent : (Finset.univ.filter (fun h : alternatingGroup (Fin 5) => h * c012_5' * h⁻¹ = c012_5')).card = 3 := by
    have heq : Finset.univ.filter (fun h : alternatingGroup (Fin 5) => h * c012_5' * h⁻¹ = c012_5') =
        ({1, c012_5', c012_5' ^ 2} : Finset (alternatingGroup (Fin 5))) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hh
        have hstep : ∀ x : Fin 5, h.1 (c012_5'.1 x) = c012_5'.1 (h.1 x) := by
          intro x
          have h1 : h * c012_5' = c012_5' * h := by
            calc h * c012_5' = (h * c012_5' * h⁻¹) * h := by group
              _ = c012_5' * h := by rw [hh]
          exact congrArg (fun g : alternatingGroup (Fin 5) => g.1 x) h1
        have h0lt : h.1 0 = 0 ∨ h.1 0 = 1 ∨ h.1 0 = 2 := by
          have hne : c012_5'.1 (h.1 0) ≠ h.1 0 := by
            rw [← hstep]; intro heq
            exact absurd (h.1.injective heq) (by rw [c012_5'_apply]; decide)
          generalize h.1 0 = y at hne
          rw [c012_5'_apply] at hne
          fin_cases y <;> simp at hne ⊢
        have hdet : ∀ (k : Fin 3), h.1 0 = (c012_5' ^ k.val).1 0 → h = c012_5' ^ k.val := by
          intro k hk0
          let r : alternatingGroup (Fin 5) := (c012_5' ^ k.val)⁻¹ * h
          have hk_comm : ∀ x : Fin 5, (c012_5' ^ k.val).1 (c012_5'.1 x) = c012_5'.1 ((c012_5' ^ k.val).1 x) := by
            intro x
            have : c012_5' ^ k.val * c012_5' = c012_5' * c012_5' ^ k.val := by rw [← pow_succ, ← pow_succ']
            exact congrArg (fun g : alternatingGroup (Fin 5) => g.1 x) this
          have hk1 : h.1 1 = (c012_5' ^ k.val).1 1 := by
            rw [show (1 : Fin 5) = c012_5'.1 0 by rw [c012_5'_apply]; rfl, hstep, hk_comm, hk0]
          have hk2 : h.1 2 = (c012_5' ^ k.val).1 2 := by
            rw [show (2 : Fin 5) = c012_5'.1 1 by rw [c012_5'_apply]; rfl, hstep, hk_comm, hk1]
          have hr0 : r.1 0 = 0 := by
            change ((c012_5' ^ k.val)⁻¹.1) (h.1 0) = 0; rw [hk0]; exact (c012_5' ^ k.val).1.symm_apply_apply 0
          have hr1 : r.1 1 = 1 := by
            change ((c012_5' ^ k.val)⁻¹.1) (h.1 1) = 1; rw [hk1]; exact (c012_5' ^ k.val).1.symm_apply_apply 1
          have hr2 : r.1 2 = 2 := by
            change ((c012_5' ^ k.val)⁻¹.1) (h.1 2) = 2; rw [hk2]; exact (c012_5' ^ k.val).1.symm_apply_apply 2
          have hr3 : r.1 3 = 3 ∨ r.1 3 = 4 := by
            have n0 : r.1 3 ≠ 0 := fun e => absurd (r.1.injective (e.trans hr0.symm)) (by decide)
            have n1 : r.1 3 ≠ 1 := fun e => absurd (r.1.injective (e.trans hr1.symm)) (by decide)
            have n2 : r.1 3 ≠ 2 := fun e => absurd (r.1.injective (e.trans hr2.symm)) (by decide)
            generalize r.1 3 = y at n0 n1 n2
            fin_cases y <;> first | exact absurd rfl n0 | exact absurd rfl n1 | exact absurd rfl n2 | simp
          have hr4 : r.1 4 = 3 ∨ r.1 4 = 4 := by
            have n0 : r.1 4 ≠ 0 := fun e => absurd (r.1.injective (e.trans hr0.symm)) (by decide)
            have n1 : r.1 4 ≠ 1 := fun e => absurd (r.1.injective (e.trans hr1.symm)) (by decide)
            have n2 : r.1 4 ≠ 2 := fun e => absurd (r.1.injective (e.trans hr2.symm)) (by decide)
            generalize r.1 4 = y at n0 n1 n2
            fin_cases y <;> first | exact absurd rfl n0 | exact absurd rfl n1 | exact absurd rfl n2 | simp
          have hr1' : r = 1 := by
            rcases hr3 with h3 | h3
            · have h4 : r.1 4 = 4 := hr4.resolve_left (fun e => absurd (r.1.injective (e.trans h3.symm)) (by decide))
              apply Subtype.ext; apply Equiv.ext; intro x; fin_cases x <;> assumption
            · exfalso
              have h4 : r.1 4 = 3 := hr4.resolve_right (fun e => absurd (r.1.injective (e.trans h3.symm)) (by decide))
              have hsw : r.1 = Equiv.swap 3 4 := by
                apply Equiv.ext; intro x
                fin_cases x
                · exact hr0.trans (by decide)
                · exact hr1.trans (by decide)
                · exact hr2.trans (by decide)
                · exact h3.trans (by decide)
                · exact h4.trans (by decide)
              have hs1 : Equiv.Perm.sign r.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp r.2
              have hs2 : Equiv.Perm.sign r.1 = -1 := by
                rw [hsw, Equiv.Perm.sign_swap (show (3 : Fin 5) ≠ 4 by decide)]
              rw [hs2] at hs1; exact absurd hs1 (by decide)
          calc h = c012_5' ^ k.val * r := by simp [r]
            _ = c012_5' ^ k.val := by rw [hr1', mul_one]
        rcases h0lt with h0 | h0 | h0
        · exact Or.inl (hdet 0 (by rw [h0]; rfl))
        · exact Or.inr (Or.inl (by simpa using hdet 1 (by rw [h0]; simp [c012_5'_apply])))
        · exact Or.inr (Or.inr (hdet 2 (by rw [h0]; simp [Equiv.Perm.coe_pow,
            Function.iterate_succ_apply', c012_5'_apply])))
      · rintro (rfl | rfl | rfl)
        · group
        · group
        · rw [sq]; group
    rw [heq]
    have hne01 : (1 : alternatingGroup (Fin 5)) ≠ c012_5' := (mkAltCycle3_ne_one _ _ _).symm
    have hne02 : (1 : alternatingGroup (Fin 5)) ≠ c012_5' ^ 2 := by
      intro h; have := congrArg (fun g : alternatingGroup (Fin 5) => g.1 0) h
      simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', c012_5'_apply] at this
    have hne12 : c012_5' ≠ c012_5' ^ 2 := by
      intro h; have := congrArg (fun g : alternatingGroup (Fin 5) => g.1 0) h
      simp [Equiv.Perm.coe_pow, Function.iterate_succ_apply', c012_5'_apply] at this
    simp [hne01, hne02, hne12]
  have hmul' : (Finset.univ.filter (fun x : alternatingGroup (Fin 5) => ∃ h, h * c012_5' * h⁻¹ = x)).card * 3 = 60 := by
    rw [← hmul, ← hcent]
    exact congrArg₂ (· * ·) (filter_card_eq_of_pred _ _) (filter_card_eq_of_pred _ _)
  omega

/-- Every irreducible representation of `A_n` (`n ≥ 6`) with `m3Of ρ (0 1 2) = 1` is isomorphic
    to the `(n-1)`-dimensional standard representation `stdRep (A_n) (Fin n)`. -/
theorem alt_m_eq_one_std {n : ℕ} (hn : 6 ≤ n)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin n)) V) (hirr : IsIrred ρ)
    (hm1 : m3Of ρ (mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (by simp) (by simp) (by simp)) = 1) :
    ∃ e : stdHyperplane (Fin n) ≃ₗ[ℂ] V,
      ∀ (g : alternatingGroup (Fin n)) (x : stdHyperplane (Fin n)),
        e (stdRep (alternatingGroup (Fin n)) (Fin n) g x) = ρ g (e x) := by
  induction n generalizing V with
  | zero => omega
  | succ k ih =>
    have hk : 5 ≤ k := by omega
    let c_k1 : alternatingGroup (Fin (k + 1)) :=
      mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    let c_k : alternatingGroup (Fin k) :=
      mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
        (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
    have hemb_c : altEmb k c_k = c_k1 := by
      dsimp only [altEmb, c_k, c_k1]
      rw [altEmbOfEmb_mkAltCycle3]
      rfl
    have hnontriv : ∃ g : alternatingGroup (Fin (k + 1)), ρ g ≠ 1 := by
      refine ⟨c_k1, ?_⟩
      have hinv : c_k1⁻¹ = mkAltCycle3 (⟨0, by omega⟩ : Fin (k + 1)) ⟨2, by omega⟩ ⟨1, by omega⟩
          (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) :=
        mkAltCycle3_inv _ _ _
      have hconj : ∃ s : alternatingGroup (Fin (k + 1)), s * c_k1 * s⁻¹ = c_k1⁻¹ := by
        rw [hinv]; exact conj_mkAltCycle3 (by omega) _ _ _ _ _ _
      have hd := m3Of_decomp ρ c_k1 (mkAltCycle3_pow_three _ _ _) hconj
      intro h1; have h0 := hd.2.2.2.mpr h1
      change m3Of ρ c_k1 = 1 at hm1; omega
    let ρ' : Representation ℂ (alternatingGroup (Fin k)) V := ρ.comp (altEmb k)
    have hm1' : m3Of ρ' c_k = 1 := by
      change m3Of ρ (altEmb k c_k) = 1; rw [hemb_c]; exact hm1
    by_cases hfix : fixedSubmodule ρ' ≠ ⊥
    · obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfix
      refine equiv_stdRep_of_fixed_pt (by rw [Fintype.card_fin]; omega)
        (isTwoTransitive_alt (by omega)) ρ hirr hnontriv (Fin.last k) v₀ hv₀_ne ?_
      intro g hg
      have hmem : g ∈ (altEmb k).range := (mem_range_altEmb_iff g).mpr hg
      rcases hmem with ⟨h, rfl⟩
      exact hv₀_mem h
    · push Not at hfix
      -- Since `fixedSubmodule ρ' = ⊥` and `m3Of ρ' c_k = 1`, `ρ'` MUST be irreducible on `A_k`!
      have hρ'_nt : ∃ g : alternatingGroup (Fin k), ρ' g ≠ 1 := by
        refine ⟨c_k, ?_⟩
        have hconj : ∃ s : alternatingGroup (Fin k), s * c_k * s⁻¹ = c_k⁻¹ := by
          dsimp only [c_k]; rw [mkAltCycle3_inv]; exact conj_mkAltCycle3 hk _ _ _ _ _ _
        have hd := m3Of_decomp ρ' c_k (mkAltCycle3_pow_three _ _ _) hconj
        intro h1; have := hd.2.2.2.mpr h1; omega
      obtain ⟨W, hW, hWne, hWirr, hWnt⟩ := exists_nontrivial_irred_sub ρ' hρ'_nt
      obtain ⟨W', hcompl, hW'⟩ := maschke_compl ρ' W hW
      have hm_add := m3Of_add_of_isCompl ρ' c_k W W' hcompl hW hW'
      have hconj_k : ∃ s : alternatingGroup (Fin k), s * c_k * s⁻¹ = c_k⁻¹ := by
        dsimp only [c_k]; rw [mkAltCycle3_inv]; exact conj_mkAltCycle3 hk _ _ _ _ _ _
      have hmW_pos : 1 ≤ m3Of (subRep ρ' W hW) c_k := by
        by_contra h0
        have h1 := (m3Of_decomp (subRep ρ' W hW) c_k (mkAltCycle3_pow_three _ _ _) hconj_k).2.2.2.mp (by omega)
        exact rep_faithful_of_nontrivial hk (subRep ρ' W hW) hWnt c_k (mkAltCycle3_ne_one _ _ _) h1
      have hmW'_zero : m3Of (subRep ρ' W' hW') c_k = 0 := by omega
      have hW'_triv : ∀ g : alternatingGroup (Fin k), subRep ρ' W' hW' g = 1 := by
        by_contra hnt; push Not at hnt
        have h1 := (m3Of_decomp (subRep ρ' W' hW') c_k (mkAltCycle3_pow_three _ _ _) hconj_k).2.2.2.mp hmW'_zero
        exact rep_faithful_of_nontrivial hk (subRep ρ' W' hW') hnt c_k (mkAltCycle3_ne_one _ _ _) h1
      have hW'_bot : W' = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro v hv
        have hvF : v ∈ fixedSubmodule ρ' := by
          intro g
          have := congrArg (fun f : W' →ₗ[ℂ] W' => (f ⟨v, hv⟩ : V)) (hW'_triv g)
          simpa [subRep] using this
        rwa [hfix, Submodule.mem_bot] at hvF
      have hW_top : W = ⊤ := by have := hcompl.sup_eq_top; rwa [hW'_bot, sup_bot_eq] at this
      have hρ'_irr : IsIrred ρ' := by
        intro S hS
        let S' : Submodule ℂ W := S.comap W.subtype
        have hS'_inv : ∀ (g : alternatingGroup (Fin k)) (x : W),
            x ∈ S' → subRep ρ' W hW g x ∈ S' := fun g x hx => hS g x.1 hx
        rcases hWirr S' hS'_inv with hbot | htop
        · left; rw [Submodule.eq_bot_iff]; intro v hv
          have hvW : v ∈ W := by rw [hW_top]; trivial
          have : (⟨v, hvW⟩ : W) ∈ S' := hv
          rw [hbot, Submodule.mem_bot] at this; exact congrArg Subtype.val this
        · right; rw [Submodule.eq_top_iff']; intro v
          have hvW : v ∈ W := by rw [hW_top]; trivial
          have : (⟨v, hvW⟩ : W) ∈ S' := by rw [htop]; trivial
          exact this
      by_cases hk5 : k = 5
      · subst hk5
        -- Base case `k = 5`, `n = 6`: `5 ≤ dim V`, yet `ρ'` is irred on `A_5` with `d^2 + 20(d-3)^2 ≤ 60`!
        exfalso
        classical
        have hdim5 : 5 ≤ Module.finrank ℂ V := alt6_min_deg ρ hirr hnontriv
        have : Nontrivial V := by rw [← Module.finrank_pos_iff (R := ℂ)]; omega
        let C3 := Finset.univ.filter (fun x : alternatingGroup (Fin 5) => ∃ h, h * c012_5' * h⁻¹ = x)
        have h1_not_C3 : (1 : alternatingGroup (Fin 5)) ∉ C3 := by
          intro h; rcases (Finset.mem_filter.mp h).2 with ⟨u, hu⟩
          have : c012_5' = 1 := by
            calc c012_5' = u⁻¹ * (u * c012_5' * u⁻¹) * u := by group
              _ = u⁻¹ * 1 * u := by rw [hu]
              _ = 1 := by group
          exact mkAltCycle3_ne_one _ _ _ this
        have hle := sum_norm_sq_trace_le_card ρ' hρ'_irr (insert 1 C3)
        rw [card_A5, Finset.sum_insert h1_not_C3] at hle
        have htr_conj : ∀ g h : alternatingGroup (Fin 5),
            LinearMap.trace ℂ V (ρ' (h * g * h⁻¹)) = LinearMap.trace ℂ V (ρ' g) := by
          intro g h
          rw [ρ'.map_mul, LinearMap.trace_mul_comm, ← ρ'.map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
        have hd3 := m3Of_decomp ρ' c012_5' (mkAltCycle3_pow_three _ _ _) hconj_k
        have htr_c : LinearMap.trace ℂ V (ρ' c012_5') = (Module.finrank ℂ V : ℂ) - 3 := by
          have hc_eq : c012_5' = c_k := rfl
          rw [hd3.2.2.1, hc_eq, hm1']; norm_num
        have hnorm1 : ‖LinearMap.trace ℂ V (ρ' 1)‖ ^ 2 = ((Module.finrank ℂ V : ℝ)) ^ 2 := by
          rw [map_one, show (1 : V →ₗ[ℂ] V) = LinearMap.id from rfl, LinearMap.trace_id]
          simp
        have hnorm_c : ‖LinearMap.trace ℂ V (ρ' c012_5')‖ ^ 2 = ((Module.finrank ℂ V : ℝ) - 3) ^ 2 := by
          rw [htr_c]
          have : ((Module.finrank ℂ V : ℂ) - 3) = (((Module.finrank ℂ V : ℝ) - 3 : ℝ) : ℂ) := by
            push_cast; ring
          rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hC3_sum : ∑ g ∈ C3, ‖LinearMap.trace ℂ V (ρ' g)‖ ^ 2 =
            20 * ((Module.finrank ℂ V : ℝ) - 3) ^ 2 := by
          have hc : ∀ g ∈ C3, ‖LinearMap.trace ℂ V (ρ' g)‖ ^ 2 = ((Module.finrank ℂ V : ℝ) - 3) ^ 2 := by
            intro g hg; rcases (Finset.mem_filter.mp hg).2 with ⟨h, rfl⟩; rw [htr_conj, hnorm_c]
          have hC3_card : C3.card = 20 := card_conj_c012_5
          rw [Finset.sum_congr rfl hc, Finset.sum_const, hC3_card, nsmul_eq_mul]; norm_num
        rw [hnorm1, hC3_sum] at hle
        have hdR : (5 : ℝ) ≤ (Module.finrank ℂ V : ℝ) := by exact_mod_cast hdim5
        push_cast at hle
        nlinarith
      · -- Inductive step `k ≥ 6`: `ρ' ≅ stdRep (A_k) (Fin k)` contradicts `alt_stdRep_no_extend`!
        exfalso
        have hk6 : 6 ≤ k := by omega
        exact alt_stdRep_no_extend hk6 ρ hm1 (ih hk6 ρ' hρ'_irr hm1')

/-- Every nontrivial irreducible finite-dimensional complex representation of `A_n` (`n ≥ 7`)
    has dimension at least `n - 1`. -/
theorem alt_min_deg.{u} {n : ℕ} (hn : 7 ≤ n)
    {V : Type u} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (alternatingGroup (Fin n)) V) (hirr : IsIrred ρ)
    (hnontriv : ∃ g, ρ g ≠ 1) :
    n - 1 ≤ Module.finrank ℂ V := by
  induction n using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    by_cases hn7 : n = 7
    · subst hn7; exact alt7_min_deg ρ hirr hnontriv
    · have hn8 : 8 ≤ n := by omega
      by_contra hlt
      let c : alternatingGroup (Fin n) :=
        mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
      have hc3 : c ^ 3 = 1 := mkAltCycle3_pow_three _ _ _
      have hc_conj : ∃ s : alternatingGroup (Fin n), s * c * s⁻¹ = c⁻¹ := by
        dsimp only [c]; rw [mkAltCycle3_inv]; exact conj_mkAltCycle3 (by omega) _ _ _ _ _ _
      have hfaith := rep_faithful_of_nontrivial (by omega) ρ hnontriv
      have hd := m3Of_decomp ρ c hc3 hc_conj
      have hm_pos : 1 ≤ m3Of ρ c := by
        by_contra h0
        exact hfaith c (mkAltCycle3_ne_one _ _ _) (hd.2.2.2.mp (by omega))
      have hm_ge2 : 2 ≤ m3Of ρ c := by
        by_contra h1
        have hm1 : m3Of ρ c = 1 := by omega
        obtain ⟨e, _⟩ := alt_m_eq_one_std (by omega) ρ hirr hm1
        have hdim_eq : Module.finrank ℂ V = n - 1 := by
          rw [← LinearEquiv.finrank_eq e, finrank_stdHyperplane (by rw [Fintype.card_fin]; omega),
            Fintype.card_fin]
        omega
      -- Subgroup `K = A({3, ..., n-1}) ≅ A_{n-3}` (`n - 3 ≥ 5`) commuting with `c = (0 1 2)`
      let ιK : Fin (n - 3) ↪ Fin n :=
        ⟨fun i => ⟨i.val + 3, by omega⟩, fun i j h => Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      let embK : alternatingGroup (Fin (n - 3)) →* alternatingGroup (Fin n) := altEmbOfEmb ιK
      have hKc_comm : ∀ g : alternatingGroup (Fin (n - 3)), embK g * c = c * embK g := by
        intro g
        let ι3 : Fin 3 ↪ Fin n :=
          ⟨fun i => ⟨i.val, by omega⟩, fun i j h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hc_emb : c = altEmbOfEmb ι3
            (mkAltCycle3 0 1 2 (by decide) (by decide) (by decide)) := by
          rw [altEmbOfEmb_mkAltCycle3]
          rfl
        rw [hc_emb]
        exact altEmbOfEmb_comm_of_disjoint ιK ι3 (fun i j h => by
          have h1 := congrArg Fin.val h; change i.val + 3 = j.val at h1; omega) g _
      -- Eigenspaces `V1, Vω, Vω2` of `ρ c`, all `K`-invariant
      let V1 := LinearMap.ker (ρ c - LinearMap.id)
      let Vω := LinearMap.ker (ρ c - ω3 • LinearMap.id)
      let Vω2 := LinearMap.ker (ρ c - (ω3 ^ 2) • LinearMap.id)
      have hK_pres : ∀ (lam : ℂ) (g : alternatingGroup (Fin (n - 3))) (v : V),
          v ∈ LinearMap.ker (ρ c - lam • LinearMap.id) →
          (ρ.comp embK) g v ∈ LinearMap.ker (ρ c - lam • LinearMap.id) := by
        intro lam g v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at hv ⊢
        change ρ c (ρ (embK g) v) = lam • ρ (embK g) v
        rw [← Module.End.mul_apply, ← map_mul, ← hKc_comm g, map_mul, Module.End.mul_apply, hv, map_smul]
      have hV1_inv : ∀ (g : alternatingGroup (Fin (n - 3))) (v : V), v ∈ V1 → (ρ.comp embK) g v ∈ V1 := by
        intro g v hv
        have := hK_pres 1 g v (by simpa [V1] using hv)
        simpa [V1] using this
      have hVω_inv : ∀ (g : alternatingGroup (Fin (n - 3))) (v : V), v ∈ Vω → (ρ.comp embK) g v ∈ Vω :=
        hK_pres ω3
      have hVω2_inv : ∀ (g : alternatingGroup (Fin (n - 3))) (v : V), v ∈ Vω2 → (ρ.comp embK) g v ∈ Vω2 :=
        hK_pres (ω3 ^ 2)
      -- Lower bound on ANY nontrivial finite-dim rep of `A_{n-3}` (from `alt5_min_deg`, `alt6_min_deg_four`, or `ih`)
      have hK_lower : ∀ {U : Type u} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
          (τ : Representation ℂ (alternatingGroup (Fin (n - 3))) U),
          (∃ g, τ g ≠ 1) →
          (if n = 8 then 3 else if n = 9 then 4 else n - 4) ≤ Module.finrank ℂ U := by
        intro U _ _ _ τ hτnt
        by_cases h8 : n = 8
        · subst h8; simp only [↓reduceIte]; exact alt5_min_deg τ hτnt
        · by_cases h9 : n = 9
          · subst h9; simp only [h8, ↓reduceIte]; exact alt6_min_deg_four τ hτnt
          · simp only [h8, h9, ↓reduceIte]
            obtain ⟨W, hW, _, hWirr, hWnt⟩ := exists_nontrivial_irred_sub τ hτnt
            have hWge := ih (n - 3) (by omega) (by omega) (subRep τ W hW) hWirr hWnt
            have hle := Submodule.finrank_le W
            omega
      -- Involution `s = (0 1)(3 4) ∈ A_n` swapping `Vω ↔ Vω2` and normalizing `K`
      let s : alternatingGroup (Fin n) :=
        mkAltDoubleSwap ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩
          (by simp) (by simp)
      have hs_inv : s⁻¹ = s := by
        apply inv_eq_of_mul_eq_one_right
        apply Subtype.ext; apply Equiv.ext; intro x
        change Equiv.swap ⟨0, _⟩ ⟨1, _⟩ (Equiv.swap ⟨3, _⟩ ⟨4, _⟩
          (Equiv.swap ⟨0, _⟩ ⟨1, _⟩ (Equiv.swap ⟨3, _⟩ ⟨4, _⟩ x))) = x
        have hcomm_sw : ∀ y : Fin n,
            Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ y) =
            Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ (Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩ y) := by
          intro y
          by_cases h0 : y = ⟨0, by omega⟩
          · subst h0; simp [Equiv.swap_apply_def, Fin.ext_iff]
          · by_cases h1 : y = ⟨1, by omega⟩
            · subst h1; simp [Equiv.swap_apply_def, Fin.ext_iff]
            · by_cases h3 : y = ⟨3, by omega⟩
              · subst h3; simp [Equiv.swap_apply_def, Fin.ext_iff]
              · by_cases h4 : y = ⟨4, by omega⟩
                · subst h4; simp [Equiv.swap_apply_def, Fin.ext_iff]
                · rw [Equiv.swap_apply_of_ne_of_ne h0 h1, Equiv.swap_apply_of_ne_of_ne h3 h4,
                    Equiv.swap_apply_of_ne_of_ne h0 h1]
        rw [hcomm_sw, Equiv.swap_apply_self, Equiv.swap_apply_self]
      have hss : s * s = 1 := by
        calc s * s = s⁻¹ * s := by rw [hs_inv]
          _ = 1 := inv_mul_cancel s
      have hs_conj_c : s * c * s⁻¹ = c⁻¹ := by
        rw [hs_inv]
        dsimp only [c]
        rw [mkAltCycle3_inv]
        apply Subtype.ext; apply Equiv.ext; intro x
        change s.1 (c.1 (s.1 x)) = (mkAltCycle3 ⟨0, _⟩ ⟨2, _⟩ ⟨1, _⟩ _ _ _).1 x
        have hs0 : s.1 ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
          change Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
            (Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨0, by omega⟩) = _
          have hinner : Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          rw [hinner, Equiv.swap_apply_left]
        have hs1 : s.1 ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
          change Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
            (Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨1, by omega⟩) = _
          have hinner : Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          rw [hinner, Equiv.swap_apply_right]
        have hs2 : s.1 ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
          change Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
            (Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨2, by omega⟩) = _
          have hinner : Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ ⟨2, by omega⟩ = ⟨2, by omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          rw [hinner, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
        by_cases h0 : x = ⟨0, by omega⟩
        · rw [h0, hs0, mkAltCycle3_apply_b, hs2, mkAltCycle3_apply_a]
        · by_cases h1 : x = ⟨1, by omega⟩
          · rw [h1, hs1, mkAltCycle3_apply_a, hs1, mkAltCycle3_apply_c]
          · by_cases h2 : x = ⟨2, by omega⟩
            · rw [h2, hs2, mkAltCycle3_apply_c, hs0, mkAltCycle3_apply_b]
            · have hne0 : s.1 x ≠ ⟨0, by omega⟩ := fun h => h1 (s.1.injective (h.trans hs1.symm))
              have hne1 : s.1 x ≠ ⟨1, by omega⟩ := fun h => h0 (s.1.injective (h.trans hs0.symm))
              have hne2 : s.1 x ≠ ⟨2, by omega⟩ := fun h => h2 (s.1.injective (h.trans hs2.symm))
              rw [mkAltCycle3_apply_other _ _ _ hne0 hne1 hne2,
                mkAltCycle3_apply_other _ _ _ h0 h2 h1]
              exact show (s * s).1 x = x by rw [hss]; rfl
      have hs_norm_K : ∀ g : alternatingGroup (Fin (n - 3)),
          ∃ g' : alternatingGroup (Fin (n - 3)), s * embK g' * s⁻¹ = embK g := by
        intro g
        let sw01 : Equiv.Perm (Fin (n - 3)) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
        let g' : alternatingGroup (Fin (n - 3)) := ⟨sw01 * g.1 * sw01, by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, Equiv.Perm.mem_alternatingGroup.mp g.2,
            mul_one, ← sq, Equiv.Perm.sign_swap (by simp)]; decide⟩
        refine ⟨g', ?_⟩
        rw [hs_inv]; apply Subtype.ext; apply Equiv.ext; intro x
        change s.1 ((embK g').1 (s.1 x)) = (embK g).1 x
        by_cases hmem : ∃ i : Fin (n - 3), ιK i = x
        · rcases hmem with ⟨i, rfl⟩
          have hs_ι : ∀ j : Fin (n - 3), s.1 (ιK j) = ιK (sw01 j) := by
            intro j
            change Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
              (Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ (ιK j)) = ιK (sw01 j)
            by_cases hj0 : j = ⟨0, by omega⟩
            · subst hj0
              have hι0 : ιK ⟨0, by omega⟩ = ⟨3, by omega⟩ := Fin.ext rfl
              have hι1 : ιK ⟨1, by omega⟩ = ⟨4, by omega⟩ := Fin.ext rfl
              rw [hι0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
              simp [sw01, hι1]
            · by_cases hj1 : j = ⟨1, by omega⟩
              · subst hj1
                have hι0 : ιK ⟨0, by omega⟩ = ⟨3, by omega⟩ := Fin.ext rfl
                have hι1 : ιK ⟨1, by omega⟩ = ⟨4, by omega⟩ := Fin.ext rfl
                rw [hι1, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
                simp [sw01, hι0]
              · have hne3 : ιK j ≠ ⟨3, by omega⟩ := fun h => hj0 (Fin.ext (by
                  have := congrArg Fin.val h; change j.val + 3 = 3 at this; change j.val = 0; omega))
                have hne4 : ιK j ≠ ⟨4, by omega⟩ := fun h => hj1 (Fin.ext (by
                  have := congrArg Fin.val h; change j.val + 3 = 4 at this; change j.val = 1; omega))
                have hne0 : ιK j ≠ ⟨0, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; change j.val + 3 = 0 at this; omega
                have hne1 : ιK j ≠ ⟨1, by omega⟩ := fun h => by
                  have := congrArg Fin.val h; change j.val + 3 = 1 at this; omega
                rw [Equiv.swap_apply_of_ne_of_ne hne3 hne4, Equiv.swap_apply_of_ne_of_ne hne0 hne1,
                  Equiv.swap_apply_of_ne_of_ne hj0 hj1]
          rw [hs_ι i, altEmbOfEmb_apply_mem ιK g', hs_ι, altEmbOfEmb_apply_mem ιK g]
          congr 1; simp [g', sw01]
        · push Not at hmem
          have hsx_not : ∀ i : Fin (n - 3), ιK i ≠ s.1 x := by
            intro i hi
            have hxlt : x.val < 3 := by
              by_contra hge
              exact hmem ⟨x.val - 3, by omega⟩ (Fin.ext (by change (x.val - 3) + 3 = x.val; omega))
            have hsx_lt : (s.1 x).val < 3 := by
              change (Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
                (Equiv.swap (⟨3, by omega⟩ : Fin n) ⟨4, by omega⟩ x)).val < 3
              have hne3 : x ≠ ⟨3, by omega⟩ := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              have hne4 : x ≠ ⟨4, by omega⟩ := fun h => by
                have := congrArg Fin.val h; simp at this; omega
              rw [Equiv.swap_apply_of_ne_of_ne hne3 hne4]
              by_cases h0 : x = ⟨0, by omega⟩
              · rw [h0, Equiv.swap_apply_left]; simp
              · by_cases h1 : x = ⟨1, by omega⟩
                · rw [h1, Equiv.swap_apply_right]; simp
                · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hxlt
            have := congrArg Fin.val hi; change i.val + 3 = (s.1 x).val at this; omega
          rw [altEmbOfEmb_apply_not_mem ιK g' hsx_not, altEmbOfEmb_apply_not_mem ιK g hmem]
          exact show (s * s).1 x = x by rw [hss]; rfl
      have hs_maps : ∀ v ∈ Vω2, ρ s v ∈ Vω := by
        intro v hv
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero] at hv ⊢
        have hcs : c * s = s * c ^ 2 := by
          have hcinv : c⁻¹ = c ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc3])
          calc c * s = s * (s⁻¹ * c * s) := by group
            _ = s * (s * c * s⁻¹) := by rw [hs_inv]
            _ = s * c ^ 2 := by rw [hs_conj_c, hcinv]
        calc ρ c (ρ s v) = ρ (c * s) v := by rw [← Module.End.mul_apply, ← map_mul]
          _ = ρ (s * c ^ 2) v := by rw [hcs]
          _ = ρ s (ρ c (ρ c v)) := by rw [map_mul, sq, map_mul, Module.End.mul_apply, Module.End.mul_apply]
          _ = ρ s ((ω3 ^ 2 * ω3 ^ 2) • v) := by rw [hv, map_smul, hv, smul_smul]
          _ = ω3 • ρ s v := by
              have : ω3 ^ 2 * ω3 ^ 2 = ω3 := by
                calc ω3 ^ 2 * ω3 ^ 2 = ω3 ^ 3 * ω3 := by ring
                  _ = ω3 := by rw [ω3_pow_three, one_mul]
              rw [this, map_smul]
      -- Case split on whether `K` acts nontrivially on `Vω`
      by_cases hKω : ∃ g : alternatingGroup (Fin (n - 3)), subRep (ρ.comp embK) Vω hVω_inv g ≠ 1
      · have hlb := hK_lower (subRep (ρ.comp embK) Vω hVω_inv) hKω
        by_cases h8 : n = 8
        · subst h8
          simp only [↓reduceIte] at hlb
          -- `n = 8`, `finrank V ≤ 6`, `3 ≤ m3Of ρ c` ⇒ `m = 3, finrank V = 6, V1 = ⊥`
          have hm3 : m3Of ρ c = 3 := by change 3 ≤ m3Of ρ c at hlb; omega
          have hdim6 : Module.finrank ℂ V = 6 := by omega
          have hVω_dim : Module.finrank ℂ Vω = 3 := hm3
          have hVω2_dim : Module.finrank ℂ Vω2 = 3 := by rw [hd.1, hm3]
          have hcompl_ω : IsCompl Vω Vω2 := by
            have hdisj : Disjoint Vω Vω2 := by
              rw [Submodule.disjoint_def]; intro v hv1 hv2
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                sub_eq_zero] at hv1 hv2
              have hsub : (ω3 - ω3 ^ 2) • v = 0 := by rw [sub_smul, ← hv1, ← hv2, sub_self]
              have hne : ω3 - ω3 ^ 2 ≠ 0 := by
                intro h0
                have hsq : ω3 ^ 2 = ω3 := (sub_eq_zero.mp h0).symm
                have h3 := ω3_pow_three
                have : ω3 ^ 3 = ω3 ^ 2 * ω3 := by ring
                rw [h3, hsq, ← sq, hsq] at this
                exact ω3_ne_one this.symm
              exact (smul_eq_zero.mp hsub).resolve_left hne
            rw [isCompl_iff]
            refine ⟨hdisj, ?_⟩
            rw [codisjoint_iff]
            apply Submodule.eq_top_of_finrank_eq
            have hadd := Submodule.finrank_sup_add_finrank_inf_eq Vω Vω2
            rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, hVω_dim, hVω2_dim] at hadd
            omega
          -- Compare `m3Of ρ c₂` with `m3Of ρ c = 3` for `c₂ = (3 4 5) = embK (0 1 2)`
          let c5 : alternatingGroup (Fin 5) := mkAltCycle3 0 1 2 (by decide) (by decide) (by decide)
          have hconj5 : ∃ u : alternatingGroup (Fin 5), u * c5 * u⁻¹ = c5⁻¹ := by
            dsimp only [c5]; rw [mkAltCycle3_inv]; exact conj_mkAltCycle3 (by omega) _ _ _ _ _ _
          have hm_add := m3Of_add_of_isCompl (ρ.comp embK) c5 Vω Vω2 hcompl_ω hVω_inv hVω2_inv
          have hm_ω_le1 : m3Of (subRep (ρ.comp embK) Vω hVω_inv) c5 ≤ 1 := by
            have := (m3Of_decomp (subRep (ρ.comp embK) Vω hVω_inv) c5
              (mkAltCycle3_pow_three _ _ _) hconj5).2.1
            rw [hVω_dim] at this; omega
          have hm_ω2_le1 : m3Of (subRep (ρ.comp embK) Vω2 hVω2_inv) c5 ≤ 1 := by
            have := (m3Of_decomp (subRep (ρ.comp embK) Vω2 hVω2_inv) c5
              (mkAltCycle3_pow_three _ _ _) hconj5).2.1
            rw [hVω2_dim] at this; omega
          have hc2_eq : embK c5 = mkAltCycle3 (⟨3, by omega⟩ : Fin 8) ⟨4, by omega⟩ ⟨5, by omega⟩
              (by simp) (by simp) (by simp) := by
            change altEmbOfEmb ιK c5 = _
            rw [altEmbOfEmb_mkAltCycle3]
            rfl
          obtain ⟨u, hu⟩ := conj_mkAltCycle3 (n := 8) (by omega)
            (a₁ := ⟨0, by omega⟩) (b₁ := ⟨1, by omega⟩) (c₁ := ⟨2, by omega⟩)
            (a₂ := ⟨3, by omega⟩) (b₂ := ⟨4, by omega⟩) (c₂ := ⟨5, by omega⟩)
            (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
          have hm_eq : m3Of (ρ.comp embK) c5 = 3 := by
            change m3Of ρ (embK c5) = 3; rw [hc2_eq, ← m3Of_eq_of_conj ρ hu, hm3]
          omega
        · by_cases h9 : n = 9
          · subst h9; simp only [h8, ↓reduceIte] at hlb
            change 4 ≤ m3Of ρ c at hlb; omega
          · simp only [h8, h9, ↓reduceIte] at hlb
            change n - 4 ≤ m3Of ρ c at hlb; omega
      · -- Case 2: `K` acts trivially on `Vω`, hence also on `Vω2`, so `K` acts nontrivially on `V1`!
        push Not at hKω
        have hKω2 : ∀ g : alternatingGroup (Fin (n - 3)), subRep (ρ.comp embK) Vω2 hVω2_inv g = 1 := by
          intro g; ext v
          obtain ⟨g', hg'⟩ := hs_norm_K g
          have hsv : ρ s v.1 ∈ Vω := hs_maps v.1 v.2
          have htriv : ρ (embK g') (ρ s v.1) = ρ s v.1 := by
            have := congrArg (fun f : Vω →ₗ[ℂ] Vω => (f ⟨ρ s v.1, hsv⟩ : V)) (hKω g')
            simpa [subRep] using this
          change ρ (embK g) v.1 = v.1
          calc ρ (embK g) v.1 = ρ (s * embK g' * s⁻¹) v.1 := by rw [hg']
            _ = ρ s (ρ (embK g') (ρ s v.1)) := by
                  rw [hs_inv, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
            _ = ρ s (ρ s v.1) := by rw [htriv]
            _ = v.1 := by
                  rw [← Module.End.mul_apply, ← map_mul, hss, map_one,
                    Module.End.one_apply]
        have hK1_nt : ∃ g : alternatingGroup (Fin (n - 3)), subRep (ρ.comp embK) V1 hV1_inv g ≠ 1 := by
          by_contra htriv1; push Not at htriv1
          -- `V1 ⊔ Vω ⊔ Vω2 = ⊤` (since their pairwise intersections are 0 and finranks sum to `finrank V`)
          have hsum_top : V1 ⊔ (Vω ⊔ Vω2) = ⊤ := by
            have hdisj_ω : Disjoint Vω Vω2 := by
              rw [Submodule.disjoint_def]; intro v hv1 hv2
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                sub_eq_zero] at hv1 hv2
              have hsub : (ω3 - ω3 ^ 2) • v = 0 := by rw [sub_smul, ← hv1, ← hv2, sub_self]
              have hne : ω3 - ω3 ^ 2 ≠ 0 := by
                intro h0; have hsq : ω3 ^ 2 = ω3 := (sub_eq_zero.mp h0).symm
                have : ω3 ^ 3 = ω3 ^ 2 * ω3 := by ring
                rw [ω3_pow_three, hsq, ← sq, hsq] at this; exact ω3_ne_one this.symm
              exact (smul_eq_zero.mp hsub).resolve_left hne
            have hdisj_1 : Disjoint V1 (Vω ⊔ Vω2) := by
              rw [Submodule.disjoint_def]; intro v hv1 hv2
              rcases Submodule.mem_sup.mp hv2 with ⟨u, hu, w, hw, rfl⟩
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hv1
              rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
                sub_eq_zero] at hu hw
              have h1 : ρ c (u + w) = ω3 • u + (ω3 ^ 2) • w := by rw [map_add, hu, hw]
              rw [hv1] at h1
              have h2 : ρ c (u + w) = ω3 ^ 2 • u + ω3 • w := by
                have hstep : ρ c (ω3 • u + (ω3 ^ 2) • w) = (ω3 ^ 2) • u + ω3 • w := by
                  rw [map_add, map_smul, map_smul, hu, hw, smul_smul, smul_smul]
                  have hsq : ω3 * ω3 = ω3 ^ 2 := (sq ω3).symm
                  have h4 : ω3 ^ 2 * ω3 ^ 2 = ω3 := by
                    calc ω3 ^ 2 * ω3 ^ 2 = ω3 ^ 3 * ω3 := by ring
                      _ = ω3 := by rw [ω3_pow_three, one_mul]
                  rw [hsq, h4]
                rw [← h1, hv1] at hstep; rw [hv1]; exact hstep
              have hsum3 : (3 : ℂ) • (u + w) = (1 + ω3 + ω3 ^ 2) • u + (1 + ω3 + ω3 ^ 2) • w := by
                have h3 : (u + w) + (ω3 • u + (ω3 ^ 2) • w) + ((ω3 ^ 2) • u + ω3 • w) =
                    (3 : ℂ) • (u + w) := by rw [← h1, ← h2, hv1]; module
                rw [← h3]; module
              rw [one_add_ω3_add_ω3_sq, zero_smul, zero_smul, add_zero] at hsum3
              exact (smul_eq_zero.mp hsum3).resolve_left (by norm_num)
            apply Submodule.eq_top_of_finrank_eq
            have hadd1 := Submodule.finrank_sup_add_finrank_inf_eq V1 (Vω ⊔ Vω2)
            have hadd2 := Submodule.finrank_sup_add_finrank_inf_eq Vω Vω2
            rw [disjoint_iff.mp hdisj_1, finrank_bot, add_zero] at hadd1
            rw [disjoint_iff.mp hdisj_ω, finrank_bot, add_zero] at hadd2
            have hd_sum : Module.finrank ℂ V1 + 2 * Module.finrank ℂ Vω = Module.finrank ℂ V := hd.2.1
            have hd_eq : Module.finrank ℂ Vω2 = Module.finrank ℂ Vω := hd.1
            rw [hd_eq] at hadd2; omega
          let g0 : alternatingGroup (Fin (n - 3)) :=
            mkAltCycle3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ (by simp) (by simp) (by simp)
          have hg0_ne : embK g0 ≠ 1 := fun h =>
            mkAltCycle3_ne_one _ _ _ (altEmbOfEmb_injective ιK (h.trans (map_one embK).symm))
          apply hfaith (embK g0) hg0_ne
          ext v
          have hv : v ∈ V1 ⊔ (Vω ⊔ Vω2) := by rw [hsum_top]; trivial
          rcases Submodule.mem_sup.mp hv with ⟨v1, hv1, v2, hv2, rfl⟩
          rcases Submodule.mem_sup.mp hv2 with ⟨va, hva, vb, hvb, rfl⟩
          have h1 : ρ (embK g0) v1 = v1 := by
            have := congrArg (fun f : V1 →ₗ[ℂ] V1 => (f ⟨v1, hv1⟩ : V)) (htriv1 g0)
            simpa [subRep] using this
          have ha : ρ (embK g0) va = va := by
            have := congrArg (fun f : Vω →ₗ[ℂ] Vω => (f ⟨va, hva⟩ : V)) (hKω g0)
            simpa [subRep] using this
          have hb : ρ (embK g0) vb = vb := by
            have := congrArg (fun f : Vω2 →ₗ[ℂ] Vω2 => (f ⟨vb, hvb⟩ : V)) (hKω2 g0)
            simpa [subRep] using this
          simp [map_add, h1, ha, hb]
        have hlb1 := hK_lower (subRep (ρ.comp embK) V1 hV1_inv) hK1_nt
        have hdim_sum : Module.finrank ℂ V1 + 2 * m3Of ρ c = Module.finrank ℂ V := hd.2.1
        by_cases h8 : n = 8
        · subst h8; simp only [↓reduceIte] at hlb1; omega
        · by_cases h9 : n = 9
          · subst h9; simp only [h8, ↓reduceIte] at hlb1; omega
          · simp only [h8, h9, ↓reduceIte] at hlb1; omega

/-- For every `n ≥ 7`, `alternatingGroup (Fin n)` does NOT satisfy `HasSylowDegrees`. -/
theorem alt_not_hasSylowDegrees {n : ℕ} (hn : 7 ≤ n) :
    ¬ HasSylowDegrees (alternatingGroup (Fin n)) := by
  intro hsylow
  obtain ⟨p, hp, hdvd, hpow, hgt1, hlt⟩ := alt_sylow_prime_in_range hn
  have hdeg : HasDegree (alternatingGroup (Fin n)) p := by
    rw [← hpow]
    exact hsylow p hp hdvd
  rcases hdeg with ⟨_, ρ, hirr⟩
  let V := Fin p → ℂ
  have hfr : Module.finrank ℂ V = p := Module.finrank_fin_fun ℂ
  have hnontriv : ∃ g : alternatingGroup (Fin n), ρ g ≠ 1 := by
    by_contra htriv; push Not at htriv
    have hdim_le1 : Module.finrank ℂ V ≤ 1 := by
      have : Nontrivial V := by rw [← Module.finrank_pos_iff (R := ℂ), hfr]; omega
      obtain ⟨v, hv0⟩ := exists_ne (0 : V)
      let L : Submodule ℂ V := Submodule.span ℂ {v}
      have hL_inv : ∀ (g : alternatingGroup (Fin n)) (x : V), x ∈ L → ρ g x ∈ L := by
        intro g x hx; rw [htriv g, Module.End.one_apply]; exact hx
      have hL_ne : L ≠ ⊥ := by
        intro hbot
        have hvL : v ∈ L := Submodule.subset_span (Set.mem_singleton v)
        rw [hbot, Submodule.mem_bot] at hvL; exact hv0 hvL
      have hL_top : L = ⊤ := (hirr L hL_inv).resolve_left hL_ne
      rw [← finrank_top (R := ℂ) (M := V), ← hL_top]
      exact finrank_span_singleton hv0 |>.le
    omega
  have hge := alt_min_deg hn ρ hirr hnontriv
  change n - 1 ≤ Module.finrank ℂ V at hge
  omega

end AltMEqOneAndMinDeg

end MO232254

theorem OMA.solution : OMA.R_mo_232254_R1.H2 :=
  fun _ hn => MO232254.alt_not_hasSylowDegrees hn
