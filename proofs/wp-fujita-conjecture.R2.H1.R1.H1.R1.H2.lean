import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1

open OMA.S_wp_fujita_conjecture
namespace FujitaJetObstruction
noncomputable section

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
  {L : HolomorphicLineBundle 1 M} {g : M → M → M → ℂ}

private def combine (a b : ℂ) (s t : GlobalSection L g) : GlobalSection L g :=
  ⟨fun i z => a * s.val i z + b * t.val i z, by
    constructor
    · intro i
      exact (analyticOnNhd_const.mul (s.property.1 i)).add
        (analyticOnNhd_const.mul (t.property.1 i))
    · intro i j x hi hj
      dsimp only
      rw [s.property.2 i j x hi hj, t.property.2 i j x hi hj]
      ring⟩

private lemma unitJet_combine (a b : ℂ) (s t : GlobalSection L g) (x : M) :
    fderiv ℂ ((combine a b s t).val x) (L.chart x x) (fun _ => 1) =
      a * fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1) +
      b * fderiv ℂ (t.val x) (L.chart x x) (fun _ => 1) := by
  let z := L.chart x x
  have hz : z ∈ (L.chart x).target := (L.chart x).map_source (L.mem_source x)
  have hs := ((s.property.1 x z hz).differentiableAt).hasFDerivAt
  have ht := ((t.property.1 x z hz).differentiableAt).hasFDerivAt
  have h := (hs.const_smul a).add (ht.const_smul b)
  change fderiv ℂ (a • s.val x + b • t.val x) z _ = _
  rw [h.fderiv]
  rfl


/-- Zeroth and first Taylor coefficients at the support of an effective divisor. -/
abbrev JetIndex (D : M →₀ ℕ) := Σ x : D.support, Fin (min (D x) 2)

def jet (D : M →₀ ℕ) (s : GlobalSection L g) (i : JetIndex D) : ℂ :=
  let x := i.1.val
  if i.2.val = 0 then s.val x (L.chart x x)
  else fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1)

private lemma jet_combine (D : M →₀ ℕ) (a b : ℂ) (s t : GlobalSection L g) :
    jet D (combine a b s t) = a • jet D s + b • jet D t := by
  ext i
  simp only [jet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split
  · rfl
  · exact unitJet_combine _ _ _ _ _

private def zeroSection (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) :
    GlobalSection L g := ⟨0,fun _ => analyticOnNhd_const,fun _ _ _ _ _ => by simp⟩

private def realized (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ) (D : M →₀ ℕ) :
    Submodule ℂ (JetIndex D → ℂ) where
  carrier := Set.range (jet D (g := g) (L := L))
  zero_mem' := by
    let s := zeroSection L g
    exact ⟨combine 0 0 s s,by simp [jet_combine]⟩
  add_mem' := by
    rintro u v ⟨s,rfl⟩ ⟨t,rfl⟩
    exact ⟨combine 1 1 s t, by simp [jet_combine]⟩
  smul_mem' := by
    rintro a v ⟨s,rfl⟩
    exact ⟨combine a 0 s s,by simp [jet_combine]⟩

/-- Failed interpolation is equivalent to a nonzero family of local weights
whose residue pairing with every holomorphic section vanishes. -/
theorem obstruction_iff (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ)
    (D : M →₀ ℕ) :
    (¬ Function.Surjective (jet D (L := L) (g := g))) ↔
      ∃ c : JetIndex D → ℂ, c ≠ 0 ∧
        ∀ s : GlobalSection L g, ∑ i, c i * jet D s i = 0 := by
  classical
  let I := JetIndex D
  let basis := Pi.basisFun ℂ I
  let W := realized L g D
  constructor
  · intro hn
    have hW : W ≠ ⊤ := by
      intro h; apply hn; intro y
      have hy : y ∈ W := h.symm ▸ Submodule.mem_top
      exact hy
    have hnon := mt (Submodule.dualAnnihilator_eq_bot_iff (W := W)).mp hW
    obtain ⟨f,hf,hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hnon
    let c := fun i : I => f (basis i)
    have expand (y : I → ℂ) : ∑ i, c i * y i = f y := by
      conv_rhs => rw [← basis.sum_repr y]
      simp [c, basis, mul_comm]
    have hcn : c ≠ 0 := by
      intro hc; apply hf0; apply LinearMap.ext; intro y
      change f y = 0
      rw [← expand, hc]
      simp
    refine ⟨c,hcn,fun s => ?_⟩
    rw [expand]
    exact (W.mem_dualAnnihilator f).mp hf _ (Set.mem_range_self s)
  · rintro ⟨c,hc,hann⟩ hsur
    apply hc
    ext i
    obtain ⟨s,hs⟩ := hsur (Pi.single i (1 : ℂ))
    have h := hann s
    rw [hs] at h
    simpa [Pi.single_apply] using h

/-- The finite vector of jets represents exactly the separately prescribed
value and unit-direction derivative in the chart centered at each point. -/
theorem interpolation_iff (L : HolomorphicLineBundle 1 M) (g : M → M → M → ℂ)
    (D : M →₀ ℕ) : Function.Surjective (jet D (L := L) (g := g)) ↔
      ∀ a b : M → ℂ, ∃ s : GlobalSection L g,
        (∀ x, D x ≠ 0 → s.val x (L.chart x x) = a x) ∧
        (∀ x, 2 ≤ D x → fderiv ℂ (s.val x) (L.chart x x) (fun _ => 1) = b x) := by
  classical
  constructor
  · intro hs a b
    obtain ⟨s,heq⟩ := hs (fun i : JetIndex D => if i.2.val = 0 then a i.1 else b i.1)
    refine ⟨s,fun x hx => ?_,fun x hx => ?_⟩
    · let i : JetIndex D := ⟨⟨x,Finsupp.mem_support_iff.mpr hx⟩,0,by dsimp; omega⟩
      exact congrFun heq i
    · let i : JetIndex D := ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,1,by dsimp; omega⟩
      exact congrFun heq i
  · intro h y
    let a := fun x => if hx : D x ≠ 0 then
      y ⟨⟨x,Finsupp.mem_support_iff.mpr hx⟩,0,by dsimp; omega⟩ else 0
    let b := fun x => if hx : 2 ≤ D x then
      y ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,1,by dsimp; omega⟩ else 0
    obtain ⟨s,ha,hb⟩ := h a b
    refine ⟨s,?_⟩
    funext ⟨⟨x,hx⟩,⟨j,hj⟩⟩
    have hn := Finsupp.mem_support_iff.mp hx
    change j < min (D x) 2 at hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · simpa [jet,a,hn] using ha x hn
    · have h2 : 2 ≤ D x := by omega
      simpa only [jet, Nat.one_ne_zero,if_false,b,dif_pos h2] using hb x h2

end
end FujitaJetObstruction

theorem OMA.solution : OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1.H2 := by
  intro M _ _ L g D
  exact (not_congr (FujitaJetObstruction.interpolation_iff L g D).symm).trans
    (FujitaJetObstruction.obstruction_iff L g D)
