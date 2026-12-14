import OMAReductions.R_wp_fujita_conjecture_R2_H1_R1_H1_R1
/- Chartwise form of the classical Mittag-Leffler principal-parts problem.
The pole order is invariant under a holomorphic coordinate and frame change. -/
namespace OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1
open OMA.S_wp_fujita_conjecture Filter Set
open scoped Manifold ContDiff Topology BigOperators

/-- The additive Mittag-Leffler theorem with the polar part prescribed in
one chosen coordinate per marked point. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Coordinates 1) M] [IsManifold (𝓘(ℂ, Coordinates 1)) ω M]
    (L : HolomorphicLineBundle 1 M) (m : ℕ) (D : M →₀ ℕ),
    D.sum (fun _ k => k) ≤ 2 →
    let g := adjointTransition L m
    let J := Σ x : D.support, Fin (min (D x) 2)
    let jet := fun (s : GlobalSection L g) (i : J) =>
      if i.2.val = 0 then s.val i.1 (L.chart i.1 i.1)
      else fderiv ℂ (s.val i.1) (L.chart i.1 i.1) (fun _ => 1)
    ∀ c : J → ℂ, (∀ s : GlobalSection L g, ∑ i, c i * jet s i = 0) →
    ∃ u : M → Coordinates 1 → ℂ,
      (∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
        u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) ∧
      (∀ p, D p = 0 → AnalyticAt ℂ (u p) (L.chart p p)) ∧
      ∀ p : D.support, ∃ h : Coordinates 1 → ℂ, AnalyticAt ℂ h (L.chart p p) ∧
        ∀ᶠ z in 𝓝 (L.chart p p), z ∈ (L.chart p).target → D ((L.chart p).symm z) = 0 →
          let t := z 0 - (L.chart p p) 0
          t ^ D p * u p z = t ^ D p * h z +
            ∑ j : Fin (min (D p) 2), c ⟨p,j⟩ * t ^ (D p - (j.val+1))

/-- The pole order of a meromorphic coefficient on a curve is independent
of both the holomorphic coordinate and the local frame. -/
def H2 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Coordinates 1) M]
    [IsManifold (𝓘(ℂ, Coordinates 1)) ω M] (L : HolomorphicLineBundle 1 M) (m : ℕ)
    (D : M →₀ ℕ) (u : M → Coordinates 1 → ℂ),
    (∀ i j x, D x = 0 → x ∈ (L.chart i).source → x ∈ (L.chart j).source →
      u j (L.chart j x) = (L.transition i j x ^ m)⁻¹ * u i (L.chart i x)) →
    let reg := fun i p (h : Coordinates 1 → ℂ) =>
      AnalyticAt ℂ h (L.chart i p) ∧
      ∀ᶠ z in 𝓝 (L.chart i p), z ∈ (L.chart i).target → D ((L.chart i).symm z) = 0 →
        h z = (z 0 - (L.chart i p) 0) ^ D p * u i z
    ∀ p i, p ∈ (L.chart i).source → (∃ h, reg p p h) → ∃ k, reg i p k

/-- The first two Taylor coefficients of a length-one or length-two regularization. -/
lemma polar_taylor (z₀ : Coordinates 1) (d : ℕ) (hd : 0 < d) (hd' : d ≤ 2)
    (c : Fin (min d 2) → ℂ) (h : Coordinates 1 → ℂ) (ha : AnalyticAt ℂ h z₀) :
    let q := fun z : Coordinates 1 => z 0 - z₀ 0
    let H := fun z => q z ^ d * h z + ∑ j, c j * q z ^ (d - (j.val+1))
    AnalyticAt ℂ H z₀ ∧ ∀ j, c j = if j.val + 1 = d then H z₀
      else fderiv ℂ H z₀ (fun _ => 1) := by
  classical
  intro q H
  have hq : AnalyticAt ℂ q z₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).analyticAt z₀).sub analyticAt_const
  have hA : AnalyticAt ℂ H z₀ :=
    ((hq.pow _).mul ha).add (Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hq.pow _))
  refine ⟨hA,?_⟩
  have alt : d = 1 ∨ d = 2 := by omega
  rcases alt with rfl | rfl
  · change Fin 1 → ℂ at c
    intro j
    change Fin 1 at j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    norm_num [H,q,Fin.sum_univ_one, Nat.min_def]
    change c 0 = ∑ j : Fin 1, c j
    simp [Fin.sum_univ_one]
  · change Fin 2 → ℂ at c
    have hqD : HasFDerivAt q (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) z₀ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt.sub_const _
    have hv (z : Coordinates 1) : H z = q z ^ 2 * h z + c 0 * q z + c 1 := by
      change q z ^ 2 * h z + (∑ j : Fin 2, c j * q z ^ (2 - (j.val+1))) = _
      simp [Fin.sum_univ_two,add_assoc]
    have he : H = fun z => q z ^ 2 * h z + c 0 * q z + c 1 := funext hv
    have dH := (((hqD.pow 2).mul ha.differentiableAt.hasFDerivAt).add
      (hqD.const_mul (c 0))).add_const (c 1)
    intro j
    change Fin 2 at j
    fin_cases j
    · change c 0 = (fderiv ℂ H z₀) (fun _ => 1)
      have dHe : HasFDerivAt H _ z₀ := he ▸ dH
      rw [dHe.fderiv]
      simp [q,ContinuousLinearMap.smul_apply]
    · simp [he,q]

theorem main : H1 → H2 → OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1.H1 := by
  classical
  intro principal changeFrame M _ _ _ _ _ L m D hmass g J jet c hann
  obtain ⟨u,htrans,hoff,hmarked⟩ := principal M L m D hmass c hann
  refine ⟨u,htrans,?_,?_⟩
  · intro i p hip
    apply changeFrame M L m D u htrans p i hip
    by_cases hz : D p = 0
    · exact ⟨u p,hoff p hz,Eventually.of_forall fun z _ _ => by simp [hz]⟩
    · let P : D.support := ⟨p,Finsupp.mem_support_iff.mpr hz⟩
      obtain ⟨h,ha,he⟩ := hmarked P
      let q := fun z : Coordinates 1 => z 0 - (L.chart p p) 0
      let H := fun z => q z ^ D p * h z + ∑ j : Fin (min (D p) 2),
        c ⟨P,j⟩ * q z ^ (D p - (j.val+1))
      have hd : D p ≤ 2 := (Finset.single_le_sum (f := fun x => D x)
        (fun _ _ => Nat.zero_le _) P.property).trans hmass
      exact ⟨H,(polar_taylor _ _ (by omega) hd _ h ha).1, he.mono fun z ez ht hn => (ez ht hn).symm⟩
  · intro P
    obtain ⟨h,ha,he⟩ := hmarked P
    have hne := Finsupp.mem_support_iff.mp P.property
    have hd : D P ≤ 2 := (Finset.single_le_sum (f := fun x => D x)
      (fun _ _ => Nat.zero_le _) P.property).trans hmass
    have data := polar_taylor (L.chart P P) (D P) (by omega) hd (fun j => c ⟨P,j⟩) h ha
    exact ⟨_,⟨data.1,he.mono fun z ez ht hn => (ez ht hn).symm⟩,data.2⟩

end OMA.R_wp_fujita_conjecture_R2_H1_R1_H1_R1_H1_R1
