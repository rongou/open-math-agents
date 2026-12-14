import OMAStatements.S_mo_316494

open OMA.S_mo_316494
open SmoothManifold (Hom line plane)
open scoped Manifold ContDiff Topology
open Filter Set

namespace OMA.P_mo_316494

universe t u

noncomputable def sndPlane : Hom plane line := ⟨Prod.snd, contDiff_snd.contMDiff⟩

noncomputable def mkPlane {T : SmoothManifold} (a b : Hom T line) : Hom T plane :=
  ⟨fun x => (a x, b x), by exact a.contMDiff.prodMk_space b.contMDiff⟩

theorem projRep : Representable.{t,u,0,0} p := by
  intro N g
  let P : SmoothManifold.{u} := N.prod line
  letI : ChartedSpace P.model P.carrier := P.charted
  let leftP : Hom P N := N.fst line
  let rightP : Hom P line := N.snd line
  let l : Hom P plane := mkPlane (g.comp leftP) rightP
  refine ⟨P, l, leftP, ?_, ?_⟩
  · apply ContMDiffMap.ext; intro x; rfl
  intro T a b h
  have hh (x : T.carrier) : (a x).1 = g (b x) := DFunLike.congr_fun h x
  refine ⟨SmoothManifold.pair b (sndPlane.comp a), ⟨?_, rfl⟩, ?_⟩
  · apply ContMDiffMap.ext
    intro x
    dsimp [l, leftP, rightP, mkPlane, SmoothManifold.pair, SmoothManifold.fst, SmoothManifold.snd, sndPlane, ContMDiffMap.comp]
    change (g (b x), (a x).2) = a x
    exact Prod.ext (hh x).symm rfl
  · intro c hc
    apply ContMDiffMap.ext
    intro x
    have h1 := DFunLike.congr_fun hc.2 x
    have h2 := DFunLike.congr_fun hc.1 x
    change (c x).1 = b x at h1
    change (g (c x).1, (c x).2) = a x at h2
    change c x = (b x, (a x).2)
    exact Prod.ext h1 (congrArg (fun v : ℝ × ℝ => v.2) h2)

theorem idRep : Representable.{t,u,0,0} (ContMDiffMap.id : Hom line line) := by
  intro N g
  refine ⟨N, g, ContMDiffMap.id, rfl, ?_⟩
  intro T a b h
  exact ⟨b, ⟨h.symm, rfl⟩, fun c hc => hc.2⟩

theorem diagPB : IsPullback.{t,0,0,0,0} F F (P := line) ContMDiffMap.id ContMDiffMap.id := by
  refine ⟨rfl, ?_⟩
  intro T a b h
  have hab : a = b := by
    apply ContMDiffMap.ext
    intro x
    exact congrArg Prod.fst (DFunLike.congr_fun h x)
  exact ⟨a, ⟨rfl, hab⟩, fun c hc => hc.1⟩

noncomputable def xaxis : Hom line plane := F
noncomputable def yaxis : Hom line plane :=
  ⟨fun x => (0, x), (contDiff_const.prodMk contDiff_id).contMDiff⟩

theorem noPB : ¬ HasPullback.{0,u,0,0,0} (F.comp p) q := by
  rintro ⟨P, l, r, hc, hu⟩
  have hz (m : P.carrier) : (r m).1 * (r m).2 = 0 :=
    (congrArg Prod.snd (DFunLike.congr_fun hc m)).symm
  obtain ⟨a, ha, hUa⟩ := hu line xaxis xaxis (by apply ContMDiffMap.ext; intro s; change (s, 0) = (s, s * 0); simp)
  obtain ⟨b, hb, hUb⟩ := hu line (ContMDiffMap.const (0, 0)) yaxis (by apply ContMDiffMap.ext; intro s; change (0, 0) = (0, 0 * s); simp)
  have ra (s : ℝ) : r (a s) = (s, 0) := DFunLike.congr_fun ha.2 s
  have rb (s : ℝ) : r (b s) = (0, s) := DFunLike.congr_fun hb.2 s
  have la : l (a 0) = (0, 0) := DFunLike.congr_fun ha.1 0
  have lb : l (b 0) = (0, 0) := DFunLike.congr_fun hb.1 0
  have hab : a 0 = b 0 := by
    obtain ⟨k, hk, hUk⟩ := hu line (ContMDiffMap.const (0, 0)) (ContMDiffMap.const (0, 0)) (by apply ContMDiffMap.ext; intro s; change (0, 0) = ((0 : ℝ), 0 * (0 : ℝ)); simp)
    have h1 : (ContMDiffMap.const (a 0) : Hom line P) = k := hUk _ ⟨by apply ContMDiffMap.ext; intro s; exact la, by apply ContMDiffMap.ext; intro s; exact ra 0⟩
    have h2 : (ContMDiffMap.const (b 0) : Hom line P) = k := hUk _ ⟨by apply ContMDiffMap.ext; intro s; exact lb, by apply ContMDiffMap.ext; intro s; exact rb 0⟩
    exact DFunLike.congr_fun (h1.trans h2.symm) 0
  let e := extChartAt 𝓘(ℝ, P.model) (a 0)
  let z := e (a 0)
  let f : P.model → ℝ × ℝ := fun m => r (e.symm m)
  have hf : DifferentiableAt ℝ f z := by
    have hh := (contMDiffAt_iff_source.mp (r.contMDiff (x := a 0)))
    have hh' : ContMDiffAt 𝓘(ℝ, P.model) 𝓘(ℝ, ℝ × ℝ) ∞ f z := by
      rw [← contMDiffWithinAt_univ]
      rw [ModelWithCorners.range_eq_univ] at hh
      exact hh
    exact hh'.contDiffAt.differentiableAt (by simp)
  have hA : DifferentiableAt ℝ (fun s : ℝ => e (a s)) 0 :=
    ((contMDiffAt_extChartAt (I := 𝓘(ℝ, P.model)) (x := a 0)).comp 0 a.contMDiff.contMDiffAt).contDiffAt.differentiableAt (by simp)
  have hB : DifferentiableAt ℝ (fun s : ℝ => e (b s)) 0 := by
    have hh : ContMDiffAt 𝓘(ℝ, P.model) 𝓘(ℝ, P.model) ∞ e (b 0) := by
      rw [← hab]
      exact contMDiffAt_extChartAt
    exact (hh.comp 0 b.contMDiff.contMDiffAt).contDiffAt.differentiableAt (by simp)
  let D := fderiv ℝ f z
  let v := deriv (fun s : ℝ => e (a s)) 0
  let w := deriv (fun s : ℝ => e (b s)) 0
  have hda : HasDerivAt (fun s : ℝ => f (e (a s))) (D v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hA.hasDerivAt rfl
  have hdb : HasDerivAt (fun s : ℝ => f (e (b s))) (D w) 0 := by
    have heq : e (b 0) = z := congrArg e hab.symm
    exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hB.hasDerivAt heq.symm)
  have hmem : e.source ∈ 𝓝 (a 0) := (isOpen_extChartAt_source _).mem_nhds (mem_extChartAt_source _)
  have ea : ∀ᶠ s : ℝ in 𝓝 0, a s ∈ e.source := a.contMDiff.continuous.continuousAt hmem
  have eb : ∀ᶠ s : ℝ in 𝓝 0, b s ∈ e.source := b.contMDiff.continuous.continuousAt (hab ▸ hmem)
  have Dv : D v = (1, 0) := by
    apply hda.unique
    apply ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ea] with s hs
    change r (e.symm (e (a s))) = (s, 0)
    rw [e.left_inv hs, ra]
  have Dw : D w = (0, 1) := by
    apply hdb.unique
    apply ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)).congr_of_eventuallyEq
    filter_upwards [eb] with s hs
    change r (e.symm (e (b s))) = (0, s)
    rw [e.left_inv hs, rb]
  let c : ℝ → P.model := fun s => e (a s) + e (b s) - z
  have hc0 : c 0 = z := by simp [c, z, ← hab]
  have hdc : HasDerivAt c (v + w) 0 := (hA.hasDerivAt.add hB.hasDerivAt).sub_const z
  have hd : HasDerivAt (fun s => f (c s)) (1, 1) 0 := by
    have hh := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hdc hc0.symm
    change HasDerivAt _ (D (v + w)) _ at hh
    have hsum : ((1, 0) : ℝ × ℝ) + (0, 1) = (1, 1) := by ext <;> simp
    rw [map_add, Dv, Dw, hsum] at hh
    exact hh
  have h1 : HasDerivAt (fun s => (f (c s)).1) 1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 : HasDerivAt (fun s => (f (c s)).2) 1 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have hne1 := h1.eventually_ne (c := 0) one_ne_zero
  have hne2 := h2.eventually_ne (c := 0) one_ne_zero
  have hfalse : ∀ᶠ s : ℝ in 𝓝[≠] 0, False := by
    filter_upwards [hne1, hne2] with s hs ht
    exact (mul_ne_zero hs ht) (hz (e.symm (c s)))
  exact (Filter.Eventually.exists hfalse).elim fun _ h => h

end OMA.P_mo_316494

theorem OMA.solution : type_of% @OMA.S_mo_316494.main := by
  exact ⟨OMA.P_mo_316494.projRep, OMA.P_mo_316494.diagPB, OMA.P_mo_316494.idRep, OMA.P_mo_316494.noPB⟩
