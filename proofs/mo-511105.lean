import OMAStatements.S_mo_511105
import Mathlib

open Filter Topology
open Complex (sin cos)

namespace OMA.S_mo_511105

private noncomputable def rootMap (a : ℂ) : ℂ := a + sin a

private lemma rootMap_hasDerivAt (a : ℂ) :
    HasDerivAt rootMap (1 + cos a) a :=
  (hasDerivAt_id a).add (Complex.hasDerivAt_sin a)

-- A critical root would force the other two roots to be a nonzero real fixed point of sine.
private lemma regular_root {a b c s : ℂ}
    (ha : rootMap a = s) (hb : rootMap b = s) (hc : rootMap c = s)
    (hsum : a + b + c = 2 * s) : 1 + cos a ≠ 0 := by
  intro hz
  have hcos : cos a = -1 := by linear_combination hz
  have hsina_sq : sin a ^ 2 = 0 := by
    have h := Complex.sin_sq_add_cos_sq a
    rw [hcos] at h
    linear_combination h
  have hsina : sin a = 0 := sq_eq_zero_iff.mp hsina_sq
  have has : a = s := by simpa [rootMap, hsina] using ha
  have habc : b + c = a := by linear_combination hsum - 2 * has
  have hsinbc : sin b = sin c := by
    have heq : b = a - c := by linear_combination habc
    nth_rewrite 1 [heq]
    rw [Complex.sin_sub, hsina, hcos]
    ring
  change b + sin b = s at hb
  change c + sin c = s at hc
  have hbc : b = c := by linear_combination hb - hc - hsinbc
  have hab : a = 2 * b := by linear_combination -habc - hbc
  have hsinb : sin b = b := by linear_combination hb - has + hab
  have hsq : b ^ 2 = (1 : ℂ) ^ 2 := by
    rw [hab, Complex.cos_two_mul_eq_one_sub, hsinb] at hcos
    linear_combination -(1 / 2 : ℂ) * hcos
  have ⟨r, hr, hreal⟩ : ∃ r : ℝ, r ≠ 0 ∧ b = (r : ℂ) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨1, by norm_num, by simpa using h⟩
    · exact ⟨-1, by norm_num, by simpa using h⟩
  have hfix : Real.sin r = r := by exact_mod_cast (show sin (r : ℂ) = ↑r by simpa [hreal] using hsinb)
  simpa [hfix] using Real.abs_sin_lt_abs hr

private lemma inverse_branch {a s : ℂ} (hs : rootMap a = s) (ha : 1 + cos a ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g s ∧
      (∀ᶠ x in 𝓝 s, rootMap (g x) = x) ∧ (∀ᶠ x in 𝓝 a, g (rootMap x) = x) := by
  have h : AnalyticAt ℂ rootMap a := analyticAt_id.add Complex.analyticAt_sin
  have h' : deriv rootMap a ≠ 0 := by rwa [(rootMap_hasDerivAt a).deriv]
  let g := h.hasStrictDerivAt.localInverse _ _ _ h'
  refine ⟨g, ?_, ?_, h.hasStrictDerivAt.eventually_left_inverse h'⟩
  · rw [← hs]
    exact h.analyticAt_localInverse h'
  · rw [← hs]
    exact h.hasStrictDerivAt.eventually_right_inverse h'

private noncomputable def halfTangent (a : ℂ) : ℂ := sin a / (1 + cos a)

private lemma halfTangent_sq (a : ℂ) (ha : 1 + cos a ≠ 0) :
    1 + halfTangent a ^ 2 = 2 / (1 + cos a) := by
  unfold halfTangent
  field_simp [ha]
  linear_combination Complex.sin_sq_add_cos_sq a

private lemma halfTangent_hasDerivAt (a : ℂ) (ha : 1 + cos a ≠ 0) :
    HasDerivAt halfTangent (1 / (1 + cos a)) a := by
  have hd := (Complex.hasDerivAt_sin a).div
    ((hasDerivAt_const a (1 : ℂ)).add (Complex.hasDerivAt_cos a)) ha
  have hcoef : (cos a * (1 + cos a) - sin a * (0 + -sin a)) / (1 + cos a) ^ 2 =
      1 / (1 + cos a) := by
    field_simp [ha]
    linear_combination Complex.sin_sq_add_cos_sq a
  change HasDerivAt halfTangent
    ((cos a * (1 + cos a) - sin a * (0 + -sin a)) / (1 + cos a) ^ 2) a at hd
  rwa [hcoef] at hd

private noncomputable def branchRate (q : ℂ) : ℂ := (1 + q ^ 2) ^ 2 / 4

private lemma branch_derivatives {a : ℂ → ℂ} {s : ℂ} (ha : DifferentiableAt ℂ a s)
    (heq : ∀ᶠ z in 𝓝 s, rootMap (a z) = z) :
    HasDerivAt a ((1 + halfTangent (a s) ^ 2) / 2) s ∧
      HasDerivAt (halfTangent ∘ a) (branchRate (halfTangent (a s))) s ∧
      branchRate (halfTangent (a s)) ≠ 0 := by
  have hchain := (rootMap_hasDerivAt (a s)).comp s ha.hasDerivAt
  have hprod : (1 + cos (a s)) * deriv a s = 1 :=
    (hchain.congr_of_eventuallyEq (heq.mono fun _ h => h.symm)).unique (hasDerivAt_id s)
  have hco : 1 + cos (a s) ≠ 0 := by
    intro hzero
    simp [hzero] at hprod
  have hsq := halfTangent_sq (a s) hco
  have hd : deriv a s = (1 + halfTangent (a s) ^ 2) / 2 := by
    rw [hsq]
    field_simp [hco]
    linear_combination hprod
  refine ⟨hd ▸ ha.hasDerivAt, ?_, ?_⟩
  · have hq := (halfTangent_hasDerivAt (a s) hco).comp s ha.hasDerivAt
    have hcoef : (1 / (1 + cos (a s))) * deriv a s = branchRate (halfTangent (a s)) := by
      rw [hd, branchRate, hsq]
      ring
    rwa [hcoef] at hq
  · rw [branchRate, hsq]
    exact div_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) hco)) (by norm_num)

-- The first differentiation uses the sum of the inverse branches.
private lemma second_power_sum {a b c : ℂ → ℂ} {s : ℂ} {x y z : ℂ}
    (ha : HasDerivAt a ((1 + x ^ 2) / 2) s)
    (hb : HasDerivAt b ((1 + y ^ 2) / 2) s)
    (hc : HasDerivAt c ((1 + z ^ 2) / 2) s)
    (hs : ∀ᶠ t in 𝓝 s, a t + b t + c t = 2 * t) :
    x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
  have hd := ((ha.add hb).add hc).congr_of_eventuallyEq (hs.mono fun _ h => h.symm)
  have heq := hd.unique ((hasDerivAt_id s).const_mul (2 : ℂ))
  linear_combination 2 * heq

private noncomputable def oddPowers (x : ℂ) : ℂ := x + 2 * x ^ 3 + x ^ 5

private lemma oddPowers_hasDerivAt (x : ℂ) :
    HasDerivAt oddPowers (1 + 6 * x ^ 2 + 5 * x ^ 4) x := by
  have hd := ((hasDerivAt_id x).add (((hasDerivAt_id x).pow 3).const_mul (2 : ℂ))).add
    ((hasDerivAt_id x).pow 5)
  change HasDerivAt oddPowers (1 + 2 * (3 * x ^ 2 * 1) + 5 * x ^ 4 * 1) x at hd
  rw [show 1 + 2 * (3 * x ^ 2 * 1) + 5 * x ^ 4 * 1 = 1 + 6 * x ^ 2 + 5 * x ^ 4 by ring] at hd
  exact hd

private lemma odd_power_sum {x y z : ℂ → ℂ} {s : ℂ}
    (hx : HasDerivAt x (branchRate (x s)) s)
    (hy : HasDerivAt y (branchRate (y s)) s)
    (hz : HasDerivAt z (branchRate (z s)) s)
    (hs : ∀ᶠ t in 𝓝 s, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1) :
    oddPowers (x s) + oddPowers (y s) + oddPowers (z s) = 0 := by
  have hd := (((hx.pow 2).add (hy.pow 2)).add (hz.pow 2)).congr_of_eventuallyEq (hs.mono fun _ h => h.symm)
  have heq := hd.unique (hasDerivAt_const s (1 : ℂ))
  simp only [branchRate] at heq
  unfold oddPowers
  linear_combination 2 * heq

private noncomputable def evenPowers (x : ℂ) : ℂ := 18 * x ^ 4 + 16 * x ^ 6 + 5 * x ^ 8

private lemma even_power_sum {x y z : ℂ → ℂ} {s : ℂ}
    (hx : HasDerivAt x (branchRate (x s)) s)
    (hy : HasDerivAt y (branchRate (y s)) s)
    (hz : HasDerivAt z (branchRate (z s)) s)
    (hs : ∀ᶠ t in 𝓝 s, oddPowers (x t) + oddPowers (y t) + oddPowers (z t) = 0)
    (hsq : x s ^ 2 + y s ^ 2 + z s ^ 2 = 1) :
    11 + (evenPowers (x s) + evenPowers (y s) + evenPowers (z s)) = 0 := by
  have dx := (oddPowers_hasDerivAt (x s)).comp s hx
  have dy := (oddPowers_hasDerivAt (y s)).comp s hy
  have dz := (oddPowers_hasDerivAt (z s)).comp s hz
  have hd := ((dx.add dy).add dz).congr_of_eventuallyEq (hs.mono fun _ h => h.symm)
  have heq := hd.unique (hasDerivAt_const s (0 : ℂ))
  simp only [branchRate] at heq
  unfold evenPowers
  linear_combination 4 * heq - 8 * hsq

private def lead {R : Type*} [CommRing R] (u : R) : R := 10 * u ^ 2 + 34
private def num {R : Type*} [CommRing R] (u : R) : R := u ^ 5 + 4 * u ^ 3 - 21 * u
private def b0 {R : Type*} [CommRing R] (u : R) : R :=
  5 * u ^ 8 - 20 * u ^ 6 - 178 * u ^ 4 + 396 * u ^ 2 + 197
private def b1 {R : Type*} [CommRing R] (u : R) : R := -80 * u ^ 5 + 160 * u ^ 3 + 1584 * u
private def b2 {R : Type*} [CommRing R] (u : R) : R := 320 * u ^ 2 + 544

-- These two ring identities eliminate the second elementary symmetric function using p₂ = 1.
private lemma eliminate_odd (x y z : ℂ) (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (hodd : oddPowers x + oddPowers y + oddPowers z = 0) :
    lead (x + y + z) * (x * y * z) = num (x + y + z) := by
  unfold lead num
  unfold oddPowers at hodd
  let u := x + y + z
  let w := x * y * z
  let k := x ^ 2 + y ^ 2 + z ^ 2
  linear_combination 4 * hodd - (5 * k * u + 17 * u + 10 * w) * hsq

private lemma eliminate_even (x y z : ℂ) (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 1)
    (heven : 11 + (evenPowers x + evenPowers y + evenPowers z) = 0) :
    b0 (x + y + z) + b1 (x + y + z) * (x * y * z) +
      b2 (x + y + z) * (x * y * z) ^ 2 = 0 := by
  unfold b0 b1 b2
  unfold evenPowers at heven
  let u := x + y + z
  let w := x * y * z
  let k := x ^ 2 + y ^ 2 + z ^ 2
  linear_combination 8 * heven -
    (5 * k ^ 3 + k ^ 2 * (60 * u ^ 2 + 37) +
      k * (-10 * u ^ 4 + 252 * u ^ 2 + 240 * u * w + 109) -
      20 * u ^ 6 - 106 * u ^ 4 + 160 * u ^ 3 * w + 396 * u ^ 2 + 1008 * u * w +
      160 * w ^ 2 + 109) * hsq

private lemma lead_ne_zero {u w : ℂ} (h : lead u * w = num u) : lead u ≠ 0 := by
  intro hz
  have hn : num u = 0 := by simpa [hz] using h.symm
  unfold lead at hz
  unfold num at hn
  have hu : u = 0 := by
    linear_combination -(25 / 576 : ℂ) * (hn - (u ^ 3 / 10 + 3 * u / 50) * hz)
  simp [hu] at hz

private noncomputable def eliminant : Polynomial ℂ :=
  let X : Polynomial ℂ := Polynomial.X
  lead X ^ 2 * b0 X + lead X * num X * b1 X + num X ^ 2 * b2 X

private lemma eliminant_eval (u w : ℂ) (ho : lead u * w = num u)
    (he : b0 u + b1 u * w + b2 u * w ^ 2 = 0) : eliminant.eval u = 0 := by
  have h : lead u ^ 2 * b0 u + lead u * num u * b1 u + num u ^ 2 * b2 u = 0 := by
    rw [← ho]
    linear_combination lead u ^ 2 * he
  simpa [eliminant, lead, num, b0, b1, b2] using h

private lemma eliminant_ne_zero : eliminant ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (0 : ℂ)) h
  norm_num [eliminant, lead, num, b0, b1, b2] at he

private lemma eventually_const_of_polynomial {f : ℂ → ℂ} {s : ℂ} {P : Polynomial ℂ}
    (hf : ContinuousAt f s) (hP : P ≠ 0)
    (he : ∀ᶠ t in 𝓝 s, P.eval (f t) = 0) :
    ∀ᶠ t in 𝓝 s, f t = f s := by
  let roots := {x : ℂ | P.IsRoot x}
  have hfinite : roots.Finite := P.finite_setOfPred_isRoot hP
  have hnhds : (roots \ {f s})ᶜ ∈ 𝓝 (f s) :=
    (hfinite.sdiff : (roots \ {f s}).Finite).isClosed.compl_mem_nhds (by simp)
  filter_upwards [hf hnhds, he] with t ht hroot
  by_contra hne
  exact ht ⟨hroot, by simpa using hne⟩

private lemma first_root_cubic (x y z : ℂ) (hsq : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    x ^ 3 - (x + y + z) * x ^ 2 + (((x + y + z) ^ 2 - 1) / 2) * x - x * y * z = 0 := by
  linear_combination x / 2 * hsq

private lemma eventually_branch_derivatives {a : ℂ → ℂ} {s : ℂ}
    (ha : AnalyticAt ℂ a s) (he : ∀ᶠ t in 𝓝 s, rootMap (a t) = t) :
    ∀ᶠ t in 𝓝 s,
      HasDerivAt a ((1 + halfTangent (a t) ^ 2) / 2) t ∧
      HasDerivAt (halfTangent ∘ a) (branchRate (halfTangent (a t))) t ∧
      branchRate (halfTangent (a t)) ≠ 0 := by
  filter_upwards [ha.eventually_analyticAt, eventually_eventually_nhds.mpr he] with t han heq
  exact branch_derivatives han.differentiableAt heq

-- Three local inverse branches cannot have their sum identically equal to twice the parameter.
private lemma no_branch_sum {a b c : ℂ → ℂ} {s : ℂ}
    (ha : AnalyticAt ℂ a s) (hb : AnalyticAt ℂ b s) (hc : AnalyticAt ℂ c s)
    (hea : ∀ᶠ t in 𝓝 s, rootMap (a t) = t)
    (heb : ∀ᶠ t in 𝓝 s, rootMap (b t) = t)
    (hec : ∀ᶠ t in 𝓝 s, rootMap (c t) = t)
    (hsum : ∀ᶠ t in 𝓝 s, a t + b t + c t = 2 * t) : False := by
  let x := halfTangent ∘ a
  let y := halfTangent ∘ b
  let z := halfTangent ∘ c
  have hda := eventually_branch_derivatives ha hea
  have hdb := eventually_branch_derivatives hb heb
  have hdc := eventually_branch_derivatives hc hec
  have hsq : ∀ᶠ t in 𝓝 s, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1 := by
    filter_upwards [hda, hdb, hdc, eventually_eventually_nhds.mpr hsum] with t da db dc hs
    exact second_power_sum da.1 db.1 dc.1 hs
  have hodd : ∀ᶠ t in 𝓝 s, oddPowers (x t) + oddPowers (y t) + oddPowers (z t) = 0 := by
    filter_upwards [hda, hdb, hdc, eventually_eventually_nhds.mpr hsq] with t da db dc hs
    exact odd_power_sum da.2.1 db.2.1 dc.2.1 hs
  have heven : ∀ᶠ t in 𝓝 s, 11 + (evenPowers (x t) + evenPowers (y t) + evenPowers (z t)) = 0 := by
    filter_upwards [hda, hdb, hdc, eventually_eventually_nhds.mpr hodd, hsq] with t da db dc ho hs
    exact even_power_sum da.2.1 db.2.1 dc.2.1 ho hs
  let u := fun t => x t + y t + z t
  let w := fun t => x t * y t * z t
  have helim : ∀ᶠ t in 𝓝 s, lead (u t) * w t = num (u t) ∧
      b0 (u t) + b1 (u t) * w t + b2 (u t) * w t ^ 2 = 0 := by
    filter_upwards [hsq, hodd, heven] with t hs ho he
    exact ⟨eliminate_odd _ _ _ hs ho, eliminate_even _ _ _ hs he⟩
  have hconx : ContinuousAt x s := hda.self_of_nhds.2.1.continuousAt
  have hcony : ContinuousAt y s := hdb.self_of_nhds.2.1.continuousAt
  have hconz : ContinuousAt z s := hdc.self_of_nhds.2.1.continuousAt
  have huc : ∀ᶠ t in 𝓝 s, u t = u s :=
    eventually_const_of_polynomial ((hconx.add hcony).add hconz) eliminant_ne_zero
      (helim.mono fun t h => eliminant_eval (u t) (w t) h.1 h.2)
  have hws := helim.self_of_nhds.1
  have hwc : ∀ᶠ t in 𝓝 s, w t = w s := by
    filter_upwards [huc, helim] with t hu ht
    have hwt : lead (u s) * w t = num (u s) := by simpa only [hu] using ht.1
    exact mul_left_cancel₀ (lead_ne_zero hws) (hwt.trans hws.symm)
  let X : Polynomial ℂ := Polynomial.X
  let P := X ^ 3 - Polynomial.C (u s) * X ^ 2 +
    Polynomial.C (((u s) ^ 2 - 1) / 2) * X - Polynomial.C (w s)
  have hP : P ≠ 0 := by
    intro hz
    have heq := congrArg (fun p : Polynomial ℂ => p.coeff 3) hz
    norm_num [P, X, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C] at heq
  have hxc : ∀ᶠ t in 𝓝 s, x t = x s := by
    apply eventually_const_of_polynomial hconx hP
    filter_upwards [huc, hwc, hsq] with t hu hw hs
    simpa [P, X, ← hu, ← hw] using first_root_cubic (x t) (y t) (z t) hs
  have hdx := hda.self_of_nhds.2.1
  have hrate := hda.self_of_nhds.2.2
  exact hrate ((hdx.congr_of_eventuallyEq (hxc.mono fun _ h => h.symm)).unique
    (hasDerivAt_const s (x s)))

private noncomputable def param (p : ℂ × ℂ × ℂ) : ℂ := p.1 + p.2.1 + p.2.2
private noncomputable def pairA (p : ℂ × ℂ × ℂ) : ℂ := p.2.1 + p.2.2
private noncomputable def pairB (p : ℂ × ℂ × ℂ) : ℂ := p.1 + p.2.2
private noncomputable def pairC (p : ℂ × ℂ × ℂ) : ℂ := p.1 + p.2.1

private lemma pair_sum (p : ℂ × ℂ × ℂ) : pairA p + pairB p + pairC p = 2 * param p := by
  unfold pairA pairB pairC param
  ring

private lemma eq_of_pairs {p q : ℂ × ℂ × ℂ} (ha : pairA p = pairA q)
    (hb : pairB p = pairB q) (hc : pairC p = pairC q) : p = q := by
  unfold pairA pairB pairC at *
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination (1 / 2 : ℂ) * (hb + hc - ha)
  · linear_combination (1 / 2 : ℂ) * (ha + hc - hb)
  · linear_combination (1 / 2 : ℂ) * (ha + hb - hc)

private def solutions : Set (ℂ × ℂ × ℂ) :=
  {p | sin (p.1 + p.2.1) = p.2.2 ∧ sin (p.1 + p.2.2) = p.2.1 ∧ sin (p.2.1 + p.2.2) = p.1}

private lemma equations {p : ℂ × ℂ × ℂ} (hp : p ∈ solutions) :
    rootMap (pairA p) = param p ∧ rootMap (pairB p) = param p ∧ rootMap (pairC p) = param p := by
  rcases hp with ⟨hc, hb, ha⟩
  unfold rootMap pairA pairB pairC param
  rw [ha, hb, hc]
  exact ⟨by ring, by ring, rfl⟩

private lemma solutions_discrete : IsDiscrete solutions := by
  rw [isDiscrete_iff_nhdsNE]
  intro p hp
  by_contra! hne
  let l := 𝓝[≠] p ⊓ 𝓟 solutions
  have : l.NeBot := hne
  have hl : l ≤ 𝓝 p := inf_le_left.trans nhdsWithin_le_nhds
  have hmem : ∀ᶠ q in l, q ∈ solutions := mem_inf_of_right (by simp)
  have hneq : ∀ᶠ q in l, q ≠ p := by
    exact (eventually_mem_nhdsWithin (a := p) (s := {p}ᶜ)).filter_mono inf_le_left
  have ⟨ha, hb, hc⟩ := equations hp
  have hsum := pair_sum p
  obtain ⟨a, ha_an, ha_inv, ha_left⟩ := inverse_branch ha (regular_root ha hb hc hsum)
  obtain ⟨b, hb_an, hb_inv, hb_left⟩ := inverse_branch hb
    (regular_root hb hc ha (by linear_combination hsum))
  obtain ⟨c, hc_an, hc_inv, hc_left⟩ := inverse_branch hc
    (regular_root hc ha hb (by linear_combination hsum))
  have hcontS : Continuous param := by unfold param; fun_prop
  have hcontA : Continuous pairA := by unfold pairA; fun_prop
  have hcontB : Continuous pairB := by unfold pairB; fun_prop
  have hcontC : Continuous pairC := by unfold pairC; fun_prop
  have hrecover : ∀ᶠ q in l,
      a (param q) = pairA q ∧ b (param q) = pairB q ∧ c (param q) = pairC q := by
    filter_upwards [hmem, (hcontA.continuousAt.tendsto.mono_left hl).eventually ha_left,
      (hcontB.continuousAt.tendsto.mono_left hl).eventually hb_left,
      (hcontC.continuousAt.tendsto.mono_left hl).eventually hc_left] with q hq hqa hqb hqc
    obtain ⟨haq, hbq, hcq⟩ := equations hq
    exact ⟨haq ▸ hqa, hbq ▸ hqb, hcq ▸ hqc⟩
  have hpp : a (param p) = pairA p ∧ b (param p) = pairB p ∧ c (param p) = pairC p :=
    ⟨ha ▸ ha_left.self_of_nhds, hb ▸ hb_left.self_of_nhds, hc ▸ hc_left.self_of_nhds⟩
  have htend : Tendsto param l (𝓝[≠] param p) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hcontS.continuousAt.tendsto.mono_left hl, ?_⟩
    filter_upwards [hrecover, hneq] with q hq hqp
    change param q ≠ param p
    intro hs
    exact hqp (eq_of_pairs (hq.1.symm.trans (hs ▸ hpp.1))
      (hq.2.1.symm.trans (hs ▸ hpp.2.1)) (hq.2.2.symm.trans (hs ▸ hpp.2.2)))
  have hfre : ∃ᶠ t in 𝓝[≠] param p, a t + b t + c t = 2 * t := by
    apply htend.frequently
    apply Eventually.frequently
    filter_upwards [hrecover] with q hq
    exact hq.1 ▸ hq.2.1 ▸ hq.2.2 ▸ pair_sum q
  have hana : AnalyticAt ℂ (fun t => 2 * t) (param p) := analyticAt_const.mul analyticAt_id
  have hident := ((ha_an.add hb_an).add hc_an).frequently_eq_iff_eventually_eq hana |>.mp hfre
  exact no_branch_sum ha_an hb_an hc_an ha_inv hb_inv hc_inv hident

end OMA.S_mo_511105

theorem OMA.solution : type_of% @OMA.S_mo_511105.main := OMA.S_mo_511105.solutions_discrete
