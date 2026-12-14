-- Credit: @MBimrose
import OMAReductions.R_Erdos657_erdos_657_R4
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-!
# Step `Erdos657.erdos_657.R4.H2`: the concyclic case of Erdős 657

The open `k = 1` spherical instance of the dimension-induction reduction
`Erdos657.erdos_657.variants.higher_dim.R3`, isolated in
`reductions/Erdos657.erdos_657.R4.lean`:

  `∀ t, ∃ N, ∀ A : Finset ℝ², N ≤ |A| → IsIsoscelesFree A →
      (A lies on a circle) → t|A| ≤ #distinctDistances A`.

This is PROVED here (it is a theorem of the literature: point sets on a circle with no isosceles
triangle determine `|A| (log |A|)^c` distinct distances for some absolute `c > 0`).

Proof outline.  If `A` lies on a circle of centre `c` and radius `r > 0`, send each point to the
argument `θ x ∈ (-π, π]` of `(x - c)/r` (an isometry `ℝ² ≅ ℂ` is used).  Then `θ` is injective on
`A`, the chords satisfy the identity `dist x y = 2r sin(|θ x - θ y| / 2)` (the arcs `|θ x - θ y|`
lie in `(0, 2π)`), and consequently

* `Λ := A.image θ` is a one-dimensional isosceles-free set (`lift_isoscelesFree`);
* the realised chords of the circle are the numbers `2r sin(δ/2)` over the realised arcs
  `δ ∈ distanceSet Λ`, so `#chordSet Λ = #distanceSet A` (`chordSet_card_eq`);
* a fibre of `δ ↦ sin(δ/2)` on arcs in `(0, 2π)` has at most two elements, so
  `#distanceSet Λ ≤ 2 #chordSet Λ` (`distinctDistances_le_two_mul_card_chordSet`).

The one-dimensional bound `bnd_size` (Dumitrescu, Discrete Math. 2008), applied with constant
`2t`, gives `2t|Λ| ≤ #distanceSet Λ ≤ 2 #distanceSet A`, i.e. `t|A| ≤ #distanceSet A`.

Credits.  The 1-D bound `bnd_size` is copied verbatim from the merged step
`proofs/Erdos657.erdos_657.variants.higher_dim.R3.H1.lean`, itself adapted from
`proofs/Erdos657.erdos_657.variants.dim_one.lean` (PR `#65013`), building on
PR `#16178` and PR `#1630`.
Statement source: `reductions/Erdos657.erdos_657.R4.lean` (`@MBimrose`).

The arcs-to-chords step is proved here by an explicit injection `δ ↦ (sin (δ/2), δ ≤ π)` of the
realised arcs into `chordSet × Bool`, rather than by counting fibres of `δ ↦ sin (δ/2)`.  An earlier
archived formalisation of the same concyclic argument (in the run artifacts of a previous session)
is the origin of the *statement* of the two-to-one count; no proof text is shared with it.
-/

namespace OMA.P_Erdos657_erdos_657_R4_H2

open Finset SimpleGraph TripartiteFromTriangles
open scoped Pointwise EuclideanGeometry

/- 1. The one-dimensional input

Copied verbatim (up to the namespace) from the merged step `variants.higher_dim.R3.H1`. -/

private def idx (A : Finset ℝ) [DecidableEq ℝ] : Finset (↥(A - A) × ↥A × ↥(A + A)) :=
  univ.map ⟨fun ab : ↥A × ↥A =>
    (⟨ab.1.1 - ab.2.1, mem_sub.mpr ⟨_, ab.1.2, _, ab.2.2, rfl⟩⟩, ab.1,
     ⟨ab.1.1 + ab.2.1, mem_add.mpr ⟨_, ab.1.2, _, ab.2.2, rfl⟩⟩),
    fun x y h => by
      have h1 : x.1 = y.1 := congrArg (fun v => v.2.1) h
      have h2 : x.1.1 + x.2.1 = y.1.1 + y.2.1 := congrArg (fun v => v.2.2.1) h
      exact Prod.ext h1 (Subtype.ext (by rw [h1] at h2; linarith))⟩

private lemma mem_idx {A : Finset ℝ} [DecidableEq ℝ] {l : ↥(A - A)} {m : ↥A} {r : ↥(A + A)} :
    (l, m, r) ∈ idx A ↔ m.1 - l.1 ∈ A ∧ r.1 = m.1 + (m.1 - l.1) := by
  constructor
  · intro ht; rw [idx, Finset.mem_map] at ht; obtain ⟨⟨a, b⟩, -, h⟩ := ht
    have hl : a.1 - b.1 = l.1 := congrArg (fun x => x.1.1) h
    have hm : a = m := congrArg (fun x => x.2.1) h
    have hr : a.1 + b.1 = r.1 := congrArg (fun x => x.2.2.1) h
    subst a; rw [show m.1 - l.1 = b.1 by linarith, hr]; exact ⟨b.2, rfl⟩
  · rintro ⟨hb, hr⟩; rw [idx, Finset.mem_map]
    exact ⟨(m, ⟨m.1 - l.1, hb⟩), mem_univ _,
      Prod.ext (Subtype.ext (by change m.1 - (m.1 - l.1) = l.1; ring)) (Prod.ext rfl (Subtype.ext hr.symm))⟩

private instance idx_disj (A : Finset ℝ) [DecidableEq ℝ] : ExplicitDisjoint (idx A) :=
  ⟨fun _ _ _ _ h h' => Subtype.ext (by have := (mem_idx.mp h).2; have := (mem_idx.mp h').2; linarith),
   fun _ _ _ _ h h' => Subtype.ext (by have := (mem_idx.mp h).2; have := (mem_idx.mp h').2; linarith),
   fun _ _ _ _ h h' => Subtype.ext ((mem_idx.mp h).2.trans (mem_idx.mp h').2.symm)⟩

private lemma bnd_size (C : ℝ) (hC : 0 ≤ C) :
    ∃ B : ℕ, ∀ A : Finset ℝ, B ≤ A.card → (A : Set ℝ).IsIsoscelesFree →
      C * A.card ≤ distinctDistances A := by
  classical
  let K := 2 * C + 1; let M := K ^ 2 + K + 1; let ε := 1 / M ^ 2
  have hK : 0 < K := by dsimp [K]; linarith
  have hM : 0 < M := by dsimp [M]; positivity
  have he : 0 < ε := by dsimp [ε]; positivity
  let δ := triangleRemovalBound ε
  have hd : 0 < δ := triangleRemovalBound_pos he
  obtain ⟨B, hB⟩ := exists_nat_gt (max 0 (1 / δ))
  refine ⟨B, fun A hcard hfree => ?_⟩
  by_contra! hsmall
  have hN : (0 : ℝ) < A.card := (lt_of_le_of_lt (le_max_left 0 (1 / δ)) hB).trans_le (by exact_mod_cast hcard)
  have hN1 : (1 : ℝ) ≤ A.card := by exact_mod_cast Nat.succ_le_of_lt (show 0 < A.card by exact_mod_cast hN)
  have hDb : (A - A).card ≤ 2 * distinctDistances A + 1 := by
    let D := distanceSet A
    have hs : A - A ⊆ insert 0 (D ∪ -D) := fun x hx => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
      by_cases h : a = b
      · simp [h]
      have hd' : dist a b ∈ D := mem_image.mpr ⟨(a, b), mem_offDiag.mpr ⟨ha, hb, h⟩, rfl⟩
      rcases le_total 0 (a - b) with hp | hn
      · exact mem_insert_of_mem (mem_union_left _ (by simpa [Real.dist_eq, abs_of_nonneg hp] using hd'))
      · exact mem_insert_of_mem (mem_union_right _ (by simpa [Real.dist_eq, abs_of_nonpos hn] using hd'))
    have hcu := card_union_le D (-D); rw [card_neg] at hcu
    have := (card_le_card hs).trans (card_insert_le _ _)
    change _ ≤ 2 * D.card + 1; omega
  have hDiff : ((A - A).card : ℝ) ≤ K * A.card := by
    have : ((A - A).card : ℝ) ≤ 2 * (distinctDistances A : ℝ) + 1 := by exact_mod_cast hDb
    dsimp [K]; nlinarith
  have hSum : ((A + A).card : ℝ) ≤ K ^ 2 * A.card := by
    have hR := NNRat.cast_le (K := ℝ).mpr (pluennecke_ruzsa_inequality_nsmul_sub (card_pos.mp (by exact_mod_cast hN)) A 2)
    have hsb : ((A + A).card : ℝ) ≤ (((A - A).card : ℝ) / A.card) ^ 2 * A.card := by
      simpa only [two_nsmul, NNRat.cast_natCast, NNRat.cast_div, NNRat.cast_pow, NNRat.cast_mul] using hR
    refine hsb.trans ?_; gcongr; exact (div_le_iff₀ hN).mpr hDiff
  let t := idx A
  have htcard : t.card = A.card ^ 2 := by simp [t, idx, Fintype.card_prod, sq]
  let : NoAccidental t := ⟨fun _ _ _ _ _ _ ha hb hc => by
    obtain ⟨h1, ha'⟩ := mem_idx.mp ha; obtain ⟨h2, hb'⟩ := mem_idx.mp hb; obtain ⟨h3, -⟩ := mem_idx.mp hc
    have h3ap : ThreeAPFree (A : Set ℝ) := fun a ha b hb c hc habc => by
      by_contra hab
      exact hfree ha hb hc hab (fun e => hab (by linarith)) (fun e => hab (by linarith))
        (Or.inl (by rw [Real.dist_eq, Real.dist_eq, show a - b = b - c by linarith]))
    have := h3ap h1 h2 h3 (by linarith); left; exact Subtype.ext (by linarith)⟩
  let v := (A - A).card + A.card + (A + A).card
  have hvu : (v : ℝ) ≤ M * A.card := by dsimp [v, M]; push_cast; nlinarith
  have hvl : (A.card : ℝ) ≤ v := by exact_mod_cast (show A.card ≤ v by dsimp [v]; omega)
  have hcnt : ε * ((v ^ 2 : ℕ) : ℝ) ≤ t.card := by
    rw [htcard]; push_cast
    calc ε * (v : ℝ) ^ 2 ≤ ε * (M * A.card) ^ 2 := by gcongr
      _ = (A.card : ℝ) ^ 2 := by dsimp [ε]; field_simp
  have htri := (farFromTriangleFree t (by simpa [v] using hcnt)).le_card_cliqueFinset
  rw [card_triangles, htcard] at htri
  have htri' : δ * (v : ℝ) ^ 3 ≤ (A.card : ℝ) ^ 2 := by
    simpa [δ, v, Fintype.card_sum, Nat.cast_add, add_assoc] using htri
  have hcancel : (A.card : ℝ) * δ ≤ 1 := le_of_mul_le_mul_right (a := (A.card : ℝ) ^ 2) (by
    rw [one_mul]; calc (A.card : ℝ) * δ * (A.card : ℝ) ^ 2 = δ * (A.card : ℝ) ^ 3 := by ring
      _ ≤ δ * (v : ℝ) ^ 3 := by gcongr
      _ ≤ _ := htri') (pow_pos hN 2)
  exact (not_lt_of_ge ((le_div_iff₀ hd).mpr hcancel)) <|
    (lt_of_le_of_lt (le_max_right 0 (1 / δ)) hB).trans_le (by exact_mod_cast hcard)

/- 2. The circle → angle lift

`zc` is the coordinates map `ℝ² → ℂ`, an isometry.  For a point set on the circle of centre `c`
and radius `r > 0`, `θ x := arg ((zc x - zc c) / r)` is the angle, and the chord subtended by the
arc `|θ x - θ y| ∈ (0, 2π)` is `2 r sin(|θ x - θ y| / 2)`.

Written for this step. -/

/-- The identification of the plane with the complex numbers. -/
noncomputable def zc (v : ℝ²) : ℂ := ⟨v 0, v 1⟩

theorem zc_injective : Function.Injective zc := by
  intro x y h
  have hre : x 0 = y 0 := by simpa [zc] using congrArg Complex.re h
  have him : x 1 = y 1 := by simpa [zc] using congrArg Complex.im h
  exact PiLp.ext fun i => by
    fin_cases i
    · exact hre
    · exact him

/-- The Euclidean distance in `ℝ²` is the complex distance under `zc`. -/
theorem dist_eq_complex (x y : ℝ²) : dist x y = ‖zc x - zc y‖ := by
  rw [EuclideanSpace.dist_eq, Complex.norm_def, Complex.normSq_apply]
  simp only [zc, Fin.sum_univ_two, Real.dist_eq, Complex.sub_re, Complex.sub_im, sq_abs]
  congr 1
  ring

/-- `‖1 - exp (ψ I)‖ = 2 |sin (ψ/2)|`. -/
theorem norm_one_sub_exp (ψ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (ψ * Complex.I)‖ = 2 * |Real.sin (ψ / 2)| := by
  rw [norm_sub_rev, ← mul_comm Complex.I (ψ : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_two]

/-- On the unit circle, the argument determines the point. -/
theorem arg_inj {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : Complex.arg u = Complex.arg v) : u = v := by
  calc u = ‖u‖ * Complex.exp (Complex.arg u * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I u).symm
    _ = ‖v‖ * Complex.exp (Complex.arg v * Complex.I) := by rw [hu, hv, h]
    _ = v := Complex.norm_mul_exp_arg_mul_I v

/-- The angular coordinate of `x` with respect to the circle with centre `c` and
radius `r`. -/
noncomputable def ang (c : ℝ²) (r : ℝ) (x : ℝ²) : ℝ := Complex.arg ((zc x - zc c) / r)

theorem norm_zc_sub (c : ℝ²) (r : ℝ) {x : ℝ²} (hx : dist x c = r) :
    ‖zc x - zc c‖ = r := by
  rw [← dist_eq_complex]
  exact hx

theorem abs_ang_le_pi (c : ℝ²) (r : ℝ) (x : ℝ²) : |ang c r x| ≤ Real.pi := by
  have h := Complex.arg_mem_Ioc ((zc x - zc c) / r)
  rw [Set.mem_Ioc] at h
  rw [ang, abs_le]
  exact ⟨le_of_lt h.1, h.2⟩

/-- On the circle, the point is recovered from its angle. -/
theorem ang_exp (c : ℝ²) (r : ℝ) (hr : 0 < r) {x : ℝ²} (hx : dist x c = r) :
    zc x - zc c = r * Complex.exp (ang c r x * Complex.I) := by
  have hn : ‖zc x - zc c‖ = r := norm_zc_sub c r hx
  have hw : Complex.exp (Complex.arg ((zc x - zc c) / r) * Complex.I) = (zc x - zc c) / r := by
    have h2 := Complex.norm_mul_exp_arg_mul_I ((zc x - zc c) / r)
    rw [norm_div, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      div_self (ne_of_gt hr)] at h2
    simpa using h2
  rw [ang, hw]
  exact (mul_div_cancel₀ (zc x - zc c)
    (Complex.ofReal_ne_zero.mpr (ne_of_gt hr))).symm

/-- The chord of the circle of radius `r` between angles `u` and `v`. -/
theorem norm_chord (r : ℝ) (hr : 0 < r) (u v : ℝ) (h : |u - v| < 2 * Real.pi) :
    ‖r * Complex.exp (u * Complex.I) - r * Complex.exp (v * Complex.I)‖ =
      2 * r * Real.sin (|u - v| / 2) := by
  have hfact : r * Complex.exp (u * Complex.I) - r * Complex.exp (v * Complex.I) =
      (r : ℂ) * (Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I)) := by ring
  rw [hfact, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hexp : Complex.exp (u * Complex.I) - Complex.exp (v * Complex.I) =
      Complex.exp (v * Complex.I) * (Complex.exp ((u - v) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1
    ring_nf
  rw [hexp, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    ← Complex.ofReal_sub u v, mul_comm ((u - v : ℝ) : ℂ) Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h2 : |(u - v) / 2| ≤ Real.pi := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi h2, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring_nf

/-- The angular coordinate is injective on a circle. -/
theorem ang_injOn (A : Finset ℝ²) (c : ℝ²) (r : ℝ) (hr : 0 < r)
    (hcirc : ∀ x ∈ A, dist x c = r) : Set.InjOn (ang c r) (A : Set ℝ²) := by
  intro x hx y hy hxy
  have hx' := ang_exp c r hr (hcirc x hx)
  have hy' := ang_exp c r hr (hcirc y hy)
  have h : zc x - zc c = zc y - zc c := by rw [hx', hy', hxy]
  refine zc_injective ?_
  simpa using congrArg (· + zc c) h

/-- Angular coordinates on a circle, with the chord identity. -/
theorem exists_angle (A : Finset ℝ²) (c : ℝ²) (r : ℝ) (hr : 0 < r)
    (hcirc : ∀ x ∈ A, dist x c = r) :
    ∃ θ : ℝ² → ℝ, Set.InjOn θ (A : Set ℝ²) ∧
      (∀ x ∈ A, |θ x| ≤ Real.pi) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        0 < |θ x - θ y| ∧ |θ x - θ y| < 2 * Real.pi ∧
          dist x y = 2 * r * Real.sin (|θ x - θ y| / 2)) := by
  refine ⟨ang c r, ang_injOn A c r hr hcirc, fun x _ => abs_ang_le_pi c r x, ?_⟩
  intro x hx y hy hne
  have h1 : ang c r x ≠ ang c r y := fun h => hne (ang_injOn A c r hr hcirc hx hy h)
  have h2 : |ang c r x - ang c r y| < 2 * Real.pi := by
    simp only [ang]
    have hA := Complex.arg_mem_Ioc ((zc x - zc c) / r)
    have hB := Complex.arg_mem_Ioc ((zc y - zc c) / r)
    rw [Set.mem_Ioc] at hA hB
    rw [abs_lt]
    constructor <;> linarith [hA.1, hA.2, hB.1, hB.2]
  refine ⟨abs_pos.mpr (sub_ne_zero.mpr h1), h2, ?_⟩
  rw [dist_eq_complex,
    show zc x - zc y = (zc x - zc c) - (zc y - zc c) by abel,
    ang_exp c r hr (hcirc x hx), ang_exp c r hr (hcirc y hy)]
  exact norm_chord r hr _ _ h2


/- 3. The combinatorial core

On a circle the realised distances are a function `δ ↦ sin(δ/2)` of the realised arcs, and on arcs
`δ ∈ (0, 2π)` that function is at most two-to-one: `δ` and `2π - δ` give the same chord.  This is
turned into a cardinal bound (`#Λ ≤ 2 #image`) by exhibiting the explicit injection
`δ ↦ (sin(δ/2), δ ≤ π)` into `image × Bool`. -/

open Real

/-- `sin` is injective on `[0, π/2]`. -/
theorem sin_inj_of_le_half_pi {u v : ℝ} (hu : u ≤ π / 2) (hv : v ≤ π / 2)
    (hu' : -(π / 2) ≤ u) (hv' : -(π / 2) ≤ v) (h : Real.sin u = Real.sin v) : u = v :=
  Real.injOn_sin ⟨hu', hu⟩ ⟨hv', hv⟩ h

/-- **The two-to-one fact.**  For arcs `δ, δ' ∈ (0, 2π)` the chord `sin(δ/2)` together with the side
of `π` on which the arc lies determines the arc. -/
theorem sin_half_fibre_inj {d d' : ℝ} (h1 : 0 < d) (h2 : d < 2 * π) (h1' : 0 < d')
    (h2' : d' < 2 * π) (hs : Real.sin (d / 2) = Real.sin (d' / 2)) (hπ : d ≤ π ↔ d' ≤ π) :
    d = d' := by
  by_cases hd : d ≤ π
  · have hd' : d' ≤ π := hπ.mp hd
    have := sin_inj_of_le_half_pi (u := d / 2) (v := d' / 2) (by linarith) (by linarith)
      (by linarith) (by linarith) hs
    linarith
  · have hdlt : π < d := not_le.1 hd
    have hd' : π < d' := by
      rcases lt_trichotomy d' π with h | h | h
      · exact absurd (hπ.mpr (le_of_lt h)) hd
      · exact absurd (hπ.mpr (le_of_eq h)) hd
      · exact h
    have hs' : Real.sin (π - d / 2) = Real.sin (π - d' / 2) := by
      rw [sin_pi_sub, sin_pi_sub]; exact hs
    have := sin_inj_of_le_half_pi (u := π - d / 2) (v := π - d' / 2) (by linarith) (by linarith)
      (by linarith) (by linarith) hs'
    linarith

/-- **The cardinal form of the two-to-one fact**: a finite set of arcs in `(0, 2π)` has at most
twice as many elements as the set of its chords, by the injection `δ ↦ (sin (δ/2), δ ≤ π)`. -/
theorem card_le_two_mul_card_image_sin {Λ : Finset ℝ}
    (hΛ : ∀ d ∈ Λ, 0 < d ∧ d < 2 * Real.pi) :
    Λ.card ≤ 2 * (Λ.image (fun d => Real.sin (d / 2))).card := by
  have hinj : ∀ a ∈ Λ, ∀ b ∈ Λ,
      (Real.sin (a / 2), decide (a ≤ Real.pi)) = (Real.sin (b / 2), decide (b ≤ Real.pi)) → a = b := by
    intro a ha b hb hab
    have hs : Real.sin (a / 2) = Real.sin (b / 2) := congrArg Prod.fst hab
    have hb' := congrArg Prod.snd hab
    have hπ : a ≤ Real.pi ↔ b ≤ Real.pi := by
      by_cases haπ : a ≤ Real.pi <;> by_cases hbπ : b ≤ Real.pi
      · exact ⟨fun _ => hbπ, fun _ => haπ⟩
      · simp [haπ, hbπ] at hb'
      · simp [haπ, hbπ] at hb'
      · exact ⟨fun h => absurd h haπ, fun h => absurd h hbπ⟩
    obtain ⟨ha1, ha2⟩ := hΛ a ha
    obtain ⟨hb1, hb2⟩ := hΛ b hb
    exact sin_half_fibre_inj ha1 ha2 hb1 hb2 hs hπ
  have hmem : ∀ a ∈ Λ,
      (Real.sin (a / 2), decide (a ≤ Real.pi)) ∈
        Λ.image (fun d => Real.sin (d / 2)) ×ˢ (Finset.univ : Finset Bool) := by
    intro a ha
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ ha, Finset.mem_univ _⟩
  have hcard := Finset.card_le_card_of_injOn
    (fun a : ℝ => (Real.sin (a / 2), decide (a ≤ Real.pi))) hmem hinj
  have h2 : (Finset.univ : Finset Bool).card = 2 := by decide
  rw [Finset.card_product, h2] at hcard
  omega

/-- Every realised arc `|a - b|` of a set `Λ ⊆ (0, 2π)` lies in `(0, 2π)`. -/
theorem distanceSet_bounds {Λ : Finset ℝ} (hΛ : ∀ x ∈ Λ, 0 < x ∧ x < 2 * π) :
    ∀ d ∈ distanceSet Λ, 0 < d ∧ d < 2 * π := by
  intro d hd
  have hd' : d ∈ Λ.offDiag.image (fun p : ℝ × ℝ => dist p.1 p.2) := by
    simpa [distanceSet] using hd
  obtain ⟨p, hp, hpd⟩ := Finset.mem_image.1 hd'
  rw [← hpd]
  have hoff := Finset.mem_offDiag.1 hp
  have h1 : 0 < p.1 ∧ p.1 < 2 * π := hΛ p.1 hoff.1
  have h2 : 0 < p.2 ∧ p.2 < 2 * π := hΛ p.2 hoff.2.1
  refine ⟨dist_pos.2 hoff.2.2, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [h2.2, h1.1], by linarith [h1.2, h2.1]⟩

/-- The set of chord half-sines of the realised arcs of `Λ`. -/
noncomputable def chordSet (Λ : Finset ℝ) : Finset ℝ :=
  (distanceSet Λ).image (fun d => Real.sin (d / 2))

/-- **(A) The difference-set 2-to-1 count.**  Hypothesis on the *difference set*
`distanceSet Λ` (every realised arc lies in `(0, 2π)`), not on the point set:
`distinctDistances Λ ≤ 2 · #(chordSet Λ)`. -/
theorem distinctDistances_le_two_mul_card_chordSet (Λ : Finset ℝ)
    (hΛ : ∀ d ∈ distanceSet Λ, 0 < d ∧ d < 2 * Real.pi) :
    distinctDistances Λ ≤ 2 * (chordSet Λ).card :=
  card_le_two_mul_card_image_sin hΛ

/-- **(B) Chord/lift cardinality identity.**  If `θ` is injective on `A`, realises all planar
distances as chords of the circle of radius `r` (the chord formula
`dist x y = 2 r sin(|θ x - θ y| / 2)`), then the chord half-sines of the lifted arc set
`A.image θ` are in bijection (`s ↦ 2 r s`) with the realised planar distances of `A`. -/
theorem chordSet_card_eq (A : Finset ℝ²) (θ : ℝ² → ℝ) (r : ℝ) (_hr : 0 < r)
    (hinj : Set.InjOn θ (A : Set ℝ²))
    (_hpos : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0 < |θ x - θ y| ∧ |θ x - θ y| < 2 * Real.pi)
    (hchord : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      dist x y = 2 * r * Real.sin (|θ x - θ y| / 2)) :
    (chordSet (A.image θ)).card = distinctDistances A := by
  have hmem : ∀ x ∈ A, θ x ∈ A.image θ := fun x hx => Finset.mem_image.2 ⟨x, hx, rfl⟩
  -- the two sets of realised distances differ by the (injective) scaling `s ↦ 2 r s`
  have hset : distanceSet A = (chordSet (A.image θ)).image (fun s => 2 * r * s) := by
    ext d
    constructor
    · -- every planar distance is `2 r` times a realised chord half-sine of `A.image θ`
      intro hd
      rw [distanceSet, Finset.mem_image] at hd
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := hd
      obtain ⟨hxA, hyA, hne⟩ := Finset.mem_offDiag.mp hxy
      have hne' : θ x ≠ θ y := fun h => hne (hinj hxA hyA h)
      have harc : |θ x - θ y| ∈ distanceSet (A.image θ) := by
        rw [distanceSet, Finset.mem_image]
        exact ⟨(θ x, θ y), Finset.mem_offDiag.2 ⟨hmem x hxA, hmem y hyA, hne'⟩,
          by rw [Real.dist_eq]⟩
      refine Finset.mem_image.2 ⟨Real.sin (|θ x - θ y| / 2), ?_, ?_⟩
      · exact Finset.mem_image.2 ⟨|θ x - θ y|, harc, rfl⟩
      · exact (hchord x hxA y hyA hne).symm
    · -- conversely every chord half-sine of `A.image θ` is `sin` of a planar distance
      intro hd
      rw [Finset.mem_image] at hd
      obtain ⟨s, hs, rfl⟩ := hd
      rw [chordSet, Finset.mem_image] at hs
      obtain ⟨d', hd', rfl⟩ := hs
      rw [distanceSet, Finset.mem_image] at hd'
      obtain ⟨⟨a, b⟩, hab, hdab⟩ := hd'
      obtain ⟨haA, hbA, hne⟩ := Finset.mem_offDiag.mp hab
      obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.1 haA
      obtain ⟨y, hyA, rfl⟩ := Finset.mem_image.1 hbA
      have hxy : x ≠ y := fun h => hne (by rw [h])
      have hd' : d' = |θ x - θ y| := by rw [← hdab, Real.dist_eq]
      rw [hd', distanceSet, Finset.mem_image]
      exact ⟨(x, y), Finset.mem_offDiag.2 ⟨hxA, hyA, hxy⟩, hchord x hxA y hyA hxy⟩
  rw [distinctDistances, hset]
  have hscale : Function.Injective (fun s : ℝ => 2 * r * s) := by
    intro a b hab
    exact mul_left_cancel₀ (ne_of_gt (by linarith : (0 : ℝ) < 2 * r)) hab
  exact (Finset.card_image_of_injective _ hscale).symm

/-- **(C) The lift is 1-D isosceles-free.**  If the chord formula holds and `A` has no isosceles
triangles, then the lifted arc set `A.image θ ⊆ ℝ` has no isosceles triples either: equal 1-D
distances of arcs are equal chords of `A`. -/
theorem lift_isoscelesFree (A : Finset ℝ²) (θ : ℝ² → ℝ) (r : ℝ) (_hr : 0 < r)
    (_hinj : Set.InjOn θ (A : Set ℝ²))
    (hchord : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      dist x y = 2 * r * Real.sin (|θ x - θ y| / 2))
    (hfree : (A : Set ℝ²).IsIsoscelesFree) :
    ((A.image θ : Finset ℝ) : Set ℝ).IsIsoscelesFree := by
  -- a 1-D distance of two lifted arcs is `2 r sin` of the corresponding planar distance
  have hbridge : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ∀ u v : ℝ, u = θ p → v = θ q →
      dist p q = 2 * r * Real.sin (dist u v / 2) := by
    intro p hp q hq hpq u v hu hv
    rw [hu, hv, Real.dist_eq]
    exact hchord p hp q hq hpq
  intro a ha b hb c hc hab hbc hca hiso
  rw [Finset.mem_coe, Finset.mem_image] at ha hb hc
  obtain ⟨x, hxA, hxa⟩ := ha
  obtain ⟨y, hyA, hyb⟩ := hb
  obtain ⟨z, hzA, hzc⟩ := hc
  have hxy : x ≠ y := fun h => hab (by rw [← hxa, ← hyb, h])
  have hyz : y ≠ z := fun h => hbc (by rw [← hyb, ← hzc, h])
  have hzx : z ≠ x := fun h => hca (by rw [← hzc, ← hxa, h])
  have hiso' : IsIsosceles x y z := by
    rcases hiso with h1 | h2 | h3
    · left
      rw [hbridge x hxA y hyA hxy a b hxa.symm hyb.symm,
        hbridge y hyA z hzA hyz b c hyb.symm hzc.symm, h1]
    · right; left
      rw [hbridge y hyA z hzA hyz b c hyb.symm hzc.symm,
        hbridge z hzA x hxA hzx c a hzc.symm hxa.symm, h2]
    · right; right
      rw [hbridge z hzA x hxA hzx c a hzc.symm hxa.symm,
        hbridge x hxA y hyA hxy a b hxa.symm hyb.symm, h3]
  exact hfree hxA hyA hzA hxy hyz hzx.symm hiso'

/- 4. The concyclic case -/

theorem h2_proof : OMA.R_Erdos657_erdos_657_R4.H2 := by
  classical
  intro t
  obtain ⟨Nb, hbnd⟩ := bnd_size (2 * (t : ℝ)) (by positivity)
  refine ⟨max Nb 2, ?_⟩
  intro A hcard hfree hcirc
  obtain ⟨c, r, hcirc⟩ := hcirc
  have hr : 0 < r := by
    rcases lt_or_ge 0 r with h | h
    · exact h
    · exfalso
      have hsingle : ∀ x ∈ A, x = c := by
        intro x hx
        have h1 : dist x c = r := hcirc x hx
        have h0 : dist x c = 0 := le_antisymm (by linarith) dist_nonneg
        exact dist_eq_zero.mp h0
      have hle : A.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy => by
        rw [hsingle x hx, hsingle y hy])
      have := le_max_right Nb 2
      omega
  obtain ⟨θ, hinj, hbdd, hchord⟩ := exists_angle A c r hr hcirc
  set Λ : Finset ℝ := A.image θ with hΛ
  have hΛcard : Λ.card = A.card := Finset.card_image_of_injOn hinj
  have hΛfree : (Λ : Set ℝ).IsIsoscelesFree :=
    lift_isoscelesFree A θ r hr hinj (fun x hx y hy hxy => (hchord x hx y hy hxy).2.2) hfree
  have hpos : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0 < |θ x - θ y| ∧ |θ x - θ y| < 2 * Real.pi :=
    fun x hx y hy hxy => ⟨(hchord x hx y hy hxy).1, (hchord x hx y hy hxy).2.1⟩
  have harcs : ∀ d ∈ distanceSet Λ, 0 < d ∧ d < 2 * Real.pi := by
    intro d hd
    rw [distanceSet, Finset.mem_image] at hd
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hd
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h => hne (by rw [h])
    simpa [Real.dist_eq] using hpos x hx y hy hxy
  have hce : (chordSet Λ).card = distinctDistances A :=
    chordSet_card_eq A θ r hr hinj hpos (fun x hx y hy hxy => (hchord x hx y hy hxy).2.2)
  have h2to1 : (distinctDistances Λ : ℝ) ≤ 2 * (distinctDistances A : ℝ) := by
    have h := distinctDistances_le_two_mul_card_chordSet Λ harcs
    rw [hce] at h
    exact_mod_cast h
  have h1d : (2 * (t : ℝ)) * (Λ.card : ℝ) ≤ (distinctDistances Λ : ℝ) :=
    hbnd Λ (by rw [hΛcard]; exact le_trans (le_max_left Nb 2) hcard) hΛfree
  have hgoal : (t : ℝ) * (A.card : ℝ) ≤ (distinctDistances A : ℝ) := by
    rw [hΛcard] at h1d
    nlinarith
  exact_mod_cast hgoal

end OMA.P_Erdos657_erdos_657_R4_H2

theorem OMA.solution : OMA.R_Erdos657_erdos_657_R4.H2 :=
  OMA.P_Erdos657_erdos_657_R4_H2.h2_proof
