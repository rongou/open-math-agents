import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_R1
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Homeomorph.Defs

/-!
# Localization of the second-countable `p`-adic Hilbert–Smith exclusion

This file reduces `Hilbert5.hilbert_smith_conjecture.R1.H3` (no continuous faithful action of
`ℤ_[p]` on a connected, Hausdorff, second-countable `n`-manifold, `n ≥ 2`) to two statements:

* `H1` (**local Euclidean form**): for `n ≥ 2`, no continuous action of `ℤ_[p]` on a connected
  open subset `W` of `ℝⁿ` (as `EuclideanSpace ℝ (Fin n)`) has a free orbit, i.e. a point whose
  stabilizer is trivial. Freeness at one point is weaker than faithfulness, so `H1` is implied by
  the faithful-action exclusion on the connected second-countable manifold `W`.
* `H2` (**Montgomery's theorem on pointwise periodic homeomorphisms**, 1937): a homeomorphism
  `h` of a connected, Hausdorff, second-countable `n`-manifold such that every point is periodic
  is itself periodic, i.e. `h^[N] = id` for some `N > 0`.

## Proof outline

Let `ℤ_[p]` act continuously and faithfully on a connected second-countable `n`-manifold `Y`.

1. **A free orbit exists.** Every nonzero `z ∈ ℤ_[p]` generates, up to a unit, the closed subgroup
   `p ^ v • ℤ_[p]`, so if `z` fixes `x` then the positive integer `p ^ v` fixes `x`
   (`exists_pos_nat_vadd_eq_of_ne_zero`, by density of `ℕ` in `ℤ_[p]` and closedness of
   stabilizers). If no orbit were free, the homeomorphism `y ↦ 1 +ᵥ y` would be pointwise
   periodic, hence periodic by `H2`, so some positive integer would act trivially, contradicting
   faithfulness and `CharZero ℤ_[p]`.
2. **Chart-sized invariant neighbourhood.** Let `x` have trivial stabilizer and let `e` be the
   chart at `x`. Using compactness of `ℤ_[p]` (`exists_pow_vadd_compact_subset`), pick `q = p ^ k`
   with `q • ℤ_[p] +ᵥ x ⊆ e.source`. The set `W = {y | ∀ z, (q * z) +ᵥ y ∈ e.source}` is open
   (projection along the compact factor `ℤ_[p]` is a closed map), contains `x`, lies in the chart
   domain, and is invariant under `q • ℤ_[p]`.
3. **Connected invariant piece.** The connected component `W₀` of `x` in `W` is open since
   manifolds are locally connected. A second compactness argument gives `r = p ^ k₂` with
   `r • ℤ_[p] +ᵥ x ⊆ W₀`; with `s = q * r`, each translate `(s * z) +ᵥ W₀` is a preconnected subset
   of `W` meeting `W₀`, so `W₀` is invariant under `s • ℤ_[p]`.
4. **Transport to `ℝⁿ`.** Since `W₀ ⊆ e.source`, the image `V = e '' W₀` is a connected open
   subset of `ℝⁿ`. The formula `z +ᵥ v = e ((s * z) +ᵥ e.symm v)` defines a continuous action of
   `ℤ_[p]` on `V` (reparametrized through the isomorphism `z ↦ s * z` onto `s • ℤ_[p]`), and
   `e x` has trivial stabilizer because `x` does and `ℤ_[p]` is a domain. This contradicts `H1`.
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R1

open scoped Manifold

/-- If a nonzero `p`-adic integer fixes a point under a continuous action on a Hausdorff space,
then so does some positive natural number (namely `p ^ v` with `v` the valuation of `z`). -/
theorem exists_pos_nat_vadd_eq_of_ne_zero {X : Type*} [TopologicalSpace X] [T2Space X]
    (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] [ContinuousVAdd ℤ_[p] X]
    {x : X} {z : ℤ_[p]} (hz : z ≠ 0) (hzx : z +ᵥ x = x) :
    ∃ k : ℕ, 0 < k ∧ (k : ℤ_[p]) +ᵥ x = x := by
  have hspec := PadicInt.unitCoeff_spec hz
  let u : ℤ_[p]ˣ := PadicInt.unitCoeff hz
  let S : Set ℤ_[p] := {a : ℤ_[p] | (a * z) +ᵥ x = x}
  have hS_closed : IsClosed S :=
    isClosed_eq ((continuous_id.mul continuous_const).vadd continuous_const) continuous_const
  have hnat : Set.range (Nat.cast : ℕ → ℤ_[p]) ⊆ S := by
    rintro _ ⟨m, rfl⟩
    induction m with
    | zero =>
      change ((0 : ℕ) : ℤ_[p]) * z +ᵥ x = x
      simp
    | succ m ih =>
      change ((m + 1 : ℕ) : ℤ_[p]) * z +ᵥ x = x
      have hexp : ((m + 1 : ℕ) : ℤ_[p]) * z = z + (m : ℤ_[p]) * z := by push_cast; ring
      have hm : ((m : ℤ_[p]) * z) +ᵥ x = x := ih
      rw [hexp, add_vadd, hm, hzx]
  have huinv : (↑(u⁻¹) : ℤ_[p]) ∈ S :=
    (closure_minimal hnat hS_closed) (PadicInt.denseRange_natCast (↑(u⁻¹) : ℤ_[p]))
  have hpk : (↑(u⁻¹) : ℤ_[p]) * z = (p : ℤ_[p]) ^ z.valuation := by
    calc
      (↑(u⁻¹) : ℤ_[p]) * z = (↑(u⁻¹) : ℤ_[p]) * ((u : ℤ_[p]) * (p : ℤ_[p]) ^ z.valuation) := by
        rw [← hspec]
      _ = ((↑(u⁻¹) : ℤ_[p]) * (u : ℤ_[p])) * (p : ℤ_[p]) ^ z.valuation := by ring
      _ = (p : ℤ_[p]) ^ z.valuation := by rw [Units.inv_mul u, one_mul]
  refine ⟨p ^ z.valuation, pow_pos (Fact.out : p.Prime).pos _, ?_⟩
  have hfix : ((↑(u⁻¹) : ℤ_[p]) * z) +ᵥ x = x := huinv
  rw [hpk] at hfix
  push_cast
  exact hfix

/-- Iterating the translation by `1` is translation by the corresponding natural number. -/
theorem iterate_one_vadd {X : Type*} (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] X] (k : ℕ) (x : X) :
    (fun y : X ↦ (1 : ℤ_[p]) +ᵥ y)^[k] x = (k : ℤ_[p]) +ᵥ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    rw [vadd_vadd, Nat.cast_succ, add_comm]

/-- **Local Euclidean form of the `p`-adic exclusion (`n ≥ 2`)**: no continuous action of the
`p`-adic integers on a connected open subset of `ℝⁿ` has a free orbit. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (W : Set (EuclideanSpace ℝ (Fin n))), IsOpen W → IsConnected W →
      ∀ (p : ℕ) [Fact p.Prime] [AddAction ℤ_[p] W] [ContinuousVAdd ℤ_[p] W],
        ¬ ∃ x : W, ∀ z : ℤ_[p], z +ᵥ x = x → z = 0

/-- **Montgomery's theorem on pointwise periodic homeomorphisms (`n ≥ 2`)**: a homeomorphism of
a connected, Hausdorff, second-countable topological `n`-manifold all of whose points are periodic
is periodic. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (Y : Type) [TopologicalSpace Y] [T2Space Y] [ConnectedSpace Y] [SecondCountableTopology Y]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] (h : Y ≃ₜ Y),
      (∀ y : Y, ∃ k : ℕ, 0 < k ∧ (⇑h)^[k] y = y) → ∃ N : ℕ, 0 < N ∧ ∀ y : Y, (⇑h)^[N] y = y

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_R1.H3 := by
  intro h1 h2
  dsimp only [OMA.R_Hilbert5_hilbert_smith_conjecture_R1.H3]
  intro n hn Y _ _ _ _ _ p _ _ _ hfaith
  have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  -- Step 1: a free orbit exists (Montgomery).
  obtain ⟨x, hx⟩ : ∃ x : Y, ∀ z : ℤ_[p], z +ᵥ x = x → z = 0 := by
    by_contra hnone
    push Not at hnone
    let hY : Y ≃ₜ Y :=
      { toFun := fun y ↦ (1 : ℤ_[p]) +ᵥ y
        invFun := fun y ↦ (-1 : ℤ_[p]) +ᵥ y
        left_inv := fun y ↦ neg_vadd_vadd (1 : ℤ_[p]) y
        right_inv := fun y ↦ vadd_neg_vadd (1 : ℤ_[p]) y
        continuous_toFun := continuous_const.vadd continuous_id
        continuous_invFun := continuous_const.vadd continuous_id }
    have hYfun : (⇑hY) = fun y : Y ↦ (1 : ℤ_[p]) +ᵥ y := rfl
    have hper : ∀ y : Y, ∃ k : ℕ, 0 < k ∧ (⇑hY)^[k] y = y := by
      intro y
      obtain ⟨z, hzy, hz⟩ := hnone y
      obtain ⟨k, hk, hky⟩ := exists_pos_nat_vadd_eq_of_ne_zero p hz hzy
      refine ⟨k, hk, ?_⟩
      rw [hYfun, iterate_one_vadd]
      exact hky
    obtain ⟨N, hN, hNy⟩ := h2 n hn Y hY hper
    have hNz : ((N : ℕ) : ℤ_[p]) = 0 := by
      refine hfaith.eq_of_vadd_eq_vadd (fun y ↦ ?_)
      rw [zero_vadd, ← iterate_one_vadd p N y, ← hYfun]
      exact hNy y
    exact (Nat.cast_ne_zero.mpr hN.ne') hNz
  -- Step 2: an open neighbourhood of `x` inside the chart, invariant under `q • ℤ_[p]`.
  have : LocallyConnectedSpace Y :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin n)) Y
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have hxe : x ∈ e.source := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  obtain ⟨k, hk⟩ := OMA.R_Hilbert5_hilbert_smith_conjecture_R1.exists_pow_vadd_compact_subset p
    (isCompact_singleton (x := x)) e.open_source (Set.singleton_subset_iff.mpr hxe)
  let q : ℤ_[p] := (p : ℤ_[p]) ^ k
  let W : Set Y := {y : Y | ∀ z : ℤ_[p], (q * z) +ᵥ y ∈ e.source}
  have hW_open : IsOpen W := by
    let T : Set (ℤ_[p] × Y) := {r : ℤ_[p] × Y | (q * r.1) +ᵥ r.2 ∉ e.source}
    have hT : IsClosed T :=
      e.open_source.isClosed_compl.preimage
        ((continuous_const.mul continuous_fst).vadd continuous_snd)
    have heq : Wᶜ = Prod.snd '' T := by
      ext y
      simp [W, T]
    rw [← isClosed_compl_iff, heq]
    exact isClosedMap_snd_of_compactSpace T hT
  have hxW : x ∈ W := fun z ↦ hk z x rfl
  have hW_src : W ⊆ e.source := by
    intro y hy
    have h0 := hy 0
    rwa [mul_zero, zero_vadd] at h0
  -- Step 3: the connected component of `x` in `W` is invariant under `s • ℤ_[p]`.
  let W₀ : Set Y := connectedComponentIn W x
  have hW₀_open : IsOpen W₀ := hW_open.connectedComponentIn
  have hxW₀ : x ∈ W₀ := mem_connectedComponentIn hxW
  have hW₀_W : W₀ ⊆ W := connectedComponentIn_subset W x
  have hW₀_src : W₀ ⊆ e.source := hW₀_W.trans hW_src
  obtain ⟨k₂, hk₂⟩ := OMA.R_Hilbert5_hilbert_smith_conjecture_R1.exists_pow_vadd_compact_subset p
    (isCompact_singleton (x := x)) hW₀_open (Set.singleton_subset_iff.mpr hxW₀)
  let r : ℤ_[p] := (p : ℤ_[p]) ^ k₂
  let s : ℤ_[p] := q * r
  have hs0 : s ≠ 0 := mul_ne_zero (pow_ne_zero k hp0) (pow_ne_zero k₂ hp0)
  have hinv : ∀ (z : ℤ_[p]) (y : Y), y ∈ W₀ → (s * z) +ᵥ y ∈ W₀ := by
    intro z y hy
    have hxz : (s * z) +ᵥ x ∈ W₀ := by
      have h := hk₂ (q * z) x rfl
      have hsz : r * (q * z) = s * z := by simp only [s]; ring
      rwa [hsz] at h
    have himg : ((s * z) +ᵥ ·) '' W₀ ⊆ W := by
      rintro _ ⟨w, hw, rfl⟩ z'
      rw [vadd_vadd]
      have h := hW₀_W hw (z' + r * z)
      have hsz : q * (z' + r * z) = q * z' + s * z := by simp only [s]; ring
      rwa [hsz] at h
    have hpre : IsPreconnected (((s * z) +ᵥ ·) '' W₀) :=
      isPreconnected_connectedComponentIn.image _ (continuous_const.vadd continuous_id).continuousOn
    have hsub := hpre.subset_connectedComponentIn ⟨x, hxW₀, rfl⟩ himg
    rw [← connectedComponentIn_eq hxz] at hsub
    exact hsub ⟨y, hy, rfl⟩
  -- Step 4: transport to the connected open subset `V = e '' W₀` of `ℝⁿ`.
  let V : Set (EuclideanSpace ℝ (Fin n)) := e '' W₀
  have hV_open : IsOpen V := e.isOpen_image_of_subset_source hW₀_open hW₀_src
  have hV_conn : IsConnected V :=
    (isConnected_connectedComponentIn_iff.mpr hxW).image _ (e.continuousOn.mono hW₀_src)
  have hV_tgt : V ⊆ e.target := by
    rintro _ ⟨y, hy, rfl⟩
    exact e.map_source (hW₀_src hy)
  have hV_symm : ∀ v ∈ V, e.symm v ∈ W₀ := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [e.left_inv (hW₀_src hy)]
  let act : ℤ_[p] → V → V := fun z v ↦
    ⟨e ((s * z) +ᵥ e.symm v.1), (s * z) +ᵥ e.symm v.1, hinv z _ (hV_symm v.1 v.2), rfl⟩
  let : AddAction ℤ_[p] V :=
    { vadd := act
      zero_vadd := fun v ↦ Subtype.ext (by
        change e ((s * 0) +ᵥ e.symm v.1) = v.1
        rw [mul_zero, zero_vadd, e.right_inv (hV_tgt v.2)])
      add_vadd := fun z₁ z₂ v ↦ Subtype.ext (by
        change e ((s * (z₁ + z₂)) +ᵥ e.symm v.1) =
          e ((s * z₁) +ᵥ e.symm (e ((s * z₂) +ᵥ e.symm v.1)))
        rw [e.left_inv (hW₀_src (hinv z₂ _ (hV_symm v.1 v.2))), vadd_vadd, mul_add]) }
  have : ContinuousVAdd ℤ_[p] V := by
    refine ⟨Continuous.subtype_mk ?_ _⟩
    have hin : Continuous (fun r : ℤ_[p] × V ↦ (s * r.1) +ᵥ e.symm r.2.1) :=
      (continuous_const.mul continuous_fst).vadd
        (e.continuousOn_symm.comp_continuous (continuous_subtype_val.comp continuous_snd)
          (fun r ↦ hV_tgt r.2.2))
    exact e.continuousOn.comp_continuous hin
      (fun r ↦ hW₀_src (hinv r.1 _ (hV_symm r.2.1 r.2.2)))
  refine h1 n hn V hV_open hV_conn p ⟨⟨e x, x, hxW₀, rfl⟩, fun z hz ↦ ?_⟩
  have hz' : e ((s * z) +ᵥ e.symm (e x)) = e x := congrArg Subtype.val hz
  rw [e.left_inv hxe] at hz'
  have hfix : (s * z) +ᵥ x = x := e.injOn (hW₀_src (hinv z x hxW₀)) hxe hz'
  exact (mul_eq_zero.mp (hx _ hfix)).resolve_left hs0

end OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H3_R1
