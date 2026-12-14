import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31_H2_R31
import Mathlib

/-!
# Step: a sixteenth of a graph in `ZMod p × ZMod p` lies in a box of side `< p / 4` and lifts to `ℤ × ℤ`

For a prime `p`, a map `ξ : ZMod p → ZMod p` and a set `H` of residues there are `H' ⊆ H` with `|H| ≤ 16 |H'|` and
a corner `(u, v)` such that every `h ∈ H'` has `4 (h - u).val < p` and `4 (ξ h - v).val < p`, and the lifted set
`{((h - u).val, (ξ h - v).val) : h ∈ H'} ⊆ ℤ × ℤ` has at most as many differences as the graph of `ξ` over `H`
(`box16`).

Proof. With `w = (p - 1) / 4 + 1` every residue `x` has `4 (x - i w).val < p` for `i = x.val / w < 4`
(`box_index`), so the sixteen boxes with corners `(i w, j w)` cover the graph and one of them holds a sixteenth of
it. Reduction mod `p` sends a difference of two lifted points to the difference of the two graph points, and it is
injective on these differences because their coordinates lie strictly between `-p / 4` and `p / 4`
(`lift_card_le`).
-/

open Finset

/-- Every residue lies in one of four intervals of length `< p / 4` starting at multiples of
`w = (p - 1) / 4 + 1`. -/
lemma box_index (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    ∃ i : Fin 4, 4 * (x - ((i.val * ((p - 1) / 4 + 1) : ℕ) : ZMod p)).val < p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = (p - 1) / 4 + 1 := ⟨_, rfl⟩
  rw [← hw]
  have hw0 : 0 < w := by omega
  have hxlt : x.val < p := ZMod.val_lt x
  have hi : x.val / w < 4 := by
    rw [Nat.div_lt_iff_lt_mul hw0]
    omega
  refine ⟨⟨x.val / w, hi⟩, ?_⟩
  have hx : x = ((x.val / w * w : ℕ) : ZMod p) + ((x.val % w : ℕ) : ZMod p) := by
    rw [← Nat.cast_add, Nat.div_add_mod', ZMod.natCast_zmod_val]
  have hsub : x - ((x.val / w * w : ℕ) : ZMod p) = ((x.val % w : ℕ) : ZMod p) := by
    rw [sub_eq_iff_eq_add']
    exact hx
  have hmod : x.val % w < w := Nat.mod_lt _ hw0
  show 4 * (x - ((x.val / w * w : ℕ) : ZMod p)).val < p
  rw [hsub, ZMod.val_natCast_of_lt (by omega)]
  omega

/-- Lifting a box of the graph to the integers does not create new differences. -/
lemma lift_card_le {p : ℕ} [Fact p.Prime] (ξ : ZMod p → ZMod p) (H H' : Finset (ZMod p))
    (u v : ZMod p) (hsub : H' ⊆ H)
    (hbox : ∀ h ∈ H', 4 * (h - u).val < p ∧ 4 * (ξ h - v).val < p) :
    ((H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ))) ×ˢ
          H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ)))).image
            (fun z => z.1 - z.2)).card ≤
        ((H.image (fun h => (h, ξ h)) ×ˢ H.image (fun h => (h, ξ h))).image
          (fun z => z.1 - z.2)).card := by
  have hcast : ∀ x : ZMod p, (((x.val : ℕ) : ℤ) : ZMod p) = x := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hmem : ∀ z ∈ (H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ))) ×ˢ
          H'.image (fun h => (((h - u).val : ℤ), ((ξ h - v).val : ℤ)))).image
            (fun z => z.1 - z.2),
      ∃ h ∈ H', ∃ h' ∈ H', z = ((((h - u).val : ℤ) - ((h' - u).val : ℤ)),
        (((ξ h - v).val : ℤ) - ((ξ h' - v).val : ℤ))) := by
    intro z hz
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h', hh', rfl⟩ := Finset.mem_image.1 hb
    exact ⟨h, hh, h', hh', rfl⟩
  refine Finset.card_le_card_of_injOn (fun z : ℤ × ℤ => ((z.1 : ZMod p), (z.2 : ZMod p))) ?_ ?_
  · intro z hz
    obtain ⟨h, hh, h', hh', rfl⟩ := hmem z (Finset.mem_coe.1 hz)
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨((h, ξ h), (h', ξ h')), Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨h, hsub hh, rfl⟩, Finset.mem_image.2 ⟨h', hsub hh', rfl⟩⟩, ?_⟩)
    refine Prod.ext ?_ ?_
    · show h - h' = ((((h - u).val : ℤ) - ((h' - u).val : ℤ) : ℤ) : ZMod p)
      rw [Int.cast_sub, hcast, hcast]
      ring
    · show ξ h - ξ h' = ((((ξ h - v).val : ℤ) - ((ξ h' - v).val : ℤ) : ℤ) : ZMod p)
      rw [Int.cast_sub, hcast, hcast]
      ring
  · intro z hz z' hz' heq
    obtain ⟨h, hh, h', hh', rfl⟩ := hmem z (Finset.mem_coe.1 hz)
    obtain ⟨k, hk, k', hk', rfl⟩ := hmem z' (Finset.mem_coe.1 hz')
    have b1 := hbox h hh
    have b2 := hbox h' hh'
    have b3 := hbox k hk
    have b4 := hbox k' hk'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 heq
    dsimp only at e1 e2
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at e1 e2
    have z1 := Int.eq_zero_of_abs_lt_dvd e1 (by rw [abs_lt]; constructor <;> omega)
    have z2 := Int.eq_zero_of_abs_lt_dvd e2 (by rw [abs_lt]; constructor <;> omega)
    rw [Prod.mk.injEq]
    exact ⟨by omega, by omega⟩

/-- One of sixteen boxes of side `< p / 4` holds a sixteenth of the graph of `ξ` over `H`, and its lift to
`ℤ × ℤ` has no more differences than the graph. -/

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R2_H2_R3_H3_R31_H2_R31.H1 := by
  intro p _ ξ H
  choose idx hidx using box_index p
  obtain ⟨b₀, -, hb₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 × Fin 4))
    (fun b => (H.filter (fun h => (idx h, idx (ξ h)) = b)).card) ⟨(0, 0), Finset.mem_univ _⟩
  have hsub : H.filter (fun h => (idx h, idx (ξ h)) = b₀) ⊆ H := Finset.filter_subset _ _
  have hcount : (H.card : ℝ) ≤ 16 * ((H.filter (fun h => (idx h, idx (ξ h)) = b₀)).card : ℝ) := by
    have h1 : H.card = ∑ b : Fin 4 × Fin 4, (H.filter (fun h => (idx h, idx (ξ h)) = b)).card :=
      Finset.card_eq_sum_card_fiberwise (fun h _ => Finset.mem_univ _)
    have h2 : ∑ b : Fin 4 × Fin 4, (H.filter (fun h => (idx h, idx (ξ h)) = b)).card
        ≤ ∑ _b : Fin 4 × Fin 4, (H.filter (fun h => (idx h, idx (ξ h)) = b₀)).card :=
      Finset.sum_le_sum (fun b _ => hb₀ b (Finset.mem_univ b))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul] at h2
    have h3 : H.card ≤ 16 * (H.filter (fun h => (idx h, idx (ξ h)) = b₀)).card := by omega
    exact_mod_cast h3
  have hbox : ∀ h ∈ H.filter (fun h => (idx h, idx (ξ h)) = b₀),
      4 * (h - ((b₀.1.val * ((p - 1) / 4 + 1) : ℕ) : ZMod p)).val < p ∧
      4 * (ξ h - ((b₀.2.val * ((p - 1) / 4 + 1) : ℕ) : ZMod p)).val < p := by
    intro h hh
    have hc : (idx h, idx (ξ h)) = b₀ := (Finset.mem_filter.1 hh).2
    have e1 : idx h = b₀.1 := congrArg Prod.fst hc
    have e2 : idx (ξ h) = b₀.2 := congrArg Prod.snd hc
    refine ⟨?_, ?_⟩
    · have := hidx h
      rw [e1] at this
      exact this
    · have := hidx (ξ h)
      rw [e2] at this
      exact this
  exact ⟨_, _, _, hsub, hcount, hbox, Nat.cast_le.2 (lift_card_le ξ H _ _ _ hsub hbox)⟩
