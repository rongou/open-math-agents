import OMAReductions.R_opg_domination_in_plane_triangulations_R1

-- Reduction opg-domination-in-plane-triangulations.R1.H1.R1 of step opg-domination-in-plane-triangulations.R1.H1
-- Credit: @kasugan0-haruka

/-!
The cut-disc and long-cylinder alternatives of King and Pelsmajer,
*Dominating sets in plane triangulations*, https://arxiv.org/abs/0806.2421.
The remaining hypotheses concern just the geometry of the two cuts. The
seven translates, projection of a colour class, and boundary estimates
are proved here, allowing repeated vertices in a cut-open drawing.
-/

namespace OMA.R_opg_domination_in_plane_triangulations_R1_H1_R1

open OMA.S_opg_domination_in_plane_triangulations

/-- The best of seven translates dominates the regular part of a cut-open
surface. Folded charts and multiple preimages are allowed. -/
private theorem chart_domination {V : Type} {G : SimpleGraph V} {B : Finset V} {m : ℕ}
    (pos : Fin m → ℤ × ℤ) (proj : Fin m → V) (D : Fin 7 → ℤ × ℤ)
    (hpalette : ∀ c : ZMod 7, ∃ d : Fin 7, ((D d).1 : ZMod 7) + 3 * ((D d).2 : ZMod 7) = c)
    (hstar : ∀ v ∉ B, ∃ x : ℤ × ℤ, ∀ d : Fin 7, ∃ j : Fin m,
      pos j = x + D d ∧ (proj j = v ∨ G.Adj (proj j) v)) :
    ∃ S : Finset V, IsDominatingSet G S ∧ 7 * S.card ≤ m + 7 * B.card := by
  classical
  let gridColour (z : ℤ × ℤ) : ZMod 7 := (z.1 : ZMod 7) + 3 * (z.2 : ZMod 7)
  have hadd (x y : ℤ × ℤ) : gridColour (x + y) = gridColour x + gridColour y := by
    simp [gridColour, mul_add]
    ring
  let colour (i : Fin m) := gridColour (pos i)
  have hlt : Fintype.card (Fin m) < Fintype.card (ZMod 7) * (m / 7 + 1) := by
    rw [Fintype.card_fin, ZMod.card]
    omega
  obtain ⟨c, hc⟩ := Fintype.exists_card_fiber_lt_of_card_lt_mul colour hlt
  let A := Finset.univ.filter fun i => colour i = c
  have hA : 7 * A.card ≤ m := by dsimp [A]; omega
  refine ⟨B ∪ A.image proj, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ B
    · exact Or.inl (Finset.mem_union_left _ hv)
    · obtain ⟨x, hx⟩ := hstar v hv
      obtain ⟨d, hd⟩ := hpalette (c - gridColour x)
      obtain ⟨j, hj, hnear⟩ := hx d
      have hjc : colour j = c := by
        dsimp [colour]
        change gridColour (D d) = _ at hd
        rw [hj, hadd, hd]
        abel
      have hjS : proj j ∈ B ∪ A.image proj :=
        Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjc⟩, rfl⟩)
      rcases hnear with heq | hadj
      · exact Or.inl (heq ▸ hjS)
      · exact Or.inr ⟨proj j, hjS, hadj⟩
  · have hu := Finset.card_union_le B (A.image proj)
    have hi : (A.image proj).card ≤ A.card := Finset.card_image_le
    omega

private theorem star_in_sheet {lo : ℤ → ℤ} {w l a b : ℤ}
    (hs : ∀ i, lo (i + 1) ≤ lo i ∧ lo i ≤ lo (i + 1) + 1)
    (ha : 1 ≤ a) (haw : a ≤ w) (hb : 1 ≤ b) (hbl : b < l) (d : Fin 7) :
    let D : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 1), (0, 1), (0, -1), (1, -1), (-1, 0)]
    let z := (a, lo a + b) + D d
    0 ≤ z.1 ∧ z.1 ≤ w + 1 ∧ 0 ≤ z.2 - lo z.1 ∧ z.2 - lo z.1 ≤ l := by
  have hp := hs a
  have hm := hs (a - 1)
  rw [sub_add_cancel] at hm
  simp only [sub_eq_add_neg] at hm
  fin_cases d <;> norm_num <;> omega

private theorem index_of_site {lo : ℤ → ℤ} {w l : ℕ} (z : ℤ × ℤ)
    (h : 0 ≤ z.1 ∧ z.1 ≤ (w : ℤ) + 1 ∧ 0 ≤ z.2 - lo z.1 ∧ z.2 - lo z.1 ≤ (l : ℤ)) :
    ∃ i : Fin (w + 2) × Fin (l + 1),
      ((i.1.val : ℤ), lo i.1.val + (i.2.val : ℤ)) = z := by
  obtain ⟨x, y⟩ := z
  change 0 ≤ x ∧ x ≤ (w : ℤ) + 1 ∧ 0 ≤ y - lo x ∧ y - lo x ≤ (l : ℤ) at h
  refine ⟨(⟨x.toNat, by omega⟩, ⟨(y - lo x).toNat, by omega⟩), ?_⟩
  change ((x.toNat : ℤ), lo (x.toNat : ℤ) + ((y - lo x).toNat : ℤ)) = (x, y)
  rw [Int.toNat_of_nonneg h.1, Int.toNat_of_nonneg h.2.2.1]
  congr 1
  omega

/-- The core of a long cylinder has exactly `w * (l - 1)` distinct
vertices. Its closed stars fit in a sheet of `(w + 2) * (l + 1)` sites. -/
private theorem cylinder_domination {V : Type} [Fintype V] {G : SimpleGraph V} {w l : ℕ}
    (lo : ℤ → ℤ) (proj : ℤ × ℤ → V)
    (hs : ∀ a, lo (a + 1) ≤ lo a ∧ lo a ≤ lo (a + 1) + 1)
    (hinj : Function.Injective (fun p : Fin w × Fin (l - 1) =>
      proj ((p.1.val : ℤ) + 1, lo ((p.1.val : ℤ) + 1) + ((p.2.val : ℤ) + 1))))
    (hedge : ∀ a b : ℤ, 1 ≤ a → a ≤ (w : ℤ) → 1 ≤ b → b < (l : ℤ) →
      let D : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 1), (0, 1), (0, -1), (1, -1), (-1, 0)]
      ∀ d : Fin 7, d ≠ 0 → G.Adj (proj ((a, lo a + b) + D d)) (proj (a, lo a + b))) :
    ∃ B : Finset V, B.card + w * (l - 1) = Fintype.card V ∧
      ∃ S : Finset V, IsDominatingSet G S ∧ 7 * S.card ≤ (w + 2) * (l + 1) + 7 * B.card := by
  classical
  let gridSite (a b : ℤ) : ℤ × ℤ := (a, lo a + b)
  let starOffset : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 1), (0, 1), (0, -1), (1, -1), (-1, 0)]
  let core (p : Fin w × Fin (l - 1)) :=
    proj (gridSite ((p.1.val : ℤ) + 1) ((p.2.val : ℤ) + 1))
  let C := Finset.univ.image core
  let B := Finset.univ \ C
  refine ⟨B, ?_, ?_⟩
  · have hC : C.card = w * (l - 1) := by
      simpa [C, core] using Finset.card_image_of_injective
        (Finset.univ : Finset (Fin w × Fin (l - 1))) hinj
    simpa only [B, hC, Finset.card_univ] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ C))
  · let e : (Fin (w + 2) × Fin (l + 1)) ≃ Fin ((w + 2) * (l + 1)) :=
      Fintype.equivFinOfCardEq (by simp)
    let pos (i : Fin ((w + 2) * (l + 1))) :=
      gridSite ((e.symm i).1.val : ℤ) ((e.symm i).2.val : ℤ)
    apply chart_domination pos (fun i => proj (pos i)) starOffset (by decide)
    intro v hv
    have hvC : v ∈ C := by simpa [B] using hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hvC
    let a : ℤ := (p.1.val : ℤ) + 1
    let b : ℤ := (p.2.val : ℤ) + 1
    have hp₁ := p.1.isLt
    have hp₂ := p.2.isLt
    have ha : 1 ≤ a := by dsimp [a]; omega
    have hw : a ≤ (w : ℤ) := by dsimp [a]; omega
    have hb : 1 ≤ b := by dsimp [b]; omega
    have hl : b < (l : ℤ) := by dsimp [b]; omega
    refine ⟨gridSite a b, ?_⟩
    intro d
    obtain ⟨i, hi⟩ := index_of_site (gridSite a b + starOffset d)
      (star_in_sheet hs ha hw hb hl d)
    have hpos : pos (e i) = gridSite a b + starOffset d := by simpa [pos] using hi
    refine ⟨e i, hpos, ?_⟩
    change proj (pos (e i)) = proj (gridSite a b) ∨
      G.Adj (proj (pos (e i))) (proj (gridSite a b))
    rw [hpos]
    by_cases hd : d = 0
    · subst d
      left
      change proj (gridSite a b + 0) = proj (gridSite a b)
      rw [add_zero]
    · exact Or.inr (hedge a b ha hw hb hl d hd)

private theorem cylinder_budget {n w l t s : ℕ}
    (hw : 3 ≤ w) (hl : 7 * w + 372 ≤ l) (hn : n ≤ w * (l + w))
    (ht : t + w * (l - 1) = n) (hs : 7 * s ≤ (w + 2) * (l + 1) + 7 * t) :
    4 * s ≤ n := by
  obtain ⟨w', rfl⟩ := Nat.exists_eq_add_of_le hw
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
  subst l
  have hpred : 7 * (3 + w') + 372 + k - 1 = 7 * (3 + w') + 371 + k := by omega
  rw [hpred] at ht
  nlinarith [Nat.zero_le (w' * k)]

/-- Cut a small connected set containing the degree defects open into a
triangulated disc. Its regular interior develops into the triangular grid. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (T : Finset V),
  4 ≤ Fintype.card V → IsTriangulation G → (∀ v, (G.neighborSet v).ncard ≤ 6) →
  (G.induce (T : Set V)).Connected → (∀ v, (G.neighborSet v).ncard < 6 → v ∈ T) →
  32 * T.card ≤ 3 * Fintype.card V →
    let D : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 1), (0, 1), (0, -1), (1, -1), (-1, 0)]
    ∃ m ≤ Fintype.card V + T.card, ∃ (pos : Fin m → ℤ × ℤ) (proj : Fin m → V),
      ∀ v ∉ T, ∃ x : ℤ × ℤ, ∀ d : Fin 7, ∃ j : Fin m,
        pos j = x + D d ∧ (proj j = v ∨ G.Adj (proj j) v)

/-- With no small connector, the long-path argument supplies a cylinder
whose caps satisfy the area bound. Unwrapping it gives a strip with two
extra seam columns. Only its interior must inject into the graph. -/
def H2 : Prop := ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  N ≤ Fintype.card V → IsTriangulation G → (∀ v, (G.neighborSet v).ncard ≤ 6) →
  (¬ ∃ T : Finset V, (G.induce (T : Set V)).Connected ∧
    (∀ v, (G.neighborSet v).ncard < 6 → v ∈ T) ∧ 32 * T.card ≤ 3 * Fintype.card V) →
    let D : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 1), (0, 1), (0, -1), (1, -1), (-1, 0)]
    ∃ (w l : ℕ) (lo : ℤ → ℤ) (proj : ℤ × ℤ → V),
      3 ≤ w ∧ 7 * w + 372 ≤ l ∧ Fintype.card V ≤ w * (l + w) ∧
      (∀ a, lo (a + 1) ≤ lo a ∧ lo a ≤ lo (a + 1) + 1) ∧
      Function.Injective (fun p : Fin w × Fin (l - 1) =>
        proj ((p.1.val : ℤ) + 1, lo ((p.1.val : ℤ) + 1) + ((p.2.val : ℤ) + 1))) ∧
      ∀ a b : ℤ, 1 ≤ a → a ≤ (w : ℤ) → 1 ≤ b → b < (l : ℤ) →
        ∀ d : Fin 7, d ≠ 0 → G.Adj (proj ((a, lo a + b) + D d)) (proj (a, lo a + b))

theorem main : H1 → H2 → OMA.R_opg_domination_in_plane_triangulations_R1.H1 := by
  classical
  rintro hcut ⟨N, hcylinder⟩
  refine ⟨max 4 N, ?_⟩
  intro V _ G hn hG hdeg
  by_cases hsmall : ∃ T : Finset V, (G.induce (T : Set V)).Connected ∧
      (∀ v, (G.neighborSet v).ncard < 6 → v ∈ T) ∧ 32 * T.card ≤ 3 * Fintype.card V
  · obtain ⟨T, hconn, hdef, ht⟩ := hsmall
    obtain ⟨m, hm, pos, proj, hstar⟩ :=
      hcut V G T ((le_max_left 4 N).trans hn) hG hdeg hconn hdef ht
    let D : Fin 7 → ℤ × ℤ := ![(0, 0), (1, 0), (-1, 1), (0, 1), (0, -1), (1, -1), (-1, 0)]
    obtain ⟨S, hdom, hS⟩ := chart_domination pos proj D (by decide) hstar
    exact ⟨S, hdom, by omega⟩
  · obtain ⟨w, l, lo, proj, hw, hl, hcount, hs, hi, he⟩ :=
      hcylinder V G ((le_max_right 4 N).trans hn) hG hdeg hsmall
    obtain ⟨B, hB, S, hdom, hS⟩ := cylinder_domination lo proj hs hi he
    exact ⟨S, hdom, cylinder_budget hw hl hcount hB hS⟩

end OMA.R_opg_domination_in_plane_triangulations_R1_H1_R1

