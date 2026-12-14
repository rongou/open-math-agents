import OMAStatements.S_mo_230843

/-!
# Proof of mo-230843: Rectangle partition bound after boundary-adjacent carvings

After `n` successive carvings of rectangles adjacent to the boundary from the unit square
`[0, 1] × [0, 1]`, the resulting region is a union of at most `2 * n + 1` interior-disjoint
rectangles.

We represent any such region on a refined rectilinear grid `Grid` with strictly increasing
coordinates `xs : Fin (p + 1) → ℝ`, `ys : Fin (q + 1) → ℝ`, and Boolean occupancy
`occ : Fin p → Fin q → Bool`. We track a non-negative integer potential `Phi G` counting,
for each row, starts of upward-exposed runs (`isU`) together with upper-left (`isL`) and
upper-right (`isR`) reflex-type corners.
- Refining the grid by duplicating a column or row preserves both `G.region` and `Phi G`.
- Carving an aligned rectangle adjacent to `frontier G.region` increases `Phi` by at most `2`.
- Maximal horizontal-run rectangles inject into the features counted by `Phi G`, cover
  `G.region`, and have pairwise disjoint interiors.
-/

namespace OMA.S_mo_230843_Proof

open Set
open OMA.S_mo_230843

section GridBasics

/-- A rectilinear grid with `p` columns, `q` rows, strictly increasing grid lines `xs` and `ys`,
and Boolean occupancy `occ`. -/
structure Grid where
  p : ℕ
  q : ℕ
  hp : 0 < p
  hq : 0 < q
  xs : Fin (p + 1) → ℝ
  ys : Fin (q + 1) → ℝ
  hxs : StrictMono xs
  hys : StrictMono ys
  occ : Fin p → Fin q → Bool

/-- Closed rectangle cell `(i, j)` of a grid `G`. -/
def Grid.cell (G : Grid) (i : Fin G.p) (j : Fin G.q) : Set (ℝ × ℝ) :=
  Icc (G.xs i.castSucc) (G.xs i.succ) ×ˢ Icc (G.ys j.castSucc) (G.ys j.succ)

/-- Region represented by `G`: the union of all occupied cells. -/
def Grid.region (G : Grid) : Set (ℝ × ℝ) :=
  ⋃ (i : Fin G.p) (j : Fin G.q) (_ : G.occ i j = true), G.cell i j

lemma Grid.isClosed_cell (G : Grid) (i : Fin G.p) (j : Fin G.q) : IsClosed (G.cell i j) :=
  isClosed_Icc.prod isClosed_Icc

lemma Grid.isClosed_region (G : Grid) : IsClosed G.region := by
  refine isClosed_iUnion_of_finite fun i => ?_
  refine isClosed_iUnion_of_finite fun j => ?_
  exact isClosed_iUnion_of_finite fun _ => G.isClosed_cell i j

/-- Integer-indexed occupancy lookup, returning `false` outside `[0, p) × [0, q)`. -/
def Grid.at (G : Grid) (i j : ℤ) : Bool :=
  if h : 0 ≤ i ∧ i < G.p ∧ 0 ≤ j ∧ j < G.q then
    G.occ ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩
  else
    false

lemma Grid.at_nat (G : Grid) (i : Fin G.p) (j : Fin G.q) :
    G.at i j = G.occ i j := by
  simp [Grid.at, i.isLt, j.isLt]

lemma Grid.at_nat' (G : Grid) (i j : ℕ) (hi : i < G.p) (hj : j < G.q) :
    G.at i j = G.occ ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [Grid.at, hi, hj]

lemma Grid.at_of_out (G : Grid) {i j : ℤ}
    (h : ¬ (0 ≤ i ∧ i < G.p ∧ 0 ≤ j ∧ j < G.q)) : G.at i j = false := by
  simp [Grid.at, h]

lemma Grid.at_eq_true_iff (G : Grid) {i j : ℤ} :
    G.at i j = true ↔
      ∃ (hi : 0 ≤ i ∧ i < G.p) (hj : 0 ≤ j ∧ j < G.q),
        G.occ ⟨i.toNat, by omega⟩ ⟨j.toNat, by omega⟩ = true := by
  by_cases h : 0 ≤ i ∧ i < G.p ∧ 0 ≤ j ∧ j < G.q
  · simp [Grid.at, h]
  · simp [Grid.at, h]; omega

/-- The 1×1 grid representing `[0, 1] × [0, 1]`. -/
def Grid.unitSquare : Grid where
  p := 1
  q := 1
  hp := by decide
  hq := by decide
  xs := ![0, 1]
  ys := ![0, 1]
  hxs := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  hys := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  occ := fun _ _ => true

lemma Grid.region_unitSquare : Grid.unitSquare.region = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  ext ⟨x, y⟩
  simp [Grid.region, Grid.cell, Grid.unitSquare]

/-- Bottom-exposed cell predicate. -/
def Grid.up (G : Grid) (i j : ℤ) : Bool :=
  G.at i j && !G.at i (j - 1)

/-- Start of an upward-exposed horizontal run at `(i, j)`. -/
def Grid.isU (G : Grid) (i j : ℤ) : Bool :=
  G.up i j && !G.up (i - 1) j

/-- Upper-left reflex corner feature at `(i, j)`. -/
def Grid.isL (G : Grid) (i j : ℤ) : Bool :=
  G.at i j && !G.at (i - 1) j && G.at i (j - 1) && G.at (i - 1) (j - 1)

/-- Upper-right reflex corner feature at `(i, j)`. -/
def Grid.isR (G : Grid) (i j : ℤ) : Bool :=
  G.at (i - 1) j && !G.at i j && G.at (i - 1) (j - 1) && G.at i (j - 1)

/-- Local feature count at `(i, j)`. -/
def Grid.feat (G : Grid) (i j : ℤ) : ℕ :=
  (if G.isU i j then 1 else 0) +
  (if G.isL i j then 1 else 0) +
  (if G.isR i j then 1 else 0)

/-- Total potential of a grid `G`. -/
def Grid.Phi (G : Grid) : ℕ :=
  ∑ j : Fin G.q, ∑ i : Fin G.p, G.feat i j

lemma Grid.Phi_unitSquare : Grid.unitSquare.Phi = 1 := by
  change ∑ j : Fin 1, ∑ i : Fin 1, Grid.unitSquare.feat i j = 1
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  simp [Grid.unitSquare, Grid.feat, Grid.isU, Grid.isL, Grid.isR, Grid.up, Grid.at]

end GridBasics

section GridRefinement

private def insGridFun {p : ℕ} (xs : Fin (p + 1) → ℝ) (c₀ : Fin p) (x : ℝ) :
    Fin (p + 2) → ℝ :=
  fun k =>
    if h1 : (k : ℕ) ≤ c₀ then xs ⟨k, by omega⟩
    else if h2 : (k : ℕ) = c₀ + 1 then x
    else xs ⟨(k : ℕ) - 1, by omega⟩

private lemma insGridFun_strictMono {p : ℕ} {xs : Fin (p + 1) → ℝ} (hxs : StrictMono xs)
    {c₀ : Fin p} {x : ℝ} (hx1 : xs c₀.castSucc < x) (hx2 : x < xs c₀.succ) :
    StrictMono (insGridFun xs c₀ x) := by
  intro a b hab
  dsimp [insGridFun]
  have hab' : (a : ℕ) < (b : ℕ) := hab
  by_cases ha1 : (a : ℕ) ≤ c₀ <;> by_cases hb1 : (b : ℕ) ≤ c₀
  · simp [ha1, hb1]
    exact hxs hab'
  · by_cases hb2 : (b : ℕ) = c₀ + 1
    · simp [ha1, hb2]
      calc xs ⟨a, by omega⟩ ≤ xs c₀.castSucc := hxs.monotone ha1
        _ < x := hx1
    · simp [ha1, hb1, hb2]
      refine hxs ?_
      change (a : ℕ) < (b : ℕ) - 1
      omega
  · have : False := by omega
    exact this.elim
  · by_cases ha2 : (a : ℕ) = c₀ + 1
    · have hb2 : (b : ℕ) ≠ c₀ + 1 := by omega
      simp [hb1, ha2, hb2]
      calc x < xs c₀.succ := hx2
        _ ≤ xs ⟨(b : ℕ) - 1, by omega⟩ := hxs.monotone (by change (c₀ : ℕ) + 1 ≤ (b : ℕ) - 1; omega)
    · have hb2 : (b : ℕ) ≠ c₀ + 1 := by omega
      simp [ha1, hb1, ha2, hb2]
      refine hxs ?_
      change (a : ℕ) - 1 < (b : ℕ) - 1
      omega

private def colCollapse (p : ℕ) (c₀ : Fin p) (i : Fin (p + 1)) : Fin p :=
  if h : (i : ℕ) ≤ c₀ then ⟨i, by omega⟩
  else ⟨(i : ℕ) - 1, by omega⟩

private lemma insGridFun_le {p : ℕ} (xs : Fin (p + 1) → ℝ) (c₀ : Fin p) (x : ℝ)
    (k : Fin (p + 2)) (hk : (k : ℕ) ≤ c₀) :
    insGridFun xs c₀ x k = xs ⟨k, by omega⟩ := by
  dsimp [insGridFun]; rw [dif_pos hk]

private lemma insGridFun_eq {p : ℕ} (xs : Fin (p + 1) → ℝ) (c₀ : Fin p) (x : ℝ)
    (k : Fin (p + 2)) (hk : (k : ℕ) = c₀ + 1) :
    insGridFun xs c₀ x k = x := by
  unfold insGridFun; split_ifs <;> first | rfl | omega

private lemma insGridFun_gt {p : ℕ} (xs : Fin (p + 1) → ℝ) (c₀ : Fin p) (x : ℝ)
    (k : Fin (p + 2)) (hk : (c₀ : ℕ) + 1 < k) :
    insGridFun xs c₀ x k = xs ⟨(k : ℕ) - 1, by omega⟩ := by
  unfold insGridFun; split_ifs <;> first | rfl | omega

private lemma colCollapse_le {p : ℕ} (c₀ : Fin p) (i : Fin (p + 1)) (hi : (i : ℕ) ≤ c₀) :
    colCollapse p c₀ i = ⟨i, by omega⟩ := by
  dsimp [colCollapse]; rw [dif_pos hi]

private lemma colCollapse_gt {p : ℕ} (c₀ : Fin p) (i : Fin (p + 1)) (hi : (c₀ : ℕ) < i) :
    colCollapse p c₀ i = ⟨(i : ℕ) - 1, by omega⟩ := by
  dsimp [colCollapse]; rw [dif_neg (by omega)]

/-- Insert a vertical grid line `x` between `G.xs c₀.castSucc` and `G.xs c₀.succ`. -/
def Grid.insertX (G : Grid) (c₀ : Fin G.p) (x : ℝ)
    (hx1 : G.xs c₀.castSucc < x) (hx2 : x < G.xs c₀.succ) : Grid where
  p := G.p + 1
  q := G.q
  hp := by omega
  hq := G.hq
  xs := insGridFun G.xs c₀ x
  ys := G.ys
  hxs := insGridFun_strictMono G.hxs hx1 hx2
  hys := G.hys
  occ := fun i j => G.occ (colCollapse G.p c₀ i) j

lemma Grid.insertX_xs_mem (G : Grid) (c₀ : Fin G.p) (x : ℝ)
    (hx1 : G.xs c₀.castSucc < x) (hx2 : x < G.xs c₀.succ) :
    x ∈ Set.range (G.insertX c₀ x hx1 hx2).xs := by
  dsimp [Grid.insertX]
  refine ⟨⟨(c₀ : ℕ) + 1, by omega⟩, ?_⟩
  simp [insGridFun]

lemma Grid.insertX_xs_preserve (G : Grid) (c₀ : Fin G.p) (x : ℝ)
    (hx1 : G.xs c₀.castSucc < x) (hx2 : x < G.xs c₀.succ) (k : Fin (G.p + 1)) :
    G.xs k ∈ Set.range (G.insertX c₀ x hx1 hx2).xs := by
  dsimp [Grid.insertX]
  by_cases hk : (k : ℕ) ≤ c₀
  · refine ⟨⟨k, by omega⟩, ?_⟩
    rw [insGridFun_le _ _ _ _ (by simp [hk])]
  · refine ⟨⟨(k : ℕ) + 1, by omega⟩, ?_⟩
    rw [insGridFun_gt _ _ _ _ (by simp; omega)]
    rfl

lemma Grid.insertX_region (G : Grid) (c₀ : Fin G.p) (x : ℝ)
    (hx1 : G.xs c₀.castSucc < x) (hx2 : x < G.xs c₀.succ) :
    (G.insertX c₀ x hx1 hx2).region = G.region := by
  ext ⟨u, v⟩
  simp only [Grid.region, Grid.insertX, mem_iUnion]
  constructor
  · rintro ⟨i, j, hocc, ⟨hu1, hu2⟩, hv⟩
    dsimp [Grid.cell] at hu1 hu2
    refine ⟨colCollapse G.p c₀ i, j, hocc, ?_, hv⟩
    dsimp [Grid.cell]
    by_cases hi : (i : ℕ) ≤ c₀
    · rw [colCollapse_le c₀ i hi]
      rw [insGridFun_le _ _ _ _ (by simp [hi])] at hu1
      by_cases hi1 : (i : ℕ) + 1 ≤ c₀
      · rw [insGridFun_le _ _ _ _ (by simp [hi1])] at hu2
        exact ⟨hu1, hu2⟩
      · have hieq : (i : ℕ) = c₀ := by omega
        rw [insGridFun_eq _ _ _ _ (by simp; omega)] at hu2
        refine ⟨hu1, hu2.trans hx2.le |>.trans_eq (congrArg G.xs (Fin.ext (by simp [hieq])))⟩
    · rw [colCollapse_gt c₀ i (by omega)]
      by_cases hi2 : (i : ℕ) = c₀ + 1
      · rw [insGridFun_eq _ _ _ _ (by simp [hi2])] at hu1
        rw [insGridFun_gt _ _ _ _ (by simp; omega)] at hu2
        refine ⟨(congrArg G.xs (Fin.ext (by simp; omega))).symm.trans_le (hx1.le.trans hu1), ?_⟩
        exact hu2.trans_eq (congrArg G.xs (Fin.ext (by simp; omega)))
      · rw [insGridFun_gt _ _ _ _ (by simp; omega)] at hu1 hu2
        refine ⟨hu1.trans_eq' (congrArg G.xs (Fin.ext (by simp))), ?_⟩
        exact hu2.trans_eq (congrArg G.xs (Fin.ext (by simp; omega)))
  · rintro ⟨i, j, hocc, ⟨hu1, hu2⟩, hv⟩
    dsimp [Grid.cell] at hu1 hu2
    by_cases hic : (i : ℕ) < c₀
    · refine ⟨⟨i, by omega⟩, j, ?_, ?_, hv⟩
      · rw [colCollapse_le c₀ _ (by simp; omega)]; exact hocc
      · dsimp [Grid.cell]
        rw [insGridFun_le _ _ _ _ (by simp; omega), insGridFun_le _ _ _ _ (by simp; omega)]
        exact ⟨hu1, hu2⟩
    · by_cases hieq : (i : ℕ) = c₀
      · by_cases hux : u ≤ x
        · refine ⟨⟨c₀, by omega⟩, j, ?_, ?_, hv⟩
          · rw [colCollapse_le c₀ _ (by simp)]; convert hocc using 2; exact Fin.ext hieq.symm
          · dsimp [Grid.cell]
            rw [insGridFun_le _ _ _ _ (by simp), insGridFun_eq _ _ _ _ (by simp)]
            refine ⟨(congrArg G.xs (Fin.ext (by simp [hieq]))).symm.trans_le hu1, hux⟩
        · have hxu : x ≤ u := le_of_not_ge hux
          refine ⟨⟨(c₀ : ℕ) + 1, by omega⟩, j, ?_, ?_, hv⟩
          · rw [colCollapse_gt c₀ _ (by simp)]; convert hocc using 2; exact Fin.ext (by simp [hieq])
          · dsimp [Grid.cell]
            rw [insGridFun_eq _ _ _ _ (by simp), insGridFun_gt _ _ _ _ (by simp)]
            refine ⟨hxu, hu2.trans_eq (congrArg G.xs (Fin.ext (by simp [hieq])))⟩
      · refine ⟨⟨(i : ℕ) + 1, by omega⟩, j, ?_, ?_, hv⟩
        · rw [colCollapse_gt c₀ _ (by simp; omega)]; convert hocc using 2; exact Fin.ext (by simp)
        · dsimp [Grid.cell]
          rw [insGridFun_gt _ _ _ _ (by simp; omega), insGridFun_gt _ _ _ _ (by simp; omega)]
          refine ⟨hu1.trans_eq' (congrArg G.xs (Fin.ext (by simp))),
            hu2.trans_eq (congrArg G.xs (Fin.ext (by simp)))⟩

lemma Grid.insertX_at (G : Grid) (c₀ : Fin G.p) (x : ℝ)
    (hx1 : G.xs c₀.castSucc < x) (hx2 : x < G.xs c₀.succ) (i j : ℤ) :
    (G.insertX c₀ x hx1 hx2).at i j =
      if i ≤ c₀ then G.at i j else G.at (i - 1) j := by
  by_cases hi : i ≤ c₀
  · rw [if_pos hi]
    by_cases hbounds : 0 ≤ i ∧ i < G.p ∧ 0 ≤ j ∧ j < G.q
    · dsimp [Grid.at, Grid.insertX]
      rw [dif_pos (by omega), dif_pos hbounds, colCollapse_le c₀ _ (by simp; omega)]
    · dsimp [Grid.at, Grid.insertX]
      rw [dif_neg (by omega), dif_neg hbounds]
  · rw [if_neg hi]
    by_cases hbounds : 0 ≤ i - 1 ∧ i - 1 < G.p ∧ 0 ≤ j ∧ j < G.q
    · dsimp [Grid.at, Grid.insertX]
      rw [dif_pos (by omega), dif_pos hbounds, colCollapse_gt c₀ _ (by simp; omega)]
      exact congrArg (fun a => G.occ a ⟨j.toNat, by omega⟩)
        (Fin.ext (show i.toNat - 1 = (i - 1).toNat by omega))
    · dsimp [Grid.at, Grid.insertX]
      rw [dif_neg (by omega), dif_neg hbounds]

lemma Grid.insertX_Phi (G : Grid) (c₀ : Fin G.p) (x : ℝ)
    (hx1 : G.xs c₀.castSucc < x) (hx2 : x < G.xs c₀.succ) :
    (G.insertX c₀ x hx1 hx2).Phi = G.Phi := by
  let G' := G.insertX c₀ x hx1 hx2
  change G'.Phi = G.Phi
  have hrow : ∀ j : Fin G.q, (∑ i : Fin G'.p, G'.feat i j) = ∑ i : Fin G.p, G.feat i j := by
    intro j
    have h1 : ∀ i : ℤ, i ≤ c₀ → G'.feat i j = G.feat i j := by
      intro i hi
      have ha : G'.at i j = G.at i j := by rw [G.insertX_at, if_pos hi]
      have hb : G'.at i (j - 1) = G.at i (j - 1) := by rw [G.insertX_at, if_pos hi]
      have hc : G'.at (i - 1) j = G.at (i - 1) j := by rw [G.insertX_at, if_pos (by omega)]
      have hd : G'.at (i - 1) (j - 1) = G.at (i - 1) (j - 1) := by
        rw [G.insertX_at, if_pos (by omega)]
      simp [Grid.feat, Grid.isU, Grid.isL, Grid.isR, Grid.up, ha, hb, hc, hd]
    have h2 : G'.feat (c₀ + 1) j = 0 := by
      have ha : G'.at ((c₀ : ℤ) + 1) j = G'.at c₀ j := by
        rw [G.insertX_at, G.insertX_at, if_neg (by omega), if_pos le_rfl]
        ring_nf
      have hb : G'.at ((c₀ : ℤ) + 1) (j - 1) = G'.at c₀ (j - 1) := by
        rw [G.insertX_at, G.insertX_at, if_neg (by omega), if_pos le_rfl]
        ring_nf
      have hsub : (c₀ : ℤ) + 1 - 1 = c₀ := by ring
      simp [Grid.feat, Grid.isU, Grid.isL, Grid.isR, Grid.up, hsub, ha, hb]
    have h3 : ∀ i : ℤ, (c₀ : ℤ) + 1 < i → G'.feat i j = G.feat (i - 1) j := by
      intro i hi
      have ha : G'.at i j = G.at (i - 1) j := by rw [G.insertX_at, if_neg (by omega)]
      have hb : G'.at i (j - 1) = G.at (i - 1) (j - 1) := by rw [G.insertX_at, if_neg (by omega)]
      have hc : G'.at (i - 1) j = G.at (i - 2) j := by
        rw [G.insertX_at, if_neg (by omega)]; ring_nf
      have hd : G'.at (i - 1) (j - 1) = G.at (i - 2) (j - 1) := by
        rw [G.insertX_at, if_neg (by omega)]; ring_nf
      have hsub : i - 1 - 1 = i - 2 := by ring
      simp [Grid.feat, Grid.isU, Grid.isL, Grid.isR, Grid.up, hsub, ha, hb, hc, hd]
    let c' : Fin (G.p + 1) := ⟨(c₀ : ℕ) + 1, by omega⟩
    have hsl : ∑ i : Fin (G.p + 1), G'.feat i j =
        G'.feat c' j + ∑ i : Fin G.p, G'.feat (c'.succAbove i) j :=
      Fin.sum_univ_succAbove (fun i => G'.feat i j) c'
    rw [show G'.p = G.p + 1 from rfl, hsl]
    have hz : G'.feat c' j = 0 := by
      convert h2 using 2; push_cast; rfl
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hic : (i : ℕ) ≤ c₀
    · have hsuc : (c'.succAbove i : ℕ) = i := by
        have hlt : i.castSucc < c' := by simp [c', Fin.lt_def]; omega
        simp [Fin.succAbove, hlt]
      have hsucZ : (c'.succAbove i : ℤ) = i := by exact_mod_cast hsuc
      rw [hsucZ]
      exact h1 i (by exact_mod_cast hic)
    · have hsuc : (c'.succAbove i : ℕ) = (i : ℕ) + 1 := by
        have hlt : ¬ (i.castSucc < c') := by
          change ¬ ((i : ℕ) < (c₀ : ℕ) + 1); omega
        simp [Fin.succAbove, hlt]
      have hsucZ : (c'.succAbove i : ℤ) = (i : ℤ) + 1 := by exact_mod_cast hsuc
      rw [hsucZ]
      have hgt : (c₀ : ℤ) + 1 < (i : ℤ) + 1 := by omega
      rw [h3 _ hgt]
      simp
  simp only [Grid.Phi]
  change ∑ j : Fin G.q, ∑ i : Fin G'.p, G'.feat i j = ∑ j : Fin G.q, ∑ i : Fin G.p, G.feat i j
  exact Finset.sum_congr rfl fun j _ => hrow j

/-- Insert a horizontal grid line `y` between `G.ys r₀.castSucc` and `G.ys r₀.succ`. -/
def Grid.insertY (G : Grid) (r₀ : Fin G.q) (y : ℝ)
    (hy1 : G.ys r₀.castSucc < y) (hy2 : y < G.ys r₀.succ) : Grid where
  p := G.p
  q := G.q + 1
  hp := G.hp
  hq := by omega
  xs := G.xs
  ys := insGridFun G.ys r₀ y
  hxs := G.hxs
  hys := insGridFun_strictMono G.hys hy1 hy2
  occ := fun i j => G.occ i (colCollapse G.q r₀ j)

lemma Grid.insertY_ys_mem (G : Grid) (r₀ : Fin G.q) (y : ℝ)
    (hy1 : G.ys r₀.castSucc < y) (hy2 : y < G.ys r₀.succ) :
    y ∈ Set.range (G.insertY r₀ y hy1 hy2).ys := by
  dsimp [Grid.insertY]
  refine ⟨⟨(r₀ : ℕ) + 1, by omega⟩, ?_⟩
  simp [insGridFun]

lemma Grid.insertY_ys_preserve (G : Grid) (r₀ : Fin G.q) (y : ℝ)
    (hy1 : G.ys r₀.castSucc < y) (hy2 : y < G.ys r₀.succ) (k : Fin (G.q + 1)) :
    G.ys k ∈ Set.range (G.insertY r₀ y hy1 hy2).ys := by
  dsimp [Grid.insertY]
  by_cases hk : (k : ℕ) ≤ r₀
  · refine ⟨⟨k, by omega⟩, ?_⟩
    rw [insGridFun_le _ _ _ _ (by simp [hk])]
  · refine ⟨⟨(k : ℕ) + 1, by omega⟩, ?_⟩
    rw [insGridFun_gt _ _ _ _ (by simp; omega)]
    rfl

lemma Grid.insertY_region (G : Grid) (r₀ : Fin G.q) (y : ℝ)
    (hy1 : G.ys r₀.castSucc < y) (hy2 : y < G.ys r₀.succ) :
    (G.insertY r₀ y hy1 hy2).region = G.region := by
  ext ⟨u, v⟩
  simp only [Grid.region, Grid.insertY, mem_iUnion]
  constructor
  · rintro ⟨i, j, hocc, hu, ⟨hv1, hv2⟩⟩
    dsimp [Grid.cell] at hv1 hv2
    refine ⟨i, colCollapse G.q r₀ j, hocc, hu, ?_⟩
    dsimp [Grid.cell]
    by_cases hj : (j : ℕ) ≤ r₀
    · rw [colCollapse_le r₀ j hj]
      rw [insGridFun_le _ _ _ _ (by simp [hj])] at hv1
      by_cases hj1 : (j : ℕ) + 1 ≤ r₀
      · rw [insGridFun_le _ _ _ _ (by simp [hj1])] at hv2
        exact ⟨hv1, hv2⟩
      · have hjeq : (j : ℕ) = r₀ := by omega
        rw [insGridFun_eq _ _ _ _ (by simp; omega)] at hv2
        refine ⟨hv1, hv2.trans hy2.le |>.trans_eq (congrArg G.ys (Fin.ext (by simp [hjeq])))⟩
    · rw [colCollapse_gt r₀ j (by omega)]
      by_cases hj2 : (j : ℕ) = r₀ + 1
      · rw [insGridFun_eq _ _ _ _ (by simp [hj2])] at hv1
        rw [insGridFun_gt _ _ _ _ (by simp; omega)] at hv2
        refine ⟨(congrArg G.ys (Fin.ext (by simp; omega))).symm.trans_le (hy1.le.trans hv1), ?_⟩
        exact hv2.trans_eq (congrArg G.ys (Fin.ext (by simp; omega)))
      · rw [insGridFun_gt _ _ _ _ (by simp; omega)] at hv1 hv2
        refine ⟨hv1.trans_eq' (congrArg G.ys (Fin.ext (by simp))), ?_⟩
        exact hv2.trans_eq (congrArg G.ys (Fin.ext (by simp; omega)))
  · rintro ⟨i, j, hocc, hu, ⟨hv1, hv2⟩⟩
    dsimp [Grid.cell] at hv1 hv2
    by_cases hjc : (j : ℕ) < r₀
    · refine ⟨i, ⟨j, by omega⟩, ?_, hu, ?_⟩
      · rw [colCollapse_le r₀ _ (by simp; omega)]; exact hocc
      · dsimp [Grid.cell]
        rw [insGridFun_le _ _ _ _ (by simp; omega), insGridFun_le _ _ _ _ (by simp; omega)]
        exact ⟨hv1, hv2⟩
    · by_cases hjeq : (j : ℕ) = r₀
      · by_cases hvy : v ≤ y
        · refine ⟨i, ⟨r₀, by omega⟩, ?_, hu, ?_⟩
          · rw [colCollapse_le r₀ _ (by simp)]; convert hocc using 2; exact Fin.ext hjeq.symm
          · dsimp [Grid.cell]
            rw [insGridFun_le _ _ _ _ (by simp), insGridFun_eq _ _ _ _ (by simp)]
            refine ⟨(congrArg G.ys (Fin.ext (by simp [hjeq]))).symm.trans_le hv1, hvy⟩
        · have hyv : y ≤ v := le_of_not_ge hvy
          refine ⟨i, ⟨(r₀ : ℕ) + 1, by omega⟩, ?_, hu, ?_⟩
          · rw [colCollapse_gt r₀ _ (by simp)]; convert hocc using 2; exact Fin.ext (by simp [hjeq])
          · dsimp [Grid.cell]
            rw [insGridFun_eq _ _ _ _ (by simp), insGridFun_gt _ _ _ _ (by simp)]
            refine ⟨hyv, hv2.trans_eq (congrArg G.ys (Fin.ext (by simp [hjeq])))⟩
      · refine ⟨i, ⟨(j : ℕ) + 1, by omega⟩, ?_, hu, ?_⟩
        · rw [colCollapse_gt r₀ _ (by simp; omega)]; convert hocc using 2; exact Fin.ext (by simp)
        · dsimp [Grid.cell]
          rw [insGridFun_gt _ _ _ _ (by simp; omega), insGridFun_gt _ _ _ _ (by simp; omega)]
          refine ⟨hv1.trans_eq' (congrArg G.ys (Fin.ext (by simp))),
            hv2.trans_eq (congrArg G.ys (Fin.ext (by simp)))⟩

lemma Grid.insertY_at (G : Grid) (r₀ : Fin G.q) (y : ℝ)
    (hy1 : G.ys r₀.castSucc < y) (hy2 : y < G.ys r₀.succ) (i j : ℤ) :
    (G.insertY r₀ y hy1 hy2).at i j =
      if j ≤ r₀ then G.at i j else G.at i (j - 1) := by
  by_cases hj : j ≤ r₀
  · rw [if_pos hj]
    by_cases hbounds : 0 ≤ i ∧ i < G.p ∧ 0 ≤ j ∧ j < G.q
    · dsimp [Grid.at, Grid.insertY]
      rw [dif_pos (by omega), dif_pos hbounds, colCollapse_le r₀ _ (by simp; omega)]
    · dsimp [Grid.at, Grid.insertY]
      rw [dif_neg (by omega), dif_neg hbounds]
  · rw [if_neg hj]
    by_cases hbounds : 0 ≤ i ∧ i < G.p ∧ 0 ≤ j - 1 ∧ j - 1 < G.q
    · dsimp [Grid.at, Grid.insertY]
      rw [dif_pos (by omega), dif_pos hbounds, colCollapse_gt r₀ _ (by simp; omega)]
      exact congrArg (G.occ ⟨i.toNat, by omega⟩)
        (Fin.ext (show j.toNat - 1 = (j - 1).toNat by omega))
    · dsimp [Grid.at, Grid.insertY]
      rw [dif_neg (by omega), dif_neg hbounds]

lemma Grid.insertY_Phi (G : Grid) (r₀ : Fin G.q) (y : ℝ)
    (hy1 : G.ys r₀.castSucc < y) (hy2 : y < G.ys r₀.succ) :
    (G.insertY r₀ y hy1 hy2).Phi = G.Phi := by
  let G' := G.insertY r₀ y hy1 hy2
  change G'.Phi = G.Phi
  have h1 : ∀ j : ℤ, j ≤ r₀ → ∀ i : Fin G.p, G'.feat i j = G.feat i j := by
    intro j hj i
    have ha : G'.at i j = G.at i j := by rw [G.insertY_at, if_pos hj]
    have hb : G'.at (i - 1) j = G.at (i - 1) j := by rw [G.insertY_at, if_pos hj]
    have hc : G'.at i (j - 1) = G.at i (j - 1) := by rw [G.insertY_at, if_pos (by omega)]
    have hd : G'.at (i - 1) (j - 1) = G.at (i - 1) (j - 1) := by
      rw [G.insertY_at, if_pos (by omega)]
    simp [Grid.feat, Grid.isU, Grid.isL, Grid.isR, Grid.up, ha, hb, hc, hd]
  have h2 : ∀ i : Fin G.p, G'.feat i (r₀ + 1) = 0 := by
    intro i
    have ha : G'.at i ((r₀ : ℤ) + 1) = G'.at i r₀ := by
      rw [G.insertY_at, G.insertY_at, if_neg (by omega), if_pos (by omega)]
      ring_nf
    have hb : G'.at ((i : ℤ) - 1) ((r₀ : ℤ) + 1) = G'.at ((i : ℤ) - 1) r₀ := by
      rw [G.insertY_at, G.insertY_at, if_neg (by omega), if_pos (by omega)]
      ring_nf
    have hsub : (r₀ : ℤ) + 1 - 1 = r₀ := by ring
    simp only [Grid.feat, Grid.isU, Grid.isL, Grid.isR, Grid.up, hsub, ha, hb]
    cases G'.at i r₀ <;> cases G'.at ((i : ℤ) - 1) r₀ <;> rfl
  have h3 : ∀ j : ℤ, (r₀ : ℤ) + 1 < j → ∀ i : Fin G.p, G'.feat i j = G.feat i (j - 1) := by
    intro j hj i
    have ha : G'.at i j = G.at i (j - 1) := by rw [G.insertY_at, if_neg (by omega)]
    have hb : G'.at (i - 1) j = G.at (i - 1) (j - 1) := by rw [G.insertY_at, if_neg (by omega)]
    have hc : G'.at i (j - 1) = G.at i (j - 2) := by
      rw [G.insertY_at, if_neg (by omega)]; ring_nf
    have hd : G'.at (i - 1) (j - 1) = G.at (i - 1) (j - 2) := by
      rw [G.insertY_at, if_neg (by omega)]; ring_nf
    have hsub : j - 1 - 1 = j - 2 := by ring
    simp [Grid.feat, Grid.isU, Grid.isL, Grid.isR, Grid.up, hsub, ha, hb, hc, hd]
  let r' : Fin (G.q + 1) := ⟨(r₀ : ℕ) + 1, by omega⟩
  simp only [Grid.Phi]
  change ∑ j : Fin (G.q + 1), ∑ i : Fin G.p, G'.feat i j =
      ∑ j : Fin G.q, ∑ i : Fin G.p, G.feat i j
  rw [Fin.sum_univ_succAbove (fun j => ∑ i : Fin G.p, G'.feat i j) r']
  have hz : ∑ i : Fin G.p, G'.feat i r' = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    convert h2 i using 2; push_cast; rfl
  rw [hz, zero_add]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases hjr : (j : ℕ) ≤ r₀
  · have hsuc : (r'.succAbove j : ℕ) = j := by
      have hlt : j.castSucc < r' := by simp [r', Fin.lt_def]; omega
      simp [Fin.succAbove, hlt]
    have hsucZ : (r'.succAbove j : ℤ) = j := by exact_mod_cast hsuc
    rw [hsucZ]
    exact h1 j (by exact_mod_cast hjr) i
  · have hsuc : (r'.succAbove j : ℕ) = (j : ℕ) + 1 := by
      have hlt : ¬ (j.castSucc < r') := by
        change ¬ ((j : ℕ) < (r₀ : ℕ) + 1); omega
      simp [Fin.succAbove, hlt]
    have hsucZ : (r'.succAbove j : ℤ) = (j : ℤ) + 1 := by exact_mod_cast hsuc
    rw [hsucZ]
    have hgt : (r₀ : ℤ) + 1 < (j : ℤ) + 1 := by omega
    rw [h3 _ hgt i]
    simp

private lemma strictMono_split_interval {m : ℕ} (f : Fin (m + 1) → ℝ) (hf : StrictMono f)
    {x : ℝ} (hx0 : f 0 ≤ x) (hxm : x ≤ f ⟨m, Nat.lt_succ_self m⟩) (hxnot : x ∉ Set.range f) :
    ∃ k : Fin m, f k.castSucc < x ∧ x < f k.succ := by
  have hx0' : f 0 < x := lt_of_le_of_ne hx0 fun h => hxnot ⟨0, h⟩
  let S : Finset (Fin (m + 1)) := Finset.univ.filter (fun k => f k < x)
  have hS : S.Nonempty := ⟨0, by simp [S, hx0']⟩
  let k₀ := S.max' hS
  have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS
  have hk₀_lt : f k₀ < x := (Finset.mem_filter.mp hk₀_mem).2
  have hk₀_ne : (k₀ : ℕ) < m := by
    by_contra hm
    have hkm : k₀ = ⟨m, Nat.lt_succ_self m⟩ :=
      Fin.ext (Nat.eq_of_le_of_lt_succ (not_lt.mp hm) k₀.isLt)
    rw [hkm] at hk₀_lt
    exact lt_irrefl _ (hk₀_lt.trans_le hxm)
  refine ⟨⟨k₀, hk₀_ne⟩, hk₀_lt, ?_⟩
  let k₁ : Fin (m + 1) := ⟨(k₀ : ℕ) + 1, by omega⟩
  change x < f k₁
  by_contra hle
  have hk₁_lt : f k₁ < x := lt_of_le_of_ne (not_lt.mp hle) fun h => hxnot ⟨k₁, h⟩
  have hk₁_mem : k₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁_lt⟩
  have hle_max : k₁ ≤ k₀ := Finset.le_max' S k₁ hk₁_mem
  change (k₀ : ℕ) + 1 ≤ (k₀ : ℕ) at hle_max
  omega

lemma Grid.region_bounds (G : Grid) {u v : ℝ} (huv : (u, v) ∈ G.region) :
    G.xs 0 ≤ u ∧ u ≤ G.xs ⟨G.p, Nat.lt_succ_self G.p⟩ ∧
    G.ys 0 ≤ v ∧ v ≤ G.ys ⟨G.q, Nat.lt_succ_self G.q⟩ := by
  simp only [Grid.region, mem_iUnion] at huv
  rcases huv with ⟨i, j, _, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (G.hxs.monotone (Fin.zero_le _)).trans hu1
  · exact hu2.trans (G.hxs.monotone (Fin.le_last _))
  · exact (G.hys.monotone (Fin.zero_le _)).trans hv1
  · exact hv2.trans (G.hys.monotone (Fin.le_last _))

lemma Grid.insert_x_mem (G : Grid) {x : ℝ}
    (hx0 : G.xs 0 ≤ x) (hxp : x ≤ G.xs ⟨G.p, Nat.lt_succ_self G.p⟩) :
    ∃ G' : Grid, G'.region = G.region ∧ G'.Phi = G.Phi ∧ x ∈ Set.range G'.xs ∧
      Set.range G.xs ⊆ Set.range G'.xs := by
  by_cases hmem : x ∈ Set.range G.xs
  · exact ⟨G, rfl, rfl, hmem, subset_rfl⟩
  · obtain ⟨c₀, hc1, hc2⟩ := strictMono_split_interval G.xs G.hxs hx0 hxp hmem
    refine ⟨G.insertX c₀ x hc1 hc2, G.insertX_region c₀ x hc1 hc2,
      G.insertX_Phi c₀ x hc1 hc2, G.insertX_xs_mem c₀ x hc1 hc2, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact G.insertX_xs_preserve c₀ x hc1 hc2 k

lemma Grid.insert_y_mem (G : Grid) {y : ℝ}
    (hy0 : G.ys 0 ≤ y) (hyq : y ≤ G.ys ⟨G.q, Nat.lt_succ_self G.q⟩) :
    ∃ G' : Grid, G'.region = G.region ∧ G'.Phi = G.Phi ∧ y ∈ Set.range G'.ys ∧
      Set.range G.ys ⊆ Set.range G'.ys ∧ Set.range G.xs ⊆ Set.range G'.xs := by
  by_cases hmem : y ∈ Set.range G.ys
  · exact ⟨G, rfl, rfl, hmem, subset_rfl, subset_rfl⟩
  · obtain ⟨r₀, hr1, hr2⟩ := strictMono_split_interval G.ys G.hys hy0 hyq hmem
    refine ⟨G.insertY r₀ y hr1 hr2, G.insertY_region r₀ y hr1 hr2,
      G.insertY_Phi r₀ y hr1 hr2, G.insertY_ys_mem r₀ y hr1 hr2, ?_, subset_rfl⟩
    rintro _ ⟨k, rfl⟩
    exact G.insertY_ys_preserve r₀ y hr1 hr2 k

lemma Grid.alignRect (G : Grid) (R : Rectangle) (hR : R.region ⊆ G.region) :
    ∃ G' : Grid, G'.region = G.region ∧ G'.Phi = G.Phi ∧
      ∃ l r : Fin (G'.p + 1), ∃ b t : Fin (G'.q + 1),
        l < r ∧ b < t ∧
        G'.xs l = R.left ∧ G'.xs r = R.right ∧
        G'.ys b = R.bottom ∧ G'.ys t = R.top := by
  have hbl : (R.left, R.bottom) ∈ G.region := hR ⟨⟨le_rfl, R.horizontal.le⟩, ⟨le_rfl, R.vertical.le⟩⟩
  have htr : (R.right, R.top) ∈ G.region := hR ⟨⟨R.horizontal.le, le_rfl⟩, ⟨R.vertical.le, le_rfl⟩⟩
  obtain ⟨hx0, _, hy0, _⟩ := G.region_bounds hbl
  obtain ⟨_, hxp2, _, hyq2⟩ := G.region_bounds htr
  obtain ⟨G1, hr1, hp1, hl1, _⟩ := G.insert_x_mem hx0 (R.horizontal.le.trans hxp2)
  have hr_bounds1 : G1.xs 0 ≤ R.right ∧ R.right ≤ G1.xs ⟨G1.p, Nat.lt_succ_self G1.p⟩ := by
    have htr1 : (R.right, R.top) ∈ G1.region := hr1.symm ▸ htr
    have hb := G1.region_bounds htr1
    exact ⟨hb.1, hb.2.1⟩
  obtain ⟨G2, hr2, hp2, hr_mem2, hxs_sub12⟩ := G1.insert_x_mem hr_bounds1.1 hr_bounds1.2
  have hl2 : R.left ∈ Set.range G2.xs := hxs_sub12 hl1
  have hy_bounds2 : G2.ys 0 ≤ R.bottom ∧ R.top ≤ G2.ys ⟨G2.q, Nat.lt_succ_self G2.q⟩ := by
    have hbl2 : (R.left, R.bottom) ∈ G2.region := hr2.symm ▸ (hr1.symm ▸ hbl)
    have htr2 : (R.right, R.top) ∈ G2.region := hr2.symm ▸ (hr1.symm ▸ htr)
    exact ⟨(G2.region_bounds hbl2).2.2.1, (G2.region_bounds htr2).2.2.2⟩
  obtain ⟨G3, hr3, hp3, hb3, _, hxs3⟩ := G2.insert_y_mem hy_bounds2.1 (R.vertical.le.trans hy_bounds2.2)
  have ht_bounds3 : G3.ys 0 ≤ R.top ∧ R.top ≤ G3.ys ⟨G3.q, Nat.lt_succ_self G3.q⟩ := by
    have htr3 : (R.right, R.top) ∈ G3.region := hr3.symm ▸ (hr2.symm ▸ (hr1.symm ▸ htr))
    have hb := G3.region_bounds htr3
    exact ⟨hb.2.2.1, hb.2.2.2⟩
  obtain ⟨G4, hr4, hp4, ht_mem4, hys_sub34, hxs4⟩ := G3.insert_y_mem ht_bounds3.1 ht_bounds3.2
  have hb4 : R.bottom ∈ Set.range G4.ys := hys_sub34 hb3
  have hl4 : R.left ∈ Set.range G4.xs := hxs4 (hxs3 hl2)
  have hr4_mem : R.right ∈ Set.range G4.xs := hxs4 (hxs3 hr_mem2)
  rcases hl4 with ⟨l, hl_eq⟩
  rcases hr4_mem with ⟨r, hr_eq⟩
  rcases hb4 with ⟨b, hb_eq⟩
  rcases ht_mem4 with ⟨t, ht_eq⟩
  refine ⟨G4, hr4.trans (hr3.trans (hr2.trans hr1)), hp4.trans (hp3.trans (hp2.trans hp1)),
    l, r, b, t, ?_, ?_, hl_eq, hr_eq, hb_eq, ht_eq⟩
  · by_contra hle
    have hrx : G4.xs r ≤ G4.xs l := G4.hxs.monotone (not_lt.mp hle)
    linarith [R.horizontal]
  · by_contra hle
    have hty : G4.ys t ≤ G4.ys b := G4.hys.monotone (not_lt.mp hle)
    linarith [R.vertical]

end GridRefinement

section Carving

lemma Grid.occ_of_rect_subset (G : Grid) (R : Rectangle) (hR : R.region ⊆ G.region)
    {l r : Fin (G.p + 1)} {b t : Fin (G.q + 1)}
    (hxl : G.xs l = R.left) (hxr : G.xs r = R.right)
    (hyb : G.ys b = R.bottom) (hyt : G.ys t = R.top)
    {i : Fin G.p} {j : Fin G.q}
    (hil : (l : ℕ) ≤ i) (hir : (i : ℕ) < r) (hjb : (b : ℕ) ≤ j) (hjt : (j : ℕ) < t) :
    G.occ i j = true := by
  let mx : ℝ := (G.xs i.castSucc + G.xs i.succ) / 2
  let my : ℝ := (G.ys j.castSucc + G.ys j.succ) / 2
  have hx1 : G.xs i.castSucc < mx := by
    have := G.hxs (Fin.castSucc_lt_succ (i := i)); dsimp [mx]; linarith
  have hx2 : mx < G.xs i.succ := by
    have := G.hxs (Fin.castSucc_lt_succ (i := i)); dsimp [mx]; linarith
  have hy1 : G.ys j.castSucc < my := by
    have := G.hys (Fin.castSucc_lt_succ (i := j)); dsimp [my]; linarith
  have hy2 : my < G.ys j.succ := by
    have := G.hys (Fin.castSucc_lt_succ (i := j)); dsimp [my]; linarith
  have hmemR : (mx, my) ∈ R.region := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← hxl]; exact (G.hxs.monotone hil).trans hx1.le
    · rw [← hxr]; exact hx2.le.trans (G.hxs.monotone hir)
    · rw [← hyb]; exact (G.hys.monotone hjb).trans hy1.le
    · rw [← hyt]; exact hy2.le.trans (G.hys.monotone hjt)
  have hmemG := hR hmemR
  simp only [Grid.region, mem_iUnion] at hmemG
  rcases hmemG with ⟨i', j', hocc, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  have hii' : i = i' := by
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : G.xs i.succ ≤ G.xs i'.castSucc := G.hxs.monotone hlt
      linarith
    · have hle : G.xs i'.succ ≤ G.xs i.castSucc := G.hxs.monotone hgt
      linarith
  have hjj' : j = j' := by
    ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : G.ys j.succ ≤ G.ys j'.castSucc := G.hys.monotone hlt
      linarith
    · have hle : G.ys j'.succ ≤ G.ys j.castSucc := G.hys.monotone hgt
      linarith
  subst hii' hjj'
  exact hocc

/-- Carve the aligned rectangle `[l, r) × [b, t)` from `G`. -/
def Grid.carve (G : Grid) (l r b t : ℕ) : Grid where
  p := G.p
  q := G.q
  hp := G.hp
  hq := G.hq
  xs := G.xs
  ys := G.ys
  hxs := G.hxs
  hys := G.hys
  occ := fun i j => if l ≤ (i : ℕ) ∧ (i : ℕ) < r ∧ b ≤ (j : ℕ) ∧ (j : ℕ) < t then false else G.occ i j

lemma Grid.carve_region (G : Grid) (R : Rectangle)
    {l r : Fin (G.p + 1)} {b t : Fin (G.q + 1)}
    (hxl : G.xs l = R.left) (hxr : G.xs r = R.right)
    (hyb : G.ys b = R.bottom) (hyt : G.ys t = R.top) :
    (G.carve l r b t).region = closure (G.region \ R.region) := by
  let G' := G.carve l r b t
  change G'.region = closure (G.region \ R.region)
  apply Subset.antisymm
  · simp only [Grid.region, iUnion_subset_iff]
    intro i j hocc
    have hocc_pair : ¬ (l ≤ (i : ℕ) ∧ (i : ℕ) < r ∧ b ≤ (j : ℕ) ∧ (j : ℕ) < t) ∧ G.occ i j = true := by
      dsimp [G', Grid.carve] at hocc
      by_cases hrect : l ≤ (i : ℕ) ∧ (i : ℕ) < r ∧ b ≤ (j : ℕ) ∧ (j : ℕ) < t
      · simp [hrect] at hocc
      · simp [hrect] at hocc; exact ⟨hrect, hocc⟩
    rcases hocc_pair with ⟨hrect, hocc'⟩
    let U := Ioo (G.xs i.castSucc) (G.xs i.succ) ×ˢ Ioo (G.ys j.castSucc) (G.ys j.succ)
    have hU_sub : U ⊆ G.region \ R.region := by
      rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
      refine ⟨?_, ?_⟩
      · simp only [Grid.region, mem_iUnion]
        exact ⟨i, j, hocc', ⟨hu1.le, hu2.le⟩, ⟨hv1.le, hv2.le⟩⟩
      · rintro ⟨⟨hru1, hru2⟩, ⟨hrv1, hrv2⟩⟩
        rw [← hxl] at hru1; rw [← hxr] at hru2
        rw [← hyb] at hrv1; rw [← hyt] at hrv2
        have hi1 : (l : ℕ) ≤ i := by
          by_contra hlt
          have hle : G.xs i.succ ≤ G.xs l := G.hxs.monotone (by change (i : ℕ) + 1 ≤ l; omega)
          linarith
        have hi2 : (i : ℕ) < r := by
          by_contra hge
          have hle : G.xs r ≤ G.xs i.castSucc := G.hxs.monotone (by change (r : ℕ) ≤ i; omega)
          linarith
        have hj1 : (b : ℕ) ≤ j := by
          by_contra hlt
          have hle : G.ys j.succ ≤ G.ys b := G.hys.monotone (by change (j : ℕ) + 1 ≤ b; omega)
          linarith
        have hj2 : (j : ℕ) < t := by
          by_contra hge
          have hle : G.ys t ≤ G.ys j.castSucc := G.hys.monotone (by change (t : ℕ) ≤ j; omega)
          linarith
        exact hrect ⟨hi1, hi2, hj1, hj2⟩
    have hcl : closure U = G.cell i j := by
      change closure (Ioo (G.xs i.castSucc) (G.xs i.succ) ×ˢ Ioo (G.ys j.castSucc) (G.ys j.succ)) =
        Icc (G.xs i.castSucc) (G.xs i.succ) ×ˢ Icc (G.ys j.castSucc) (G.ys j.succ)
      rw [closure_prod_eq, closure_Ioo (G.hxs (Fin.castSucc_lt_succ (i := i))).ne,
        closure_Ioo (G.hys (Fin.castSucc_lt_succ (i := j))).ne]
    have hcell_eq : G'.cell i j = G.cell i j := rfl
    rw [hcell_eq, ← hcl]
    exact closure_mono hU_sub
  · refine G'.isClosed_region.closure_subset_iff.mpr ?_
    rintro ⟨u, v⟩ ⟨hmemG, hnmemR⟩
    simp only [Grid.region, mem_iUnion] at hmemG ⊢
    rcases hmemG with ⟨i, j, hocc, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    refine ⟨i, j, ?_, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    dsimp [G', Grid.carve]
    split_ifs with hrect
    · exfalso
      apply hnmemR
      rcases hrect with ⟨hi1, hi2, hj1, hj2⟩
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · rw [← hxl]; exact (G.hxs.monotone hi1).trans hu1
      · rw [← hxr]; exact hu2.trans (G.hxs.monotone hi2)
      · rw [← hyb]; exact (G.hys.monotone hj1).trans hv1
      · rw [← hyt]; exact hv2.trans (G.hys.monotone hj2)
    · exact hocc

private lemma Grid.interior_cell (G : Grid) (i : Fin G.p) (j : Fin G.q) (hocc : G.occ i j = true) :
    Ioo (G.xs i.castSucc) (G.xs i.succ) ×ˢ Ioo (G.ys j.castSucc) (G.ys j.succ) ⊆ interior G.region := by
  refine interior_maximal ?_ (isOpen_Ioo.prod isOpen_Ioo)
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  simp only [Grid.region, mem_iUnion]
  exact ⟨i, j, hocc, ⟨hu1.le, hu2.le⟩, ⟨hv1.le, hv2.le⟩⟩

private lemma Grid.interior_adjX (G : Grid) (i : Fin G.p) (hi : (i : ℕ) + 1 < G.p)
    (j : Fin G.q) (h1 : G.occ i j = true) (h2 : G.occ ⟨(i : ℕ) + 1, hi⟩ j = true) :
    Ioo (G.xs i.castSucc) (G.xs ⟨(i : ℕ) + 2, by omega⟩) ×ˢ
      Ioo (G.ys j.castSucc) (G.ys j.succ) ⊆ interior G.region := by
  refine interior_maximal ?_ (isOpen_Ioo.prod isOpen_Ioo)
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  simp only [Grid.region, mem_iUnion]
  by_cases hum : u ≤ G.xs i.succ
  · exact ⟨i, j, h1, ⟨hu1.le, hum⟩, ⟨hv1.le, hv2.le⟩⟩
  · exact ⟨⟨(i : ℕ) + 1, hi⟩, j, h2, ⟨le_of_not_ge hum, hu2.le⟩, ⟨hv1.le, hv2.le⟩⟩

private lemma Grid.interior_adjY (G : Grid) (i : Fin G.p)
    (j : Fin G.q) (hj : (j : ℕ) + 1 < G.q) (h1 : G.occ i j = true)
    (h2 : G.occ i ⟨(j : ℕ) + 1, hj⟩ = true) :
    Ioo (G.xs i.castSucc) (G.xs i.succ) ×ˢ
      Ioo (G.ys j.castSucc) (G.ys ⟨(j : ℕ) + 2, by omega⟩) ⊆ interior G.region := by
  refine interior_maximal ?_ (isOpen_Ioo.prod isOpen_Ioo)
  rintro ⟨u, v⟩ ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
  simp only [Grid.region, mem_iUnion]
  by_cases hvm : v ≤ G.ys j.succ
  · exact ⟨i, j, h1, ⟨hu1.le, hu2.le⟩, ⟨hv1.le, hvm⟩⟩
  · exact ⟨i, ⟨(j : ℕ) + 1, hj⟩, h2, ⟨hu1.le, hu2.le⟩, ⟨le_of_not_ge hvm, hv2.le⟩⟩

private lemma mem_segment_real {a b y : ℝ} (hy1 : min a b ≤ y) (hy2 : y ≤ max a b) :
    y ∈ segment ℝ a b := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab] at hy1
    rw [max_eq_right hab] at hy2
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have : y = a := le_antisymm hy2 hy1; subst this; exact left_mem_segment ℝ _ _
    · rw [segment_eq_image]
      refine ⟨(y - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hab),
        (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hy2 _)⟩, ?_⟩
      have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
      dsimp; field_simp; ring
  · rw [min_eq_right hba] at hy1
    rw [max_eq_left hba] at hy2
    rw [segment_symm]
    rcases eq_or_lt_of_le hba with rfl | hlt
    · have : y = b := le_antisymm hy2 hy1; subst this; exact left_mem_segment ℝ _ _
    · rw [segment_eq_image]
      refine ⟨(y - b) / (a - b), ⟨div_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hba),
        (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hy2 _)⟩, ?_⟩
      have hne : a - b ≠ 0 := sub_ne_zero.mpr hlt.ne'
      dsimp; field_simp; ring

lemma Grid.adj_combinatorial (G : Grid) (R : Rectangle) (hR : R.region ⊆ G.region)
    (hadj : AdjacentToBoundary R G.region)
    {l r : Fin (G.p + 1)} {b t : Fin (G.q + 1)}
    (hlr : l < r) (hbt : b < t)
    (hxl : G.xs l = R.left) (hxr : G.xs r = R.right)
    (hyb : G.ys b = R.bottom) (hyt : G.ys t = R.top) :
    (∃ i : ℤ, (l : ℤ) ≤ i ∧ i < r ∧ G.at i ((b : ℤ) - 1) = false) ∨
    (∃ i : ℤ, (l : ℤ) ≤ i ∧ i < r ∧ G.at i t = false) ∨
    (∃ j : ℤ, (b : ℤ) ≤ j ∧ j < t ∧ G.at ((l : ℤ) - 1) j = false) ∨
    (∃ j : ℤ, (b : ℤ) ≤ j ∧ j < t ∧ G.at r j = false) := by
  rcases hadj with ⟨p1, p2, hpne, haxis, hseg⟩
  have hsubR : segment ℝ p1 p2 ⊆ R.region := hseg.trans inter_subset_right
  have hsubF : segment ℝ p1 p2 ⊆ frontier G.region := hseg.trans inter_subset_left
  have hp1R : p1 ∈ R.region := hsubR (left_mem_segment ℝ p1 p2)
  have hp2R : p2 ∈ R.region := hsubR (right_mem_segment ℝ p1 p2)
  have hnotInt : ∀ p ∈ segment ℝ p1 p2, p ∉ interior G.region := by
    intro p hp hpin
    have hfp := hsubF hp
    rw [G.isClosed_region.frontier_eq] at hfp
    exact hfp.2 hpin
  rcases haxis with hx_eq | hy_eq
  · have hy_ne : p1.2 ≠ p2.2 := fun h => hpne (Prod.ext hx_eq h)
    let ylo := min p1.2 p2.2
    let yhi := max p1.2 p2.2
    have hylohi : ylo < yhi := min_lt_max.mpr hy_ne
    have hInf : (Ioo ylo yhi \ Set.range G.ys).Infinite :=
      Ioo_infinite hylohi |>.sdiff (Set.finite_range G.ys)
    obtain ⟨y₀, hy₀_ioo, hy₀_not⟩ := hInf.nonempty
    have hy₀_mem : (p1.1, y₀) ∈ segment ℝ p1 p2 := by
      have hy_seg : y₀ ∈ segment ℝ p1.2 p2.2 :=
        mem_segment_real hy₀_ioo.1.le hy₀_ioo.2.le
      rw [segment_eq_image] at hy_seg ⊢
      rcases hy_seg with ⟨θ, hθ, hθeq⟩
      refine ⟨θ, hθ, Prod.ext ?_ hθeq⟩
      dsimp; rw [← hx_eq]; ring
    have hy₀_bt : G.ys b < y₀ ∧ y₀ < G.ys t := by
      have hb1 : G.ys b ≤ ylo := by rw [hyb]; exact le_min hp1R.2.1 hp2R.2.1
      have ht1 : yhi ≤ G.ys t := by rw [hyt]; exact max_le hp1R.2.2 hp2R.2.2
      exact ⟨hb1.trans_lt hy₀_ioo.1, hy₀_ioo.2.trans_le ht1⟩
    have hy₀_bounds : G.ys 0 ≤ y₀ ∧ y₀ ≤ G.ys ⟨G.q, Nat.lt_succ_self G.q⟩ :=
      ⟨(G.hys.monotone (Fin.zero_le _)).trans hy₀_bt.1.le,
        hy₀_bt.2.le.trans (G.hys.monotone (Fin.le_last _))⟩
    obtain ⟨j, hj1, hj2⟩ := strictMono_split_interval G.ys G.hys hy₀_bounds.1 hy₀_bounds.2 hy₀_not
    have hjb : (b : ℕ) ≤ j := by
      by_contra hlt
      have : G.ys j.succ ≤ G.ys b := G.hys.monotone (by change (j : ℕ) + 1 ≤ b; omega)
      linarith
    have hjt : (j : ℕ) < t := by
      by_contra hge
      have : G.ys t ≤ G.ys j.castSucc := G.hys.monotone (by change (t : ℕ) ≤ j; omega)
      linarith
    have hcx_bounds : G.xs l ≤ p1.1 ∧ p1.1 ≤ G.xs r := by
      rw [hxl, hxr]; exact hp1R.1
    by_cases hcl : p1.1 = G.xs l
    · right; right; left
      refine ⟨j, by exact_mod_cast hjb, by exact_mod_cast hjt, ?_⟩
      by_cases hl0 : (l : ℕ) = 0
      · exact G.at_of_out (by omega)
      · have hl1_lt : (l : ℕ) - 1 < G.p := by omega
        let i1 : Fin G.p := ⟨(l : ℕ) - 1, hl1_lt⟩
        have hl_lt_p : (l : ℕ) < G.p := lt_of_lt_of_le hlr (Nat.le_of_lt_succ r.isLt)
        let i2 : Fin G.p := ⟨l, hl_lt_p⟩
        have hi2_occ : G.occ i2 j = true :=
          G.occ_of_rect_subset R hR hxl hxr hyb hyt le_rfl hlr hjb hjt
        by_cases hocc1 : G.occ i1 j = true
        · exfalso
          apply hnotInt (p1.1, y₀) hy₀_mem
          have hi1_lt : (i1 : ℕ) + 1 < G.p := by dsimp [i1]; omega
          have hi1_eq : (⟨(i1 : ℕ) + 1, hi1_lt⟩ : Fin G.p) = i2 := Fin.ext (by dsimp [i1, i2]; omega)
          have hsub := G.interior_adjX i1 hi1_lt j hocc1 (hi1_eq ▸ hi2_occ)
          refine hsub ⟨⟨?_, ?_⟩, ⟨hj1, hj2⟩⟩
          · rw [hcl]; exact G.hxs (Fin.mk_lt_mk.mpr (by dsimp [i1]; omega))
          · rw [hcl]; exact G.hxs (Fin.mk_lt_mk.mpr (by dsimp [i1]; omega))
        · have hfalse : G.occ i1 j = false := Bool.eq_false_iff.mpr hocc1
          have h1 : 0 ≤ (l : ℤ) - 1 ∧ (l : ℤ) - 1 < G.p ∧ 0 ≤ (j : ℤ) ∧ (j : ℤ) < G.q := by omega
          simp only [Grid.at, h1, ↓reduceDIte]
          exact (congrArg (fun a => G.occ a ⟨(j : ℤ).toNat, by omega⟩)
            (Fin.ext (by dsimp [i1]; omega))).trans
            ((congrArg (fun b => G.occ i1 b) (Fin.ext (by simp))).trans hfalse)
    · by_cases hcr : p1.1 = G.xs r
      · right; right; right
        refine ⟨j, by exact_mod_cast hjb, by exact_mod_cast hjt, ?_⟩
        by_cases hrp : (r : ℕ) = G.p
        · exact G.at_of_out (by omega)
        · have hrp_lt : (r : ℕ) < G.p := lt_of_le_of_ne (Nat.le_of_lt_succ r.isLt) hrp
          have hr1_lt : (r : ℕ) - 1 < G.p := by omega
          let i1 : Fin G.p := ⟨(r : ℕ) - 1, hr1_lt⟩
          let i2 : Fin G.p := ⟨r, hrp_lt⟩
          have hi1_occ : G.occ i1 j = true :=
            G.occ_of_rect_subset R hR hxl hxr hyb hyt (by dsimp [i1]; omega)
              (by dsimp [i1]; omega) hjb hjt
          by_cases hocc2 : G.occ i2 j = true
          · exfalso
            apply hnotInt (p1.1, y₀) hy₀_mem
            have hi1_lt : (i1 : ℕ) + 1 < G.p := by dsimp [i1]; omega
            have hi1_eq : (⟨(i1 : ℕ) + 1, hi1_lt⟩ : Fin G.p) = i2 := Fin.ext (by dsimp [i1, i2]; omega)
            have hsub := G.interior_adjX i1 hi1_lt j hi1_occ (hi1_eq ▸ hocc2)
            refine hsub ⟨⟨?_, ?_⟩, ⟨hj1, hj2⟩⟩
            · rw [hcr]; exact G.hxs (Fin.mk_lt_mk.mpr (by dsimp [i1]; omega))
            · rw [hcr]; exact G.hxs (Fin.mk_lt_mk.mpr (by dsimp [i1]; omega))
          · have hfalse : G.occ i2 j = false := Bool.eq_false_iff.mpr hocc2
            have h1 : 0 ≤ (r : ℤ) ∧ (r : ℤ) < G.p ∧ 0 ≤ (j : ℤ) ∧ (j : ℤ) < G.q := by omega
            have hat_eq : G.at r j = G.occ i2 j := by
              rw [Grid.at, dif_pos h1]
              exact congrArg (fun a => G.occ a j) (Fin.ext (by dsimp [i2]))
            exact hat_eq.trans hfalse
      · exfalso
        apply hnotInt (p1.1, y₀) hy₀_mem
        by_cases hxnot : p1.1 ∈ Set.range G.xs
        · rcases hxnot with ⟨k, hk⟩
          have hlk : (l : ℕ) < k := by
            by_contra hge
            have hle : G.xs k ≤ G.xs l := G.hxs.monotone (not_lt.mp hge)
            exact hcl (le_antisymm (hk ▸ hle) hcx_bounds.1)
          have hkr : (k : ℕ) < r := by
            by_contra hge
            have hle : G.xs r ≤ G.xs k := G.hxs.monotone (not_lt.mp hge)
            exact hcr (le_antisymm hcx_bounds.2 (hk ▸ hle))
          have hk1_lt : (k : ℕ) - 1 < G.p := by omega
          let i1 : Fin G.p := ⟨(k : ℕ) - 1, hk1_lt⟩
          have hk_lt_p : (k : ℕ) < G.p := lt_of_lt_of_le hkr (Nat.le_of_lt_succ r.isLt)
          let i2 : Fin G.p := ⟨k, hk_lt_p⟩
          have hi1_occ : G.occ i1 j = true :=
            G.occ_of_rect_subset R hR hxl hxr hyb hyt (by dsimp [i1]; omega)
              (by dsimp [i1]; omega) hjb hjt
          have hi2_occ : G.occ i2 j = true :=
            G.occ_of_rect_subset R hR hxl hxr hyb hyt (by dsimp [i2]; omega) hkr hjb hjt
          have hi1_lt : (i1 : ℕ) + 1 < G.p := by dsimp [i1]; omega
          have hi1_eq : (⟨(i1 : ℕ) + 1, hi1_lt⟩ : Fin G.p) = i2 := Fin.ext (by dsimp [i1, i2]; omega)
          have hsub := G.interior_adjX i1 hi1_lt j hi1_occ (hi1_eq ▸ hi2_occ)
          refine hsub ⟨⟨?_, ?_⟩, ⟨hj1, hj2⟩⟩
          · rw [← hk]; exact G.hxs (Fin.mk_lt_mk.mpr (by dsimp [i1]; omega))
          · rw [← hk]; exact G.hxs (Fin.mk_lt_mk.mpr (by dsimp [i1]; omega))
        · have hx_bds : G.xs 0 ≤ p1.1 ∧ p1.1 ≤ G.xs ⟨G.p, Nat.lt_succ_self G.p⟩ :=
            ⟨(G.hxs.monotone (Fin.zero_le _)).trans hcx_bounds.1,
              hcx_bounds.2.trans (G.hxs.monotone (Fin.le_last _))⟩
          obtain ⟨i, hi1, hi2⟩ := strictMono_split_interval G.xs G.hxs hx_bds.1 hx_bds.2 hxnot
          have hil : (l : ℕ) ≤ i := by
            by_contra hlt
            have : G.xs i.succ ≤ G.xs l := G.hxs.monotone (by change (i : ℕ) + 1 ≤ l; omega)
            linarith
          have hir : (i : ℕ) < r := by
            by_contra hge
            have : G.xs r ≤ G.xs i.castSucc := G.hxs.monotone (by change (r : ℕ) ≤ i; omega)
            linarith
          have hocc := G.occ_of_rect_subset R hR hxl hxr hyb hyt hil hir hjb hjt
          exact G.interior_cell i j hocc ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩
  · have hx_ne : p1.1 ≠ p2.1 := fun h => hpne (Prod.ext h hy_eq)
    let xlo := min p1.1 p2.1
    let xhi := max p1.1 p2.1
    have hxlohi : xlo < xhi := min_lt_max.mpr hx_ne
    have hInf : (Ioo xlo xhi \ Set.range G.xs).Infinite :=
      Ioo_infinite hxlohi |>.sdiff (Set.finite_range G.xs)
    obtain ⟨x₀, hx₀_ioo, hx₀_not⟩ := hInf.nonempty
    have hx₀_mem : (x₀, p1.2) ∈ segment ℝ p1 p2 := by
      have hx_seg : x₀ ∈ segment ℝ p1.1 p2.1 :=
        mem_segment_real hx₀_ioo.1.le hx₀_ioo.2.le
      rw [segment_eq_image] at hx_seg ⊢
      rcases hx_seg with ⟨θ, hθ, hθeq⟩
      refine ⟨θ, hθ, Prod.ext hθeq ?_⟩
      dsimp; rw [← hy_eq]; ring
    have hx₀_lr : G.xs l < x₀ ∧ x₀ < G.xs r := by
      have hl1 : G.xs l ≤ xlo := by rw [hxl]; exact le_min hp1R.1.1 hp2R.1.1
      have hr1 : xhi ≤ G.xs r := by rw [hxr]; exact max_le hp1R.1.2 hp2R.1.2
      exact ⟨hl1.trans_lt hx₀_ioo.1, hx₀_ioo.2.trans_le hr1⟩
    have hx₀_bounds : G.xs 0 ≤ x₀ ∧ x₀ ≤ G.xs ⟨G.p, Nat.lt_succ_self G.p⟩ :=
      ⟨(G.hxs.monotone (Fin.zero_le _)).trans hx₀_lr.1.le,
        hx₀_lr.2.le.trans (G.hxs.monotone (Fin.le_last _))⟩
    obtain ⟨i, hi1, hi2⟩ := strictMono_split_interval G.xs G.hxs hx₀_bounds.1 hx₀_bounds.2 hx₀_not
    have hil : (l : ℕ) ≤ i := by
      by_contra hlt
      have : G.xs i.succ ≤ G.xs l := G.hxs.monotone (by change (i : ℕ) + 1 ≤ l; omega)
      linarith
    have hir : (i : ℕ) < r := by
      by_contra hge
      have : G.xs r ≤ G.xs i.castSucc := G.hxs.monotone (by change (r : ℕ) ≤ i; omega)
      linarith
    have hcy_bounds : G.ys b ≤ p1.2 ∧ p1.2 ≤ G.ys t := by
      rw [hyb, hyt]; exact hp1R.2
    by_cases hcb : p1.2 = G.ys b
    · left
      refine ⟨i, by exact_mod_cast hil, by exact_mod_cast hir, ?_⟩
      by_cases hb0 : (b : ℕ) = 0
      · exact G.at_of_out (by omega)
      · have hb1_lt : (b : ℕ) - 1 < G.q := by omega
        let j1 : Fin G.q := ⟨(b : ℕ) - 1, hb1_lt⟩
        have hb_lt_q : (b : ℕ) < G.q := lt_of_lt_of_le hbt (Nat.le_of_lt_succ t.isLt)
        let j2 : Fin G.q := ⟨b, hb_lt_q⟩
        have hj2_occ : G.occ i j2 = true :=
          G.occ_of_rect_subset R hR hxl hxr hyb hyt hil hir le_rfl hbt
        by_cases hocc1 : G.occ i j1 = true
        · exfalso
          apply hnotInt (x₀, p1.2) hx₀_mem
          have hj1_lt : (j1 : ℕ) + 1 < G.q := by dsimp [j1]; omega
          have hj1_eq : (⟨(j1 : ℕ) + 1, hj1_lt⟩ : Fin G.q) = j2 := Fin.ext (by dsimp [j1, j2]; omega)
          have hsub := G.interior_adjY i j1 hj1_lt hocc1 (hj1_eq ▸ hj2_occ)
          refine hsub ⟨⟨hi1, hi2⟩, ⟨?_, ?_⟩⟩
          · rw [hcb]; exact G.hys (Fin.mk_lt_mk.mpr (by dsimp [j1]; omega))
          · rw [hcb]; exact G.hys (Fin.mk_lt_mk.mpr (by dsimp [j1]; omega))
        · have hfalse : G.occ i j1 = false := Bool.eq_false_iff.mpr hocc1
          have h1 : 0 ≤ (i : ℤ) ∧ (i : ℤ) < G.p ∧ 0 ≤ (b : ℤ) - 1 ∧ (b : ℤ) - 1 < G.q := by omega
          have hat_eq : G.at i ((b : ℤ) - 1) = G.occ i j1 := by
            simp only [Grid.at, h1, ↓reduceDIte]
            exact congrArg (G.occ i) (Fin.ext (by dsimp [j1]; omega))
          exact hat_eq.trans hfalse
    · by_cases hct : p1.2 = G.ys t
      · right; left
        refine ⟨i, by exact_mod_cast hil, by exact_mod_cast hir, ?_⟩
        by_cases htq : (t : ℕ) = G.q
        · exact G.at_of_out (by omega)
        · have htq_lt : (t : ℕ) < G.q := lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt) htq
          have ht1_lt : (t : ℕ) - 1 < G.q := by omega
          let j1 : Fin G.q := ⟨(t : ℕ) - 1, ht1_lt⟩
          let j2 : Fin G.q := ⟨t, htq_lt⟩
          have hj1_occ : G.occ i j1 = true :=
            G.occ_of_rect_subset R hR hxl hxr hyb hyt hil hir (by dsimp [j1]; omega)
              (by dsimp [j1]; omega)
          by_cases hocc2 : G.occ i j2 = true
          · exfalso
            apply hnotInt (x₀, p1.2) hx₀_mem
            have hj1_lt : (j1 : ℕ) + 1 < G.q := by dsimp [j1]; omega
            have hj1_eq : (⟨(j1 : ℕ) + 1, hj1_lt⟩ : Fin G.q) = j2 := Fin.ext (by dsimp [j1, j2]; omega)
            have hsub := G.interior_adjY i j1 hj1_lt hj1_occ (hj1_eq ▸ hocc2)
            refine hsub ⟨⟨hi1, hi2⟩, ⟨?_, ?_⟩⟩
            · rw [hct]; exact G.hys (Fin.mk_lt_mk.mpr (by dsimp [j1]; omega))
            · rw [hct]; exact G.hys (Fin.mk_lt_mk.mpr (by dsimp [j1]; omega))
          · have hfalse : G.occ i j2 = false := Bool.eq_false_iff.mpr hocc2
            have h1 : 0 ≤ (i : ℤ) ∧ (i : ℤ) < G.p ∧ 0 ≤ (t : ℤ) ∧ (t : ℤ) < G.q := by omega
            have hat_eq : G.at i t = G.occ i j2 := by
              rw [Grid.at, dif_pos h1]
              exact congrArg (G.occ i) (Fin.ext (by dsimp [j2]))
            exact hat_eq.trans hfalse
      · exfalso
        apply hnotInt (x₀, p1.2) hx₀_mem
        by_cases hynot : p1.2 ∈ Set.range G.ys
        · rcases hynot with ⟨k, hk⟩
          have hbk : (b : ℕ) < k := by
            by_contra hge
            have hle : G.ys k ≤ G.ys b := G.hys.monotone (not_lt.mp hge)
            exact hcb (le_antisymm (hk ▸ hle) hcy_bounds.1)
          have hkt : (k : ℕ) < t := by
            by_contra hge
            have hle : G.ys t ≤ G.ys k := G.hys.monotone (not_lt.mp hge)
            exact hct (le_antisymm hcy_bounds.2 (hk ▸ hle))
          have hk1_lt : (k : ℕ) - 1 < G.q := by omega
          let j1 : Fin G.q := ⟨(k : ℕ) - 1, hk1_lt⟩
          have hk_lt_q : (k : ℕ) < G.q := lt_of_lt_of_le hkt (Nat.le_of_lt_succ t.isLt)
          let j2 : Fin G.q := ⟨k, hk_lt_q⟩
          have hj1_occ : G.occ i j1 = true :=
            G.occ_of_rect_subset R hR hxl hxr hyb hyt hil hir (by dsimp [j1]; omega)
              (by dsimp [j1]; omega)
          have hj2_occ : G.occ i j2 = true :=
            G.occ_of_rect_subset R hR hxl hxr hyb hyt hil hir (by dsimp [j2]; omega) hkt
          have hj1_lt : (j1 : ℕ) + 1 < G.q := by dsimp [j1]; omega
          have hj1_eq : (⟨(j1 : ℕ) + 1, hj1_lt⟩ : Fin G.q) = j2 := Fin.ext (by dsimp [j1, j2]; omega)
          have hsub := G.interior_adjY i j1 hj1_lt hj1_occ (hj1_eq ▸ hj2_occ)
          refine hsub ⟨⟨hi1, hi2⟩, ⟨?_, ?_⟩⟩
          · rw [← hk]; exact G.hys (Fin.mk_lt_mk.mpr (by dsimp [j1]; omega))
          · rw [← hk]; exact G.hys (Fin.mk_lt_mk.mpr (by dsimp [j1]; omega))
        · have hy_bds : G.ys 0 ≤ p1.2 ∧ p1.2 ≤ G.ys ⟨G.q, Nat.lt_succ_self G.q⟩ :=
            ⟨(G.hys.monotone (Fin.zero_le _)).trans hcy_bounds.1,
              hcy_bounds.2.trans (G.hys.monotone (Fin.le_last _))⟩
          obtain ⟨j, hj1, hj2⟩ := strictMono_split_interval G.ys G.hys hy_bds.1 hy_bds.2 hynot
          have hjb : (b : ℕ) ≤ j := by
            by_contra hlt
            have : G.ys j.succ ≤ G.ys b := G.hys.monotone (by change (j : ℕ) + 1 ≤ b; omega)
            linarith
          have hjt : (j : ℕ) < t := by
            by_contra hge
            have : G.ys t ≤ G.ys j.castSucc := G.hys.monotone (by change (t : ℕ) ≤ j; omega)
            linarith
          have hocc := G.occ_of_rect_subset R hR hxl hxr hyb hyt hil hir hjb hjt
          exact G.interior_cell i j hocc ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩

lemma Grid.carve_at (G : Grid) (l r b t : ℕ) (i j : ℤ) :
    (G.carve l r b t).at i j =
      if (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t then false else G.at i j := by
  by_cases hbounds : 0 ≤ i ∧ i < G.p ∧ 0 ≤ j ∧ j < G.q
  · dsimp [Grid.at, Grid.carve]
    rw [dif_pos hbounds, dif_pos hbounds]
    by_cases hrect : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t
    · have hrectN : l ≤ i.toNat ∧ i.toNat < r ∧ b ≤ j.toNat ∧ j.toNat < t := by omega
      rw [if_pos hrect, if_pos hrectN]
    · have hrectN : ¬ (l ≤ i.toNat ∧ i.toNat < r ∧ b ≤ j.toNat ∧ j.toNat < t) := by omega
      rw [if_neg hrect, if_neg hrectN]
  · dsimp [Grid.at, Grid.carve]
    rw [dif_neg hbounds, dif_neg hbounds, ite_self]

private def feat2x2 (a00 a01 a10 a11 : Bool) : ℕ :=
  let up1 := a11 && !a10
  let up0 := a01 && !a00
  (if up1 && !up0 then 1 else 0) +
  (if a11 && !a01 && a10 && a00 then 1 else 0) +
  (if a01 && !a11 && a00 && a10 then 1 else 0)

private lemma feat2x2_interior :
    feat2x2 false false false false ≤ feat2x2 true true true true := by
  unfold feat2x2; decide

private lemma feat2x2_top (b01 b11 : Bool) :
    feat2x2 false b01 false b11 ≤ feat2x2 true b01 true b11 := by
  cases b01 <;> cases b11 <;> unfold feat2x2 <;> decide

private lemma feat2x2_bottom (b00 b10 : Bool) :
    feat2x2 b00 false b10 false ≤ feat2x2 b00 true b10 true := by
  cases b00 <;> cases b10 <;> unfold feat2x2 <;> decide

private lemma feat2x2_right (b10 b11 : Bool) :
    feat2x2 false false b10 b11 ≤ feat2x2 true true b10 b11 := by
  cases b10 <;> cases b11 <;> unfold feat2x2 <;> decide

private lemma feat2x2_left (b00 b01 : Bool) :
    feat2x2 b00 b01 false false ≤ feat2x2 b00 b01 true true := by
  cases b00 <;> cases b01 <;> unfold feat2x2 <;> decide

private lemma feat2x2_tr (b01 b10 b11 : Bool) :
    feat2x2 false b01 b10 b11 ≤ feat2x2 true b01 b10 b11 := by
  cases b01 <;> cases b10 <;> cases b11 <;> unfold feat2x2 <;> decide

private lemma feat2x2_br (b00 b10 b11 : Bool) :
    feat2x2 b00 false b10 b11 ≤ feat2x2 b00 true b10 b11 + 1 := by
  cases b00 <;> cases b10 <;> cases b11 <;> unfold feat2x2 <;> decide

private lemma feat2x2_tl (b00 b01 b11 : Bool) :
    feat2x2 b00 b01 false b11 ≤ feat2x2 b00 b01 true b11 + 1 := by
  cases b00 <;> cases b01 <;> cases b11 <;> unfold feat2x2 <;> decide

private lemma feat2x2_bl (b00 b01 b10 : Bool) :
    feat2x2 b00 b01 b10 false ≤ feat2x2 b00 b01 b10 true + 1 := by
  cases b00 <;> cases b01 <;> cases b10 <;> unfold feat2x2 <;> decide

private lemma feat2x2_adjB_corner (b00 b01 : Bool) :
    feat2x2 b00 b01 false false + 1 ≤ feat2x2 b00 b01 false true + 1 := by
  cases b00 <;> cases b01 <;> unfold feat2x2 <;> decide

private lemma feat2x2_adjB_edge :
    feat2x2 false false false false + 1 ≤ feat2x2 true true false true := by
  unfold feat2x2; decide

private lemma feat2x2_adjT_corner (b00 b01 : Bool) :
    feat2x2 b00 b01 false false + 1 ≤ feat2x2 b00 b01 true false + 1 := by
  cases b00 <;> cases b01 <;> unfold feat2x2 <;> decide

private lemma feat2x2_adjT_edge :
    feat2x2 false true false false + 1 ≤ feat2x2 true true true false := by
  unfold feat2x2; decide

private lemma feat2x2_adjL_corner (b00 b10 : Bool) :
    feat2x2 b00 false b10 false + 1 ≤ feat2x2 b00 false b10 true + 1 := by
  cases b00 <;> cases b10 <;> unfold feat2x2 <;> decide

private lemma feat2x2_adjL_edge :
    feat2x2 true false false false + 1 ≤ feat2x2 true false true true := by
  unfold feat2x2; decide

private lemma feat2x2_adjR_corner (b00 b10 : Bool) :
    feat2x2 b00 false b10 false + 1 ≤ feat2x2 b00 true b10 false + 1 := by
  cases b00 <;> cases b10 <;> unfold feat2x2 <;> decide

private lemma feat2x2_adjR_edge :
    feat2x2 true true false false + 1 ≤ feat2x2 true true true false := by
  unfold feat2x2; decide

private lemma Grid.feat_eq_feat2x2 (G : Grid) (i j : ℤ) :
    G.feat i j = feat2x2 (G.at (i - 1) (j - 1)) (G.at (i - 1) j) (G.at i (j - 1)) (G.at i j) := by
  simp [Grid.feat, feat2x2, Grid.isU, Grid.isL, Grid.isR, Grid.up]

lemma Grid.phi_carve_le (G : Grid) (l r b t : ℕ)
    (hlr : l < r) (hrp : r ≤ G.p) (hbt : b < t) (htq : t ≤ G.q)
    (hocc : ∀ i j : ℤ, (l : ℤ) ≤ i → i < r → (b : ℤ) ≤ j → j < t → G.at i j = true)
    (hadj :
      (∃ i : ℤ, (l : ℤ) ≤ i ∧ i < r ∧ G.at i ((b : ℤ) - 1) = false) ∨
      (∃ i : ℤ, (l : ℤ) ≤ i ∧ i < r ∧ G.at i t = false) ∨
      (∃ j : ℤ, (b : ℤ) ≤ j ∧ j < t ∧ G.at ((l : ℤ) - 1) j = false) ∨
      (∃ j : ℤ, (b : ℤ) ≤ j ∧ j < t ∧ G.at r j = false)) :
    (G.carve l r b t).Phi ≤ G.Phi + 2 := by
  let G' := G.carve l r b t
  change G'.Phi ≤ G.Phi + 2
  let bonus : Fin G.p × Fin G.q → ℕ := fun ⟨i, j⟩ =>
    (if i.1 = l ∧ j.1 = b then 1 else 0) +
    (if i.1 = r ∧ j.1 = b then 1 else 0) +
    (if i.1 = l ∧ j.1 = t then 1 else 0)
  have hpoint : ∀ x : Fin G.p × Fin G.q,
      G'.feat x.1 x.2 ≤ G.feat x.1 x.2 + bonus x := by
    rintro ⟨iFin, jFin⟩
    let i : ℤ := iFin
    let j : ℤ := jFin
    change G'.feat i j ≤ G.feat i j + bonus (iFin, jFin)
    rw [G'.feat_eq_feat2x2, G.feat_eq_feat2x2]
    rw [G.carve_at, G.carve_at, G.carve_at, G.carve_at]
    by_cases hbox : (l : ℤ) ≤ i ∧ i ≤ r ∧ (b : ℤ) ≤ j ∧ j ≤ t
    · rcases hbox with ⟨hil, hir, hjb, hjt⟩
      rcases lt_or_eq_of_le hil with hil_lt | hil_eq <;>
        rcases lt_or_eq_of_le hir with hir_lt | hir_eq <;>
        rcases lt_or_eq_of_le hjb with hjb_lt | hjb_eq <;>
        rcases lt_or_eq_of_le hjt with hjt_lt | hjt_eq
      · -- strict interior (l < i < r, b < j < t)
        have h1 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h2 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        have h3 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h4 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        rw [if_pos h1, if_pos h2, if_pos h3, if_pos h4,
          hocc _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
          hocc _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
          hocc _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2,
          hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2]
        exact feat2x2_interior.trans (Nat.le_add_right _ _)
      · -- top edge (l < i < r, j = t)
        have h1 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h2 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        have h3 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h4 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        rw [if_pos h1, if_neg h2, if_pos h3, if_neg h4,
          hocc _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
          hocc _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2]
        exact (feat2x2_top _ _).trans (Nat.le_add_right _ _)
      · -- bottom edge (l < i < r, j = b)
        have h1 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h2 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        have h3 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h4 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        rw [if_neg h1, if_pos h2, if_neg h3, if_pos h4,
          hocc _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2,
          hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2]
        exact (feat2x2_bottom _ _).trans (Nat.le_add_right _ _)
      · exfalso; omega
      · -- right edge (i = r, b < j < t)
        have h1 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h2 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        have h3 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h4 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        rw [if_pos h1, if_pos h2, if_neg h3, if_neg h4,
          hocc _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2,
          hocc _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
        exact (feat2x2_right _ _).trans (Nat.le_add_right _ _)
      · -- top-right corner (i = r, j = t)
        have h1 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h2 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        have h3 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h4 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        rw [if_pos h1, if_neg h2, if_neg h3, if_neg h4,
          hocc _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2]
        exact (feat2x2_tr _ _ _).trans (Nat.le_add_right _ _)
      · -- bottom-right corner (i = r, j = b)
        have h1 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h2 : (l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        have h3 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h4 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4,
          hocc _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2]
        have hi1 : iFin.1 = r := Nat.cast_inj.mp (by dsimp [i] at hir_eq; exact hir_eq)
        have hj1 : jFin.1 = b := Nat.cast_inj.mp (by dsimp [j] at hjb_eq; exact hjb_eq.symm)
        have hb : bonus (iFin, jFin) = 1 := by simp only [bonus, hi1, hj1, hlr.ne, hbt.ne, hlr.ne.symm, hbt.ne.symm]; decide
        rw [hb]
        exact feat2x2_br _ _ _
      · exfalso; omega
      · -- left edge (i = l, b < j < t)
        have h1 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h2 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        have h3 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h4 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        rw [if_neg h1, if_neg h2, if_pos h3, if_pos h4,
          hocc _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2,
          hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2]
        exact (feat2x2_left _ _).trans (Nat.le_add_right _ _)
      · -- top-left corner (i = l, j = t)
        have h1 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h2 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        have h3 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t := by omega
        have h4 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4,
          hocc _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2]
        have hi1 : iFin.1 = l := Nat.cast_inj.mp (by dsimp [i] at hil_eq; exact hil_eq.symm)
        have hj1 : jFin.1 = t := Nat.cast_inj.mp (by dsimp [j] at hjt_eq; exact hjt_eq)
        have hb : bonus (iFin, jFin) = 1 := by simp only [bonus, hi1, hj1, hlr.ne, hbt.ne, hlr.ne.symm, hbt.ne.symm]; decide
        rw [hb]
        exact feat2x2_tl _ _ _
      · -- bottom-left corner (i = l, j = b)
        have h1 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h2 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
        have h3 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
        have h4 : (l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t := by omega
        rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4,
          hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2]
        have hi1 : iFin.1 = l := Nat.cast_inj.mp (by dsimp [i] at hil_eq; exact hil_eq.symm)
        have hj1 : jFin.1 = b := Nat.cast_inj.mp (by dsimp [j] at hjb_eq; exact hjb_eq.symm)
        have hb : bonus (iFin, jFin) = 1 := by simp only [bonus, hi1, hj1, hlr.ne, hbt.ne, hlr.ne.symm, hbt.ne.symm]; decide
        rw [hb]
        exact feat2x2_bl _ _ _
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    · have h1 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
      have h2 : ¬ ((l : ℤ) ≤ i - 1 ∧ i - 1 < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
      have h3 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j - 1 ∧ j - 1 < t) := by omega
      have h4 : ¬ ((l : ℤ) ≤ i ∧ i < r ∧ (b : ℤ) ≤ j ∧ j < t) := by omega
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      exact Nat.le_add_right _ _
  have hPhiG : G.Phi = ∑ x : Fin G.p × Fin G.q, G.feat x.1 x.2 := by
    rw [Grid.Phi, Fintype.sum_prod_type_right]
  have hPhiG' : G'.Phi = ∑ x : Fin G.p × Fin G.q, G'.feat x.1 x.2 := by
    change (∑ j : Fin G.q, ∑ i : Fin G.p, G'.feat i j) = _
    rw [Fintype.sum_prod_type_right]
  have hbonus_le3 : ∑ x : Fin G.p × Fin G.q, bonus x ≤ 3 := by
    have hs : ∑ x : Fin G.p × Fin G.q, bonus x =
        (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = b then 1 else 0) +
        (∑ x : Fin G.p × Fin G.q, if x.1.1 = r ∧ x.2.1 = b then 1 else 0) +
        (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = t then 1 else 0) := by
      simp only [bonus, Finset.sum_add_distrib]
    rw [hs]
    have hle1 : (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = b then 1 else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      exact Finset.card_le_one.mpr fun a ha b' hb' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
        ext <;> omega
    have hle2 : (∑ x : Fin G.p × Fin G.q, if x.1.1 = r ∧ x.2.1 = b then 1 else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      exact Finset.card_le_one.mpr fun a ha b' hb' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
        ext <;> omega
    have hle3 : (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = t then 1 else 0) ≤ 1 := by
      rw [← Finset.card_filter]
      exact Finset.card_le_one.mpr fun a ha b' hb' => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
        ext <;> omega
    omega
  have hfrom_drop : ∀ x₀ : Fin G.p × Fin G.q,
      G'.feat x₀.1 x₀.2 + 1 ≤ G.feat x₀.1 x₀.2 + bonus x₀ →
      G'.Phi ≤ G.Phi + 2 := by
    intro x₀ hx₀
    rw [hPhiG', hPhiG]
    have hsum1 : (∑ x : Fin G.p × Fin G.q, G'.feat x.1 x.2) + 1 ≤
        ∑ x : Fin G.p × Fin G.q, (G.feat x.1 x.2 + bonus x) := by
      rw [← Finset.add_sum_erase Finset.univ (fun x : Fin G.p × Fin G.q => G'.feat x.1 x.2)
            (Finset.mem_univ x₀),
          ← Finset.add_sum_erase Finset.univ (fun x : Fin G.p × Fin G.q => G.feat x.1 x.2 + bonus x)
            (Finset.mem_univ x₀)]
      have hrest : ∑ x ∈ Finset.univ.erase x₀, G'.feat x.1 x.2 ≤
          ∑ x ∈ Finset.univ.erase x₀, (G.feat x.1 x.2 + bonus x) :=
        Finset.sum_le_sum fun x _ => hpoint x
      omega
    rw [Finset.sum_add_distrib] at hsum1
    omega
  rcases hadj with ⟨i, hil, hir, hfal⟩ | ⟨i, hil, hir, hfal⟩ | ⟨j, hjb, hjt, hfal⟩ | ⟨j, hjb, hjt, hfal⟩
  · -- adjB: ∃ i ∈ [l, r), G.at i (b - 1) = false
    let S := (Finset.Ico l r).filter (fun k : ℕ => G.at k ((b : ℤ) - 1) = false)
    have hS : S.Nonempty := ⟨i.toNat, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
        have hiZ : ((i.toNat : ℕ) : ℤ) = i := by omega
        rw [hiZ]; exact hfal⟩⟩
    let k₀ := S.min' hS
    have hk₀_mem := Finset.min'_mem S hS
    have hk₀_range := Finset.mem_Ico.mp (Finset.mem_filter.mp hk₀_mem).1
    have hk₀_fal : G.at k₀ ((b : ℤ) - 1) = false := (Finset.mem_filter.mp hk₀_mem).2
    let x₀ : Fin G.p × Fin G.q := (⟨k₀, by omega⟩, ⟨b, by omega⟩)
    refine hfrom_drop x₀ ?_
    rw [G'.feat_eq_feat2x2, G.feat_eq_feat2x2, G.carve_at, G.carve_at, G.carve_at, G.carve_at]
    by_cases hk₀_eq : k₀ = l
    · have hb : bonus x₀ = 1 := by
        dsimp [bonus, x₀]; simp [hk₀_eq, hlr.ne, hbt.ne, hlr.ne.symm, hbt.ne.symm]
      have h1 : ¬ ((l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ b - 1 ∧ (b : ℤ) - 1 < t) := by omega
      have h2 : ¬ ((l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ b ∧ (b : ℤ) < t) := by omega
      have h3 : ¬ ((l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ b - 1 ∧ (b : ℤ) - 1 < t) := by omega
      have h4 : (l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ b ∧ (b : ℤ) < t := by omega
      have hocc4 := hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
      dsimp [x₀]
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, hk₀_fal, hocc4, hb]
      exact feat2x2_adjB_corner _ _
    · have hk₀_prev : G.at ((k₀ : ℤ) - 1) ((b : ℤ) - 1) = true := by
        by_contra hf
        have hf' : G.at ((k₀ - 1 : ℕ)) ((b : ℤ) - 1) = false := by
          convert Bool.eq_false_iff.mpr hf using 2; omega
        have hmem : k₀ - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hf'⟩
        have := Finset.min'_le S (k₀ - 1) hmem
        omega
      have hne1 : k₀ ≠ l := hk₀_eq
      have hne2 : k₀ ≠ r := hk₀_range.2.ne
      have hb : bonus x₀ = 0 := by dsimp [bonus, x₀]; simp [hne1, hne2]
      have h1 : ¬ ((l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ b - 1 ∧ (b : ℤ) - 1 < t) := by omega
      have h2 : (l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ b ∧ (b : ℤ) < t := by omega
      have h3 : ¬ ((l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ b - 1 ∧ (b : ℤ) - 1 < t) := by omega
      have h4 : (l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ b ∧ (b : ℤ) < t := by omega
      dsimp [x₀]
      rw [if_neg h1, if_pos h2, if_neg h3, if_pos h4, hk₀_fal, hk₀_prev,
        hocc _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2, hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2, hb, add_zero]
      exact feat2x2_adjB_edge
  · -- adjT: ∃ i ∈ [l, r), G.at i t = false
    by_cases ht_eq : t = G.q
    · rw [hPhiG', hPhiG]
      have hsum1 : ∑ x : Fin G.p × Fin G.q, G'.feat x.1 x.2 ≤
          ∑ x : Fin G.p × Fin G.q, (G.feat x.1 x.2 + bonus x) :=
        Finset.sum_le_sum fun x _ => hpoint x
      have hbonus_le2 : ∑ x : Fin G.p × Fin G.q, bonus x ≤ 2 := by
        have hs : ∑ x : Fin G.p × Fin G.q, bonus x =
            (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = b then 1 else 0) +
            (∑ x : Fin G.p × Fin G.q, if x.1.1 = r ∧ x.2.1 = b then 1 else 0) +
            (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = t then 1 else 0) := by
          simp only [bonus, Finset.sum_add_distrib]
        rw [hs]
        have hzero : (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = t then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hxq := x.2.isLt
          have hne : ¬ (x.1.1 = l ∧ x.2.1 = t) := by omega
          simp [hne]
        have hle1 : (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = b then 1 else 0) ≤ 1 := by
          rw [← Finset.card_filter]
          exact Finset.card_le_one.mpr fun a ha b' hb' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
            ext <;> omega
        have hle2 : (∑ x : Fin G.p × Fin G.q, if x.1.1 = r ∧ x.2.1 = b then 1 else 0) ≤ 1 := by
          rw [← Finset.card_filter]
          exact Finset.card_le_one.mpr fun a ha b' hb' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
            ext <;> omega
        omega
      rw [Finset.sum_add_distrib] at hsum1
      omega
    · have ht_lt : t < G.q := lt_of_le_of_ne htq ht_eq
      let S := (Finset.Ico l r).filter (fun k : ℕ => G.at k t = false)
      have hS : S.Nonempty := ⟨i.toNat, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
          have hiZ : ((i.toNat : ℕ) : ℤ) = i := by omega
          rw [hiZ]; exact hfal⟩⟩
      let k₀ := S.min' hS
      have hk₀_mem := Finset.min'_mem S hS
      have hk₀_range := Finset.mem_Ico.mp (Finset.mem_filter.mp hk₀_mem).1
      have hk₀_fal : G.at k₀ t = false := (Finset.mem_filter.mp hk₀_mem).2
      let x₀ : Fin G.p × Fin G.q := (⟨k₀, by omega⟩, ⟨t, ht_lt⟩)
      refine hfrom_drop x₀ ?_
      rw [G'.feat_eq_feat2x2, G.feat_eq_feat2x2, G.carve_at, G.carve_at, G.carve_at, G.carve_at]
      by_cases hk₀_eq : k₀ = l
      · have hb : bonus x₀ = 1 := by
          dsimp [bonus, x₀]; simp [hk₀_eq, hlr.ne, hbt.ne, hlr.ne.symm, hbt.ne.symm]
        have h1 : ¬ ((l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ t - 1 ∧ (t : ℤ) - 1 < t) := by omega
        have h2 : ¬ ((l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ t ∧ (t : ℤ) < t) := by omega
        have h3 : (l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ t - 1 ∧ (t : ℤ) - 1 < t := by omega
        have h4 : ¬ ((l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ t ∧ (t : ℤ) < t) := by omega
        dsimp [x₀]
        rw [if_neg h1, if_neg h2, if_pos h3, if_neg h4, hk₀_fal,
          hocc _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2, hb]
        exact feat2x2_adjT_corner _ _
      · have hk₀_prev : G.at ((k₀ : ℤ) - 1) t = true := by
          by_contra hf
          have hf' : G.at ((k₀ - 1 : ℕ)) t = false := by
            convert Bool.eq_false_iff.mpr hf using 2; omega
          have hmem : k₀ - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hf'⟩
          have := Finset.min'_le S (k₀ - 1) hmem
          omega
        have hne1 : k₀ ≠ l := hk₀_eq
        have hne2 : k₀ ≠ r := hk₀_range.2.ne
        have hb : bonus x₀ = 0 := by dsimp [bonus, x₀]; simp [hne1, hne2]
        have h1 : (l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ t - 1 ∧ (t : ℤ) - 1 < t := by omega
        have h2 : ¬ ((l : ℤ) ≤ (k₀ : ℤ) - 1 ∧ (k₀ : ℤ) - 1 < r ∧ (b : ℤ) ≤ t ∧ (t : ℤ) < t) := by omega
        have h3 : (l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ t - 1 ∧ (t : ℤ) - 1 < t := by omega
        have h4 : ¬ ((l : ℤ) ≤ k₀ ∧ (k₀ : ℤ) < r ∧ (b : ℤ) ≤ t ∧ (t : ℤ) < t) := by omega
        dsimp [x₀]
        rw [if_pos h1, if_neg h2, if_pos h3, if_neg h4, hk₀_fal, hk₀_prev,
          hocc _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2, hocc _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2, hb, add_zero]
        exact feat2x2_adjT_edge
  · -- adjL: ∃ j ∈ [b, t), G.at (l - 1) j = false
    let S := (Finset.Ico b t).filter (fun k : ℕ => G.at ((l : ℤ) - 1) k = false)
    have hS : S.Nonempty := ⟨j.toNat, Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
        have hjZ : ((j.toNat : ℕ) : ℤ) = j := by omega
        rw [hjZ]; exact hfal⟩⟩
    let j₀ := S.min' hS
    have hj₀_mem := Finset.min'_mem S hS
    have hj₀_range := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₀_mem).1
    have hj₀_fal : G.at ((l : ℤ) - 1) j₀ = false := (Finset.mem_filter.mp hj₀_mem).2
    let x₀ : Fin G.p × Fin G.q := (⟨l, by omega⟩, ⟨j₀, by omega⟩)
    refine hfrom_drop x₀ ?_
    rw [G'.feat_eq_feat2x2, G.feat_eq_feat2x2, G.carve_at, G.carve_at, G.carve_at, G.carve_at]
    by_cases hj₀_eq : j₀ = b
    · have hb : bonus x₀ = 1 := by
        dsimp [bonus, x₀]; simp [hj₀_eq, hlr.ne, hbt.ne, hlr.ne.symm, hbt.ne.symm]
      have h1 : ¬ ((l : ℤ) ≤ (l : ℤ) - 1 ∧ (l : ℤ) - 1 < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t) := by omega
      have h2 : ¬ ((l : ℤ) ≤ (l : ℤ) - 1 ∧ (l : ℤ) - 1 < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t) := by omega
      have h3 : ¬ ((l : ℤ) ≤ l ∧ (l : ℤ) < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t) := by omega
      have h4 : (l : ℤ) ≤ l ∧ (l : ℤ) < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t := by omega
      dsimp [x₀]
      rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4, hj₀_fal,
        hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2, hb]
      exact feat2x2_adjL_corner _ _
    · have hj₀_prev : G.at ((l : ℤ) - 1) ((j₀ : ℤ) - 1) = true := by
        by_contra hf
        have hf' : G.at ((l : ℤ) - 1) ((j₀ - 1 : ℕ)) = false := by
          convert Bool.eq_false_iff.mpr hf using 2; omega
        have hmem : j₀ - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hf'⟩
        have := Finset.min'_le S (j₀ - 1) hmem
        omega
      have hne1 : j₀ ≠ b := hj₀_eq
      have hne2 : j₀ ≠ t := hj₀_range.2.ne
      have hb : bonus x₀ = 0 := by dsimp [bonus, x₀]; simp [hne1, hne2]
      have h1 : ¬ ((l : ℤ) ≤ (l : ℤ) - 1 ∧ (l : ℤ) - 1 < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t) := by omega
      have h2 : ¬ ((l : ℤ) ≤ (l : ℤ) - 1 ∧ (l : ℤ) - 1 < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t) := by omega
      have h3 : (l : ℤ) ≤ l ∧ (l : ℤ) < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t := by omega
      have h4 : (l : ℤ) ≤ l ∧ (l : ℤ) < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t := by omega
      dsimp [x₀]
      rw [if_neg h1, if_neg h2, if_pos h3, if_pos h4, hj₀_fal, hj₀_prev,
        hocc _ _ h3.1 h3.2.1 h3.2.2.1 h3.2.2.2, hocc _ _ h4.1 h4.2.1 h4.2.2.1 h4.2.2.2, hb, add_zero]
      exact feat2x2_adjL_edge
  · -- adjR: ∃ j ∈ [b, t), G.at r j = false
    by_cases hr_eq : r = G.p
    · rw [hPhiG', hPhiG]
      have hsum1 : ∑ x : Fin G.p × Fin G.q, G'.feat x.1 x.2 ≤
          ∑ x : Fin G.p × Fin G.q, (G.feat x.1 x.2 + bonus x) :=
        Finset.sum_le_sum fun x _ => hpoint x
      have hbonus_le2 : ∑ x : Fin G.p × Fin G.q, bonus x ≤ 2 := by
        have hs : ∑ x : Fin G.p × Fin G.q, bonus x =
            (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = b then 1 else 0) +
            (∑ x : Fin G.p × Fin G.q, if x.1.1 = r ∧ x.2.1 = b then 1 else 0) +
            (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = t then 1 else 0) := by
          simp only [bonus, Finset.sum_add_distrib]
        rw [hs]
        have hzero : (∑ x : Fin G.p × Fin G.q, if x.1.1 = r ∧ x.2.1 = b then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun x _ => ?_
          have hxp := x.1.isLt
          have hne : ¬ (x.1.1 = r ∧ x.2.1 = b) := by omega
          simp [hne]
        have hle1 : (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = b then 1 else 0) ≤ 1 := by
          rw [← Finset.card_filter]
          exact Finset.card_le_one.mpr fun a ha b' hb' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
            ext <;> omega
        have hle3 : (∑ x : Fin G.p × Fin G.q, if x.1.1 = l ∧ x.2.1 = t then 1 else 0) ≤ 1 := by
          rw [← Finset.card_filter]
          exact Finset.card_le_one.mpr fun a ha b' hb' => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb'
            ext <;> omega
        omega
      rw [Finset.sum_add_distrib] at hsum1
      omega
    · have hr_lt : r < G.p := lt_of_le_of_ne hrp hr_eq
      let S := (Finset.Ico b t).filter (fun k : ℕ => G.at r k = false)
      have hS : S.Nonempty := ⟨j.toNat, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
          have hjZ : ((j.toNat : ℕ) : ℤ) = j := by omega
          rw [hjZ]; exact hfal⟩⟩
      let j₀ := S.min' hS
      have hj₀_mem := Finset.min'_mem S hS
      have hj₀_range := Finset.mem_Ico.mp (Finset.mem_filter.mp hj₀_mem).1
      have hj₀_fal : G.at r j₀ = false := (Finset.mem_filter.mp hj₀_mem).2
      let x₀ : Fin G.p × Fin G.q := (⟨r, hr_lt⟩, ⟨j₀, by omega⟩)
      refine hfrom_drop x₀ ?_
      rw [G'.feat_eq_feat2x2, G.feat_eq_feat2x2, G.carve_at, G.carve_at, G.carve_at, G.carve_at]
      by_cases hj₀_eq : j₀ = b
      · have hb : bonus x₀ = 1 := by
          dsimp [bonus, x₀]; simp [hj₀_eq, hlr.ne, hbt.ne, hlr.ne.symm, hbt.ne.symm]
        have h1 : ¬ ((l : ℤ) ≤ (r : ℤ) - 1 ∧ (r : ℤ) - 1 < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t) := by omega
        have h2 : (l : ℤ) ≤ (r : ℤ) - 1 ∧ (r : ℤ) - 1 < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t := by omega
        have h3 : ¬ ((l : ℤ) ≤ r ∧ (r : ℤ) < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t) := by omega
        have h4 : ¬ ((l : ℤ) ≤ r ∧ (r : ℤ) < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t) := by omega
        dsimp [x₀]
        rw [if_neg h1, if_pos h2, if_neg h3, if_neg h4, hj₀_fal,
          hocc _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2, hb]
        exact feat2x2_adjR_corner _ _
      · have hj₀_prev : G.at r ((j₀ : ℤ) - 1) = true := by
          by_contra hf
          have hf' : G.at r ((j₀ - 1 : ℕ)) = false := by
            convert Bool.eq_false_iff.mpr hf using 2; omega
          have hmem : j₀ - 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hf'⟩
          have := Finset.min'_le S (j₀ - 1) hmem
          omega
        have hne1 : j₀ ≠ b := hj₀_eq
        have hne2 : j₀ ≠ t := hj₀_range.2.ne
        have hb : bonus x₀ = 0 := by dsimp [bonus, x₀]; simp [hne1, hne2]
        have h1 : (l : ℤ) ≤ (r : ℤ) - 1 ∧ (r : ℤ) - 1 < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t := by omega
        have h2 : (l : ℤ) ≤ (r : ℤ) - 1 ∧ (r : ℤ) - 1 < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t := by omega
        have h3 : ¬ ((l : ℤ) ≤ r ∧ (r : ℤ) < r ∧ (b : ℤ) ≤ (j₀ : ℤ) - 1 ∧ (j₀ : ℤ) - 1 < t) := by omega
        have h4 : ¬ ((l : ℤ) ≤ r ∧ (r : ℤ) < r ∧ (b : ℤ) ≤ j₀ ∧ (j₀ : ℤ) < t) := by omega
        dsimp [x₀]
        rw [if_pos h1, if_pos h2, if_neg h3, if_neg h4, hj₀_fal, hj₀_prev,
          hocc _ _ h1.1 h1.2.1 h1.2.2.1 h1.2.2.2, hocc _ _ h2.1 h2.2.1 h2.2.2.1 h2.2.2.2, hb, add_zero]
        exact feat2x2_adjR_edge

end Carving

section Partition

/-- Decidable predicate: `[a, b)` is a maximal horizontal occupied run in row `j`. -/
def Grid.isRunB (G : Grid) (j a b : ℕ) : Bool :=
  decide (a < b ∧ b ≤ G.p ∧ j < G.q) &&
  decide (∀ i ∈ Finset.Ico a b, G.at i j = true) &&
  !G.at ((a : ℤ) - 1) j &&
  !G.at b j

lemma Grid.isRunB_iff (G : Grid) {j a b : ℕ} :
    G.isRunB j a b = true ↔
      a < b ∧ b ≤ G.p ∧ j < G.q ∧
      (∀ i, a ≤ i → i < b → G.at i j = true) ∧
      G.at ((a : ℤ) - 1) j = false ∧
      G.at b j = false := by
  simp only [Grid.isRunB, Bool.and_eq_true, decide_eq_true_eq,
    Finset.mem_Ico, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨hab, hall⟩, hL⟩, hR⟩
    exact ⟨hab.1, hab.2.1, hab.2.2, fun i hai hib => hall i ⟨hai, hib⟩, hL, hR⟩
  · rintro ⟨hab, hbp, hjq, hall, hL, hR⟩
    exact ⟨⟨⟨⟨hab, hbp, hjq⟩, fun i (h : a ≤ i ∧ i < b) => hall i h.1 h.2⟩, hL⟩, hR⟩

/-- Decidable predicate: `(j, a, b)` starts a maximal horizontal-run rectangle at row `j`. -/
def Grid.isStartB (G : Grid) (j a b : ℕ) : Bool :=
  G.isRunB j a b && !(if j = 0 then false else G.isRunB (j - 1) a b)

lemma Grid.isStartB_iff (G : Grid) {j a b : ℕ} :
    G.isStartB j a b = true ↔
      G.isRunB j a b = true ∧ (j = 0 ∨ G.isRunB (j - 1) a b = false) := by
  unfold Grid.isStartB
  by_cases hj : j = 0 <;> simp [hj]

lemma Grid.isRunB_unique {G : Grid} {j a1 b1 a2 b2 i : ℕ}
    (h1 : G.isRunB j a1 b1 = true) (h2 : G.isRunB j a2 b2 = true)
    (hi1 : a1 ≤ i ∧ i < b1) (hi2 : a2 ≤ i ∧ i < b2) :
    a1 = a2 ∧ b1 = b2 := by
  rw [Grid.isRunB_iff] at h1 h2
  rcases h1 with ⟨_, _, _, h1occ, h1L, h1R⟩
  rcases h2 with ⟨_, _, _, h2occ, h2L, h2R⟩
  have ha : a1 = a2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht := h1occ (a2 - 1) (by omega) (by omega)
      have hf : G.at ((a2 : ℤ) - 1) j = false := h2L
      have heq : (a2 - 1 : ℕ) = (a2 : ℤ) - 1 := by omega
      rw [heq, hf] at ht; cases ht
    · have ht := h2occ (a1 - 1) (by omega) (by omega)
      have hf : G.at ((a1 : ℤ) - 1) j = false := h1L
      have heq : (a1 - 1 : ℕ) = (a1 : ℤ) - 1 := by omega
      rw [heq, hf] at ht; cases ht
  have hb : b1 = b2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ht := h2occ b1 (by omega) hlt
      rw [h1R] at ht; cases ht
    · have ht := h1occ b2 (by omega) hgt
      rw [h2R] at ht; cases ht
  exact ⟨ha, hb⟩

/-- Finset of all rectangle starts `(j, a, b)`. -/
def Grid.starts (G : Grid) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range G.q) ×ˢ ((Finset.range G.p) ×ˢ (Finset.range (G.p + 1)))).filter
    (fun s => G.isStartB s.1 s.2.1 s.2.2)

lemma Grid.mem_starts_iff (G : Grid) {s : ℕ × ℕ × ℕ} :
    s ∈ G.starts ↔ G.isStartB s.1 s.2.1 s.2.2 = true := by
  simp only [Grid.starts, Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
  intro hs
  rw [Grid.isStartB_iff, Grid.isRunB_iff] at hs
  omega

/-- Upper bound `topOf G j a b` for the vertical extent of a rectangle starting at `(j, a, b)`. -/
def Grid.topOf (G : Grid) (j a b : ℕ) : ℕ :=
  if hj : j < G.q then
    ((Finset.Ioc j G.q).filter (fun t => t = G.q ∨ !G.isRunB t a b)).min'
      ⟨G.q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj, le_rfl⟩, Or.inl rfl⟩⟩
  else G.q

lemma Grid.lt_topOf {G : Grid} {j a b : ℕ} (hj : j < G.q) : j < G.topOf j a b := by
  simp only [Grid.topOf, hj, ↓reduceDIte]
  have hmem := Finset.min'_mem ((Finset.Ioc j G.q).filter (fun t => t = G.q ∨ !G.isRunB t a b))
    ⟨G.q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj, le_rfl⟩, Or.inl rfl⟩⟩
  exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).1

lemma Grid.topOf_le {G : Grid} {j a b : ℕ} (hj : j < G.q) : G.topOf j a b ≤ G.q := by
  simp only [Grid.topOf, hj, ↓reduceDIte]
  have hmem := Finset.min'_mem ((Finset.Ioc j G.q).filter (fun t => t = G.q ∨ !G.isRunB t a b))
    ⟨G.q, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj, le_rfl⟩, Or.inl rfl⟩⟩
  exact (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).2

lemma Grid.isRunB_of_lt_topOf {G : Grid} {j a b k : ℕ}
    (hs : G.isStartB j a b = true) (hjk : j ≤ k) (hk : k < G.topOf j a b) :
    G.isRunB k a b = true := by
  have hj_lt : j < G.q := by
    rw [Grid.isStartB_iff, Grid.isRunB_iff] at hs; exact hs.1.2.2.1
  rcases eq_or_lt_of_le hjk with rfl | hjk_lt
  · rw [Grid.isStartB_iff] at hs; exact hs.1
  · by_contra hfal
    have hk_not : G.isRunB k a b = false := Bool.eq_false_iff.mpr hfal
    have hk_le_q : k ≤ G.q := hk.le.trans (G.topOf_le hj_lt)
    have hmem : k ∈ (Finset.Ioc j G.q).filter (fun t => t = G.q ∨ !G.isRunB t a b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hjk_lt, hk_le_q⟩, Or.inr (by simp [hk_not])⟩
    have hmin : G.topOf j a b ≤ k := by
      simp only [Grid.topOf, hj_lt, ↓reduceDIte]
      exact Finset.min'_le _ k hmem
    omega

/-- Feature finset whose cardinality equals `G.Phi`. -/
private def Grid.featSet (G : Grid) : Finset (Fin G.p × Fin G.q × Fin 3) :=
  Finset.univ.filter fun x =>
    (match x.2.2 with
    | 0 => G.isU x.1 x.2.1
    | 1 => G.isL x.1 x.2.1
    | 2 => G.isR x.1 x.2.1) = true

private lemma Grid.featSet_card (G : Grid) : G.featSet.card = G.Phi := by
  rw [Grid.featSet, Finset.card_filter, Grid.Phi]
  rw [Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_three]
  dsimp [Grid.feat]

lemma Grid.starts_card_le_Phi (G : Grid) : G.starts.card ≤ G.Phi := by
  rw [← G.featSet_card]
  let f : ℕ × ℕ × ℕ → Fin G.p × Fin G.q × Fin 3 := fun ⟨j, a, b⟩ =>
    if h : G.isStartB j a b = true then
      let hj_lt : j < G.q := by rw [Grid.isStartB_iff, Grid.isRunB_iff] at h; exact h.1.2.2.1
      let ha_lt : a < b := by rw [Grid.isStartB_iff, Grid.isRunB_iff] at h; exact h.1.1
      let hb_le : b ≤ G.p := by rw [Grid.isStartB_iff, Grid.isRunB_iff] at h; exact h.1.2.1
      if hup : ∃ i ∈ Finset.Ico a b, G.up i j = true then
        let S := (Finset.Ico a b).filter (fun i : ℕ => G.up i j = true)
        have hS : S.Nonempty := by
          rcases hup with ⟨i, hi, hui⟩
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, hui⟩⟩
        let i₀ := S.min' hS
        have hi₀_lt : i₀ < G.p := by
          have hm := (Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem S hS)).1).2
          omega
        (⟨i₀, hi₀_lt⟩, ⟨j, hj_lt⟩, 0)
      else if hL : G.at ((a : ℤ) - 1) ((j : ℤ) - 1) = true then
        (⟨a, by omega⟩, ⟨j, hj_lt⟩, 1)
      else
        have hb_lt : b < G.p := by
          rw [Grid.isStartB_iff] at h
          rcases h with ⟨hrun, hj0⟩
          rw [Grid.isRunB_iff] at hrun
          rcases hrun with ⟨_, _, _, hocc, hL0, hR0⟩
          have hjpos : j ≠ 0 := by
            intro hjz
            subst hjz
            have ha_fal : G.up a 0 = false := by
              by_contra hn
              exact hup ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, ha_lt⟩, Bool.eq_true_of_not_eq_false hn⟩
            have ha_at : G.at a 0 = true := hocc a le_rfl ha_lt
            have ha_neg : G.at a (-1 : ℤ) = false := G.at_of_out (by omega)
            have : G.up a 0 = true := by simp [Grid.up, ha_at, ha_neg]
            rw [this] at ha_fal; cases ha_fal
          rcases hj0 with hj0 | hprev
          · exact False.elim (hjpos hj0)
          · have hprev_at : ∀ i, a ≤ i → i < b → G.at i ((j - 1 : ℕ) : ℤ) = true := by
              intro i hai hib
              have hupf : G.up i j = false := by
                by_contra hn
                exact hup ⟨i, Finset.mem_Ico.mpr ⟨hai, hib⟩, Bool.eq_true_of_not_eq_false hn⟩
              have hat : G.at i j = true := hocc i hai hib
              simp only [Grid.up, hat, Bool.true_and, Bool.not_eq_false'] at hupf
              convert hupf using 2; omega
            have hb_at : G.at b ((j - 1 : ℕ) : ℤ) = true := by
              by_contra hbf
              have hbf' : G.at b ((j - 1 : ℕ) : ℤ) = false := Bool.eq_false_iff.mpr hbf
              have hLf' : G.at ((a : ℤ) - 1) ((j - 1 : ℕ) : ℤ) = false := by
                convert Bool.eq_false_iff.mpr hL using 2; omega
              have : G.isRunB (j - 1) a b = true := by
                rw [Grid.isRunB_iff]
                exact ⟨ha_lt, hb_le, by omega, hprev_at, hLf', hbf'⟩
              rw [this] at hprev; cases hprev
            by_contra hge
            have : G.at b ((j - 1 : ℕ) : ℤ) = false := G.at_of_out (by omega)
            rw [this] at hb_at; cases hb_at
        (⟨b, hb_lt⟩, ⟨j, hj_lt⟩, 2)
    else (⟨0, G.hp⟩, ⟨0, G.hq⟩, 0)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro s hs
    rcases s with ⟨j, a, b⟩
    have hst : G.isStartB j a b = true := (G.mem_starts_iff.mp hs)
    have hrun := ((Grid.isStartB_iff G).mp hst).1
    rcases ((Grid.isRunB_iff G).mp hrun) with ⟨hab, hbp, hjq, hocc, hL0, hR0⟩
    dsimp [f]
    simp only [hst, ↓reduceDIte]
    split_ifs with hup hL
    · simp only [Grid.featSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      let S := (Finset.Ico a b).filter (fun i : ℕ => G.up i j = true)
      have hS : S.Nonempty := by rcases hup with ⟨i, hi, hui⟩; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hui⟩⟩
      let i₀ := S.min' hS
      have hi₀_mem := Finset.min'_mem S hS
      have hi₀_range := Finset.mem_Ico.mp (Finset.mem_filter.mp hi₀_mem).1
      have hi₀_up : G.up i₀ j = true := (Finset.mem_filter.mp hi₀_mem).2
      change G.isU i₀ j = true
      simp only [Grid.isU, hi₀_up, Bool.true_and, Bool.not_eq_true']
      by_cases hi₀_eq : i₀ = a
      · rw [hi₀_eq]
        simp [Grid.up, hL0]
      · have hi₀_prev : i₀ - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        by_contra htr
        have htr' : G.up (i₀ - 1 : ℕ) j = true := by
          have := Bool.eq_true_of_not_eq_false htr
          convert this using 2; omega
        have hle := Finset.min'_le S (i₀ - 1) (Finset.mem_filter.mpr ⟨hi₀_prev, htr'⟩)
        omega
    · simp only [Grid.featSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_up : G.up a j = false := by
        by_contra hn
        exact hup ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, Bool.eq_true_of_not_eq_false hn⟩
      have ha_at : G.at a j = true := hocc a le_rfl hab
      have ha_below : G.at a ((j : ℤ) - 1) = true := by
        simpa [Grid.up, ha_at] using ha_up
      change G.isL a j = true
      simp [Grid.isL, ha_at, hL0, ha_below, hL]
    · simp only [Grid.featSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      change G.isR b j = true
      have hb1_occ : G.at ((b : ℤ) - 1) j = true := by
        have := hocc (b - 1) (by omega) (by omega)
        convert this using 2; omega
      have hb1_up : G.up (b - 1 : ℕ) j = false := by
        by_contra hn
        exact hup ⟨b - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Bool.eq_true_of_not_eq_false hn⟩
      have hb1_below : G.at ((b : ℤ) - 1) ((j : ℤ) - 1) = true := by
        have ht : G.at (b - 1 : ℕ) j = true := hocc (b - 1) (by omega) (by omega)
        simp only [Grid.up, ht, Bool.true_and, Bool.not_eq_false'] at hb1_up
        convert hb1_up using 2 <;> omega
      have hprev_run : G.isRunB (j - 1) a b = false := by
        rcases ((Grid.isStartB_iff G).mp hst).2 with rfl | hpr
        · exfalso
          have ha_up : G.up a 0 = false := by
            by_contra hn
            exact hup ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, Bool.eq_true_of_not_eq_false hn⟩
          have ha_at : G.at a 0 = true := hocc a le_rfl hab
          have ha_neg : G.at a (-1 : ℤ) = false := G.at_of_out (by omega)
          simp [Grid.up, ha_at, ha_neg] at ha_up
        · exact hpr
      have hj_pos : j ≠ 0 := by
        intro hjz; subst hjz
        have ha_up : G.up a 0 = false := by
          by_contra hn
          exact hup ⟨a, Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, Bool.eq_true_of_not_eq_false hn⟩
        have ha_at : G.at a 0 = true := hocc a le_rfl hab
        have ha_neg : G.at a (-1 : ℤ) = false := G.at_of_out (by omega)
        simp [Grid.up, ha_at, ha_neg] at ha_up
      have hprev_at : ∀ i, a ≤ i → i < b → G.at i ((j - 1 : ℕ) : ℤ) = true := by
        intro i hai hib
        have hupf : G.up i j = false := by
          by_contra hn
          exact hup ⟨i, Finset.mem_Ico.mpr ⟨hai, hib⟩, Bool.eq_true_of_not_eq_false hn⟩
        have hat : G.at i j = true := hocc i hai hib
        simp only [Grid.up, hat, Bool.true_and, Bool.not_eq_false'] at hupf
        convert hupf using 2; omega
      have hb_below : G.at b ((j : ℤ) - 1) = true := by
        by_contra hbf
        have hbf' : G.at b ((j - 1 : ℕ) : ℤ) = false := by
          convert Bool.eq_false_iff.mpr hbf using 2; omega
        have hLf' : G.at ((a : ℤ) - 1) ((j - 1 : ℕ) : ℤ) = false := by
          convert Bool.eq_false_iff.mpr hL using 2; omega
        have : G.isRunB (j - 1) a b = true := by
          rw [Grid.isRunB_iff]
          exact ⟨hab, hbp, by omega, hprev_at, hLf', hbf'⟩
        rw [this] at hprev_run; cases hprev_run
      simp [Grid.isR, hb1_occ, hR0, hb1_below, hb_below]
  · intro s1 hs1 s2 hs2 heq
    rcases s1 with ⟨j1, a1, b1⟩
    rcases s2 with ⟨j2, a2, b2⟩
    have hst1 := G.mem_starts_iff.mp hs1
    have hst2 := G.mem_starts_iff.mp hs2
    dsimp only at hst1 hst2
    have hrun1 := ((Grid.isStartB_iff G).mp hst1).1
    have hrun2 := ((Grid.isStartB_iff G).mp hst2).1
    rcases ((Grid.isRunB_iff G).mp hrun1) with ⟨hab1, hbp1, hjq1, _⟩
    rcases ((Grid.isRunB_iff G).mp hrun2) with ⟨hab2, hbp2, hjq2, _⟩
    dsimp [f] at heq
    simp only [hst1, hst2, ↓reduceDIte] at heq
    have hj_eq : j1 = j2 := by
      split_ifs at heq <;>
        exact congrArg Fin.val (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).1
    subst hj_eq
    suffices h : a1 = a2 ∧ b1 = b2 from Prod.ext rfl (Prod.ext h.1 h.2)
    split_ifs at heq with hup1 hup2 hL2 hL1 hup2b hL2b
    · have hi_eq := congrArg Fin.val (Prod.ext_iff.mp heq).1
      dsimp at hi_eq
      let S1 := (Finset.Ico a1 b1).filter (fun i : ℕ => G.up i j1 = true)
      let S2 := (Finset.Ico a2 b2).filter (fun i : ℕ => G.up i j1 = true)
      have hS1 : S1.Nonempty := by rcases hup1 with ⟨i, hi, hui⟩; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hui⟩⟩
      have hS2 : S2.Nonempty := by rcases hup2 with ⟨i, hi, hui⟩; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hui⟩⟩
      have hm1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem S1 hS1)).1
      have hm2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.min'_mem S2 hS2)).1
      rw [hi_eq] at hm1
      exact G.isRunB_unique hrun1 hrun2 hm1 hm2
    · exfalso; have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2; simp at h2
    · exfalso; have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2; simp at h2
    · exfalso; have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2; simp at h2
    · have ha_eq : a1 = a2 := congrArg Fin.val (Prod.ext_iff.mp heq).1
      subst ha_eq
      exact G.isRunB_unique hrun1 hrun2 ⟨le_rfl, hab1⟩ ⟨le_rfl, hab2⟩
    · exfalso; have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2; simp at h2
    · exfalso; have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2; simp at h2
    · exfalso; have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp heq).2).2; simp at h2
    · have hb_eq : b1 = b2 := congrArg Fin.val (Prod.ext_iff.mp heq).1
      subst hb_eq
      exact G.isRunB_unique hrun1 hrun2 (i := b1 - 1) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩

/-- Rectangle corresponding to a start `(j, a, b)`. -/
def Grid.rectOf (G : Grid) (s : ℕ × ℕ × ℕ) (hs : s ∈ G.starts) : Rectangle :=
  have hst : G.isStartB s.1 s.2.1 s.2.2 = true := G.mem_starts_iff.mp hs
  have hrun := (Grid.isStartB_iff G).mp hst |>.1
  have hrb := (Grid.isRunB_iff G).mp hrun
  have ha_lt_b : s.2.1 < s.2.2 := hrb.1
  have hb_le_p : s.2.2 ≤ G.p := hrb.2.1
  have hj_lt_q : s.1 < G.q := hrb.2.2.1
  { left := G.xs ⟨s.2.1, by omega⟩
    right := G.xs ⟨s.2.2, by omega⟩
    bottom := G.ys ⟨s.1, by omega⟩
    top := G.ys ⟨G.topOf s.1 s.2.1 s.2.2, by
      have := G.topOf_le hj_lt_q (a := s.2.1) (b := s.2.2); omega⟩
    horizontal := G.hxs (Fin.mk_lt_mk.mpr ha_lt_b)
    vertical := G.hys (Fin.mk_lt_mk.mpr (G.lt_topOf hj_lt_q)) }

lemma Grid.rectOf_region_subset (G : Grid) (s : ℕ × ℕ × ℕ) (hs : s ∈ G.starts) :
    (G.rectOf s hs).region ⊆ G.region := by
  rcases s with ⟨j, a, b⟩
  have hst := G.mem_starts_iff.mp hs
  dsimp only at hst
  have hrb := (Grid.isRunB_iff G).mp ((Grid.isStartB_iff G).mp hst).1
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  dsimp [Grid.rectOf] at hx1 hx2 hy1 hy2
  let Sx := (Finset.Ico a b).filter (fun i : ℕ => G.xs ⟨min i G.p, Nat.lt_succ_of_le (Nat.min_le_right i G.p)⟩ ≤ x)
  have hSx : Sx.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hrb.1⟩, by
    simpa [Nat.min_eq_left (by omega : a ≤ G.p)] using hx1⟩⟩
  let i := Sx.max' hSx
  have hi_mem := Finset.mem_filter.mp (Finset.max'_mem Sx hSx)
  have hi_range := Finset.mem_Ico.mp hi_mem.1
  have hx_lo : G.xs ⟨i, by omega⟩ ≤ x :=
    (congrArg (· ≤ x) (congrArg G.xs (Fin.ext (Nat.min_eq_left (by omega : i ≤ G.p))))).mp hi_mem.2
  have hx_hi : x ≤ G.xs ⟨i + 1, by omega⟩ := by
    by_cases hie : i + 1 = b
    · exact hx2.trans_eq (congrArg G.xs (Fin.ext (by simp [hie])))
    · by_contra hgt
      have hle : G.xs ⟨i + 1, by omega⟩ ≤ x := (not_le.mp hgt).le
      have hm : i + 1 ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
        simpa [Nat.min_eq_left (by omega : i + 1 ≤ G.p)] using hle⟩
      have := Finset.le_max' Sx (i + 1) hm
      omega
  have hjtop := G.lt_topOf hrb.2.2.1 (a := a) (b := b)
  let Sy := (Finset.Ico j (G.topOf j a b)).filter (fun k : ℕ => G.ys ⟨min k G.q, Nat.lt_succ_of_le (Nat.min_le_right k G.q)⟩ ≤ y)
  have hSy : Sy.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hjtop⟩, by
    simpa [Nat.min_eq_left (by omega : j ≤ G.q)] using hy1⟩⟩
  let k := Sy.max' hSy
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem Sy hSy)
  have hk_range := Finset.mem_Ico.mp hk_mem.1
  have hy_lo : G.ys ⟨k, by have := G.topOf_le hrb.2.2.1 (a := a) (b := b); omega⟩ ≤ y :=
    (congrArg (· ≤ y) (congrArg G.ys (Fin.ext (Nat.min_eq_left (by have := G.topOf_le hrb.2.2.1 (a := a) (b := b); omega : k ≤ G.q))))).mp hk_mem.2
  have hy_hi : y ≤ G.ys ⟨k + 1, by have := G.topOf_le hrb.2.2.1 (a := a) (b := b); omega⟩ := by
    by_cases hke : k + 1 = G.topOf j a b
    · exact hy2.trans_eq (congrArg G.ys (Fin.ext (by simp [hke])))
    · by_contra hgt
      have hle : G.ys ⟨k + 1, by have := G.topOf_le hrb.2.2.1 (a := a) (b := b); omega⟩ ≤ y :=
        (not_le.mp hgt).le
      have hm : k + 1 ∈ Sy := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by
        simpa [Nat.min_eq_left (by have := G.topOf_le hrb.2.2.1 (a := a) (b := b); omega : k + 1 ≤ G.q)] using hle⟩
      have := Finset.le_max' Sy (k + 1) hm
      omega
  have hk_run := G.isRunB_of_lt_topOf hst hk_range.1 hk_range.2
  have hk_rb := (Grid.isRunB_iff G).mp hk_run
  have hocc_at : G.at i k = true := hk_rb.2.2.2.1 i hi_range.1 hi_range.2
  have hocc : G.occ ⟨i, by omega⟩ ⟨k, hk_rb.2.2.1⟩ = true := by
    rw [← G.at_nat']; exact hocc_at
  simp only [Grid.region, mem_iUnion]
  exact ⟨⟨i, by omega⟩, ⟨k, hk_rb.2.2.1⟩, hocc, ⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩

lemma Grid.region_subset_rectOf_union (G : Grid) :
    G.region ⊆ ⋃ (s : ℕ × ℕ × ℕ) (hs : s ∈ G.starts), (G.rectOf s hs).region := by
  rintro ⟨x, y⟩ hxy
  simp only [Grid.region, mem_iUnion] at hxy
  rcases hxy with ⟨i, j', hocc, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
  have hij' : G.at i j' = true := by rw [G.at_nat]; exact hocc
  -- Left endpoint `a` of the maximal horizontal run containing `i` in row `j'`
  let Sa := (Finset.Icc 0 (i : ℕ)).filter (fun a : ℕ => ∀ u : ℕ, a ≤ u → u ≤ (i : ℕ) → G.at u j' = true)
  have hSa : Sa.Nonempty := ⟨(i : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩,
    fun u hua hui => by rw [Nat.le_antisymm hui hua]; exact hij'⟩⟩
  let a := Sa.min' hSa
  have ha_mem := Finset.mem_filter.mp (Finset.min'_mem Sa hSa)
  have ha_le : a ≤ i := (Finset.mem_Icc.mp ha_mem.1).2
  have ha_occ : ∀ u, a ≤ u → u ≤ i → G.at u j' = true := ha_mem.2
  have ha_left : G.at ((a : ℤ) - 1) j' = false := by
    by_cases ha0 : a = 0
    · rw [ha0]; exact G.at_of_out (by omega)
    · by_contra htr
      have htr' : G.at (a - 1 : ℕ) j' = true := by
        have := Bool.eq_true_of_not_eq_false htr
        convert this using 2; omega
      have hmem : a - 1 ∈ Sa := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, fun u hu1 hu2 => by
          rcases eq_or_lt_of_le hu1 with rfl | hgt
          · exact htr'
          · exact ha_occ u (by omega) (by omega)⟩
      have := Finset.min'_le Sa (a - 1) hmem
      omega
  -- Right endpoint `b` of the maximal horizontal run containing `i` in row `j'`
  let Sb := (Finset.Icc (i : ℕ) (G.p - 1)).filter (fun c : ℕ => ∀ u : ℕ, (i : ℕ) ≤ u → u ≤ c → G.at u j' = true)
  have hSb : Sb.Nonempty := ⟨(i : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    fun u hui huc => by rw [Nat.le_antisymm huc hui]; exact hij'⟩⟩
  let c := Sb.max' hSb
  have hc_mem := Finset.mem_filter.mp (Finset.max'_mem Sb hSb)
  have hc_range := Finset.mem_Icc.mp hc_mem.1
  have hc_occ : ∀ u, (i : ℕ) ≤ u → u ≤ c → G.at u j' = true := hc_mem.2
  let b := c + 1
  have hb_right : G.at b j' = false := by
    by_cases hcp : b = G.p
    · exact G.at_of_out (by omega)
    · by_contra htr
      have htr' : G.at b j' = true := Bool.eq_true_of_not_eq_false htr
      have hmem : b ∈ Sb := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun u hu1 hu2 => by
          rcases eq_or_lt_of_le hu2 with rfl | hlt
          · exact htr'
          · exact hc_occ u hu1 (by omega)⟩
      have := Finset.le_max' Sb b hmem
      omega
  have hj'_run : G.isRunB j' a b = true := by
    rw [Grid.isRunB_iff]
    refine ⟨by omega, by omega, j'.isLt, fun u hua hub => ?_, ha_left, hb_right⟩
    by_cases hui : u ≤ i
    · exact ha_occ u hua hui
    · exact hc_occ u (by omega) (by omega)
  -- Bottom endpoint `j` of the vertical run of `[a, b)` containing `j'`
  let Sj := (Finset.Icc 0 (j' : ℕ)).filter (fun v : ℕ => ∀ w : ℕ, v ≤ w → w ≤ (j' : ℕ) → G.isRunB w a b = true)
  have hSj : Sj.Nonempty := ⟨(j' : ℕ), Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩,
    fun w h1 h2 => by rw [Nat.le_antisymm h2 h1]; exact hj'_run⟩⟩
  let j := Sj.min' hSj
  have hj_mem := Finset.mem_filter.mp (Finset.min'_mem Sj hSj)
  have hj_le : j ≤ j' := (Finset.mem_Icc.mp hj_mem.1).2
  have hj_runs : ∀ w, j ≤ w → w ≤ j' → G.isRunB w a b = true := hj_mem.2
  have hj_start : G.isStartB j a b = true := by
    rw [Grid.isStartB_iff]
    refine ⟨hj_runs j le_rfl hj_le, ?_⟩
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      by_contra htr
      have htr' : G.isRunB (j - 1) a b = true := Bool.eq_true_of_not_eq_false htr
      have hmem : j - 1 ∈ Sj := Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, fun w hw1 hw2 => by
          rcases eq_or_lt_of_le hw1 with rfl | hgt
          · exact htr'
          · exact hj_runs w (by omega) hw2⟩
      have := Finset.min'_le Sj (j - 1) hmem
      omega
  have hj'_lt_top : (j' : ℕ) < G.topOf j a b := by
    have hj_lt_q : j < G.q := lt_of_le_of_lt hj_le j'.isLt
    simp only [Grid.topOf, hj_lt_q, ↓reduceDIte]
    refine (Finset.lt_min'_iff _ _).mpr ?_
    intro t ht
    have ht_mem := Finset.mem_filter.mp ht
    have ht_ioc := Finset.mem_Ioc.mp ht_mem.1
    rcases ht_mem.2 with rfl | hnotrun
    · exact j'.isLt
    · by_contra hle
      have htr := hj_runs t (by omega) (by omega)
      simp [htr] at hnotrun
  have hs_mem : (j, a, b) ∈ G.starts := G.mem_starts_iff.mpr hj_start
  simp only [mem_iUnion]
  refine ⟨(j, a, b), hs_mem, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · dsimp [Grid.rectOf]
    exact (G.hxs.monotone ha_le).trans hx1
  · dsimp [Grid.rectOf]
    exact hx2.trans (G.hxs.monotone (by change (i : ℕ) + 1 ≤ b; omega))
  · dsimp [Grid.rectOf]
    exact (G.hys.monotone hj_le).trans hy1
  · dsimp [Grid.rectOf]
    exact hy2.trans (G.hys.monotone (Fin.mk_le_mk.mpr hj'_lt_top))

lemma Grid.rectOf_interior_disjoint (G : Grid)
    {s1 s2 : ℕ × ℕ × ℕ} (hs1 : s1 ∈ G.starts) (hs2 : s2 ∈ G.starts) (hne : s1 ≠ s2) :
    Disjoint (interior (G.rectOf s1 hs1).region) (interior (G.rectOf s2 hs2).region) := by
  rw [Set.disjoint_iff]
  rintro ⟨x, y⟩ ⟨hp1, hp2⟩
  dsimp [Rectangle.region, Grid.rectOf] at hp1 hp2
  rw [interior_prod_eq, interior_Icc, interior_Icc] at hp1 hp2
  rcases s1 with ⟨j1, a1, b1⟩
  rcases s2 with ⟨j2, a2, b2⟩
  have hst1 := G.mem_starts_iff.mp hs1
  have hst2 := G.mem_starts_iff.mp hs2
  dsimp only at hst1 hst2
  have hrb1 := (Grid.isRunB_iff G).mp ((Grid.isStartB_iff G).mp hst1).1
  have hrb2 := (Grid.isRunB_iff G).mp ((Grid.isStartB_iff G).mp hst2).1
  rcases hp1 with ⟨⟨hx1a, hx1b⟩, ⟨hy1j, hy1t⟩⟩
  rcases hp2 with ⟨⟨hx2a, hx2b⟩, ⟨hy2j, hy2t⟩⟩
  -- Find grid cell `(i, j')` with `G.xs i ≤ x < G.xs (i+1)` and `G.ys j' ≤ y < G.ys (j'+1)`
  let Sx := (Finset.range G.p).filter (fun i : ℕ => G.xs ⟨min i G.p, Nat.lt_succ_of_le (Nat.min_le_right i G.p)⟩ ≤ x)
  have hSx : Sx.Nonempty := ⟨a1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
    simpa [Nat.min_eq_left (by omega : a1 ≤ G.p)] using hx1a.le⟩⟩
  let i := Sx.max' hSx
  have hi_mem := Finset.mem_filter.mp (Finset.max'_mem Sx hSx)
  have hi_lt : i < G.p := Finset.mem_range.mp hi_mem.1
  have hx_lo : G.xs ⟨i, by omega⟩ ≤ x :=
    (congrArg (· ≤ x) (congrArg G.xs (Fin.ext (Nat.min_eq_left (by omega : i ≤ G.p))))).mp hi_mem.2
  have hx_hi : x < G.xs ⟨i + 1, by omega⟩ := by
    by_cases hip : i + 1 = G.p
    · have : x < G.xs ⟨G.p, Nat.lt_succ_self G.p⟩ :=
        hx1b.trans_le (G.hxs.monotone (Fin.mk_le_mk.mpr hrb1.2.1))
      exact this.trans_eq (congrArg G.xs (Fin.ext (by simp [hip])))
    · by_contra hle
      have hmem : i + 1 ∈ Sx := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by
          simpa [Nat.min_eq_left (by omega : i + 1 ≤ G.p)] using not_lt.mp hle⟩
      have := Finset.le_max' Sx (i + 1) hmem
      omega
  let Sy := (Finset.range G.q).filter (fun k : ℕ => G.ys ⟨min k G.q, Nat.lt_succ_of_le (Nat.min_le_right k G.q)⟩ ≤ y)
  have hSy : Sy.Nonempty := ⟨j1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrb1.2.2.1, by
    simpa [Nat.min_eq_left (by omega : j1 ≤ G.q)] using hy1j.le⟩⟩
  let k := Sy.max' hSy
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem Sy hSy)
  have hk_lt : k < G.q := Finset.mem_range.mp hk_mem.1
  have hy_lo : G.ys ⟨k, by omega⟩ ≤ y :=
    (congrArg (· ≤ y) (congrArg G.ys (Fin.ext (Nat.min_eq_left (by omega : k ≤ G.q))))).mp hk_mem.2
  have hy_hi : y < G.ys ⟨k + 1, by omega⟩ := by
    by_cases hkq : k + 1 = G.q
    · have : y < G.ys ⟨G.q, Nat.lt_succ_self G.q⟩ :=
        hy1t.trans_le (G.hys.monotone (Fin.mk_le_mk.mpr (G.topOf_le hrb1.2.2.1)))
      exact this.trans_eq (congrArg G.ys (Fin.ext (by simp [hkq])))
    · by_contra hle
      have hmem : k + 1 ∈ Sy := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by
          simpa [Nat.min_eq_left (by omega : k + 1 ≤ G.q)] using not_lt.mp hle⟩
      have := Finset.le_max' Sy (k + 1) hmem
      omega
  have hi1 : a1 ≤ i ∧ i < b1 := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have : G.xs ⟨i + 1, by omega⟩ ≤ G.xs ⟨a1, by omega⟩ :=
        G.hxs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · by_contra hge
      have : G.xs ⟨b1, by omega⟩ ≤ G.xs ⟨i, by omega⟩ :=
        G.hxs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hi2 : a2 ≤ i ∧ i < b2 := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have : G.xs ⟨i + 1, by omega⟩ ≤ G.xs ⟨a2, by omega⟩ :=
        G.hxs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · by_contra hge
      have : G.xs ⟨b2, by omega⟩ ≤ G.xs ⟨i, by omega⟩ :=
        G.hxs.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hk1 : j1 ≤ k ∧ k < G.topOf j1 a1 b1 := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have : G.ys ⟨k + 1, by omega⟩ ≤ G.ys ⟨j1, by omega⟩ :=
        G.hys.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · by_contra hge
      have : G.ys ⟨G.topOf j1 a1 b1, by
        have := G.topOf_le hrb1.2.2.1 (a := a1) (b := b1); omega⟩ ≤ G.ys ⟨k, by omega⟩ :=
        G.hys.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hk2 : j2 ≤ k ∧ k < G.topOf j2 a2 b2 := by
    refine ⟨?_, ?_⟩
    · by_contra hlt
      have : G.ys ⟨k + 1, by omega⟩ ≤ G.ys ⟨j2, by omega⟩ :=
        G.hys.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · by_contra hge
      have : G.ys ⟨G.topOf j2 a2 b2, by
        have := G.topOf_le hrb2.2.2.1 (a := a2) (b := b2); omega⟩ ≤ G.ys ⟨k, by omega⟩ :=
        G.hys.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hrun1k := G.isRunB_of_lt_topOf hst1 hk1.1 hk1.2
  have hrun2k := G.isRunB_of_lt_topOf hst2 hk2.1 hk2.2
  obtain ⟨ha_eq, hb_eq⟩ := G.isRunB_unique hrun1k hrun2k hi1 hi2
  subst ha_eq hb_eq
  have hj_eq : j1 = j2 := by
    by_contra hjne
    rcases lt_or_gt_of_ne hjne with hlt | hgt
    · have hrun_prev := G.isRunB_of_lt_topOf hst1 (j := j1) (k := j2 - 1) (by omega) (by omega)
      rcases ((Grid.isStartB_iff G).mp hst2).2 with rfl | hfal
      · omega
      · rw [hrun_prev] at hfal; cases hfal
    · have hrun_prev := G.isRunB_of_lt_topOf hst2 (j := j2) (k := j1 - 1) (by omega) (by omega)
      rcases ((Grid.isStartB_iff G).mp hst1).2 with rfl | hfal
      · omega
      · rw [hrun_prev] at hfal; cases hfal
  exact hne (by subst hj_eq; rfl)

theorem hasRectanglePartition_of_grid (G : Grid) :
    HasRectanglePartition G.region G.Phi := by
  let e := G.starts.equivFin.symm
  refine ⟨G.starts.card, G.starts_card_le_Phi, fun i => G.rectOf (e i).1 (e i).2, ?_, ?_⟩
  · apply Subset.antisymm
    · simp only [iUnion_subset_iff]
      intro i
      exact G.rectOf_region_subset (e i).1 (e i).2
    · refine G.region_subset_rectOf_union.trans ?_
      simp only [iUnion_subset_iff]
      intro s hs
      refine subset_iUnion_of_subset (G.starts.equivFin ⟨s, hs⟩) ?_
      simp [e]
  · intro i j hij
    apply G.rectOf_interior_disjoint (e i).2 (e j).2
    intro hval
    apply hij
    exact e.injective (Subtype.ext hval)

end Partition

section MainTheorem

lemma exists_grid_of_carved :
    ∀ n : ℕ, ∀ P : Set (ℝ × ℝ), Carved n P →
      ∃ G : Grid, G.region = P ∧ G.Phi ≤ 2 * n + 1 := by
  intro n P hP
  induction hP with
  | square =>
      refine ⟨Grid.unitSquare, Grid.region_unitSquare, ?_⟩
      rw [Grid.Phi_unitSquare]
  | step hCarved hsub hadj ih =>
      rcases ih with ⟨G, rfl, hPhi⟩
      obtain ⟨G1, hr1, hp1, l, r, b, t, hlr, hbt, hxl, hxr, hyb, hyt⟩ := G.alignRect _ hsub
      have hsub1 : _ ⊆ G1.region := hr1.symm ▸ hsub
      have hadj1 : AdjacentToBoundary _ G1.region := hr1.symm ▸ hadj
      have hocc : ∀ i j : ℤ, (l : ℤ) ≤ i → i < r → (b : ℤ) ≤ j → j < t → G1.at i j = true := by
        intro i j hil hir hjb hjt
        have hi_lt : i.toNat < G1.p := by
          have : (r : ℕ) < G1.p + 1 := r.isLt; omega
        have hj_lt : j.toNat < G1.q := by
          have : (t : ℕ) < G1.q + 1 := t.isLt; omega
        have hl' : (l : ℕ) ≤ i.toNat := by omega
        have hr' : i.toNat < r := by omega
        have hb' : (b : ℕ) ≤ j.toNat := by omega
        have ht' : j.toNat < t := by omega
        have hat := G1.occ_of_rect_subset _ hsub1 hxl hxr hyb hyt
          (i := ⟨i.toNat, hi_lt⟩) (j := ⟨j.toNat, hj_lt⟩) hl' hr' hb' ht'
        have h1 : 0 ≤ i ∧ i < G1.p ∧ 0 ≤ j ∧ j < G1.q := by omega
        simp [Grid.at, h1, hat]
      have hadj_comb := G1.adj_combinatorial _ hsub1 hadj1 hlr hbt hxl hxr hyb hyt
      let G2 := G1.carve l r b t
      refine ⟨G2, ?_, ?_⟩
      · rw [G1.carve_region _ hxl hxr hyb hyt, hr1]
      · have hle := G1.phi_carve_le l r b t hlr (Nat.le_of_lt_succ r.isLt)
          hbt (Nat.le_of_lt_succ t.isLt) hocc hadj_comb
        rw [hp1] at hle
        dsimp [G2]
        omega

end MainTheorem

end OMA.S_mo_230843_Proof

theorem OMA.solution : type_of% @OMA.S_mo_230843.main := by
  intro n P hP
  obtain ⟨G, rfl, hPhi⟩ := OMA.S_mo_230843_Proof.exists_grid_of_carved n P hP
  obtain ⟨m, hm, parts, hunion, hdisj⟩ := OMA.S_mo_230843_Proof.hasRectanglePartition_of_grid G
  exact ⟨m, hm.trans hPhi, parts, hunion, hdisj⟩


