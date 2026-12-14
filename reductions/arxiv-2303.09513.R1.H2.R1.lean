import OMAReductions.R_arxiv_2303_09513_R1

/-!
If a rational unit rhombus consists of two equilateral triangles, its long
diagonal joins two points of the same color in every proper three-coloring.
A sum of such diagonals consequently cannot be an edge. This gives a geometric
target for the class that admits equilateral triangles (see Noble, Australas.
J. Combin. 65 (2016), 59–70). We verify the case of squared distance six using
three explicit rhombi. For the triangle-free class we check squared distance 22
from the 29 points in the appendix to Joe and Noble, arXiv:2303.09513.
-/

namespace OMA.R_arxiv_2303_09513_R1_H2_R1

open OMA.S_arxiv_2303_09513

private abbrev Point := Fin 3 → ℚ

private def sqdist (a b : Point) : ℚ :=
  (a 0 - b 0)^2 + (a 1 - b 1)^2 + (a 2 - b 2)^2

private theorem adj_of_dist {n : ℕ} (hn : 0 < n) {a b : Point}
    (h : sqdist a b = n) : (distGraph (Real.sqrt (n : ℝ))).Adj a b := by
  simp only [distGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro hab
    subst b
    have hz : (n : ℚ) = 0 := by simpa [sqdist] using h.symm
    exact (ne_of_gt hn) (by exact_mod_cast hz)
  · rw [Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    unfold sqdist at h
    exact_mod_cast h

private theorem sqdist_translate (p a b : Point) : sqdist (p+a) (p+b) = sqdist a b := by
  simp [sqdist, Pi.add_apply]

private def Rhombus (n : ℕ) (d : Point) : Prop :=
  ∃ a b : Point, sqdist 0 a = n ∧ sqdist 0 b = n ∧ sqdist a b = n ∧
    sqdist d a = n ∧ sqdist d b = n

private def RhombusPath (n : ℕ) : Prop :=
  ∃ ds : List Point, (∀ d ∈ ds, Rhombus n d) ∧ sqdist 0 ds.sum = n

private theorem third_color : ∀ a b c d : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide +kernel

private theorem rhombus_path_ne_three {n : ℕ} (hn : 0 < n) (h : RhombusPath n) :
    (distGraph (Real.sqrt (n : ℝ))).chromaticNumber ≠ 3 := by
  intro hc
  obtain ⟨c⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 3)).mp hc.le
  have edge (p : Point) {a b : Point} (hp : sqdist a b = n) : c (p+a) ≠ c (p+b) :=
    c.valid (adj_of_dist hn ((sqdist_translate p a b).trans hp))
  have same {d : Point} (hd : Rhombus n d) (p : Point) : c p = c (p+d) := by
    obtain ⟨a, b, h0a, h0b, hab, hda, hdb⟩ := hd
    simpa using third_color _ _ _ _ (edge p hab) (edge p h0a) (edge p h0b)
      (edge p hda) (edge p hdb)
  obtain ⟨ds, hds, hsum⟩ := h
  have walk (xs : List Point) (hxs : ∀ d ∈ xs, Rhombus n d) (p : Point) :
      c p = c (p+xs.sum) := by
    induction xs generalizing p with
    | nil => simp
    | cons d ds ih =>
      have h1 := same (hxs d (by simp)) p
      have h2 := ih (fun j hj => hxs j (by simp [hj])) (p+d)
      simpa [List.sum_cons, add_assoc] using h1.trans h2
  exact c.valid (adj_of_dist hn hsum) (by simpa using walk ds hds 0)

private theorem six_path : RhombusPath 6 := by
  let d₁ : Point := ![4, 1, 1]
  let d₂ : Point := ![-1, 4, -1]
  let d₃ : Point := ![-1, -4, 1]
  refine ⟨[d₁,d₂,d₃], ?_, by decide +kernel⟩
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · exact ⟨![7/3,1/3,-2/3], ![5/3,2/3,5/3], by decide +kernel⟩
  · exact ⟨![-1/3,7/3,2/3], ![-2/3,5/3,-5/3], by decide +kernel⟩
  · exact ⟨![-1/3,-7/3,-2/3], ![-2/3,-5/3,5/3], by decide +kernel⟩

/-- Each row lists a point and the backwards offsets of its earlier neighbors. -/
private abbrev Row := Point × List ℕ

private def edgesOK (n : ℕ) (before : List Point) : List Row → Bool
  | [] => true
  | (p, js) :: rows =>
    (js.all fun j => match before[j]? with
      | none => false
      | some q => decide (sqdist p q = n)) && edgesOK n (p::before) rows

private def extendsColoring (before : List (Fin 3)) : List (List ℕ) → Bool
  | [] => true
  | js :: rows => ([0, 1, 2] : List (Fin 3)).any fun a =>
    (js.all fun j => before[j]? != some a) && extendsColoring (a::before) rows

private theorem coloring_survives {n : ℕ} (f : Point → Fin 3)
    (proper : ∀ p q, sqdist p q = n → f p ≠ f q) (before : List Point) (rows : List Row)
    (valid : edgesOK n before rows = true) :
    extendsColoring (before.map f) (rows.map Prod.snd) = true := by
  induction rows generalizing before with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨p, js⟩ := row
    simp only [edgesOK, Bool.and_eq_true] at valid
    simp only [List.map_cons, extendsColoring, List.any_eq_true, Bool.and_eq_true]
    refine ⟨f p, ?_, ?_, ?_⟩
    · exact (show ∀ a : Fin 3, a ∈ ([0, 1, 2] : List (Fin 3)) by decide +kernel) (f p)
    · apply List.all_eq_true.mpr
      intro j hj
      have h := List.all_eq_true.mp valid.1 j hj
      cases he : before[j]? with
      | none => simp [he] at h
      | some q =>
        have hd : sqdist p q = n := by simpa [he] using h
        simp [List.getElem?_map, he, (proper p q hd).symm]
    · exact ih (p::before) valid.2

private theorem no_three_from_rows {n : ℕ} (hn : 0 < n) (rows : List Row)
    (hv : edgesOK n [] rows = true) (hs : extendsColoring [] (rows.map Prod.snd) = false) :
    (distGraph (Real.sqrt (n : ℝ))).chromaticNumber ≠ 3 := by
  intro hc
  obtain ⟨c⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 3)).mp hc.le
  have h := coloring_survives (fun p => c p) (fun _ _ h => c.valid (adj_of_dist hn h)) [] rows hv
  simp [hs] at h

-- Figure 5 of arXiv:2303.09513, ordered so incompatible colorings are discarded early.
private def rows22 : List Row :=
  [(![2/3, 1/3, 1/3], []),
   (![8/3, -8/3, 10/3], [0]),
   (![3, -2, -3], [1]),
   (![6, 0, 0], [0]),
   (![3, -3, -2], [0, 3]),
   (![0, 0, 0], [0, 2]),
   (![3, 3, 2], [0, 2]),
   (![14/3, 1/3, 1/3], [1, 5]),
   (![8/3, 10/3, -8/3], [0, 1, 7]),
   (![-1/3, -2/3, 1/3], [4, 7]),
   (![-7/3, 7/3, 10/3], [0, 4, 9]),
   (![10/3, -5/3, 5/3], [4, 8]),
   (![11/3, 10/3, 7/3], [8, 11]),
   (![4, -4/3, 2], [0, 3]),
   (![1, 5/3, 4], [0, 2, 12]),
   (![1, -10/3, -1], [1, 13]),
   (![4/3, 4/3, -4/3], [0, 4, 11]),
   (![-1, 11/3, 2], [0, 4, 7]),
   (![17/3, -14/3, 1/3], [14, 16]),
   (![26/3, -5/3, 7/3], [0, 5]),
   (![17/3, 1/3, 16/3], [0, 7, 18]),
   (![23/3, 10/3, 7/3], [0, 13, 14]),
   (![16/3, 0, 0], [0, 3, 21]),
   (![8/3, -5/3, 5/3], [16, 20]),
   (![-2, -4/3, 2], [0, 8, 9]),
   (![-4, 5/3, -1], [0, 7, 14]),
   (![3, -19/3, 2], [2, 10, 14]),
   (![17/3, 4/3, 1/3], [7, 18]),
   (![19/3, -1/3, 14/3], [0, 20, 24])]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem distance22_ne_three : (distGraph (Real.sqrt 22)).chromaticNumber ≠ 3 := by
  exact no_three_from_rows (n := 22) (by decide) rows22 (by decide +kernel) (by decide +kernel)

/-- Construct a path of long diagonals for the class admitting rational equilateral triangles. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k ≠ 3 → Squarefree (2*k) → k%4 = 3 →
  (∀ p : ℕ, p.Prime → p ∣ k → p%3 ≠ 2) → RhombusPath (2*k)

/-- Realize finite obstructing graphs by rational coordinates in the remaining triangle-free cases. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → k ≠ 11 → Squarefree (2*k) → k%4 = 3 →
  (∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p%3 = 2) →
  ∃ rows : List Row, edgesOK (2*k) [] rows = true ∧ extendsColoring [] (rows.map Prod.snd) = false

theorem main : H1 → H2 → OMA.R_arxiv_2303_09513_R1.H2 := by
  intro h1 h2 k hk hsf hmod
  by_cases h3 : k = 3
  · subst k
    exact rhombus_path_ne_three (n := 6) (by decide) six_path
  by_cases h11 : k = 11
  · subst k
    exact distance22_ne_three
  by_cases hp : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p%3 = 2
  · obtain ⟨rows, hv, hs⟩ := h2 k hk h11 hsf hmod hp
    exact no_three_from_rows (by omega) rows hv hs
  · exact rhombus_path_ne_three (by omega)
      (h1 k hk h3 hsf hmod fun p hpr hd hres => hp ⟨p, hpr, hd, hres⟩)

end OMA.R_arxiv_2303_09513_R1_H2_R1
