import OMAStatements.S_mo_487157

-- Credit: @Deldor14
-- The spanning, congruence and corner lemmas and the exterior/interior split below
-- are from @Venkat-RJ, with the path observation of @sarrazola.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0eed42d50503b4c793720426cb2fed0a1d8ae265/reductions/mo-487157.R1.lean (via LTS Wiki)
-- uses note #483926
-- @sarrazola observed that a connected p-cell piece meeting every column must be
-- a row. Here a path between opposite board edges forces precisely this situation.
-- The corner pigeonhole argument handles p=2 and p=3 without enumerating shapes.

namespace OMA.R_mo_487157_R2
open OMA.S_mo_487157

/-- Uniform nonempty fibres of a map on a prime-size set force either
a single image point or a surjection. -/
private lemma unequal_fibres {p : ℕ} (hp : p.Prime) (f : Fin p → Fin p)
    (many : 1 < (Finset.univ.image f).card) (missing : ∃ j, j ∉ Finset.univ.image f) :
    ∃ i j : Fin p,
      0 < (Finset.univ.filter (fun a => f a = i)).card ∧
      0 < (Finset.univ.filter (fun a => f a = j)).card ∧
      (Finset.univ.filter (fun a => f a = i)).card ≠
      (Finset.univ.filter (fun a => f a = j)).card := by
  classical
  let I := Finset.univ.image f
  let n := fun i => (Finset.univ.filter (fun a => f a = i)).card
  have pos (i) (hi : i ∈ I) : 0 < n i := by
    obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hi
    exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  let i₀ := f ⟨0, hp.pos⟩
  have h₀ : i₀ ∈ I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_contra! contra
  have uniform (i) (hi : i ∈ I) : n i = n i₀ := contra i i₀ (pos i hi) (pos i₀ h₀)
  have he : p = I.card * n i₀ := calc
    p = ∑ i ∈ I, n i := by simpa [I, n] using Finset.card_eq_sum_card_image f Finset.univ
    _ = _ := Finset.sum_const_nat uniform
  have div : I.card ∣ p := ⟨n i₀, he⟩
  rcases (Nat.dvd_prime hp).mp div with h | h
  · exact (ne_of_gt many) h
  · obtain ⟨j, hj⟩ := missing
    have hu : I = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ I) (by simp [h])
    exact hj (by change j ∈ I; simp [hu])

private lemma mixed_of_short {p : ℕ} (t : Fin p → Finset Cell) (hp : p.Prime)
    (hd : ∀ i j, i ≠ j → Disjoint (t i) (t j))
    (cover : ∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))
    (short : ∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) :
    (∀ horizontal high : Bool,
      let fixed : ℤ := if high then (p : ℤ) - 1 else 0
      let cell := fun a : Fin p => if horizontal then ((a.val : ℤ), fixed) else (fixed, (a.val : ℤ))
      let count := fun i : Fin p => (Finset.univ.filter (fun a : Fin p => cell a ∈ t i)).card
      ∃ i j : Fin p, 0 < count i ∧ 0 < count j ∧ count i ≠ count j) := by
  classical
  intro v b
  let sideCell := fun (horizontal high : Bool) (a : Fin p) =>
    let fixed : ℤ := if high then (p : ℤ) - 1 else 0
    if horizontal then ((a.val : ℤ), fixed) else (fixed, (a.val : ℤ))
  let sideCount := fun i : Fin p => (Finset.univ.filter (fun a : Fin p => sideCell v b a ∈ t i)).card
  change ∃ i j : Fin p, 0 < sideCount i ∧ 0 < sideCount j ∧ sideCount i ≠ sideCount j
  let lo : Fin p := ⟨0, hp.pos⟩
  let hi : Fin p := ⟨p-1, by have := hp.pos; omega⟩
  have hh : (hi.val : ℤ) = (p : ℤ) - 1 := by
    change ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  have owned (b' : Bool) (a : Fin p) : ∃ i, sideCell v b' a ∈ t i := by
    apply (cover _).mpr
    have := a.isLt
    cases v <;> cases b' <;> simp [sideCell] <;> omega
  choose f hf using owned b
  have f_unique (a : Fin p) (i : Fin p) : sideCell v b a ∈ t i ↔ f a = i := by
    constructor
    · intro ha
      by_contra h
      exact Finset.disjoint_left.mp (hd (f a) i h) (hf a) ha
    · rintro rfl
      exact hf a
  have many : 1 < (Finset.univ.image f).card := by
    apply Finset.one_lt_card.mpr
    refine ⟨f lo, Finset.mem_image_of_mem _ (Finset.mem_univ _), f hi,
      Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    intro he
    have hend : sideCell v b hi ∈ t (f lo) := he ▸ hf hi
    apply short (f lo) (!v) _ (hf lo) _ hend
    · cases v <;> simp [sideCell, lo]
    · cases v <;> simp [sideCell, hh]
  obtain ⟨j,hj⟩ := owned (!b) lo
  have missing : j ∉ Finset.univ.image f := by
    intro hj'
    obtain ⟨a, _, e⟩ := Finset.mem_image.mp hj'
    have ha := (f_unique a j).mpr e
    cases b
    · apply short j v _ ha _ hj <;> cases v <;> simp [sideCell]
    · apply short j v _ hj _ ha <;> cases v <;> simp [sideCell]
  obtain ⟨i, j, h₁, h₂, h₃⟩ := unequal_fibres hp f many ⟨j,missing⟩
  refine ⟨i,j, ?_⟩
  simpa only [sideCount, f_unique] using And.intro h₁ (And.intro h₂ h₃)

/-- Every tile meets the boundary and all four sides have unequal positive footprints. -/
def H1 : Prop :=
  ∀ (p : ℕ) (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ horizontal high : Bool,
      let fixed : ℤ := if high then (p : ℤ) - 1 else 0
      let cell := fun a : Fin p => if horizontal then ((a.val : ℤ), fixed) else (fixed, (a.val : ℤ))
      let count := fun i : Fin p => (Finset.univ.filter (fun a : Fin p => cell a ∈ t i)).card
      ∃ i j : Fin p, 0 < count i ∧ 0 < count j ∧ count i ≠ count j) →
    (∀ i, ¬ (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    ∀ i, Straight (t i)

/-- Some tile is strictly interior and all four sides have unequal positive footprints. -/
def H2 : Prop :=
  ∀ (p : ℕ) (t : Fin p → Finset Cell), 5 ≤ p →
    (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) →
    (∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) →
    (∀ horizontal high : Bool,
      let fixed : ℤ := if high then (p : ℤ) - 1 else 0
      let cell := fun a : Fin p => if horizontal then ((a.val : ℤ), fixed) else (fixed, (a.val : ℤ))
      let count := fun i : Fin p => (Finset.univ.filter (fun a : Fin p => cell a ∈ t i)).card
      ∃ i j : Fin p, 0 < count i ∧ 0 < count j ∧ count i ≠ count j) →
    (∃ i, (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)) →
    ∀ i, Straight (t i)

lemma step_bound (v : Bool) (x y : Cell)
    (h : |x.1 - y.1| + |x.2 - y.2| = 1) : |(if v then x.2 else x.1) - (if v then y.2 else y.1)| ≤ 1 := by
  have hx := abs_nonneg (x.1 - y.1)
  have hy := abs_nonneg (x.2 - y.2)
  cases v <;> simp <;> omega

/-- Projection of a side-connected path hits all integral levels between its endpoints. -/
private lemma hit_level (s : Finset Cell) (v : Bool) (hconn : SideConnected s)
    (a b : Cell) (ha : a ∈ s) (hb : b ∈ s) (m : ℤ)
    (hlo : (if v then a.2 else a.1) ≤ m) (hhi : m ≤ (if v then b.2 else b.1)) :
    ∃ z ∈ s, (if v then z.2 else z.1) = m := by
  have reach := hconn.2 a ha b hb
  have walk {z : Cell} (h : Relation.ReflTransGen
      (fun x y : Cell => x ∈ s ∧ y ∈ s ∧ |x.1 - y.1| + |x.2 - y.2| = 1) a z) :
      (if v then z.2 else z.1) < m ∨ ∃ w ∈ s, (if v then w.2 else w.1) = m := by
    induction h with
    | refl => by_cases he : (if v then a.2 else a.1) = m; exact Or.inr ⟨a, ha, he⟩; exact Or.inl (by omega)
    | @tail x y _ edge ih =>
      rcases ih with hlt | hhit
      · have hbnd := (abs_le.mp (step_bound v x y edge.2.2)).1
        by_cases he : (if v then y.2 else y.1) = m
        · exact Or.inr ⟨y, edge.2.1, he⟩
        · exact Or.inl (by omega)
      · exact Or.inr hhit
  exact (walk reach).resolve_left (not_lt.mpr hhi)

/-- Reaching opposite edges uses every cell for a new coordinate; side
connectivity therefore forces the other coordinate to remain constant. -/
theorem straight_of_span (p : ℕ) (s : Finset Cell) (hc : s.card = p)
    (hconn : SideConnected s) (v : Bool) (a b : Cell)
    (ha : a ∈ s) (hb : b ∈ s) (hlo : (if v then a.2 else a.1) = 0) (hhi : (if v then b.2 else b.1) = (p : ℤ) - 1) :
    Straight s := by
  have hall : Finset.Ico (0 : ℤ) p ⊆ s.image (fun z : Cell => if v then z.2 else z.1) := by
    intro m hm
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hm
    obtain ⟨z, hz, he⟩ := hit_level s v hconn a b ha hb m (by omega) (by omega)
    exact Finset.mem_image.mpr ⟨z, hz, he⟩
  have hcard := Finset.card_le_card hall
  have hsize : (Finset.Ico (0 : ℤ) p).card = p := by simp
  rw [hsize, ← hc] at hcard
  have hinj : Set.InjOn (fun z : Cell => if v then z.2 else z.1) s :=
    Finset.card_image_iff.mp (le_antisymm Finset.card_image_le hcard)
  have edge_const (x y : Cell) (hx : x ∈ s) (hy : y ∈ s)
      (hstep : |x.1 - y.1| + |x.2 - y.2| = 1) : (if !v then x.2 else x.1) = (if !v then y.2 else y.1) := by
    have hcase : x.1 = y.1 ∨ x.2 = y.2 := by
      by_contra! h
      have h1 := abs_pos.mpr (sub_ne_zero.mpr h.1)
      have h2 := abs_pos.mpr (sub_ne_zero.mpr h.2)
      omega
    cases v <;> rcases hcase with h | h <;> simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true] at *
    · exact congrArg Prod.snd (hinj hx hy h)
    · exact h
    · exact h
    · exact congrArg Prod.fst (hinj hx hy h)
  have hline (z : Cell) (hz : z ∈ s) : (if !v then z.2 else z.1) = (if !v then a.2 else a.1) := by
    have hw := hconn.2 a ha z hz
    induction hw with
    | refl => rfl
    | tail _ e ih => exact (edge_const _ _ e.1 e.2.1 e.2.2).symm.trans (ih e.1)
  cases v
  · exact Or.inr ⟨a.2, hline⟩
  · exact Or.inl ⟨a.1, hline⟩

private lemma straight_congruent {s t : Finset Cell} (hs : Straight s)
    (h : Congruent s t) : Straight t := by
  obtain ⟨d, sx, sy, sw, _, _, ht⟩ := h
  rcases hs with ⟨c, hc⟩ | ⟨c, hc⟩
  · cases sw
    · left; refine ⟨d.1 + sx * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]
    · right; refine ⟨d.2 + sy * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]
  · cases sw
    · right; refine ⟨d.2 + sy * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]
    · left; refine ⟨d.1 + sx * c, ?_⟩; intro z hz
      obtain ⟨x, hx, rfl⟩ := (ht z).mp hz
      simp [hc x hx]

/-- Each of the four corner cells belongs to a different tile in a tiling by short pieces. -/
theorem four_corner_tiles (p : ℕ) (t : Fin p → Finset Cell) (ht : (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))))
    (hs : ∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1) : 4 ≤ p := by
  classical
  let side (b : Bool) : ℤ := if b then (p : ℤ) - 1 else 0
  let corner (c : Bool × Bool) : Cell := (side c.1, side c.2)
  have hp := ht.1.two_le
  have cover (c : Bool × Bool) : ∃ i, corner c ∈ t i := by
    apply (ht.2.2.2.2 _).2
    obtain ⟨b₁,b₂⟩ := c
    cases b₁ <;> cases b₂ <;> simp [corner, side] <;> omega
  choose idx hidx using cover
  have distinct (i : Fin p) (v : Bool) (x y : Cell) (hx : x ∈ t i) (hy : y ∈ t i)
      (b c : Bool) (hb : (if v then x.2 else x.1) = side b) (hc : (if v then y.2 else y.1) = side c) : b = c := by
    cases b <;> cases c
    · rfl
    · exact (hs i v x hx y hy hb hc).elim
    · exact (hs i v y hy x hx hc hb).elim
    · rfl
  have hinj : Function.Injective idx := by
    intro x y he
    have hy : corner y ∈ t (idx x) := he ▸ hidx y
    apply Prod.ext
    · exact distinct _ false _ _ (hidx x) hy _ _ rfl rfl
    · exact distinct _ true _ _ (hidx x) hy _ _ rfl rfl
  simpa using Fintype.card_le_of_injective idx hinj

theorem main : H1 → H2 → type_of% @OMA.S_mo_487157.main := by
  intro h1 h2 p t hp hc hg hd hb
  have ht : (p.Prime ∧ (∀ i, (t i).card = p ∧ SideConnected (t i)) ∧
    (∀ i j, Congruent (t i) (t j)) ∧
    (∀ i j, i ≠ j → Disjoint (t i) (t j)) ∧
    (∀ z : Cell, (∃ i, z ∈ t i) ↔
      0 ≤ z.1 ∧ z.1 < (p : ℤ) ∧ 0 ≤ z.2 ∧ z.2 < (p : ℤ))) := ⟨hp, hc, hg, hd, hb⟩
  by_cases hs : ∀ i (v : Bool) (x : Cell), x ∈ t i → ∀ y ∈ t i,
      (if v then x.2 else x.1) = 0 → (if v then y.2 else y.1) ≠ (p : ℤ) - 1
  · have mixed := mixed_of_short t hp hd hb hs
    have h4 := four_corner_tiles p t ht hs
    have h5 : 5 ≤ p := by
      by_contra! hl
      have he : p = 4 := by omega
      subst p
      exact (by decide : ¬ Nat.Prime 4) hp
    by_cases hi : ∃ i, (∀ z ∈ t i, 0 < z.1 ∧ z.1 < (p : ℤ) - 1 ∧ 0 < z.2 ∧ z.2 < (p : ℤ) - 1)
    · exact h2 p t h5 ht hs mixed hi
    · exact h1 p t h5 ht hs mixed (by simpa using hi)
  · push Not at hs
    obtain ⟨i, v, x, hx, y, hy, h0, hp'⟩ := hs
    have hbar := straight_of_span p (t i) (hc i).1 (hc i).2 v x y hx hy h0 hp'
    exact fun j => straight_congruent hbar (hg i j)

end OMA.R_mo_487157_R2
