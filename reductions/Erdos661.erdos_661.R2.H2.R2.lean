import OMAReductions.R_Erdos661_erdos_661_R2
import Mathlib

/-!
# Exact finite graphs from a squared-distance palette

Normalize two blue anchors to (0,0) and (1,0). Two squared labels and
a sign determine a red candidate by intersecting the two circles.
Two distinct red candidates serve as anchors for the blue candidates.
Edges test membership of the actual squared distance in the palette.
A balanced complete bipartite subgraph gives a configuration. At a
fixed palette size each side has at most 2m² candidate codes, with
the palette providing the only real parameters. Conversely, every dyadic
configuration with at least two points per side has such an encoding.
-/

namespace OMA.R_Erdos661_erdos_661_R2_H2_R2

open Filter EuclideanGeometry

/-- Decode complete bipartite subgraphs of finite labelled site catalogs. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (R B : Finset (Fin m × Fin m × Bool))
      (u v : Fin m × Fin m × Bool → ℝ × ℝ) (s : Fin m → ℝ),
    R.card = n → B.card = n → (∀ l, 0 < s l) →
    Set.InjOn u (R : Set _) → Set.InjOn v (B : Set _) →
    (∀ i ∈ R, ∀ j ∈ B, ∃ l, ((u i).1-(v j).1)^2 + ((u i).2-(v j).2)^2 = s l) →
    ∃ A B : Finset ℝ², A.card = n ∧ B.card = n ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ m

/-- Find a balanced biclique in an exact graph whose vertices are pairs of
squared-distance labels and a Boolean. Once s and the red anchors are
chosen, all sites and all edges are determined. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop,
    ∃ m : ℕ, (m : ℝ) ≤ ε * ((2 ^ k : ℝ) / Real.sqrt (k : ℝ)) ∧
    ∃ s : Fin m → ℝ, (∀ l, 0 < s l) ∧
    let site (u v : ℝ × ℝ) (c : Fin m × Fin m × Bool) : ℝ × ℝ :=
      let dx := v.1-u.1
      let dy := v.2-u.2
      let d := dx^2 + dy^2
      let a := (1 + (s c.1-s c.2.1)/d)/2
      let root := Real.sqrt (s c.1/d-a^2)
      let h := if c.2.2 then root else -root
      (u.1+a*dx-h*dy, u.2+a*dy+h*dx)
    let red := site (0,0) (1,0)
    ∃ r₀ r₁ : Fin m × Fin m × Bool, red r₀ ≠ red r₁ ∧
    let blue := site (red r₀) (red r₁)
    ∃ R B : Finset (Fin m × Fin m × Bool),
      R.card = 2^k ∧ B.card = 2^k ∧
      Set.InjOn red (R : Set _) ∧ Set.InjOn blue (B : Set _) ∧
      ∀ i ∈ R, ∀ j ∈ B, ∃ l, ((red i).1-(blue j).1)^2 + ((red i).2-(blue j).2)^2 = s l

/-- A balanced biclique decodes to disjoint sets with at most one distance per label. -/
theorem decode : H1 := by
  classical
  intro n m R B u v s hR hB hs hu hv hedges
  let embed (p : ℝ × ℝ) : ℝ² := !₂[p.1,p.2]
  have he : Function.Injective embed := by
    intro p q h
    apply Prod.ext
    · exact congrArg (fun w : ℝ² => w 0) h
    · exact congrArg (fun w : ℝ² => w 1) h
  have hdist (p q : ℝ × ℝ) :
      dist (embed p) (embed q)^2 = (p.1 - q.1)^2 + (p.2 - q.2)^2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [embed, Real.dist_eq, sq_abs]
  let A := R.image (embed ∘ u)
  let B' := B.image (embed ∘ v)
  let D := Finset.univ.image fun l : Fin m => Real.sqrt (s l)
  refine ⟨A,B',?_,?_,?_,?_⟩
  · exact (Finset.card_image_of_injOn fun i hi j hj h => hu hi hj (he h)).trans hR
  · exact (Finset.card_image_of_injOn fun i hi j hj h => hv hi hj (he h)).trans hB
  · apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp hp
    obtain ⟨j,hj,ej⟩ := Finset.mem_image.mp hq
    have hsame : u i = v j := he (ei.trans ej.symm)
    obtain ⟨l,hl⟩ := hedges i hi j hj
    rw [hsame] at hl
    have hzero : 0 = s l := by simpa using hl
    exact (hs l).ne' hzero.symm
  · have hsub : Erdos661.crossDistanceSet A B' ⊆ D := by
      intro d hd
      obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨l,hl⟩ := hedges i hi j hj
      refine Finset.mem_image.mpr ⟨l,Finset.mem_univ _,?_⟩
      rw [← hl, ← hdist, Real.sqrt_sq dist_nonneg]
      rfl
    calc
      _ ≤ D.card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp

theorem main : H1 → H2 → OMA.R_Erdos661_erdos_661_R2.H2 := by
  intro decode graphs ε hε
  filter_upwards [graphs ε hε] with k hk
  obtain ⟨m, hm, s, hs, r₀, r₁, _, R, B, hR, hB, hu, hv, hedges⟩ := hk
  obtain ⟨A, B', hA, hB', hdisjoint, hcard⟩ :=
    decode (2^k) m R B _ _ s hR hB hs hu hv hedges
  exact ⟨A, B', hA, hB', hdisjoint,
    (show ((Erdos661.crossDistanceSet A B').card : ℝ) ≤ m by exact_mod_cast hcard).trans hm⟩

/-- Constructing the bicliques alone suffices for the dyadic distance bound. -/
theorem of_graphs : H2 → OMA.R_Erdos661_erdos_661_R2.H2 := main decode

/-- Every dyadic configuration can be encoded using its actual distance palette. -/
theorem graphs_of_dyadic : OMA.R_Erdos661_erdos_661_R2.H2 → H2 := by
  classical

  let Point := ℝ × ℝ

  let sqDist (z u : Point) : ℝ := (z.1 - u.1)^2 + (z.2 - u.2)^2

  have sqDist_pos {u v : Point} (huv : u ≠ v) : 0 < sqDist v u := by
    by_cases hx : v.1 = u.1
    · have hy : v.2 ≠ u.2 := fun h => huv (Prod.ext hx h).symm
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hy))
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (sq_nonneg _)

  -- Resolve each point into coordinates along and perpendicular to the anchor segment.
  let frame (u v : Point) (a h : ℝ) : Point :=
    (u.1 + a * (v.1 - u.1) - h * (v.2 - u.2),
     u.2 + a * (v.2 - u.2) + h * (v.1 - u.1))

  let along (u v : Point) (s t : ℝ) : ℝ :=
    (1 + (s - t) / sqDist v u) / 2

  let radicand (u v : Point) (s t : ℝ) : ℝ :=
    s / sqDist v u - (along u v s t)^2

  let chart (u v : Point) (s t : ℝ) (sign : Bool) : Point :=
    let h := Real.sqrt (radicand u v s t)
    frame u v (along u v s t) (if sign then h else -h)

  have sqDist_frame_left (u v : Point) (a h : ℝ) :
      sqDist (frame u v a h) u = (a^2 + h^2) * sqDist v u := by
    dsimp only [sqDist, frame]
    ring

  have sqDist_frame_right (u v : Point) (a h : ℝ) :
      sqDist (frame u v a h) v = ((a-1)^2 + h^2) * sqDist v u := by
    dsimp only [sqDist, frame]
    ring

  have exists_frame (u v z : Point) (huv : u ≠ v) :
      ∃ a h : ℝ, frame u v a h = z := by
    let dx := v.1 - u.1
    let dy := v.2 - u.2
    let px := z.1 - u.1
    let py := z.2 - u.2
    have hd := (sqDist_pos huv).ne'
    refine ⟨(px*dx + py*dy) / sqDist v u, (py*dx - px*dy) / sqDist v u, ?_⟩
    apply Prod.ext <;> dsimp [frame, dx, dy, px, py] <;> field_simp [hd] <;> dsimp only [sqDist] <;> ring

  have chart_recovery_data (u v z : Point) (huv : u ≠ v) :
      0 ≤ radicand u v (sqDist z u) (sqDist z v) ∧
      ∃ sign : Bool, chart u v (sqDist z u) (sqDist z v) sign = z := by
    obtain ⟨a,h,rfl⟩ := exists_frame u v z huv
    have hd := (sqDist_pos huv).ne'
    let s := sqDist (frame u v a h) u
    let t := sqDist (frame u v a h) v
    have ha : along u v s t = a := by
      dsimp only [s,t,along]
      rw [sqDist_frame_left, sqDist_frame_right]
      field_simp [hd]
      ring
    have hr : radicand u v s t = h^2 := by
      dsimp only [radicand]
      rw [ha]
      dsimp only [s]
      rw [sqDist_frame_left]
      field_simp [hd]
      ring
    refine ⟨hr.symm ▸ sq_nonneg h, ?_⟩
    change ∃ sign : Bool, chart u v s t sign = frame u v a h
    by_cases hh : 0 ≤ h
    · exact ⟨true, by simp [chart, ha, hr, Real.sqrt_sq_eq_abs, abs_of_nonneg hh]⟩
    · exact ⟨false, by simp [chart, ha, hr, Real.sqrt_sq_eq_abs, abs_of_neg (lt_of_not_ge hh)]⟩

  let Code (m : ℕ) := Fin m × Fin m × Bool

  let site {m : ℕ} (s : Fin m → ℝ) (u v : Point) (c : Code m) : Point :=
    chart u v (s c.1) (s c.2.1) c.2.2

  have dist_sq (x y : ℝ²) :
      dist x y ^ 2 = (x 0-y 0)^2 + (x 1-y 1)^2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [Real.dist_eq,sq_abs]

  -- Send two blue points to (0,0) and (1,0) by a similarity.
  let normalize (o p x : ℝ²) : Point :=
    (((x 0-o 0)*(p 0-o 0)+(x 1-o 1)*(p 1-o 1)) / dist p o ^ 2,
     ((x 1-o 1)*(p 0-o 0)-(x 0-o 0)*(p 1-o 1)) / dist p o ^ 2)

  have normalize_sqDist (o p x y : ℝ²) (hp : p ≠ o) :
      sqDist (normalize o p x) (normalize o p y) = dist x y^2 / dist p o^2 := by
    have hn := pow_ne_zero 2 (dist_ne_zero.mpr hp)
    rw [dist_sq x y]
    dsimp only [sqDist,normalize]
    generalize he : dist p o ^ 2 = d
    have hd : d ≠ 0 := he ▸ hn
    field_simp [hd]
    rw [he.symm.trans (dist_sq p o)]
    ring

  have normalize_origin (o p : ℝ²) : normalize o p o = (0,0) := by simp [normalize]

  have normalize_unit (o p : ℝ²) (hp : p ≠ o) : normalize o p p = (1,0) := by
    have hsq : (p 0-o 0)*(p 0-o 0)+(p 1-o 1)*(p 1-o 1) = dist p o^2 := by
      rw [dist_sq]
      ring
    have hn := pow_ne_zero 2 (dist_ne_zero.mpr hp)
    simp [normalize, hsq, hn, mul_comm]

  have normalize_injective (o p : ℝ²) (hp : p ≠ o) : Function.Injective (normalize o p) := by
    intro x y h
    have hh := normalize_sqDist o p x y hp
    rw [h] at hh
    have hz : dist x y ^ 2 / dist p o ^ 2 = 0 := by simpa [sqDist] using hh.symm
    have hd := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 (dist_ne_zero.mpr hp))
    exact dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

  -- Encode each point by its two squared-distance labels and one choice of sign.
  have encode_points {m n : ℕ} (s : Fin m → ℝ) (u v : Point) (huv : u ≠ v)
      (points : Fin n → Point) (first second : Fin n → Fin m)
      (left : ∀ i, sqDist (points i) u = s (first i))
      (right : ∀ i, sqDist (points i) v = s (second i)) :
      ∃ code : Fin n → Code m, ∀ i, site s u v (code i) = points i ∧
        0 ≤ radicand u v (s (code i).1) (s (code i).2.1) := by
    have recovered (i : Fin n) := chart_recovery_data u v (points i) huv
    simp_rw [left, right] at recovered
    choose sign hsign using fun i => (recovered i).2
    exact ⟨fun i => (first i,second i,sign i), fun i => ⟨hsign i,(recovered i).1⟩⟩

  let Catalog (n m : ℕ) : Prop :=
    ∃ s : Fin m → ℝ, (∀ l, 0 < s l) ∧
    let red := site s (0,0) (1,0)
    ∃ r₀ r₁ : Code m, red r₀ ≠ red r₁ ∧
    let blue := site s (red r₀) (red r₁)
    ∃ R B : Finset (Code m), R.card = n ∧ B.card = n ∧
      Set.InjOn red (R : Set _) ∧ Set.InjOn blue (B : Set _) ∧
      ∀ i ∈ R, ∀ j ∈ B, ∃ l, sqDist (red i) (blue j) = s l

  have decoded_image {m n : ℕ} (code : Fin n → Code m)
      (siteFn : Code m → Point) (points : Fin n → Point) (hinj : Function.Injective points)
      (decodes : ∀ i, siteFn (code i) = points i) :
      (by classical exact (Finset.univ.image code).card) = n ∧
      (by classical exact Set.InjOn siteFn ((Finset.univ.image code : Finset (Code m)) : Set _)) := by
    classical
    have hcode : Function.Injective code := by
      intro i j h
      apply hinj
      rw [← decodes, ← decodes, h]
    constructor
    · simp [Finset.card_image_of_injective _ hcode]
    · intro c hc e he h
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
      rw [decodes,decodes] at h
      exact congrArg code (hinj h)

  -- Use the observed distances as labels and take the images of the two color classes.
  have packing_of_exact {n : ℕ} (hn : 2 ≤ n) (A B : Finset ℝ²)
      (hA : A.card = n) (hB : B.card = n) (hab : Disjoint A B) :
      Catalog n (Erdos661.crossDistanceSet A B).card := by
    classical
    let D := Erdos661.crossDistanceSet A B
    let ea := (Finset.equivFinOfCardEq hA).symm
    let eb := (Finset.equivFinOfCardEq hB).symm
    let a (i : Fin n) := (ea i).val
    let b (i : Fin n) := (eb i).val
    let f₀ : Fin n := ⟨0,by omega⟩
    let f₁ : Fin n := ⟨1,by omega⟩
    have hindex : f₁ ≠ f₀ := fun e => by have hh := congrArg Fin.val e; simp [f₀,f₁] at hh
    have ha : Function.Injective a := Subtype.val_injective.comp ea.injective
    have hb : Function.Injective b := Subtype.val_injective.comp eb.injective
    have hanchor : b f₁ ≠ b f₀ := hb.ne hindex
    let f := normalize (b f₀) (b f₁)
    have hfinj : Function.Injective f := normalize_injective _ _ hanchor
    let red (i : Fin n) := f (a i)
    let blue (i : Fin n) := f (b i)
    have hr : Function.Injective red := hfinj.comp ha
    have hbl : Function.Injective blue := hfinj.comp hb
    have hzero : blue f₀ = (0,0) := normalize_origin _ _
    have hone : blue f₁ = (1,0) := normalize_unit _ _ hanchor
    let idx (i j : Fin n) : Fin D.card := D.equivFin ⟨dist (a i) (b j),
      Finset.mem_image.mpr ⟨(a i,b j),Finset.mem_product.mpr ⟨(ea i).property,(eb j).property⟩,rfl⟩⟩
    let s (l : Fin D.card) := ((D.equivFin.symm l).val)^2 / dist (b f₁) (b f₀)^2
    have hs (l : Fin D.card) : 0 < s l := by
      have hpos : ∀ d ∈ D, 0 < d := by
        intro d hd
        obtain ⟨⟨x,y⟩,hxy,rfl⟩ := Finset.mem_image.mp hd
        obtain ⟨hx,hy⟩ := Finset.mem_product.mp hxy
        exact dist_pos.mpr (fun heq => hab.notMem_of_mem_left_finset hx (heq ▸ hy))
      exact div_pos (pow_pos (hpos _ (D.equivFin.symm l).property) _)
        (pow_pos (dist_pos.mpr hanchor) _)
    have labels (i j : Fin n) : sqDist (red i) (blue j) = s (idx i j) := by
      simpa [red,blue,f,s,idx] using normalize_sqDist (b f₀) (b f₁) (a i) (b j) hanchor
    have red0 (i : Fin n) : sqDist (red i) (0,0) = s (idx i f₀) := hzero ▸ labels i f₀
    have red1 (i : Fin n) : sqDist (red i) (1,0) = s (idx i f₁) := hone ▸ labels i f₁
    have hanchors : ((0,0) : Point) ≠ (1,0) := by norm_num
    obtain ⟨rc,hrc⟩ := encode_points s (0,0) (1,0) hanchors red
      (fun i => idx i f₀) (fun i => idx i f₁) red0 red1
    let redSite := site s (0,0) (1,0)
    have rdecode (i : Fin n) : redSite (rc i) = red i := (hrc i).1
    have hrAnch : redSite (rc f₀) ≠ redSite (rc f₁) := by
      rw [rdecode,rdecode]
      exact hr.ne hindex.symm
    have rev (z w : Point) : sqDist z w = sqDist w z := by dsimp only [sqDist]; ring
    have blue0 (j : Fin n) : sqDist (blue j) (redSite (rc f₀)) = s (idx f₀ j) := by
      rw [rdecode,rev]
      exact labels f₀ j
    have blue1 (j : Fin n) : sqDist (blue j) (redSite (rc f₁)) = s (idx f₁ j) := by
      rw [rdecode,rev]
      exact labels f₁ j
    obtain ⟨bc,hbc⟩ := encode_points s _ _ hrAnch blue (idx f₀) (idx f₁) blue0 blue1
    let blueSite := site s (redSite (rc f₀)) (redSite (rc f₁))
    have bdecode (i : Fin n) : blueSite (bc i) = blue i := (hbc i).1
    have rr := decoded_image rc redSite red hr rdecode
    have bb := decoded_image bc blueSite blue hbl bdecode
    refine ⟨s,hs,rc f₀,rc f₁,hrAnch,Finset.univ.image rc,Finset.univ.image bc,
      rr.1,bb.1,rr.2,bb.2,?_⟩
    intro c hc e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
    refine ⟨idx i j,?_⟩
    change sqDist (redSite (rc i)) (blueSite (bc j)) = _
    rw [rdecode,bdecode]
    exact labels i j

  intro h ε hε
  filter_upwards [h ε hε, Filter.eventually_ge_atTop 1] with k hk hkpos
  obtain ⟨A,B,hA,hB,hab,hcard⟩ := hk
  refine ⟨(Erdos661.crossDistanceSet A B).card,hcard,?_⟩
  have hk' : 2 ≤ 2 ^ k := by
    simpa using (Nat.pow_le_pow_right (by omega : 0 < 2) hkpos)
  exact packing_of_exact hk' A B hA hB hab

/-- The exact graph construction and the dyadic geometric construction are equivalent. -/
theorem exact_iff_graphs : OMA.R_Erdos661_erdos_661_R2.H2 ↔ H2 :=
  ⟨graphs_of_dyadic, of_graphs⟩

end OMA.R_Erdos661_erdos_661_R2_H2_R2
