import OMAStatements.S_oeis_a290653

/-!
# The explicit perfect dissection of side 39 and the two enumeration ranges

Source: https://oeis.org/A290653 and Drápal and Hämäläinen, arXiv:0910.5199.
Credit: @gearashi. Signed tile coordinates from @para1lel, desk note #1008699,
based on https://www.squaring.net/tri/petts/o15/o15pett.pdf.

The coordinates use the triangular-lattice basis (1,0), (1/2,√3/2). The
witness proves upper attainment directly in the stated Euclidean convex-hull
model. Vertical slices prove coverage. Projections onto three axes certify
disjoint interiors, and the extrema of the same projections recover the signed
side length, which is invariant under translation. The enumeration ranges are
split at 10, the boundary of the smaller-order counts listed in the statement.
-/
open OMA.S_oeis_a290653 Set

namespace OMA.R_oeis_a290653_R3

set_option maxHeartbeats 2000000 in
private theorem order_fifteen : HasPerfectDissection 15 := by
  classical
  let p (a b : ℝ) : Plane := WithLp.toLp 2 ![a+b/2, Real.sqrt 3 * b/2]
  let Y : Plane →L[ℝ] ℝ := (2 / Real.sqrt 3) • EuclideanSpace.proj 1
  let X : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0 - (1/2 : ℝ) • Y
  let Z : Plane →L[ℝ] ℝ := X+Y

  have sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have nz3 : Real.sqrt 3 ≠ 0 := by positivity
  have Yp (a b : ℝ) : Y (p a b) = b := by
    change (2 / Real.sqrt 3) * (Real.sqrt 3*b/2) = b
    field_simp [nz3]
  have Xp (a b : ℝ) : X (p a b) = a := by
    change (a+b/2) - (1/2:ℝ)*Y (p a b) = a
    rw [Yp]
    ring
  have Zp (a b : ℝ) : Z (p a b) = a+b := by simp [Z,Xp,Yp]

  have coords_ext {u v : Plane} (hx : X u = X v) (hy : Y u = Y v) : u = v := by
    change (2/Real.sqrt 3)*u 1 = (2/Real.sqrt 3)*v 1 at hy
    have h1 : u 1 = v 1 := mul_left_cancel₀ (div_ne_zero (by norm_num) nz3) hy
    change u 0 - (1/2:ℝ) * Y u = v 0 - (1/2:ℝ) * Y v at hx
    have hh : Y u=Y v := hy
    ext i
    fin_cases i
    · simpa [hh] using hx
    · exact h1

  let tile (a b s : ℝ) : Set Plane :=
    if 0 < s then {u | a ≤ X u ∧ b ≤ Y u ∧ Z u ≤ a+b+s}
    else {u | X u ≤ a ∧ Y u ≤ b ∧ a+b+s ≤ Z u}

  have convex_tile (a b s : ℝ) : Convex ℝ (tile a b s) := by
    dsimp only [tile]
    split
    · exact (convex_halfSpace_ge X.toLinearMap.isLinear _).inter
        ((convex_halfSpace_ge Y.toLinearMap.isLinear _).inter (convex_halfSpace_le Z.toLinearMap.isLinear _))
    · exact (convex_halfSpace_le X.toLinearMap.isLinear _).inter
        ((convex_halfSpace_le Y.toLinearMap.isLinear _).inter (convex_halfSpace_ge Z.toLinearMap.isLinear _))

  have vertices (a b s : ℝ) : ({p a b,p (a+s) b,p a (b+s)} : Set Plane) ⊆ tile a b s := by
    intro u hu
    simp only [mem_insert_iff,mem_singleton_iff] at hu
    rcases hu with rfl|rfl|rfl <;> dsimp only [tile] <;> split <;> simp only [mem_ofPred_eq,Xp,Yp,Zp] <;>
      exact ⟨by linarith,by linarith,by linarith⟩

  have hull (a b s : ℝ) (hs : s ≠ 0) :
      tile a b s = convexHull ℝ {p a b,p (a+s) b,p a (b+s)} := by
    apply le_antisymm _ (convexHull_min (vertices a b s) (convex_tile a b s))
    intro u hu
    let A := (X u-a)/s
    let B := (Y u-b)/s
    have bary : 0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 := by
      dsimp [A,B]
      by_cases h : 0 < s
      · have ⟨hx,hy,hz⟩ := (show a ≤ X u ∧ b ≤ Y u ∧ X u+Y u ≤ a+b+s by simpa [tile,h,Z] using hu)
        refine ⟨div_nonneg (by linarith) h.le,div_nonneg (by linarith) h.le,?_⟩
        rw [←add_div,div_le_one h]; linarith
      · have hneg : s < 0 := lt_of_le_of_ne (le_of_not_gt h) hs
        have ⟨hx,hy,hz⟩ := (show X u ≤ a ∧ Y u ≤ b ∧ a+b+s ≤ X u+Y u by simpa [tile,h,Z] using hu)
        refine ⟨div_nonneg_of_nonpos (by linarith) hneg.le,
          div_nonneg_of_nonpos (by linarith) hneg.le,?_⟩
        rw [←add_div,div_le_one_of_neg hneg]; linarith
    let w : Fin 3 → ℝ := ![1-A-B,A,B]
    let pts : Fin 3 → Plane := ![p a b,p (a+s) b,p a (b+s)]
    have hw (i : Fin 3) : 0 ≤ w i := by
      fin_cases i <;> simp [w] <;> linarith [bary.1,bary.2.1,bary.2.2]
    have hsum : ∑ i, w i = 1 := by simp [w,Fin.sum_univ_three]; ring
    have hv (i : Fin 3) : pts i ∈ ({p a b,p (a+s) b,p a (b+s)} : Set Plane) := by
      fin_cases i <;> simp [pts]
    have mem := (convex_convexHull ℝ ({p a b,p (a+s) b,p a (b+s)} : Set Plane)).sum_mem
      (fun i (_ : i ∈ Finset.univ) => hw i) hsum (fun i _ => subset_convexHull _ _ (hv i))
    have eq : ∑ i, w i • pts i = u := by
      apply coords_ext <;> simp [Fin.sum_univ_three,w,pts,A,B,Xp,Yp] <;> field_simp [hs] <;> ring
    rwa [eq] at mem

  have distance (a b c d : ℝ) :
      dist (p a b) (p c d) ^ 2 = (a-c)^2 + (a-c)*(b-d) + (b-d)^2 := by
    rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    change ((a+b/2)-(c+d/2))^2 + (Real.sqrt 3*b/2 - Real.sqrt 3*d/2)^2 = _
    nlinarith only [sq3,congrArg (fun r : ℝ => r*(b-d)^2) sq3]

  have equilateral (a b s : ℝ) (hs : s ≠ 0) : IsEquilateralTriangle |s| (tile a b s) := by
    refine ⟨abs_pos.mpr hs,p a b,p (a+s) b,p a (b+s),?_,?_,?_,hull a b s hs⟩
    all_goals
      apply (sq_eq_sq₀ dist_nonneg (abs_nonneg s)).mp
      rw [distance,sq_abs]
      ring

  let peak (f : Plane →L[ℝ] ℝ) (a b s : ℝ) : ℝ :=
    max (f (p a b)) (max (f (p (a+s) b)) (f (p a (b+s))))

  have support (f : Plane →L[ℝ] ℝ) (a b s : ℝ) (hs : s ≠ 0) :
      IsGreatest (f '' tile a b s) (peak f a b s) := by
    constructor
    · let v := vertices a b s
      have h₀ := v (show p a b ∈ _ by simp)
      have h₁ := v (show p (a+s) b ∈ _ by simp)
      have h₂ := v (show p a (b+s) ∈ _ by simp)
      dsimp only [peak]
      rw [max_def,max_def]
      split_ifs <;> first | exact ⟨_,h₀,rfl⟩ | exact ⟨_,h₁,rfl⟩ | exact ⟨_,h₂,rfl⟩
    · rintro y ⟨z,hz,rfl⟩
      rw [hull a b s hs] at hz
      apply convexHull_min (t := {z | f z ≤ peak f a b s}) _ (convex_halfSpace_le f.toLinearMap.isLinear _) hz
      intro u hu
      change f u ≤ max (f (p a b)) (max (f (p (a+s) b)) (f (p a (b+s))))
      rcases hu with rfl|rfl|hu
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · rcases hu with rfl
        exact (le_max_right _ _).trans (le_max_right _ _)

  have translate_peak (f : Plane →L[ℝ] ℝ) {a b s c d r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0)
      {v : Plane} (eq : tile c d r = (fun z => z+v) '' tile a b s) :
      peak f c d r = peak f a b s + f v := by
    have l := support f a b s hs
    have h := support f c d r hr
    apply le_antisymm
    · obtain ⟨z,hz,he⟩ := h.1
      rw [eq] at hz
      obtain ⟨u,hu,rfl⟩ := hz
      rw [← he,map_add]
      have h' := l.2 (show f u ∈ _ from ⟨u,hu,rfl⟩)
      linarith
    · obtain ⟨u,hu,he⟩ := l.1
      rw [← he,←map_add]
      exact h.2 ⟨u+v,eq ▸ ⟨u,hu,rfl⟩,rfl⟩

  have signed_peak (a b s : ℝ) :
      2*(peak X a b s+peak Y a b s-peak Z a b s) -
        (peak X a b s + peak (-X) a b s) = s := by
    by_cases h : 0 ≤ s
    · simp only [peak,Xp,Yp,Zp,neg_apply,max_def]
      split_ifs <;> linarith
    · simp only [peak,Xp,Yp,Zp,neg_apply,max_def]
      split_ifs <;> linarith

  have no_translate {a b s c d r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0) (hne : s ≠ r) (v : Plane) :
      tile c d r ≠ (fun z => z+v) '' tile a b s := by
    intro eq
    have hx := translate_peak X hs hr eq
    have hy := translate_peak Y hs hr eq
    have hz := translate_peak Z hs hr eq
    have hn := translate_peak (-X) hs hr eq
    change _ = _ + (X v+Y v) at hz
    change _ = _ + -X v at hn
    apply hne
    linarith [signed_peak a b s,signed_peak c d r]

  have strict_max (f : Plane →L[ℝ] ℝ) (surj : Function.Surjective f)
      {a b s : ℝ} (hs : s ≠ 0) {z : Plane} (hz : z ∈ interior (tile a b s)) :
      f z < peak f a b s := by
    have incl : tile a b s ⊆ f ⁻¹' Iic (peak f a b s) := fun x hx => (support f a b s hs).2 ⟨x,hx,rfl⟩
    have op : IsOpenMap (fun w : Plane => f w) := f.toLinearMap.isOpenMap_of_finiteDimensional surj
    have hp : f z ∈ interior (Iic (peak f a b s)) :=
      op.interior_preimage_subset_preimage_interior ((interior_mono incl) hz)
    rw [interior_Iic] at hp
    exact hp

  let fcoord : Fin 3 → Plane →L[ℝ] ℝ := ![X,Y,Z]
  have onto (i : Fin 3) : Function.Surjective (fcoord i) := by
    intro r
    fin_cases i
    · exact ⟨p r 0,Xp _ _⟩
    · exact ⟨p 0 r,Yp _ _⟩
    · exact ⟨p r 0,by simp [fcoord,Zp]⟩

  let originCoord (i : Fin 3) (a b : ℝ) : ℝ := ![a,b,a+b] i
  have peak_hi (i : Fin 3) (a b s : ℝ) :
      peak (fcoord i) a b s = originCoord i a b + max 0 s := by
    fin_cases i <;> simp [peak,fcoord,originCoord,Xp,Yp,Zp,max_def] <;> split_ifs <;> linarith
  have peak_lo (i : Fin 3) (a b s : ℝ) :
      -peak (-(fcoord i)) a b s = originCoord i a b + min 0 s := by
    fin_cases i <;> simp [peak,fcoord,originCoord,Xp,Yp,Zp,max_def,min_def] <;> split_ifs <;> linarith

  have separated (i : Fin 3) {a b s c d r : ℝ} (hs : s ≠ 0) (hr : r ≠ 0)
      (gap : originCoord i a b + max 0 s ≤ originCoord i c d + min 0 r) :
      Disjoint (interior (tile a b s)) (interior (tile c d r)) := by
    apply Set.disjoint_left.mpr
    intro z hl hh
    have less := strict_max (fcoord i) (onto i) hs hl
    have other := (support (-(fcoord i)) c d r hr).2
      (show (-(fcoord i)) z ∈ _ from ⟨z,interior_subset hh,rfl⟩)
    rw [peak_hi] at less
    have lo := peak_lo i c d r
    change -(fcoord i z) ≤ _ at other
    linarith

  -- Signed lattice coordinates from @para1lel, desk note #1008699.
  let a : Fin 15 → ℤ := ![20, 0, 11, 20, 11, 13, 8, 0, 8, 20, 11, 13, 8, 0, 13]
  let b : Fin 15 → ℤ := ![12, 20, 19, 0, 17, 17, 17, 0, 20, 19, 28, 19, 12, 28, 12]
  let s : Fin 15 → ℤ := ![(-12), 8, 9, 19, 2, (-5), 3, 20, (-8), (-7), (-11), (-2), 5, 11, 7]

  let piece (i : Fin 15) := tile (a i) (b i) (s i)
  let base (k : Fin 3) (i : Fin 15) : ℤ := ![a i,b i,a i+b i] k
  have base_cast (k : Fin 3) (i : Fin 15) :
      originCoord k (a i) (b i) = (base k i : ℝ) := by
    fin_cases k <;> simp [base,originCoord]

  have sizes : ∀ i : Fin 15, s i ≠ 0 := by dsimp only [s]; decide
  have unique_sizes : Function.Injective s := by
    change ∀ i j : Fin 15, s i = s j → i=j
    dsimp only [s]
    decide
  have gaps : ∀ i j : Fin 15, i ≠ j → ∃ k : Fin 3,
      base k i + max 0 (s i) ≤ base k j + min 0 (s j) ∨
      base k j + max 0 (s j) ≤ base k i + min 0 (s i) := by dsimp only [base,a,b,s]; decide +kernel

  have pieces_disjoint (i j : Fin 15) (hne : i ≠ j) :
      Disjoint (interior (piece i)) (interior (piece j)) := by
    have cert {u v : Fin 15} (k : Fin 3)
        (h : base k u + max 0 (s u) ≤ base k v + min 0 (s v)) :
        Disjoint (interior (piece u)) (interior (piece v)) := by
      apply separated k (by exact_mod_cast sizes u) (by exact_mod_cast sizes v)
      rw [base_cast,base_cast]
      exact_mod_cast h
    obtain ⟨k,h|h⟩ := gaps i j hne
    · exact cert k h
    · exact (cert k h).symm

  have pieces_cover : (⋃ i, piece i) = tile 0 0 39 := by
    ext u
    constructor
    · rintro ⟨_,⟨i,rfl⟩,hi⟩
      change u ∈ tile (a i) (b i) (s i) at hi
      fin_cases i <;> norm_num [a,b,s,tile,Z] at hi ⊢ <;>
        obtain ⟨hx,hy,hxy⟩ := hi <;> exact ⟨by linarith,by linarith,by linarith⟩
    · intro houter
      have ⟨hx,hy,hxy⟩ := (show 0 ≤ X u ∧ 0 ≤ Y u ∧ X u+Y u ≤ 39 by simpa [tile,Z] using houter)
      have covers (i : Fin 15) (x y d : ℤ) (ha : a i = x) (hb : b i = y) (hs : s i = d)
          (h : u ∈ tile x y d) : u ∈ ⋃ j, piece j := by
        apply mem_iUnion.mpr
        refine ⟨i,?_⟩
        simpa only [piece,ha,hb,hs] using h
      by_cases x8 : X u ≤ 8
      ·
        by_cases y0 : Y u ≤ 20 - X u
        ·
          refine covers 7 0 0 20 (by decide) (by decide) (by decide) ?_
          norm_num [tile,Z]
          exact ⟨by linarith,by linarith,by linarith⟩
        ·
          by_cases y1 : Y u ≤ 20
          ·
            refine covers 8 8 20 (-8) (by decide) (by decide) (by decide) ?_
            norm_num [tile,Z]
            exact ⟨by linarith,by linarith,by linarith⟩
          ·
            by_cases y2 : Y u ≤ 28 - X u
            ·
              refine covers 1 0 20 8 (by decide) (by decide) (by decide) ?_
              norm_num [tile,Z]
              exact ⟨by linarith,by linarith,by linarith⟩
            ·
              by_cases y3 : Y u ≤ 28
              ·
                refine covers 10 11 28 (-11) (by decide) (by decide) (by decide) ?_
                norm_num [tile,Z]
                exact ⟨by linarith,by linarith,by linarith⟩
              ·
                refine covers 13 0 28 11 (by decide) (by decide) (by decide) ?_
                norm_num [tile,Z]
                exact ⟨by linarith,by linarith,by linarith⟩
      ·
        by_cases x11 : X u ≤ 11
        ·
          by_cases y0 : Y u ≤ 20 - X u
          ·
            refine covers 7 0 0 20 (by decide) (by decide) (by decide) ?_
            norm_num [tile,Z]
            exact ⟨by linarith,by linarith,by linarith⟩
          ·
            by_cases y1 : Y u ≤ 12
            ·
              refine covers 0 20 12 (-12) (by decide) (by decide) (by decide) ?_
              norm_num [tile,Z]
              exact ⟨by linarith,by linarith,by linarith⟩
            ·
              by_cases y2 : Y u ≤ 25 - X u
              ·
                refine covers 12 8 12 5 (by decide) (by decide) (by decide) ?_
                norm_num [tile,Z]
                exact ⟨by linarith,by linarith,by linarith⟩
              ·
                by_cases y3 : Y u ≤ 17
                ·
                  refine covers 5 13 17 (-5) (by decide) (by decide) (by decide) ?_
                  norm_num [tile,Z]
                  exact ⟨by linarith,by linarith,by linarith⟩
                ·
                  by_cases y4 : Y u ≤ 28 - X u
                  ·
                    refine covers 6 8 17 3 (by decide) (by decide) (by decide) ?_
                    norm_num [tile,Z]
                    exact ⟨by linarith,by linarith,by linarith⟩
                  ·
                    by_cases y5 : Y u ≤ 28
                    ·
                      refine covers 10 11 28 (-11) (by decide) (by decide) (by decide) ?_
                      norm_num [tile,Z]
                      exact ⟨by linarith,by linarith,by linarith⟩
                    ·
                      refine covers 13 0 28 11 (by decide) (by decide) (by decide) ?_
                      norm_num [tile,Z]
                      exact ⟨by linarith,by linarith,by linarith⟩
        ·
          by_cases x13 : X u ≤ 13
          ·
            by_cases y0 : Y u ≤ 20 - X u
            ·
              refine covers 7 0 0 20 (by decide) (by decide) (by decide) ?_
              norm_num [tile,Z]
              exact ⟨by linarith,by linarith,by linarith⟩
            ·
              by_cases y1 : Y u ≤ 12
              ·
                refine covers 0 20 12 (-12) (by decide) (by decide) (by decide) ?_
                norm_num [tile,Z]
                exact ⟨by linarith,by linarith,by linarith⟩
              ·
                by_cases y2 : Y u ≤ 25 - X u
                ·
                  refine covers 12 8 12 5 (by decide) (by decide) (by decide) ?_
                  norm_num [tile,Z]
                  exact ⟨by linarith,by linarith,by linarith⟩
                ·
                  by_cases y3 : Y u ≤ 17
                  ·
                    refine covers 5 13 17 (-5) (by decide) (by decide) (by decide) ?_
                    norm_num [tile,Z]
                    exact ⟨by linarith,by linarith,by linarith⟩
                  ·
                    by_cases y4 : Y u ≤ 30 - X u
                    ·
                      refine covers 4 11 17 2 (by decide) (by decide) (by decide) ?_
                      norm_num [tile,Z]
                      exact ⟨by linarith,by linarith,by linarith⟩
                    ·
                      by_cases y5 : Y u ≤ 19
                      ·
                        refine covers 11 13 19 (-2) (by decide) (by decide) (by decide) ?_
                        norm_num [tile,Z]
                        exact ⟨by linarith,by linarith,by linarith⟩
                      ·
                        refine covers 2 11 19 9 (by decide) (by decide) (by decide) ?_
                        norm_num [tile,Z]
                        exact ⟨by linarith,by linarith,by linarith⟩
          ·
            by_cases x20 : X u ≤ 20
            ·
              by_cases y0 : Y u ≤ 20 - X u
              ·
                refine covers 7 0 0 20 (by decide) (by decide) (by decide) ?_
                norm_num [tile,Z]
                exact ⟨by linarith,by linarith,by linarith⟩
              ·
                by_cases y1 : Y u ≤ 12
                ·
                  refine covers 0 20 12 (-12) (by decide) (by decide) (by decide) ?_
                  norm_num [tile,Z]
                  exact ⟨by linarith,by linarith,by linarith⟩
                ·
                  by_cases y2 : Y u ≤ 32 - X u
                  ·
                    refine covers 14 13 12 7 (by decide) (by decide) (by decide) ?_
                    norm_num [tile,Z]
                    exact ⟨by linarith,by linarith,by linarith⟩
                  ·
                    by_cases y3 : Y u ≤ 19
                    ·
                      refine covers 9 20 19 (-7) (by decide) (by decide) (by decide) ?_
                      norm_num [tile,Z]
                      exact ⟨by linarith,by linarith,by linarith⟩
                    ·
                      refine covers 2 11 19 9 (by decide) (by decide) (by decide) ?_
                      norm_num [tile,Z]
                      exact ⟨by linarith,by linarith,by linarith⟩
            ·
              refine covers 3 20 0 19 (by decide) (by decide) (by decide) ?_
              norm_num [tile,Z]
              exact ⟨by linarith,by linarith,by linarith⟩

  refine ⟨39,tile 0 0 39,fun i => (s i).natAbs,piece,?_,?_,pieces_cover,pieces_disjoint,?_⟩
  · simpa using equilateral 0 0 39 (by norm_num)
  · intro i
    simpa [piece] using equilateral (a i) (b i) (s i) (by exact_mod_cast sizes i)
  · intro i j h v
    apply no_translate (by exact_mod_cast sizes i) (by exact_mod_cast sizes j) _ v
    intro eq
    apply h
    exact unique_sizes (by exact_mod_cast eq)


/-- Exclude the small orders for which the source lists all the dissection counts. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 10 → ¬ HasPerfectDissection n

/-- Exclude the orders between the smaller catalogue and the first perfect dissection. -/
def H2 : Prop := ∀ n : ℕ, 10 < n → n < 15 → ¬ HasPerfectDissection n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290653.main := by
  intro small upper
  refine ⟨⟨by decide,order_fifteen⟩,?_⟩
  rintro n ⟨hn,hdis⟩
  by_contra! below
  by_cases h : n ≤ 10
  · exact small n hn h hdis
  · exact upper n (by omega) below hdis
end OMA.R_oeis_a290653_R3
