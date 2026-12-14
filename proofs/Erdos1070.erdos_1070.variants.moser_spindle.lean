import FormalConjectures.ErdosProblems.«1070»

/-!
# Short proof of Erdős Problem 1070 (Moser spindle bound)

Constructs `m` separated copies of the 7-vertex Moser spindle via the rotation
`(cos θ, sin θ) = (5/6, √11/6)`, proves every 3 vertices of a copy contain a
unit-distance edge, and sums the fiber bounds with `Finset.card_biUnion_le`.
-/

open SimpleGraph Finset
open scoped EuclideanGeometry

private def moserE : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (1, 2), (3, 1), (3, 2), (0, 4), (0, 5), (4, 5), (6, 4), (6, 5), (3, 6)]

private def moserAdj (a b : Fin 7) : Bool :=
  decide ((a, b) ∈ moserE ∨ (b, a) ∈ moserE)

private lemma moser_tri :
    ∀ a b c : Fin 7, a ≠ b → a ≠ c → b ≠ c →
      moserAdj a b ∨ moserAdj a c ∨ moserAdj b c := by decide

theorem OMA.solution : type_of% @Erdos1070.erdos_1070.variants.moser_spindle := by
  intro m
  classical
  let R (p : ℝ × ℝ) : ℝ × ℝ := ((5 * p.1 - √11 * p.2) / 6, (√11 * p.1 + 5 * p.2) / 6)
  let v : Fin 7 → ℝ × ℝ
    | 0 => (0, 0) | 1 => (√3 / 2, 1 / 2) | 2 => (√3 / 2, -1 / 2) | 3 => (√3, 0)
    | 4 => R (√3 / 2, 1 / 2) | 5 => R (√3 / 2, -1 / 2) | 6 => R (√3, 0)
  let pt (p : Fin m × Fin 7) : ℝ² := !₂[(v p.2).1 + 5 * p.1, (v p.2).2]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : √11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  have h33 : (√3 * √11) ^ 2 = 33 := by rw [mul_pow, h3, h11]; norm_num
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ :
      1 < √3 ∧ √3 < 2 ∧ 3 < √11 ∧ √11 < 4 ∧ (11 : ℝ) / 2 < √3 * √11 ∧ √3 * √11 < 6 := by
    have p3 := Real.sqrt_nonneg 3; have p11 := Real.sqrt_nonneg 11
    have p33 := mul_nonneg p3 p11
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
  have hE : ∀ p ∈ moserE, ((v p.1).1 - (v p.2).1) ^ 2 + ((v p.1).2 - (v p.2).2) ^ 2 = 1 := by
    intro p hp
    simp only [moserE, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (dsimp [v, R]; ring_nf; try simp only [h3, h11]; try norm_num)
  have hdist (i : Fin m) (a b : Fin 7) (h : moserAdj a b) : dist (pt (i, a)) (pt (i, b)) = 1 := by
    have hd {x y : Fin 7} (hxy : (x, y) ∈ moserE) : dist (pt (i, x)) (pt (i, y)) = 1 := by
      simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, pt, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.dist_eq, sq_abs, add_sub_add_right_eq_sub, hE _ hxy,
        Real.sqrt_one]
    simp only [moserAdj, decide_eq_true_eq] at h
    exact h.elim hd fun h' => (dist_comm _ _).trans (hd h')
  have hφ : Function.Injective pt := by
    rintro ⟨i, a⟩ ⟨i', b⟩ h
    have hx : (v a).1 + 5 * (i : ℝ) = (v b).1 + 5 * (i' : ℝ) := by simpa [pt] using congrArg (· 0) h
    have hy : (v a).2 = (v b).2 := by simpa [pt] using congrArg (· 1) h
    have vx : ∀ j : Fin 7, 0 ≤ (v j).1 ∧ (v j).1 ≤ 2 := fun j => by
      fin_cases j <;> dsimp [v, R] <;> constructor <;> linarith only [b1, b2, b3, b4]
    have hi : i = i' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt <;>
        (have : _ := (Nat.cast_le (α := ℝ)).2 hlt
         push_cast at this
         linarith only [hx, (vx a).1, (vx a).2, (vx b).1, (vx b).2, this])
    subst hi
    have hx' : (v a).1 = (v b).1 := by linarith only [hx]
    refine Prod.ext rfl ?_
    fin_cases a <;> fin_cases b <;> dsimp [v, R] at hx' hy ⊢ <;>
      first | rfl | linarith only [hx', hy, b1, b2, b3, b4, b5, b6]
  set X : Finset ℝ² := univ.image pt
  refine (show X.card = 7 * m by rw [card_image_of_injective _ hφ]; simp [mul_comm]) ▸
    (Erdos1070.f_le X).trans ?_
  obtain ⟨s, hs⟩ := (UnitDistancePlaneGraph (X : Set ℝ²)).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  let g (i : Fin m) (j : Fin 7) : X := ⟨pt (i, j), mem_coe.2 (mem_image_of_mem _ (mem_univ _))⟩
  let F (i : Fin m) : Finset (Fin 7) := univ.filter fun j => g i j ∈ s
  have hfib (i : Fin m) : (F i).card ≤ 2 := by
    by_contra h
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (lt_of_not_ge h)
    have hit {x y} (hx : x ∈ F i) (hy : y ∈ F i) (he : moserAdj x y) :=
      hs.isIndepSet (mem_filter.1 hx).2 (mem_filter.1 hy).2
        (fun e => by simpa [show pt (i, x) = pt (i, y) from congrArg Subtype.val e] using hdist i x y he)
        (hdist i x y he)
    rcases moser_tri a b c hab hac hbc with e | e | e
    · exact hit ha hb e
    · exact hit ha hc e
    · exact hit hb hc e
  calc s.card
    _ ≤ (univ.biUnion fun i => (F i).image (g i)).card := card_le_card fun x hx => by
        obtain ⟨⟨i, j⟩, -, hij⟩ := mem_image.1 (mem_coe.1 x.2)
        have hx' : g i j = x := Subtype.ext hij
        subst hx'
        exact mem_biUnion.2 ⟨i, mem_univ _, mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩⟩
    _ ≤ ∑ i : Fin m, (F i).card := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    _ ≤ 2 * m := by simpa [mul_comm] using sum_le_sum fun i (_ : i ∈ univ) => hfib i
