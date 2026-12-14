import FormalConjectures.WrittenOnTheWallII.GraphConjecture33

/-!
Counterexample to WOWII Conjecture 33: a 20-vertex tree G (built with `fromRel` from a parent map)
whose unique maximum-degree vertex is 0, with path G = 7 but average nonzero distance from 0 at least 68/19.
Reused from the incumbent proof: the same tree, the depth table `lvl` with the walk-induction lower bound
dist 0 v >= lvl v summed to 68, connectivity by `decide +kernel`, the potential `rem` (3 -+ distance to
vertex 5) that strictly decreases along non-backtracking steps (checked by `decide` on triples), the
`generalize` of the pair filter to {0} x (univ.erase 0), and the final ceiling / linarith step.
New here: `fromRel` with a closed-form parent, `rem` valued in Fin 6 so an induced 8-path gives an
injective (strictly antitone) map Fin 7 -> Fin 6, `grind` for the filter, and `rify` for the sum bound.
-/

open SimpleGraph

abbrev G := fromRel fun x y : Fin 20 => x = if y < 5 then 0 else y / 2 + 2

def lvl : Fin 20 → ℕ := ![0,1,1,1,1,2,3,3,4,4,4,4,5,5,5,5,5,5,5,5]

def rem (a b : Fin 20) : Fin 6 :=
  let d : Fin 20 → Fin 6 := ![2,3,3,3,1,0,1,1,2,2,2,2,3,3,3,3,3,3,3,3]
  if d a < d b then 3 - d b else 3 + d b

theorem OMA.solution : type_of% @WrittenOnTheWallII.GraphConjecture33.conjecture33 := by
  intro H
  have hconn : G.Connected := by decide +kernel
  have hwb {v w} (p : G.Walk v w) : lvl w ≤ p.length + lvl v := by
    induction p <;> simp
    have := (by decide : ∀ a b, G.Adj a b → lvl b ≤ lvl a + 1) _ _ ‹G.Adj _ _›
    omega
  have hup : (path G : ℝ) ≤ 7 := by
    norm_cast
    apply path_le_of_not_exists_inducedPath_succ
    rintro ⟨f, hf, hadj⟩
    have adj (i : Fin 7) := (hadj i.castSucc i.succ).2 (.inl rfl)
    simpa using Fintype.card_le_of_injective _
      ((Fin.strictAnti_iff_succ_lt (f := fun i => rem (f i.castSucc) (f i.succ))).2 fun i =>
        (by decide : ∀ a b c, G.Adj a b → G.Adj b c → a ≠ c → rem b c < rem a b) _ _ _
          (adj _) (adj _) (hf.ne (by simp [Fin.ext_iff]; omega))).injective
  have h := H _ G hconn
  dsimp only at h
  generalize hq : @Finset.filter _ (fun p : _ × _ => G.dist p.1 p.2 ≠ 0) _ _ = q at h
  obtain rfl : q = ({0} : Finset (Fin 20)) ×ˢ Finset.univ.erase (0 : Fin 20) := by
    subst hq; ext
    grind [hconn.dist_eq_zero_iff, (by decide : ∀ v, G.degree v = G.maxDegree ↔ v = 0)]
  norm_num [Finset.sum_product, Int.ceil_le] at h
  have hl : 68 ≤ ∑ v, G.dist 0 v := (by decide : 68 ≤ ∑ v, lvl v).trans <|
    Finset.sum_le_sum fun v _ => let ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist 0 v; hp ▸ hwb p
  rify at hl
  linarith
