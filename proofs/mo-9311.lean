import OMAStatements.S_mo_9311

open scoped BigOperators ContDiff
open OMA.S_mo_9311

/-- Products of cardinal splines interpolate the grid data, and expanding their
coordinate polynomials gives the bicubic coefficients on each rectangle. -/
theorem OMA.solution : type_of% @OMA.S_mo_9311.main := by
  intro m n x y B C data hB hC
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp [interpolate, hB.1, hC.1, mul_ite]
  · unfold interpolate
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact contDiff_const.mul
      (((hB.2 i).1.comp contDiff_fst).mul ((hC.2 j).1.comp contDiff_snd))
  · intro i i' j j' hi hj
    choose b hb using fun k => (hB.2 k).2 i i' hi
    choose c hc using fun l => (hC.2 l).2 j j' hj
    refine ⟨fun r s => ∑ k, ∑ l, data k l * (b k r * c l s), ?_⟩
    intro u hu v hv
    let term (k : Fin m) (l : Fin n) (r s : Fin 4) :=
      data k l * (b k r * c l s) * (u ^ r.val * v ^ s.val)
    calc
      interpolate B C data (u, v) = ∑ k, ∑ l, ∑ r, ∑ s, term k l r s := by
        unfold interpolate
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        change data k l * (B k u * C l v) = ∑ r, ∑ s, term k l r s
        rw [hb k u hu, hc l v hv, Fintype.sum_mul_sum]
        simp only [Finset.mul_sum, term]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        ring
      _ = ∑ r, ∑ s, ∑ k, ∑ l, term k l r s := by
        simpa only [Fintype.sum_prod_type] using
          (Finset.sum_comm (f := fun (kl : Fin m × Fin n) (rs : Fin 4 × Fin 4) =>
            term kl.1 kl.2 rs.1 rs.2) (s := Finset.univ) (t := Finset.univ))
      _ = _ := by simp only [Finset.sum_mul, term]
