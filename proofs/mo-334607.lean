import OMAStatements.S_mo_334607
open Polynomial
theorem OMA.solution : type_of% @OMA.S_mo_334607.main := by
  intro F _ _ _ K E Γ _ v _ Ω j c
  let : Valued E Γ := Valued.mk' v
  rintro ⟨D,_,hD⟩
  let q := Fintype.card F
  let T := (algebraMap K E) ((algebraMap (RatFunc F) K) (c X))
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq T (show 0 < q from Fintype.card_pos)
  let i := (algebraMap E Ω)
  have hroot : (i s)^q = j (c X) := by
    rw [← map_pow,hs]
    rfl
  have hchar : (q : Ω) = 0 := by
    let emb := j.comp (algebraMap F (RatFunc F))
    simpa only [q, map_natCast, map_zero] using congrArg emb (FiniteField.cast_card_eq_zero F)
  have hz : D (j (c X)) = 0 := by
    rw [← hroot,D.leibniz_pow,nsmul_eq_mul,hchar,zero_mul]
  have hone : D (j (c X)) = 1 := by
    simpa using hD X 1 one_ne_zero
  exact zero_ne_one (hz.symm.trans hone)
