-- Credit: @zhibuzhibu
import OMAStatements.S_mo_141030

namespace OMA.Work

open Polynomial OMA.S_mo_141030

lemma quotient_one_obstruction {A B : Type} [CommRing A] [CommRing B]
    [Nontrivial B] (q : A[X]) (f : A[X] →+* B) (hf : f q = 0) :
    ¬ Nonempty (Q (1 : A[X]) ≃+* Q q) := by
  rintro ⟨e⟩
  have hleft : (1 : Q (1 : A[X])) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (Set.mem_singleton 1)
  have hright : (1 : Q q) = 0 := by
    simpa only [map_one, map_zero] using congrArg e hleft
  have hmem : (1 : A[X]) ∈ Ideal.span {q} :=
    Ideal.Quotient.eq_zero_iff_mem.mp hright
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have hbad : (1 : B) = 0 := by
    calc
      (1 : B) = f 1 := (map_one f).symm
      _ = f (q * u) := congrArg f hu
      _ = 0 := by rw [map_mul, hf, zero_mul]
  exact one_ne_zero hbad

lemma not_artinian_claim : ¬ ArtinianClaim := by
  intro h
  let A := PowerSeries ℚ
  let F := FractionRing A
  let t : A := PowerSeries.X
  let q : A[X] := 1 - C t * X
  let f : A[X] →+* F :=
    eval₂RingHom (algebraMap A F) ((algebraMap A F t)⁻¹)
  have ht : t ≠ 0 := PowerSeries.X_ne_zero
  have htf : algebraMap A F t ≠ 0 := by
    intro hz
    exact ht (IsFractionRing.injective A F (by simpa using hz))
  have hf : f q = 0 := by
    simp [f, q, mul_inv_cancel₀ htf]
  have hd : (1 : A[X]).discr = 1 := by
    simpa only [C_1] using (discr_C (1 : A))
  have hcong : C ((1 : A[X]).discr ^ 2 * t) ∣ q - 1 := by
    rw [hd]
    simp only [one_pow, one_mul]
    refine ⟨-X, ?_⟩
    dsimp [q]
    ring
  exact quotient_one_obstruction q f hf (h ℚ 1 q hcong)

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141030.main) := by
  intro h
  exact OMA.Work.not_artinian_claim h.2

