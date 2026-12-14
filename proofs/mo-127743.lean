import OMAStatements.S_mo_127743

namespace OMA.S_mo_127743

private theorem sum_mul_deriv {z : ℂ} {f g : Fin 2 → ℂ → ℂ}
    {df dg : Fin 2 → ℂ} (hf : ∀ k, HasDerivAt (f k) (df k) z)
    (hg : ∀ k, HasDerivAt (g k) (dg k) z) :
    HasDerivAt (fun t => ∑ k, f k t * g k t)
      ((∑ k, df k * g k z) + ∑ k, f k z * dg k) z := by
  have h : HasDerivAt (fun t => ∑ k, f k t * g k t)
      (∑ k, (df k * g k z + f k z * dg k)) z := by
    have he : (∑ k, f k * g k) = (fun t => ∑ k, f k t * g k t) := by
      funext t
      simp only [Finset.sum_apply, Pi.mul_apply]
    rw [← he]
    exact HasDerivAt.sum (u := Finset.univ) (fun k _ => (hf k).mul (hg k))
  simpa only [Finset.sum_add_distrib] using h

end OMA.S_mo_127743

open OMA.S_mo_127743

theorem OMA.solution : type_of% @OMA.S_mo_127743.main := by
  intro U A B C M N
  refine ⟨?_, ?_, ?_⟩
  · intro z hz i j
    simpa using (hasDerivAt_const (x := z) ((1 : Mat) i j))
  · intro hM hN z hz i j
    have h := sum_mul_deriv (fun k => hN z hz i k) (fun k => hM z hz k j)
    change HasDerivAt (fun t => (N t * M t) i j)
      ((((C z * N z - N z * B z) * M z) +
        N z * (B z * M z - M z * A z)) i j) z at h
    have he : (C z * N z - N z * B z) * M z +
        N z * (B z * M z - M z * A z) =
        C z * (N z * M z) - (N z * M z) * A z := by
      noncomm_ring
    rwa [he] at h
  · intro hM y hy z hz i
    have h := sum_mul_deriv (fun k => hM z hz i k) (hy z hz)
    change HasDerivAt (fun t => (M t).mulVec (y t) i)
      (((B z * M z - M z * A z).mulVec (y z)) i +
        (M z).mulVec ((A z).mulVec (y z)) i) z at h
    simpa only [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Pi.sub_apply,
      sub_add_cancel] using h
