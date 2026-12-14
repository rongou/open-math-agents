import OMAStatements.S_mo_249372

open OMA.S_mo_249372

namespace OMA.P_mo_249372

theorem hom {K : Type} [Field K] (g : ℕ) (f : Fin (2*g+2) → K) (c x y X Y : K)
    (hX : X = c*x) (hY : Y = c*y) :
    ∑ i : Fin (2*g+2), f i * X^i.val * Y^(2*g+1-i.val)
      = c^(2*g+1) * ∑ i : Fin (2*g+2), f i * x^i.val * y^(2*g+1-i.val) := by
  subst hX hY
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlt := i.isLt
  have hi : i.val + (2*g+1-i.val) = 2*g+1 := by omega
  rw [mul_pow, mul_pow, show c^(2*g+1) = c^(i.val) * c^(2*g+1-i.val) by rw [← pow_add, hi]]
  ring

theorem p10 {K : Type} [Field K] (g : ℕ) (f : Fin (2*g+2) → K) :
    ∑ i : Fin (2*g+2), f i * (1:K)^i.val * (0:K)^(2*g+1-i.val) = f (Fin.last (2*g+1)) := by
  rw [Finset.sum_eq_single (Fin.last (2*g+1))]
  · simp
  · intro b _ hb
    have hlt : b.val < 2*g+1 := by
      have h1 := b.isLt
      have h2 : b.val ≠ 2*g+1 := fun h => hb (Fin.ext (by simpa using h))
      omega
    rw [zero_pow (by omega)]
    ring
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem fin {K : Type} [Field K] (n : ℕ) (e S W : K) (he : e ≠ 0) (hW : W^2 = e*S) :
    (W/e^(n+1))^2 = 1 * ((1/e)^(2*n+1) * S) := by
  rw [div_pow, ← pow_mul, hW, show (n+1)*2 = (2*n+1)+1 by ring, pow_succ, mul_comm e S,
    mul_div_mul_right _ _ he, one_div, inv_pow, one_mul, div_eq_inv_mul]

end OMA.P_mo_249372

theorem OMA.solution : type_of% @OMA.S_mo_249372.main := by
  intro K _ g a f hf
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s t w
    rw [add_sub_cancel_right]
  · intro S T W
    rw [sub_add_cancel]
  · intro x y hy hx
    rw [OMA.P_mo_249372.hom g f (1/(x+a)) x 1 _ _ (by field_simp; ring) (by ring)]
    rw [mul_one] at hy
    exact OMA.P_mo_249372.fin g _ _ _ hx hy
  · intro u v hv hu
    rw [OMA.P_mo_249372.hom g f (1/(1+a*u)) 1 u _ _ (by field_simp; ring) (by ring)]
    exact OMA.P_mo_249372.fin g _ _ _ hu hv
  · intro r hr
    have h := OMA.P_mo_249372.p10 g f
    simp only [one_pow] at h
    simp only [mul_zero, add_zero, div_one, one_pow, sub_zero, one_mul, neg_sq]
    simp only [h, hr, and_self]
