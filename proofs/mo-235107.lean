import OMAStatements.S_mo_235107
import Mathlib

/-!
Nilpotent Higgs fields on a line bundle over a reduced space vanish. At each stalk the bundle is
free of rank one (`line p : M p ≃ R p`), so an endomorphism `f` acts as multiplication by the
scalar `r = e (f (e⁻¹ 1))`, and `fᵏ` acts as `rᵏ`. If `fⁿ = 0` then `rⁿ = 0`, so `r = 0`
because `R p` is reduced, and hence `f = 0`. Thus `germ u = 0 = germ 0`, and injectivity gives
`u = 0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_235107.main := by
  intro P R M _ _ _ _ line H _ germ hinj h0 u n hn hnil
  have key : ∀ p (f : Module.End (R p) (M p)), f ^ n = 0 → f = 0 := by
    intro p f hf
    set e := line p
    set r : R p := e (f (e.symm 1)) with hr
    have hfx : ∀ x, e (f x) = r * e x := by
      intro x
      obtain ⟨y, rfl⟩ := e.symm.surjective x
      rw [show e.symm y = y • e.symm 1 by rw [← map_smul]; simp]
      simp [hr, mul_comm]
    have hpow : ∀ k x, e ((f ^ k) x) = r ^ k * e x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => intro x; simp [pow_succ, ih, hfx, mul_assoc]
    have hr0 : r = 0 := IsReduced.eq_zero r ⟨n, by simpa [hf, eq_comm] using hpow n (e.symm 1)⟩
    ext x
    apply e.injective
    simp [hfx, hr0]
  apply hinj
  rw [h0]
  funext p
  exact key p _ (hnil p)
