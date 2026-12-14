import OMAStatements.S_arxiv_2610_20182

open OMA.S_arxiv_2610_20182

private theorem e_nat (m : ℕ) [NeZero m] (k : ℕ) :
    e m (k : ZMod m) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / m) := by
  rw [← ZMod.toCircle_natCast (N := m)]
  exact (ZMod.toCircle_apply (k : ZMod m)).symm

private theorem e_add (m : ℕ) [NeZero m] (a b : ZMod m) :
    e m (a + b) = e m a * e m b := by
  have he (t : ZMod m) : e m t = ZMod.stdAddChar t :=
    (ZMod.stdAddChar_apply t).trans (ZMod.toCircle_apply t) |>.symm
  simp only [he, AddChar.map_add_eq_mul]

private theorem e_scale (n q : ℕ) [NeZero n] [NeZero q]
    (a : ZMod (n * q)) (x : ZMod q) :
    e (n * q) ((n : ZMod (n * q)) * a * (x.val : ZMod (n * q))) =
      e q (ZMod.castHom (Dvd.intro_left n rfl) (ZMod q) a * x) := by
  have ha : ZMod.castHom (Dvd.intro_left n rfl) (ZMod q) a = (a.val : ZMod q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast]
  rw [ha]
  have h₁ : (n : ZMod (n * q)) * a * (x.val : ZMod (n * q)) =
      ((n * a.val * x.val : ℕ) : ZMod (n * q)) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have h₂ : (a.val : ZMod q) * x = ((a.val * x.val : ℕ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [h₁, h₂, e_nat, e_nat]
  congr 1
  push_cast
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  field_simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_20182.main := by
  intro n q _ _ h d n₂
  classical
  unfold charSum kl
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro b hb
  have he :
      (h : ZMod (n * q)) * (b : ZMod (n * q)) +
        ((d : ZMod (n * q)) + (n : ZMod (n * q)) * ((x : ZMod q).val : ZMod (n * q))) *
          (↑(b⁻¹ : (ZMod (n * q))ˣ) : ZMod (n * q)) =
      ((h : ZMod (n * q)) * (b : ZMod (n * q)) +
        (↑(b⁻¹ : (ZMod (n * q))ˣ) : ZMod (n * q)) * (d : ZMod (n * q))) +
        (n : ZMod (n * q)) * (↑(b⁻¹ : (ZMod (n * q))ˣ) : ZMod (n * q)) *
          ((x : ZMod q).val : ZMod (n * q)) := by ring
  rw [he]
  simp_rw [e_add, e_scale]
  ring
