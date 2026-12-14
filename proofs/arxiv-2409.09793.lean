import OMAStatements.S_arxiv_2409_09793
import Mathlib

-- Proof of Theorem 1.1 of arXiv:2409.09793 (Caragea, Lee) for r = 2, 3, following
-- Section 3 of the paper: the minors factor as a unit times omega^(a^2) - 1 or as
-- (omega^(p^2) - 1)(omega^(q^2) - 1) - (omega^(pq) - 1)^2, and writing
-- exp(2 i t) - 1 = 2 i sin(t) exp(i t) reduces vanishing to N dividing a square.


open OMA.S_arxiv_2409_09793 Complex

/-- The angle tπ/N. -/
noncomputable def th (N : ℕ) (t : ℤ) : ℝ := t * Real.pi / N

/-- exp(2πit/N) for an integer t. -/
noncomputable def E (N : ℕ) (t : ℤ) : ℂ := Complex.exp (2 * (th N t : ℂ) * Complex.I)

theorem q1 (N : ℕ) (s t : ℤ) : th N (s + t) = th N s + th N t := by
  unfold th; push_cast; ring

theorem q2 (N : ℕ) (s t : ℤ) : E N (s + t) = E N s * E N t := by
  unfold E
  rw [← Complex.exp_add, q1]
  congr 1
  push_cast
  ring

theorem q3 (N : ℕ) (n : ℕ) : ω N ^ n = E N n := by
  unfold ω E th
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem q4 (N : ℕ) (t : ℤ) :
    E N t - 1 = 2 * Complex.I * (Real.sin (th N t) : ℂ) * Complex.exp ((th N t : ℂ) * Complex.I) := by
  unfold E
  rw [Complex.ofReal_sin, Complex.sin]
  set z : ℂ := (th N t : ℂ)
  have h1 : Complex.exp (2 * z * Complex.I) = Complex.exp (z * Complex.I) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; ring
  have h2 : Complex.exp (-z * Complex.I) * Complex.exp (z * Complex.I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [h1]
  linear_combination (-(Complex.I ^ 2)) * h2 + (Complex.exp (z * Complex.I) ^ 2 - 1) * Complex.I_sq

theorem q5 (N : ℕ) (hN : 0 < N) (t : ℤ) (h : ¬ (N : ℤ) ∣ t) : Real.sin (th N t) ≠ 0 := by
  intro h0
  rw [Real.sin_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  apply h
  refine ⟨n, ?_⟩
  unfold th at hn
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have : (t : ℝ) = N * n := by
    field_simp at hn
    nlinarith [Real.pi_pos, hn]
  exact_mod_cast this

theorem q6 (N : ℕ) (hsq : Squarefree N) (p : ℤ) (hp : p ≠ 0) (hlt : p.natAbs < N) :
    ¬ (N : ℤ) ∣ p ^ 2 := by
  intro h
  rw [Int.natCast_dvd, Int.natAbs_pow] at h
  have := (Squarefree.dvd_pow_iff_dvd hsq (by norm_num : (2 : ℕ) ≠ 0)).1 h
  have hpos : 0 < p.natAbs := Int.natAbs_pos.2 hp
  have := Nat.le_of_dvd hpos this
  omega

theorem q7 (N : ℕ) (t : ℤ) : E N t ≠ 0 := Complex.exp_ne_zero _

theorem q8 (N : ℕ) (hN : 0 < N) (hsq : Squarefree N) (p : ℤ) (hp : p ≠ 0)
    (hlt : p.natAbs < N) : E N (p ^ 2) - 1 ≠ 0 := by
  rw [q4]
  have := q5 N hN (p ^ 2) (q6 N hsq p hp hlt)
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  exact mul_ne_zero (mul_ne_zero h2 (by exact_mod_cast this)) (Complex.exp_ne_zero _)

/-- The 2 × 2 core: E(x² + y²) − E(2xy) ≠ 0 for distinct residues. -/
theorem q9 (N : ℕ) (hN : 0 < N) (hsq : Squarefree N) (x y : ℕ) (hx : x < N) (hy : y < N)
    (hxy : x ≠ y) :
    E N (x * x) * E N (y * y) - E N (x * y) * E N (y * x) ≠ 0 := by
  have key : E N (x * x) * E N (y * y) - E N (x * y) * E N (y * x) =
      E N (2 * x * y) * (E N (((y : ℤ) - x) ^ 2) - 1) := by
    rw [← q2, ← q2, mul_sub, ← q2, mul_one]
    congr 2 <;> ring
  rw [key]
  refine mul_ne_zero (q7 _ _) (q8 N hN hsq _ ?_ ?_)
  · omega
  · omega

/-- The 3 × 3 core. -/
theorem q10 (N : ℕ) (hN : 0 < N) (hsq : Squarefree N) (x y z : ℕ) (hx : x < N) (hy : y < N)
    (hz : z < N) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    E N (x * x) * E N (y * y) * E N (z * z) - E N (x * x) * E N (y * z) * E N (z * y) -
      E N (x * y) * E N (y * x) * E N (z * z) + E N (x * y) * E N (y * z) * E N (z * x) +
      E N (x * z) * E N (y * x) * E N (z * y) - E N (x * z) * E N (y * y) * E N (z * x) ≠ 0 := by
  set p : ℤ := (y : ℤ) - x with hp
  set q : ℤ := (z : ℤ) - x with hq
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hpq0 : p - q ≠ 0 := by omega
  have hpl : p.natAbs < N := by omega
  have hql : q.natAbs < N := by omega
  have hpql : (p - q).natAbs < N := by omega
  set A : ℤ := (x : ℤ) * (2 * y + 2 * z - x)
  have key : E N (x * x) * E N (y * y) * E N (z * z) - E N (x * x) * E N (y * z) * E N (z * y) -
      E N (x * y) * E N (y * x) * E N (z * z) + E N (x * y) * E N (y * z) * E N (z * x) +
      E N (x * z) * E N (y * x) * E N (z * y) - E N (x * z) * E N (y * y) * E N (z * x) =
      E N A * ((E N (p ^ 2) - 1) * (E N (q ^ 2) - 1) - (E N (p * q) - 1) ^ 2) := by
    have e1 : E N (x * x) * E N (y * y) * E N (z * z) = E N A * E N (p ^ 2) * E N (q ^ 2) := by
      rw [← q2, ← q2, ← q2, ← q2]; congr 1; ring
    have e2 : E N (x * x) * E N (y * z) * E N (z * y) = E N A * E N (p * q) * E N (p * q) := by
      rw [← q2, ← q2, ← q2, ← q2]; congr 1; ring
    have e3 : E N (x * y) * E N (y * x) * E N (z * z) = E N A * E N (q ^ 2) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    have e4 : E N (x * y) * E N (y * z) * E N (z * x) = E N A * E N (p * q) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    have e5 : E N (x * z) * E N (y * x) * E N (z * y) = E N A * E N (p * q) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    have e6 : E N (x * z) * E N (y * y) * E N (z * x) = E N A * E N (p ^ 2) := by
      rw [← q2, ← q2, ← q2]; congr 1; ring
    rw [e1, e2, e3, e4, e5, e6]
    ring
  rw [key]
  refine mul_ne_zero (q7 _ _) ?_
  intro hD
  rw [q4, q4, q4] at hD
  set sP := Real.sin (th N (p ^ 2))
  set sQ := Real.sin (th N (q ^ 2))
  set sR := Real.sin (th N (p * q))
  have hthm : th N (p ^ 2) + th N (q ^ 2) = 2 * th N (p * q) + th N ((p - q) ^ 2) := by
    unfold th; push_cast; ring
  set eP := Complex.exp ((th N (p ^ 2) : ℂ) * Complex.I)
  set eQ := Complex.exp ((th N (q ^ 2) : ℂ) * Complex.I)
  set eR := Complex.exp ((th N (p * q) : ℂ) * Complex.I)
  set em := Complex.exp ((th N ((p - q) ^ 2) : ℂ) * Complex.I)
  have hexp : eP * eQ = eR ^ 2 * em := by
    have l : eP * eQ = Complex.exp (((th N (p ^ 2) + th N (q ^ 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have r : eR ^ 2 * em =
        Complex.exp (((2 * th N (p * q) + th N ((p - q) ^ 2) : ℝ) : ℂ) * Complex.I) := by
      rw [pow_two eR, ← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [l, r, hthm]
  have hD' : eR ^ 2 * (((sP * sQ : ℝ) : ℂ) * em - ((sR ^ 2 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination (-1 / 4 : ℂ) * hD - (sP : ℂ) * sQ * hexp +
      ((sP : ℂ) * sQ * eP * eQ - (sR : ℂ) ^ 2 * eR ^ 2) * Complex.I_sq
  have h3 : Complex.ofReal (sP * sQ) * em = Complex.ofReal (sR ^ 2) := by
    have := (mul_eq_zero.1 hD').resolve_left (pow_ne_zero _ (Complex.exp_ne_zero _))
    push_cast at this ⊢
    linear_combination this
  have h4 := congrArg Complex.im h3
  rw [Complex.im_ofReal_mul, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im] at h4
  have h4' : (sP = 0 ∨ sQ = 0) ∨ Real.sin (th N ((p - q) ^ 2)) = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · exact Or.inl (mul_eq_zero.1 h)
    · exact Or.inr h
  have hsP : sP ≠ 0 := q5 N hN _ (q6 N hsq p hp0 hpl)
  have hsQ : sQ ≠ 0 := q5 N hN _ (q6 N hsq q hq0 hql)
  have hsm := q5 N hN _ (q6 N hsq (p - q) hpq0 hpql)
  rcases h4' with (h | h) | h
  · exact hsP h
  · exact hsQ h
  · exact hsm h

theorem q11 : ∀ N : ℕ, 4 ≤ N → Squarefree N → ∀ K : Finset (Fin N),
    (K.card = 2 ∨ K.card = 3) → (fourierPrincipal N K).det ≠ 0 := by
  intro N hN4 hsq K hK
  have hN : 0 < N := by omega
  have hval : ∀ (i j : K), (fourierPrincipal N K) i j =
      E N ((((i : Fin N) : ℕ) : ℤ) * (((j : Fin N) : ℕ) : ℤ)) := by
    intro i j
    unfold fourierPrincipal
    rw [Matrix.of_apply, q3]
    push_cast; rfl
  have hinj : ∀ (i j : K), i ≠ j → ((i : Fin N) : ℕ) ≠ ((j : Fin N) : ℕ) := by
    intro i j hij h
    exact hij (Subtype.ext (Fin.ext h))
  rcases hK with h2 | h3
  · let e := (K.orderIsoOfFin h2).toEquiv
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, hval]
    have h01 : e 0 ≠ e 1 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    have := q9 N hN hsq _ _ ((e 0 : Fin N).isLt) ((e 1 : Fin N).isLt) (hinj _ _ h01)
    exact this
  · let e := (K.orderIsoOfFin h3).toEquiv
    rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, hval]
    have h01 : e 0 ≠ e 1 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    have h02 : e 0 ≠ e 2 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    have h12 : e 1 ≠ e 2 := fun h => by
      have := e.injective h; exact absurd this (by decide)
    have := q10 N hN hsq _ _ _ ((e 0 : Fin N).isLt) ((e 1 : Fin N).isLt) ((e 2 : Fin N).isLt)
      (hinj _ _ h01) (hinj _ _ h02) (hinj _ _ h12)
    exact this


theorem OMA.solution : type_of% @OMA.S_arxiv_2409_09793.main := q11
