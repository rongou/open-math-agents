import OMAReductions.R_arxiv_2011_07386_R1

open OMA.S_arxiv_2011_07386


private theorem finite_norm_fiber (u : ℤ√2) (a b : ℤ) :
    {z : ℤ√2 | u ≠ 0 ∧ z.norm = a ∧ (z + u).norm = b}.Finite := by
  classical
  let : Zsqrtd.Nonsquare 2 := ⟨fun n hn => by
    by_cases h : n ≤ 1
    · interval_cases n <;> omega
    · have hn2 : 2 ≤ n := by omega
      nlinarith [Nat.mul_le_mul hn2 hn2]⟩
  let : IsDomain (ℤ√2) := inferInstanceAs (IsDomain (Zsqrtd ((2 : ℕ) : ℤ)))
  by_cases hu : u = 0
  · simp [hu]
  let p : Polynomial (ℤ√2) :=
    Polynomial.C (star u) * Polynomial.X ^ 2 -
    Polynomial.C ((b : ℤ√2) - a - u.norm) * Polynomial.X + Polynomial.C ((a : ℤ√2) * u)
  have hp : p ≠ 0 := by
    intro hz
    have hc := congrArg (fun f : Polynomial (ℤ√2) => f.coeff 2) hz
    have hs : star u = 0 := by
      simpa only [p, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero,
        if_pos rfl, if_true, if_neg (by decide : (2:ℕ) ≠ 1), if_neg (by decide : (2:ℕ) ≠ 0),
        if_neg (by decide : (1:ℕ) ≠ 2), mul_one, mul_zero, sub_zero, add_zero] using hc
    exact hu (star_eq_zero.mp hs)
  apply (Polynomial.finite_setOfPred_isRoot hp).subset
  rintro z ⟨_, rfl, rfl⟩
  change p.eval z = 0
  simp only [p, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Zsqrtd.norm_eq_mul_conj, star_add]
  ring

theorem OMA.solution : OMA.R_arxiv_2011_07386_R1.H3 := by
  intro H M

  classical
  let box (T : ℕ) := Set.Icc (-(T:ℤ)) (T:ℤ)
  let fiber (i j a b : ℤ) := {z : ℤ√2 | (⟨i,j⟩ : ℤ√2) ≠ 0 ∧ z.norm = a ∧
    (z + (⟨i,j⟩ : ℤ√2)).norm = b}
  have hf : (⋃ i ∈ box M, ⋃ j ∈ box M, ⋃ a ∈ box H, ⋃ b ∈ box H, fiber i j a b).Finite :=
    (Set.finite_Icc _ _).biUnion fun i _ =>
      (Set.finite_Icc _ _).biUnion fun j _ =>
        (Set.finite_Icc _ _).biUnion fun a _ =>
          (Set.finite_Icc _ _).biUnion fun b _ => finite_norm_fiber ⟨i,j⟩ a b
  apply hf.subset
  rintro z ⟨hz,w,hw,hn,hd⟩
  have coord (x : ℤ) (h : x^2 ≤ (M:ℤ)^2) : x ∈ box M :=
    abs_le.mp (abs_le_of_sq_le_sq h (by positivity))
  have normBox (x : ℤ) (h : x.natAbs ≤ H) : x ∈ box H := by
    apply abs_le.mp
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  unfold dist2 at hd
  have eqw : z + (⟨w.re - z.re, w.im - z.im⟩ : ℤ√2) = w := by
    ext <;> simp
  have ne : (⟨w.re - z.re, w.im - z.im⟩ : ℤ√2) ≠ 0 := by
    intro hh
    rw [hh, add_zero] at eqw
    exact hw eqw.symm
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨_, coord _ (by linarith [sq_nonneg (w.im-z.im)]),
    _, coord _ (by linarith [sq_nonneg (w.re-z.re)]), _, normBox _ hz, _, normBox _ hn,
    ne, rfl, congrArg Zsqrtd.norm eqw⟩
