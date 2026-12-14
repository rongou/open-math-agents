import OMAStatements.S_mo_263006

open OMA.S_mo_263006

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263006.main) := by
  intro h
  have haut : IsAut (LinearEquiv.refl ℝ Oct) := by
    unfold IsAut
    exact ⟨rfl, fun _ _ => rfl⟩
  obtain ⟨b, p, q, r, -, -, -, -, -, -, -, hsum, -, hp, hq, hr⟩ :=
    h (LinearEquiv.refl ℝ Oct) haut
  have key : ∀ (a : ℝ) (i j : Fin 8), i ≠ j →
      block (LinearEquiv.refl ℝ Oct) a (b i) (b j) →
      Real.cos a = 1 ∧ Real.sin a = 0 := by
    intro a i j hij hb
    unfold block at hb
    obtain ⟨h1, -⟩ := hb
    have e1 := congrArg (fun v => b.repr v i) h1
    have e2 := congrArg (fun v => b.repr v j) h1
    simp [Finsupp.single_apply, hij, Ne.symm hij] at e1 e2
    constructor <;> linarith
  obtain ⟨cp, sp⟩ := key p 2 3 (by decide) hp
  obtain ⟨cq, -⟩ := key q 4 5 (by decide) hq
  obtain ⟨cr, sr⟩ := key r 6 7 (by decide) hr
  have h1 : Real.cos (p + q + r) = -1 := by rw [hsum]; exact Real.cos_pi
  rw [Real.cos_add, Real.cos_add, cp, cq, cr, sr, sp] at h1
  norm_num at h1
