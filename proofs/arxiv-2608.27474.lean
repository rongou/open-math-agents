import OMAStatements.S_arxiv_2608_27474

open Matrix OMA.S_arxiv_2608_27474

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_27474.main := by
  intro n L K a b d s lam hKL hLK hl hba ρ η α β γ hr
  let u := K *ᵥ b
  let Q := L + lam • vecMulVec b b
  let y := d + lam • a
  let z := K *ᵥ y
  let c := (β + lam * γ) / (1 + lam * ρ)
  have hc : c + lam * c * ρ = β + lam * γ := by
    dsimp only [c]
    field_simp <;> ring
  have hz : b ⬝ᵥ z = β + lam * γ := by
    simp only [z, y, β, γ, mulVec_add, mulVec_smul,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hpush (g : Vec n) : K *ᵥ (Q *ᵥ g) = g + (lam * (b ⬝ᵥ g)) • u := by
    simp only [Q, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_add, mulVec_smul,
      mulVec_mulVec, hKL, one_mulVec, smul_smul, u]
  have hsys (g : Vec n) : Q *ᵥ g = y ↔ g + (lam * (b ⬝ᵥ g)) • u = z := by
    constructor
    · intro h
      rw [← hpush, h]
    · intro h
      rw [← hpush] at h
      simpa only [mulVec_mulVec, ← Matrix.mul_assoc, hLK, Matrix.one_mul, one_mulVec, z] using
        congrArg (fun v => L *ᵥ v) h
  let w : Vec n := z - (lam * c) • u
  have hw : Q *ᵥ w = y := by
    apply (hsys w).2
    have hd : b ⬝ᵥ w = c := by
      simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hz]
      rw [← hc]
      ring
    rw [hd]
    exact sub_add_cancel _ _
  have huniq (g : Vec n) (hg : Q *ᵥ g = y) : g = w := by
    have he := (hsys g).1 hg
    have h := congrArg (b ⬝ᵥ ·) he
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, hz] at h
    change (b ⬝ᵥ g) + lam * (b ⬝ᵥ g) * ρ = β + lam * γ at h
    have hprod : ((b ⬝ᵥ g) - c) * (1 + lam * ρ) = 0 := by
      linear_combination h - hc
    have hgc : (b ⬝ᵥ g) = c :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (by positivity))
    rw [hgc] at he
    exact eq_sub_of_add_eq he
  refine ⟨⟨w, hw, huniq⟩, ?_⟩
  intro g hg
  rw [huniq g hg]
  constructor
  · have he : w s - (K *ᵥ d) s = lam * η - (lam * c) * α := by
      simp only [w, z, y, u, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, η, α]
      ring
    rw [he]
    dsimp only [c]
    field_simp <;> ring
  · intro hb
    simp [w, u, z, y, hb, hba hb]

