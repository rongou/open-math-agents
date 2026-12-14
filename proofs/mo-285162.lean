import OMAStatements.S_mo_285162

private lemma surjective_of_C_and_T_in_range {k : Type} [Field k]
    (f : MvPolynomial (Fin 3) k →+* LaurentPolynomial k)
    (hC : ∀ c : k, f (MvPolynomial.C c) = LaurentPolynomial.C c)
    (hT1 : ∃ p, f p = LaurentPolynomial.T 1)
    (hTm1 : ∃ q, f q = LaurentPolynomial.T (-1)) :
    Function.Surjective f := by
  obtain ⟨p, hp⟩ := hT1
  obtain ⟨q, hq⟩ := hTm1
  intro x
  induction x using LaurentPolynomial.induction_on' with
  | add x y hx hy =>
    obtain ⟨px, rfl⟩ := hx
    obtain ⟨py, rfl⟩ := hy
    exact ⟨px + py, map_add f px py⟩
  | C_mul_T n c =>
    cases n with
    | ofNat m =>
      refine ⟨MvPolynomial.C c * p ^ m, ?_⟩
      rw [map_mul, map_pow, hC, hp, LaurentPolynomial.T_pow]
      simp
    | negSucc m =>
      refine ⟨MvPolynomial.C c * q ^ (m + 1), ?_⟩
      rw [map_mul, map_pow, hC, hq, LaurentPolynomial.T_pow]
      simp [Int.negSucc_eq]

theorem OMA.solution : type_of% @OMA.S_mo_285162.main := by
  intro k _
  let val₀ : Fin 3 → LaurentPolynomial k := ![LaurentPolynomial.T (-1), LaurentPolynomial.T 1, LaurentPolynomial.T (-1)]
  let val_inf : Fin 3 → LaurentPolynomial k := ![LaurentPolynomial.T 1, LaurentPolynomial.T 1, LaurentPolynomial.T (-1)]
  let f₀ : MvPolynomial (Fin 3) k →+* LaurentPolynomial k :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C val₀
  let f_inf : MvPolynomial (Fin 3) k →+* LaurentPolynomial k :=
    MvPolynomial.eval₂Hom LaurentPolynomial.C val_inf
  refine ⟨f₀, f_inf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [f₀, val₀]
  · simp [f₀, val₀]
  · simp [f₀, val₀]
  · simp [f_inf, val_inf]
  · simp [f_inf, val_inf]
  · simp [f_inf, val_inf]
  · exact surjective_of_C_and_T_in_range f₀
      (fun c => by simp [f₀])
      ⟨MvPolynomial.X 1, by simp [f₀, val₀]⟩
      ⟨MvPolynomial.X 2, by simp [f₀, val₀]⟩
  · exact surjective_of_C_and_T_in_range f_inf
      (fun c => by simp [f_inf])
      ⟨MvPolynomial.X 1, by simp [f_inf, val_inf]⟩
      ⟨MvPolynomial.X 2, by simp [f_inf, val_inf]⟩
  · intro S _ φ₀ φ_inf hcomp
    let R := RingHom.eqLocus
      (f₀.comp (RingHom.fst (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)))
      (f_inf.comp (RingHom.snd (MvPolynomial (Fin 3) k) (MvPolynomial (Fin 3) k)))
    let ψ : S →+* R :=
      { toFun := fun s =>
          ⟨(φ₀ s, φ_inf s), by
            change f₀ (φ₀ s) = f_inf (φ_inf s)
            exact RingHom.congr_fun hcomp s⟩
        map_one' := by ext <;> simp
        map_mul' := fun x y => by ext <;> simp
        map_zero' := by ext <;> simp
        map_add' := fun x y => by ext <;> simp }
    refine ⟨ψ, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    intro ψ' ⟨h1, h2⟩
    apply RingHom.ext
    intro s
    apply Subtype.ext
    apply Prod.ext
    · exact h1 s
    · exact h2 s
