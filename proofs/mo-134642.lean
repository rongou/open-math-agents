import OMAStatements.S_mo_134642

open CategoryTheory OMA.S_mo_134642

private def eqToHomEquiv {A : Type*} [Category A] {X X' Y Y' : A}
    (hX : X' = X) (hY : Y = Y') : (X ⟶ Y) ≃ (X' ⟶ Y') where
  toFun f := eqToHom hX ≫ f ≫ eqToHom hY
  invFun g := eqToHom hX.symm ≫ g ≫ eqToHom hY.symm
  left_inv f := by simp
  right_inv g := by simp

private def stepEquiv {A : Type*} [Category A] {F G : ℤ → (A ⥤ A)}
    (adjF : ∀ n : ℤ, F n ⊣ F (n + 1)) (adjG : ∀ n : ℤ, G n ⊣ G (n + 1)) (k : ℤ) :
    (F (2 * k) ⟶ G (2 * k)) ≃ (F (2 * (k + 1)) ⟶ G (2 * (k + 1))) :=
  ((conjugateEquiv (adjG (2 * k)) (adjF (2 * k))).trans
    (conjugateEquiv (adjF (2 * k + 1)) (adjG (2 * k + 1)))).trans
    (eqToHomEquiv
      (congrArg F (show 2 * (k + 1) = 2 * k + 1 + 1 by omega))
      (congrArg G (show 2 * k + 1 + 1 = 2 * (k + 1) by omega)))

private def buildPos {A : Type*} [Category A] {F G : ℤ → (A ⥤ A)}
    (adjF : ∀ n : ℤ, F n ⊣ F (n + 1)) (adjG : ∀ n : ℤ, G n ⊣ G (n + 1))
    (η₀ : F 0 ⟶ G 0) : ∀ n : ℕ, F (2 * (n : ℤ)) ⟶ G (2 * (n : ℤ))
  | 0 => η₀
  | n + 1 =>
    let f := stepEquiv adjF adjG (n : ℤ) (buildPos adjF adjG η₀ n)
    eqToHom (congrArg F (show 2 * ((n + 1 : ℕ) : ℤ) = 2 * ((n : ℤ) + 1) by omega)) ≫
      f ≫
      eqToHom (congrArg G (show 2 * ((n : ℤ) + 1) = 2 * ((n + 1 : ℕ) : ℤ) by omega))

private def buildNeg {A : Type*} [Category A] {F G : ℤ → (A ⥤ A)}
    (adjF : ∀ n : ℤ, F n ⊣ F (n + 1)) (adjG : ∀ n : ℤ, G n ⊣ G (n + 1))
    (η₀ : F 0 ⟶ G 0) : ∀ n : ℕ, F (2 * Int.negSucc n) ⟶ G (2 * Int.negSucc n)
  | 0 =>
    (stepEquiv adjF adjG (Int.negSucc 0)).symm
      (eqToHom (congrArg F (show 2 * (Int.negSucc 0 + 1) = 0 by omega)) ≫
        η₀ ≫
        eqToHom (congrArg G (show 0 = 2 * (Int.negSucc 0 + 1) by omega)))
  | n + 1 =>
    (stepEquiv adjF adjG (Int.negSucc (n + 1))).symm
      (eqToHom (congrArg F (show 2 * (Int.negSucc (n + 1) + 1) = 2 * Int.negSucc n by omega)) ≫
        buildNeg adjF adjG η₀ n ≫
        eqToHom (congrArg G (show 2 * Int.negSucc n = 2 * (Int.negSucc (n + 1) + 1) by omega)))

private def buildEven {A : Type*} [Category A] {F G : ℤ → (A ⥤ A)}
    (adjF : ∀ n : ℤ, F n ⊣ F (n + 1)) (adjG : ∀ n : ℤ, G n ⊣ G (n + 1))
    (η₀ : F 0 ⟶ G 0) : ∀ k : ℤ, F (2 * k) ⟶ G (2 * k)
  | Int.ofNat n => buildPos adjF adjG η₀ n
  | Int.negSucc n => buildNeg adjF adjG η₀ n

private lemma buildEven_step {A : Type*} [Category A] {F G : ℤ → (A ⥤ A)}
    (adjF : ∀ n : ℤ, F n ⊣ F (n + 1)) (adjG : ∀ n : ℤ, G n ⊣ G (n + 1))
    (η₀ : F 0 ⟶ G 0) (k : ℤ) :
    buildEven adjF adjG η₀ (k + 1) = stepEquiv adjF adjG k (buildEven adjF adjG η₀ k) := by
  cases k with
  | ofNat n =>
    change buildPos adjF adjG η₀ (n + 1) = stepEquiv adjF adjG (n : ℤ) (buildPos adjF adjG η₀ n)
    simp [buildPos]
  | negSucc n =>
    cases n with
    | zero =>
      change buildPos adjF adjG η₀ 0 = stepEquiv adjF adjG (Int.negSucc 0) (buildNeg adjF adjG η₀ 0)
      simp [buildNeg, buildPos]
    | succ m =>
      change buildNeg adjF adjG η₀ m =
        stepEquiv adjF adjG (Int.negSucc (m + 1)) (buildNeg adjF adjG η₀ (m + 1))
      simp [buildNeg]

theorem OMA.solution : type_of% @OMA.S_mo_134642.main := by
  intro A _ F G adjF adjG η₀
  let ηEven := buildEven adjF adjG η₀
  let ηOdd : ∀ k : ℤ, G (2 * k + 1) ⟶ F (2 * k + 1) :=
    fun k => conjugateEquiv (adjG (2 * k)) (adjF (2 * k)) (ηEven k)
  refine ⟨(ηEven, ηOdd), ⟨rfl, fun _ => rfl, fun k => ?_⟩, ?_⟩
  · simpa [ηEven, ηOdd, stepEquiv, eqToHomEquiv] using buildEven_step adjF adjG η₀ k
  · rintro ⟨e, o⟩ ⟨he0, ho, hstep⟩
    have hstep' : ∀ k : ℤ, e (k + 1) = stepEquiv adjF adjG k (e k) := by
      intro k
      have hk := hstep k
      rw [ho k] at hk
      simpa [stepEquiv, eqToHomEquiv] using hk
    have he : e = ηEven := by
      funext k
      cases k with
      | ofNat n =>
        induction n with
        | zero => exact he0
        | succ n ih =>
          change e (n : ℤ) = ηEven (n : ℤ) at ih
          change e ((n : ℤ) + 1) = ηEven ((n : ℤ) + 1)
          rw [hstep', ih]
          exact (buildEven_step adjF adjG η₀ (n : ℤ)).symm
      | negSucc n =>
        induction n with
        | zero =>
          have h1 : stepEquiv adjF adjG (Int.negSucc 0) (e (Int.negSucc 0)) =
              stepEquiv adjF adjG (Int.negSucc 0) (ηEven (Int.negSucc 0)) := by
            rw [← hstep', ← buildEven_step adjF adjG η₀ (Int.negSucc 0)]
            exact he0
          exact (stepEquiv adjF adjG (Int.negSucc 0)).injective h1
        | succ n ih =>
          have h1 : stepEquiv adjF adjG (Int.negSucc (n + 1)) (e (Int.negSucc (n + 1))) =
              stepEquiv adjF adjG (Int.negSucc (n + 1)) (ηEven (Int.negSucc (n + 1))) := by
            rw [← hstep', ← buildEven_step adjF adjG η₀ (Int.negSucc (n + 1))]
            exact ih
          exact (stepEquiv adjF adjG (Int.negSucc (n + 1))).injective h1
    subst he
    have ho' : o = ηOdd := by
      funext k
      exact ho k
    subst ho'
    rfl
