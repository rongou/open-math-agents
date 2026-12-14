import OMAStatements.S_mo_345712

open OMA.S_mo_345712

private theorem refl_diag_iff (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) (I : IdTypeForm C X) :
    ReflFactorsDiag I ↔ (ReflIsCompositeSection I ∧ ReflIsSecondSection I) := by
  constructor
  · intro hdiag
    constructor
    · exact (C.comp_assoc (C.fstProj X) I.idProj I.refl).trans
        ((congrArg (C.comp (C.fstProj X)) hdiag).trans
          (C.pullLift_proj (C.proj X) (C.id X) (C.id X) rfl))
    · exact (C.comp_assoc (C.sndProj X) I.idProj I.refl).trans
        ((congrArg (C.comp (C.sndProj X)) hdiag).trans
          (C.pullLift_hom (C.proj X) (C.id X) (C.id X) rfl))
  · rintro ⟨h1, h2⟩
    dsimp [ReflFactorsDiag, CtxCat.diag]
    apply C.pullLift_uniq (C.proj X) (C.id X) (C.id X) rfl
    · exact (C.comp_assoc (C.fstProj X) I.idProj I.refl).symm.trans h1
    · exact (C.comp_assoc (C.sndProj X) I.idProj I.refl).symm.trans h2

private theorem llp_to_jelim_aux {C : CtxCat} {n : Nat} {X : C.Obj (n + 1)}
    {Y : C.Obj (n + 3)} (r : C.Hom X Y)
    (hllp : ∀ {m : Nat} (E : C.Obj (m + 1)) (u : C.Hom Y (C.ft E)) (d : C.Hom X E),
      C.comp (C.proj E) d = C.comp u r →
      ∃ l : C.Hom Y E, C.comp (C.proj E) l = u ∧ C.comp l r = d)
    (B : C.Obj (n + 4)) (hft : C.ft B = Y) (d : C.Hom X B)
    (hd : C.comp (hft ▸ C.proj B) d = r) :
    ∃ j : C.Hom Y B, C.comp (hft ▸ C.proj B) j = C.id Y ∧ C.comp j r = d := by
  cases hft
  dsimp at hd ⊢
  have hsq : C.comp (C.proj B) d = C.comp (C.id (C.ft B)) r := by
    rw [C.id_comp]
    exact hd
  exact hllp B (C.id (C.ft B)) d hsq

private theorem hasJElim_iff_llp (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) (I : IdTypeForm C X) :
    HasJElim C I ↔ HasLLPAgainstDisplay C I := by
  constructor
  · intro hj m E u d hsq
    have hprojEq : C.pullProj u =
        Eq.rec (motive := fun Y _ => C.Hom (C.pullObj u) Y)
          (C.proj (C.pullObj u)) (C.ft_pullObj u) := C.pullProj_eq u
    let d' : C.Hom X (C.pullObj u) := C.pullLift u I.refl d hsq.symm
    have hd' : C.comp (Eq.rec (motive := fun Y _ => C.Hom (C.pullObj u) Y)
        (C.proj (C.pullObj u)) (C.ft_pullObj u)) d' = I.refl := by
      rw [← hprojEq]
      exact C.pullLift_proj u I.refl d hsq.symm
    rcases hj (C.pullObj u) (C.ft_pullObj u) d' hd' with ⟨j, hjsec, hjcomp⟩
    refine ⟨C.comp (C.pullHom u) j, ?_, ?_⟩
    · rw [← C.comp_assoc, ← C.pull_comm u, C.comp_assoc, hprojEq, hjsec, C.comp_id]
    · rw [C.comp_assoc, hjcomp]
      exact C.pullLift_hom u I.refl d hsq.symm
  · intro hllp B hft d hd
    exact llp_to_jelim_aux I.refl hllp B hft d hd

private theorem twist_diag (C : CtxCat) {n : Nat} (X : C.Obj (n + 1)) :
    C.comp (C.twist X) (C.diag X) = C.diag X := by
  dsimp [CtxCat.diag]
  apply C.pullLift_uniq (C.proj X) (C.id X) (C.id X) rfl
  · have h1 : C.comp (C.fstProj X) (C.twist X) = C.sndProj X :=
      C.pullLift_proj (C.proj X) (C.sndProj X) (C.fstProj X) (C.pull_comm (C.proj X)).symm
    have h2 : C.comp (C.sndProj X) (C.diag X) = C.id X :=
      C.pullLift_hom (C.proj X) (C.id X) (C.id X) rfl
    exact (C.comp_assoc (C.fstProj X) (C.twist X) (C.diag X)).symm.trans
      ((congrArg (fun f => C.comp f (C.diag X)) h1).trans h2)
  · have h1 : C.comp (C.sndProj X) (C.twist X) = C.fstProj X :=
      C.pullLift_hom (C.proj X) (C.sndProj X) (C.fstProj X) (C.pull_comm (C.proj X)).symm
    have h2 : C.comp (C.fstProj X) (C.diag X) = C.id X :=
      C.pullLift_proj (C.proj X) (C.id X) (C.id X) rfl
    exact (C.comp_assoc (C.sndProj X) (C.twist X) (C.diag X)).symm.trans
      ((congrArg (fun f => C.comp f (C.diag X)) h1).trans h2)

private theorem llp_over {C : CtxCat} {n m : Nat} {X : C.Obj (n + 1)} {I : IdTypeForm C X}
    (llp : HasLLPAgainstDisplay C I) {S : C.Obj m} (E : C.Obj (m + 1)) (hft : C.ft E = S)
    (u : C.Hom I.idObj S) (d : C.Hom X E)
    (hsq : C.comp (hft ▸ C.proj E) d = C.comp u I.refl) :
    ∃ l : C.Hom I.idObj E,
      C.comp (hft ▸ C.proj E) l = u ∧
      C.comp l I.refl = d := by
  cases hft
  exact llp E u d hsq

private theorem hasSymmetry_of_defB13 (C : CtxCat) {n : Nat} (X : C.Obj (n + 1))
    (I : IdTypeForm C X) (hproj : I.idProj = (I.ft_idObj ▸ C.proj I.idObj))
    (hdiag : ReflFactorsDiag I) (hj : HasJElim C I) : HasSymmetry I := by
  have llp : HasLLPAgainstDisplay C I := (hasJElim_iff_llp C X I).mp hj
  have hsq : C.comp (I.ft_idObj ▸ C.proj I.idObj) I.refl =
      C.comp (C.comp (C.twist X) I.idProj) I.refl := by
    rw [← hproj, C.comp_assoc, hdiag, twist_diag]
  rcases llp_over llp I.idObj I.ft_idObj (C.comp (C.twist X) I.idProj) I.refl hsq with
    ⟨symm, hs1, hs2⟩
  refine ⟨symm, ?_, hs2⟩
  exact (congrArg (fun f => C.comp f symm) hproj).trans hs1

private theorem setCtxCat_std_valid (n : Nat) (X : SetCtxCat.Obj (n + 1)) :
    ReflFactorsDiag (stdIdType X) ∧ HasJElim SetCtxCat (stdIdType X) := by
  refine ⟨rfl, ?_⟩
  intro B hft d hd
  cases B with
  | mk base fam =>
    dsimp [SetCtxCat] at hft
    subst hft
    dsimp [SetCtxCat] at hd
    let B' : SetCtxCat.Obj (n + 4) := ⟨(stdIdType X).idObj, fam⟩
    let j : SetCtxCat.Hom (stdIdType X).idObj B' :=
      fun z =>
        match z with
        | ⟨⟨⟨γ, a⟩, b⟩, ⟨hab⟩⟩ =>
          match b, hab with
          | _, rfl =>
            have hfst : (d ⟨γ, a⟩).1 = ⟨⟨⟨γ, a⟩, a⟩, ⟨rfl⟩⟩ := congrFun hd ⟨γ, a⟩
            ⟨⟨⟨⟨γ, a⟩, a⟩, ⟨rfl⟩⟩, Eq.rec (motive := fun y _ => fam y) (d ⟨γ, a⟩).2 hfst⟩
    refine ⟨j, ?_, ?_⟩
    · funext z
      rcases z with ⟨⟨⟨γ, a⟩, b⟩, ⟨hab⟩⟩
      cases hab
      rfl
    · funext x
      rcases x with ⟨γ, a⟩
      dsimp [SetCtxCat, stdIdType, j]
      have hrec : ∀ {y : TelEval (stdIdType X).idObj} (p : Σ u, fam u) (e : p.1 = y),
          Sigma.mk y (Eq.rec (motive := fun u _ => fam u) p.2 e) = p := by
        intro y p e
        cases p with | mk u v => cases e; rfl
      exact hrec (d ⟨γ, a⟩) (congrFun hd ⟨γ, a⟩)

private theorem twisted_contrast :
    ReflIsCompositeSection twistedIdForm ∧
    HasJElim SetCtxCat twistedIdForm ∧
    ¬ ReflFactorsDiag twistedIdForm := by
  refine ⟨rfl, ?_, ?_⟩
  · intro B hft d hd
    cases B with
    | mk base fam =>
      dsimp [SetCtxCat] at hft
      subst hft
      dsimp [SetCtxCat] at hd
      let B' : SetCtxCat.Obj 4 := ⟨twistedIdForm.idObj, fam⟩
      let j : SetCtxCat.Hom twistedIdForm.idObj B' :=
        fun z =>
          match z with
          | ⟨⟨⟨γ, a⟩, b⟩, ⟨hab⟩⟩ =>
            match b, hab with
            | _, rfl =>
              have hfst : (d ⟨γ, a⟩).1 = ⟨⟨⟨γ, a⟩, Bool.not a⟩, ⟨rfl⟩⟩ := congrFun hd ⟨γ, a⟩
              ⟨⟨⟨⟨γ, a⟩, Bool.not a⟩, ⟨rfl⟩⟩,
                Eq.rec (motive := fun y _ => fam y) (d ⟨γ, a⟩).2 hfst⟩
      refine ⟨j, ?_, ?_⟩
      · funext z
        rcases z with ⟨⟨⟨γ, a⟩, b⟩, ⟨hab⟩⟩
        cases hab
        rfl
      · funext x
        rcases x with ⟨γ, a⟩
        dsimp [SetCtxCat, twistedIdForm, j]
        have hrec : ∀ {y : TelEval twistedIdForm.idObj} (p : Σ u, fam u) (e : p.1 = y),
            Sigma.mk y (Eq.rec (motive := fun u _ => fam u) p.2 e) = p := by
          intro y p e
          cases p with | mk u v => cases e; rfl
        exact hrec (d ⟨γ, a⟩) (congrFun hd ⟨γ, a⟩)
  · intro hdiag
    have hval := congrFun hdiag ⟨PUnit.unit, true⟩
    have h2 : false = true := congrArg Sigma.snd hval
    exact Bool.noConfusion h2

private theorem triv_contrast :
    ReflFactorsDiag trivIdForm ∧ ¬ HasJElim SetCtxCat trivIdForm := by
  refine ⟨rfl, ?_⟩
  intro hj
  let B : SetCtxCat.Obj 4 :=
    ⟨trivIdForm.idObj, fun ⟨⟨⟨_, a⟩, b⟩, _⟩ => PLift (a = b)⟩
  let d : SetCtxCat.Hom boolObj B :=
    fun ⟨γ, a⟩ => ⟨⟨⟨⟨γ, a⟩, a⟩, PUnit.unit⟩, ⟨rfl⟩⟩
  rcases hj B rfl d rfl with ⟨j, hjsec, _⟩
  let z : TelEval trivIdForm.idObj := ⟨⟨⟨PUnit.unit, true⟩, false⟩, PUnit.unit⟩
  have hfst : (j z).1 = z := congrFun hjsec z
  have heq : (j z).1.1.1.2 = (j z).1.1.2 := (j z).2.down
  rw [hfst] at heq
  exact Bool.noConfusion heq

theorem OMA.solution : type_of% @OMA.S_mo_345712.main :=
  ⟨fun C _ X I => refl_diag_iff C X I,
   fun C _ X I => hasJElim_iff_llp C X I,
   fun C _ X I hproj hdiag hj => hasSymmetry_of_defB13 C X I hproj hdiag hj,
   fun n X => setCtxCat_std_valid n X,
   twisted_contrast,
   triv_contrast⟩
