import OMAStatements.S_mo_80054

open OMA.S_mo_80054

/-! ### Helper Lemmas on MonHom & List Folding -/

private theorem monHom_ext {M N : MonoidData} {φ ψ : MonHom M N}
    (h : ∀ x, φ.toFun x = ψ.toFun x) : φ = ψ := by
  cases φ
  cases ψ
  congr 1
  exact funext h

private theorem monHom_inv {M : MonoidData} {G : GroupData} (φ : MonHom M G.toMonoidData)
    {a b : M.Carrier} (hab : M.mul a b = M.one) :
    φ.toFun b = G.inv (φ.toFun a) := by
  have h1 : G.mul (φ.toFun a) (φ.toFun b) = G.one := by
    rw [← φ.map_mul, hab, φ.map_one]
  calc
    φ.toFun b = G.mul G.one (φ.toFun b) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.inv (φ.toFun a)) (φ.toFun a)) (φ.toFun b) := by rw [G.inv_mul]
    _ = G.mul (G.inv (φ.toFun a)) (G.mul (φ.toFun a) (φ.toFun b)) := G.mul_assoc _ _ _
    _ = G.mul (G.inv (φ.toFun a)) G.one := by rw [h1]
    _ = G.inv (φ.toFun a) := G.mul_one _

private theorem foldr_mon_append {M : MonoidData} {α : Type} (g : α → M.Carrier)
    (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr (fun x acc => M.mul (g x) acc) M.one =
      M.mul (l₁.foldr (fun x acc => M.mul (g x) acc) M.one)
            (l₂.foldr (fun x acc => M.mul (g x) acc) M.one) := by
  induction l₁ with
  | nil =>
    simp only [List.nil_append, List.foldr_nil]
    exact (M.one_mul _).symm
  | cons a t ih =>
    simp only [List.cons_append, List.foldr_cons]
    rw [ih, M.mul_assoc]

/-! ### Part 2: Universal Property of `JamesMonoid P` -/

private def jamesLiftFun (P : PointedType) (M : MonoidData) (f : P.Carrier → M.Carrier)
    (hf : f P.pt = M.one) : (JamesMonoid P).Carrier → M.Carrier :=
  Quot.lift (List.foldr (fun x acc => M.mul (f x) acc) M.one) (fun a b h => by
    cases h with
    | ins u v =>
      rw [foldr_mon_append, foldr_mon_append, foldr_mon_append]
      simp only [List.foldr_cons, List.foldr_nil, hf, M.mul_one]
    | del u v =>
      rw [foldr_mon_append, foldr_mon_append, foldr_mon_append]
      simp only [List.foldr_cons, List.foldr_nil, hf, M.mul_one])

private def jamesLift (P : PointedType) (M : MonoidData) (f : P.Carrier → M.Carrier)
    (hf : f P.pt = M.one) : MonHom (JamesMonoid P) M where
  toFun := jamesLiftFun P M f hf
  map_one := rfl
  map_mul := fun a b => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact foldr_mon_append f x y

private theorem james_universal (P : PointedType) (M : MonoidData)
    (f : P.Carrier → M.Carrier) (hf : f P.pt = M.one) :
    ∃! φ : MonHom (JamesMonoid P) M, ∀ x : P.Carrier, φ.toFun (jamesEta P x) = f x := by
  refine ⟨jamesLift P M f hf, fun x => M.mul_one (f x), fun φ hφ => ?_⟩
  apply monHom_ext
  intro a
  refine Quot.inductionOn a (fun l => ?_)
  induction l with
  | nil => exact φ.map_one
  | cons x t ih =>
    let t' : (JamesMonoid P).Carrier := Quot.mk (JamesRel P) t
    have hmul : Quot.mk (JamesRel P) (x :: t) =
        (JamesMonoid P).mul (jamesEta P x) t' := rfl
    rw [hmul, φ.map_mul, hφ x, ih]
    rfl

/-! ### Part 3: Universal Property of `GroupComp M` -/

private def groupCompLiftFun (M : MonoidData) (G : GroupData)
    (f : MonHom M G.toMonoidData) : (GroupComp M).Carrier → G.Carrier :=
  Quot.lift
    (List.foldr (fun p acc => G.mul (if p.2 then f.toFun p.1 else G.inv (f.toFun p.1)) acc) G.one)
    (fun a b h => by
      cases h with
      | ins_one s u v =>
        rw [foldr_mon_append, foldr_mon_append, foldr_mon_append]
        simp only [List.foldr_cons, List.foldr_nil]
        cases s with
        | true =>
          simp only [ite_true, f.map_one, G.mul_one]
        | false =>
          have hinv1 : G.inv G.one = G.one := by
            have h := G.mul_inv G.one
            rw [G.one_mul] at h
            exact h
          simp only [Bool.false_eq_true, ite_false, f.map_one, hinv1, G.mul_one]
      | mul_pair x y u v =>
        rw [foldr_mon_append, foldr_mon_append, foldr_mon_append, foldr_mon_append]
        simp only [List.foldr_cons, List.foldr_nil, ite_true, f.map_mul, G.mul_one, G.mul_assoc]
      | inv_right x u v =>
        rw [foldr_mon_append, foldr_mon_append, foldr_mon_append]
        simp only [List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ite_true, ite_false,
          G.mul_one, ← G.mul_assoc]
        rw [G.mul_assoc _ (f.toFun x) (G.inv (f.toFun x)), G.mul_inv, G.mul_one]
      | inv_left x u v =>
        rw [foldr_mon_append, foldr_mon_append, foldr_mon_append]
        simp only [List.foldr_cons, List.foldr_nil, Bool.false_eq_true, ite_true, ite_false,
          G.mul_one, ← G.mul_assoc]
        rw [G.mul_assoc _ (G.inv (f.toFun x)) (f.toFun x), G.inv_mul, G.mul_one])

private def groupCompLift (M : MonoidData) (G : GroupData)
    (f : MonHom M G.toMonoidData) : MonHom (GroupComp M).toMonoidData G.toMonoidData where
  toFun := groupCompLiftFun M G f
  map_one := rfl
  map_mul := fun a b => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact foldr_mon_append _ x y

private theorem groupComp_universal (M : MonoidData) (G : GroupData)
    (f : MonHom M G.toMonoidData) :
    ∃! φ : MonHom (GroupComp M).toMonoidData G.toMonoidData,
      ∀ m : M.Carrier, φ.toFun ((groupCompEta M).toFun m) = f.toFun m := by
  refine ⟨groupCompLift M G f, fun m => G.mul_one (f.toFun m), fun φ hφ => ?_⟩
  apply monHom_ext
  intro a
  refine Quot.inductionOn a (fun w => ?_)
  induction w with
  | nil => exact φ.map_one
  | cons p t ih =>
    rcases p with ⟨m, b⟩
    let p' : (GroupComp M).Carrier := Quot.mk (GroupCompRel M) [⟨m, b⟩]
    let t' : (GroupComp M).Carrier := Quot.mk (GroupCompRel M) t
    have hmul : Quot.mk (GroupCompRel M) (⟨m, b⟩ :: t) =
        (GroupComp M).toMonoidData.mul p' t' := rfl
    rw [hmul, φ.map_mul, ih]
    have hgen : φ.toFun p' = (if b then f.toFun m else G.inv (f.toFun m)) := by
      cases b with
      | true => exact hφ m
      | false =>
        have hinv : (GroupComp M).toMonoidData.mul
            ((groupCompEta M).toFun m) p' = (GroupComp M).toMonoidData.one :=
          Quot.sound (GroupCompRel.inv_right m [] [])
        have h := monHom_inv φ hinv
        rw [hφ m] at h
        exact h
    rw [hgen]
    rfl

/-! ### Part 4: Exact Group-Likeness Criterion (Constructive, Zero `Classical.choice`) -/

private inductive EvalWord (M : MonoidData) : List (M.Carrier × Bool) → M.Carrier → Prop where
  | nil : EvalWord M [] M.one
  | cons_true {a m : M.Carrier} {t : List (M.Carrier × Bool)} :
      EvalWord M t m → EvalWord M ((a, true) :: t) (M.mul a m)
  | cons_false {a b m : M.Carrier} {t : List (M.Carrier × Bool)} :
      M.mul a b = M.one → M.mul b a = M.one → EvalWord M t m →
      EvalWord M ((a, false) :: t) (M.mul b m)

private theorem mon_inv_unique {M : MonoidData} {a b₁ b₂ : M.Carrier}
    (hab₁ : M.mul a b₁ = M.one) (hba₂ : M.mul b₂ a = M.one) : b₁ = b₂ := by
  calc
    b₁ = M.mul M.one b₁ := (M.one_mul b₁).symm
    _ = M.mul (M.mul b₂ a) b₁ := by rw [← hba₂]
    _ = M.mul b₂ (M.mul a b₁) := M.mul_assoc b₂ a b₁
    _ = M.mul b₂ M.one := by rw [hab₁]
    _ = b₂ := M.mul_one b₂

private theorem evalWord_unique {M : MonoidData} {w : List (M.Carrier × Bool)} {m₁ m₂ : M.Carrier}
    (h₁ : EvalWord M w m₁) (h₂ : EvalWord M w m₂) : m₁ = m₂ := by
  induction h₁ generalizing m₂ with
  | nil =>
    cases h₂
    rfl
  | cons_true ht₁ ih =>
    cases h₂ with
    | cons_true ht₂ => rw [ih ht₂]
  | cons_false hab₁ _ ht₁ ih =>
    cases h₂ with
    | cons_false _ hba₂ ht₂ => rw [mon_inv_unique hab₁ hba₂, ih ht₂]

private theorem evalWord_singleton_true (M : MonoidData) (x : M.Carrier) :
    EvalWord M [(x, true)] x := by
  have h := EvalWord.cons_true (a := x) (EvalWord.nil (M := M))
  rwa [M.mul_one] at h

private theorem evalWord_singleton_false {M : MonoidData} {a b : M.Carrier}
    (hab : M.mul a b = M.one) (hba : M.mul b a = M.one) :
    EvalWord M [(a, false)] b := by
  have h := EvalWord.cons_false hab hba (EvalWord.nil (M := M))
  rwa [M.mul_one] at h

private theorem evalWord_append {M : MonoidData} {u v : List (M.Carrier × Bool)} {m₁ m₂ : M.Carrier}
    (hu : EvalWord M u m₁) (hv : EvalWord M v m₂) :
    EvalWord M (u ++ v) (M.mul m₁ m₂) := by
  induction hu with
  | nil =>
    simp only [List.nil_append, M.one_mul]
    exact hv
  | cons_true ht ih =>
    simp only [List.cons_append, M.mul_assoc]
    exact EvalWord.cons_true ih
  | cons_false hab hba ht ih =>
    simp only [List.cons_append, M.mul_assoc]
    exact EvalWord.cons_false hab hba ih

private theorem evalWord_append_inv {M : MonoidData} {u v : List (M.Carrier × Bool)} {m : M.Carrier}
    (h : EvalWord M (u ++ v) m) :
    ∃ m₁ m₂ : M.Carrier, EvalWord M u m₁ ∧ EvalWord M v m₂ ∧ m = M.mul m₁ m₂ := by
  induction u generalizing m with
  | nil =>
    exact ⟨M.one, m, EvalWord.nil, h, (M.one_mul m).symm⟩
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | true =>
      cases h with
      | cons_true ht =>
        rcases ih ht with ⟨m₁, m₂, ht₁, hv₂, hm⟩
        exact ⟨M.mul a m₁, m₂, EvalWord.cons_true ht₁, hv₂, by rw [hm, M.mul_assoc]⟩
    | false =>
      cases h with
      | cons_false hab hba ht =>
        rcases ih ht with ⟨m₁, m₂, ht₁, hv₂, hm⟩
        exact ⟨M.mul _ m₁, m₂, EvalWord.cons_false hab hba ht₁, hv₂, by rw [hm, M.mul_assoc]⟩

private theorem evalWord_rel {M : MonoidData}
    (hinv : ∀ a : M.Carrier, ∃ b : M.Carrier, M.mul a b = M.one ∧ M.mul b a = M.one)
    {a b : List (M.Carrier × Bool)} (hr : GroupCompRel M a b) (m : M.Carrier) :
    EvalWord M a m ↔ EvalWord M b m := by
  cases hr with
  | ins_one s u v =>
    constructor
    · intro h
      rcases evalWord_append_inv h with ⟨m₁, m₂, hu, hv, rfl⟩
      have h1 : EvalWord M [(M.one, s)] M.one := by
        cases s with
        | true => exact evalWord_singleton_true M M.one
        | false => exact evalWord_singleton_false (M.one_mul M.one) (M.one_mul M.one)
      simpa only [List.append_assoc, M.one_mul] using evalWord_append hu (evalWord_append h1 hv)
    · intro h
      rw [List.append_assoc] at h
      rcases evalWord_append_inv (u := u) (v := [(M.one, s)] ++ v) h with ⟨m₁, m₂, hu, hv, rfl⟩
      rcases evalWord_append_inv (u := [(M.one, s)]) (v := v) hv with ⟨m₃, m₄, hs, hv', rfl⟩
      have hm3 : m₃ = M.one := by
        cases s with
        | true =>
          cases hs with
          | cons_true hnil =>
            cases hnil
            exact M.one_mul M.one
        | false =>
          cases hs with
          | cons_false hab _ hnil =>
            cases hnil
            rw [M.mul_one, ← hab, M.one_mul]
      rw [hm3, M.one_mul]
      exact evalWord_append hu hv'
  | mul_pair x y u v =>
    constructor
    · intro h
      rw [List.append_assoc] at h
      rcases evalWord_append_inv (u := u) (v := [(x, true), (y, true)] ++ v) h with ⟨m₁, m₂, hu, hv, rfl⟩
      rcases evalWord_append_inv (u := [(x, true), (y, true)]) (v := v) hv with ⟨m₃, m₄, hxy, hv', rfl⟩
      cases hxy with
      | cons_true hxy' =>
        cases hxy' with
        | cons_true hnil =>
          cases hnil
          rw [M.mul_one, ← M.mul_assoc]
          have hpair : EvalWord M [(M.mul x y, true)] (M.mul x y) :=
            evalWord_singleton_true M (M.mul x y)
          simpa only [List.append_assoc, M.mul_assoc] using evalWord_append hu (evalWord_append hpair hv')
    · intro h
      rw [List.append_assoc] at h
      rcases evalWord_append_inv (u := u) (v := [(M.mul x y, true)] ++ v) h with ⟨m₁, m₂, hu, hv, rfl⟩
      rcases evalWord_append_inv (u := [(M.mul x y, true)]) (v := v) hv with ⟨m₃, m₄, hxy, hv', rfl⟩
      cases hxy with
      | cons_true hnil =>
        cases hnil
        rw [M.mul_one]
        have hpair : EvalWord M [(x, true), (y, true)] (M.mul x y) :=
          EvalWord.cons_true (evalWord_singleton_true M y)
        simpa only [List.append_assoc] using evalWord_append hu (evalWord_append hpair hv')
  | inv_right x u v =>
    constructor
    · intro h
      rw [List.append_assoc] at h
      rcases evalWord_append_inv (u := u) (v := [(x, true), (x, false)] ++ v) h with ⟨m₁, m₂, hu, hv, rfl⟩
      rcases evalWord_append_inv (u := [(x, true), (x, false)]) (v := v) hv with ⟨m₃, m₄, hxx, hv', rfl⟩
      cases hxx with
      | cons_true hx' =>
        cases hx' with
        | cons_false hxy _ hnil =>
          cases hnil
          rw [M.mul_one, hxy, M.one_mul]
          exact evalWord_append hu hv'
    · intro h
      rcases evalWord_append_inv h with ⟨m₁, m₂, hu, hv, rfl⟩
      rcases hinv x with ⟨y, hxy, hyx⟩
      have hxx : EvalWord M [(x, true), (x, false)] M.one := by
        have h2 : EvalWord M [(x, false)] y := evalWord_singleton_false hxy hyx
        rw [← hxy]
        exact EvalWord.cons_true h2
      simpa only [List.append_assoc, M.one_mul] using evalWord_append hu (evalWord_append hxx hv)
  | inv_left x u v =>
    constructor
    · intro h
      rw [List.append_assoc] at h
      rcases evalWord_append_inv (u := u) (v := [(x, false), (x, true)] ++ v) h with ⟨m₁, m₂, hu, hv, rfl⟩
      rcases evalWord_append_inv (u := [(x, false), (x, true)]) (v := v) hv with ⟨m₃, m₄, hxx, hv', rfl⟩
      cases hxx with
      | cons_false _ hyx hx' =>
        cases hx' with
        | cons_true hnil =>
          cases hnil
          rw [M.mul_one, hyx, M.one_mul]
          exact evalWord_append hu hv'
    · intro h
      rcases evalWord_append_inv h with ⟨m₁, m₂, hu, hv, rfl⟩
      rcases hinv x with ⟨y, hxy, hyx⟩
      have hxx : EvalWord M [(x, false), (x, true)] M.one := by
        have h2 : EvalWord M [(x, true)] x := evalWord_singleton_true M x
        rw [← hyx]
        exact EvalWord.cons_false hxy hyx h2
      simpa only [List.append_assoc, M.one_mul] using evalWord_append hu (evalWord_append hxx hv)

private theorem groupCompEta_bijective_iff (M : MonoidData) :
    Function.Bijective (groupCompEta M).toFun ↔
    (∀ a : M.Carrier, ∃ b : M.Carrier, M.mul a b = M.one ∧ M.mul b a = M.one) := by
  constructor
  · rintro ⟨hinj, hsurj⟩ a
    rcases hsurj ((GroupComp M).inv ((groupCompEta M).toFun a)) with ⟨b, hb⟩
    refine ⟨b, ?_, ?_⟩
    · apply hinj
      rw [(groupCompEta M).map_mul, hb, (GroupComp M).mul_inv, (groupCompEta M).map_one]
    · apply hinj
      rw [(groupCompEta M).map_mul, hb, (GroupComp M).inv_mul, (groupCompEta M).map_one]
  · intro hinv
    let EvalQ : (GroupComp M).Carrier → M.Carrier → Prop :=
      Quot.lift (EvalWord M) (fun a b hr => funext (fun m => propext (evalWord_rel hinv hr m)))
    refine ⟨?_, ?_⟩
    · intro a₁ a₂ heq
      have h1 : EvalQ ((groupCompEta M).toFun a₁) a₁ := by
        change EvalWord M [(a₁, true)] a₁
        exact evalWord_singleton_true M a₁
      have h2 : EvalQ ((groupCompEta M).toFun a₂) a₂ := by
        change EvalWord M [(a₂, true)] a₂
        exact evalWord_singleton_true M a₂
      rw [← heq] at h2
      exact evalWord_unique h1 h2
    · intro x
      refine Quot.inductionOn x (fun w => ?_)
      induction w with
      | nil => exact ⟨M.one, (groupCompEta M).map_one⟩
      | cons p t ih =>
        rcases ih with ⟨m, hm⟩
        rcases p with ⟨a, b⟩
        let ab : (GroupComp M).Carrier := Quot.mk (GroupCompRel M) [⟨a, b⟩]
        let t' : (GroupComp M).Carrier := Quot.mk (GroupCompRel M) t
        have hmul : Quot.mk (GroupCompRel M) (⟨a, b⟩ :: t) =
            (GroupComp M).mul ab t' := rfl
        change (groupCompEta M).toFun m = t' at hm
        rw [hmul, ← hm]
        cases b with
        | true =>
          exact ⟨M.mul a m, (groupCompEta M).map_mul a m⟩
        | false =>
          rcases hinv a with ⟨y, hay, hya⟩
          have hy : ab = (groupCompEta M).toFun y := by
            have h1 : (GroupComp M).mul ab
                ((GroupComp M).mul ((groupCompEta M).toFun a) ((groupCompEta M).toFun y)) = ab := by
              rw [← (groupCompEta M).map_mul, hay, (groupCompEta M).map_one, (GroupComp M).mul_one]
            have h2 : (GroupComp M).mul
                ((GroupComp M).mul ab ((groupCompEta M).toFun a))
                ((groupCompEta M).toFun y) = (groupCompEta M).toFun y := by
              have hinv_l : (GroupComp M).mul ab ((groupCompEta M).toFun a) = (GroupComp M).one :=
                Quot.sound (GroupCompRel.inv_left a [] [])
              rw [hinv_l, (GroupComp M).one_mul]
            rw [← (GroupComp M).mul_assoc] at h1
            exact h1.symm.trans h2
          refine ⟨M.mul y m, ?_⟩
          rw [(groupCompEta M).map_mul, ← hy]

/-! ### Part 5: `GroupComp (JamesMonoid P) ≃* FreeGroup P` -/

private def jamesToFreeGroup (P : PointedType) :
    MonHom (GroupComp (JamesMonoid P)).toMonoidData (FreeGroup P).toMonoidData :=
  groupCompLift (JamesMonoid P) (FreeGroup P)
    (jamesLift P (FreeGroup P).toMonoidData
      (fun x => Quot.mk (FreeGroupRel P) [(x, true)])
      (Quot.sound (FreeGroupRel.ins_pt true [] [])).symm)

private def freeGroupToJamesFun (P : PointedType) :
    (FreeGroup P).Carrier → (GroupComp (JamesMonoid P)).Carrier :=
  Quot.lift
    (List.foldr (fun p acc =>
      (GroupComp (JamesMonoid P)).toMonoidData.mul
        (Quot.mk (GroupCompRel (JamesMonoid P)) [(jamesEta P p.1, p.2)] :
          (GroupComp (JamesMonoid P)).toMonoidData.Carrier) acc)
      (GroupComp (JamesMonoid P)).toMonoidData.one)
    (fun a b h => by
      let f : P.Carrier × Bool → (GroupComp (JamesMonoid P)).toMonoidData.Carrier :=
        fun p => Quot.mk (GroupCompRel (JamesMonoid P)) [(jamesEta P p.1, p.2)]
      cases h with
      | ins_pt s u v =>
        rw [foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f,
            foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f,
            foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f]
        simp only [List.foldr_cons, List.foldr_nil]
        have hpt : jamesEta P P.pt = (JamesMonoid P).one :=
          Quot.sound (JamesRel.del [] [])
        have h1 : f (P.pt, s) = (GroupComp (JamesMonoid P)).toMonoidData.one := by
          change Quot.mk (GroupCompRel (JamesMonoid P)) [(jamesEta P P.pt, s)] = _
          rw [hpt]
          exact (Quot.sound (GroupCompRel.ins_one s [] [])).symm
        rw [h1, (GroupComp (JamesMonoid P)).toMonoidData.mul_one, (GroupComp (JamesMonoid P)).toMonoidData.mul_one]
      | inv_right x u v =>
        rw [foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f,
            foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f,
            foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f]
        simp only [List.foldr_cons, List.foldr_nil, (GroupComp (JamesMonoid P)).mul_one,
          ← (GroupComp (JamesMonoid P)).mul_assoc]
        have h1 : (GroupComp (JamesMonoid P)).toMonoidData.mul (f (x, true)) (f (x, false)) =
            (GroupComp (JamesMonoid P)).toMonoidData.one :=
          Quot.sound (GroupCompRel.inv_right (jamesEta P x) [] [])
        rw [(GroupComp (JamesMonoid P)).mul_assoc _ (f (x, true)) (f (x, false)),
            h1, (GroupComp (JamesMonoid P)).mul_one]
      | inv_left x u v =>
        rw [foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f,
            foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f,
            foldr_mon_append (M := (GroupComp (JamesMonoid P)).toMonoidData) f]
        simp only [List.foldr_cons, List.foldr_nil, (GroupComp (JamesMonoid P)).mul_one,
          ← (GroupComp (JamesMonoid P)).mul_assoc]
        have h1 : (GroupComp (JamesMonoid P)).toMonoidData.mul (f (x, false)) (f (x, true)) =
            (GroupComp (JamesMonoid P)).toMonoidData.one :=
          Quot.sound (GroupCompRel.inv_left (jamesEta P x) [] [])
        rw [(GroupComp (JamesMonoid P)).mul_assoc _ (f (x, false)) (f (x, true)),
            h1, (GroupComp (JamesMonoid P)).mul_one])

private def freeGroupToJames (P : PointedType) :
    MonHom (FreeGroup P).toMonoidData (GroupComp (JamesMonoid P)).toMonoidData where
  toFun := freeGroupToJamesFun P
  map_one := rfl
  map_mul := fun a b => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact foldr_mon_append _ x y

private def groupCompJamesEquivFreeGroup (P : PointedType) :
    MonEquiv (GroupComp (JamesMonoid P)).toMonoidData (FreeGroup P).toMonoidData where
  toFun := (jamesToFreeGroup P).toFun
  invFun := (freeGroupToJames P).toFun
  left_inv := fun x => by
    refine Quot.inductionOn x (fun w => ?_)
    induction w with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨m, b⟩
      let p' : (GroupComp (JamesMonoid P)).Carrier := Quot.mk (GroupCompRel (JamesMonoid P)) [⟨m, b⟩]
      let t' : (GroupComp (JamesMonoid P)).Carrier := Quot.mk (GroupCompRel (JamesMonoid P)) t
      have hmul : Quot.mk (GroupCompRel (JamesMonoid P)) (⟨m, b⟩ :: t) =
          (GroupComp (JamesMonoid P)).toMonoidData.mul p' t' := rfl
      rw [hmul, (jamesToFreeGroup P).map_mul, (freeGroupToJames P).map_mul, ih]
      have hgen : (freeGroupToJames P).toFun ((jamesToFreeGroup P).toFun
          (Quot.mk (GroupCompRel (JamesMonoid P)) [⟨m, b⟩])) =
          Quot.mk (GroupCompRel (JamesMonoid P)) [⟨m, b⟩] := by
        have htrue : (freeGroupToJames P).toFun ((jamesToFreeGroup P).toFun
            ((groupCompEta (JamesMonoid P)).toFun m)) =
            (groupCompEta (JamesMonoid P)).toFun m := by
          refine Quot.inductionOn m (fun l => ?_)
          induction l with
          | nil =>
            change (freeGroupToJames P).toFun ((jamesToFreeGroup P).toFun
              ((groupCompEta (JamesMonoid P)).toFun (JamesMonoid P).one)) =
              (groupCompEta (JamesMonoid P)).toFun (JamesMonoid P).one
            rw [(groupCompEta (JamesMonoid P)).map_one, (jamesToFreeGroup P).map_one,
              (freeGroupToJames P).map_one]
          | cons y ys ihl =>
            let ys' : (JamesMonoid P).Carrier := Quot.mk (JamesRel P) ys
            have hymul : Quot.mk (JamesRel P) (y :: ys) =
                (JamesMonoid P).mul (jamesEta P y) ys' := rfl
            rw [hymul, (groupCompEta (JamesMonoid P)).map_mul, (jamesToFreeGroup P).map_mul,
              (freeGroupToJames P).map_mul, ihl]
            congr 1
        cases b with
        | true => exact htrue
        | false =>
          let fm : (GroupComp (JamesMonoid P)).Carrier :=
            Quot.mk (GroupCompRel (JamesMonoid P)) [(m, false)]
          have hinv1 : fm = (GroupComp (JamesMonoid P)).inv ((groupCompEta (JamesMonoid P)).toFun m) :=
            monHom_inv (M := (GroupComp (JamesMonoid P)).toMonoidData)
              (G := GroupComp (JamesMonoid P))
              (MonHom.mk id rfl (fun _ _ => rfl))
              (Quot.sound (GroupCompRel.inv_right m [] []))
          change (freeGroupToJames P).toFun ((jamesToFreeGroup P).toFun fm) = fm
          rw [hinv1, monHom_inv (jamesToFreeGroup P) ((GroupComp (JamesMonoid P)).mul_inv _),
            monHom_inv (freeGroupToJames P) ((FreeGroup P).mul_inv _), htrue]
      rw [hgen]
  right_inv := fun y => by
    refine Quot.inductionOn y (fun w => ?_)
    induction w with
    | nil => rfl
    | cons p t ih =>
      rcases p with ⟨x, b⟩
      let p' : (FreeGroup P).Carrier := Quot.mk (FreeGroupRel P) [⟨x, b⟩]
      let t' : (FreeGroup P).Carrier := Quot.mk (FreeGroupRel P) t
      have hmul : Quot.mk (FreeGroupRel P) (⟨x, b⟩ :: t) =
          (FreeGroup P).toMonoidData.mul p' t' := rfl
      rw [hmul, (freeGroupToJames P).map_mul, (jamesToFreeGroup P).map_mul, ih]
      have hgen : (jamesToFreeGroup P).toFun ((freeGroupToJames P).toFun
          (Quot.mk (FreeGroupRel P) [⟨x, b⟩])) =
          Quot.mk (FreeGroupRel P) [⟨x, b⟩] := by
        have htrue : (jamesToFreeGroup P).toFun ((freeGroupToJames P).toFun
            (Quot.mk (FreeGroupRel P) [(x, true)])) =
            Quot.mk (FreeGroupRel P) [(x, true)] := by
          change (jamesToFreeGroup P).toFun ((GroupComp (JamesMonoid P)).mul
            ((groupCompEta (JamesMonoid P)).toFun (jamesEta P x))
            (GroupComp (JamesMonoid P)).one) = Quot.mk (FreeGroupRel P) [(x, true)]
          rw [(GroupComp (JamesMonoid P)).mul_one]
          let tx : (FreeGroup P).Carrier := Quot.mk (FreeGroupRel P) [(x, true)]
          change (FreeGroup P).mul ((FreeGroup P).mul tx (FreeGroup P).one) (FreeGroup P).one = tx
          rw [(FreeGroup P).mul_one, (FreeGroup P).mul_one]
        cases b with
        | true => exact htrue
        | false =>
          let tx : (FreeGroup P).Carrier := Quot.mk (FreeGroupRel P) [(x, true)]
          let fx : (FreeGroup P).Carrier := Quot.mk (FreeGroupRel P) [(x, false)]
          have hinv1 : fx = (FreeGroup P).inv tx :=
            monHom_inv (M := (FreeGroup P).toMonoidData) (G := FreeGroup P)
              (MonHom.mk id rfl (fun _ _ => rfl))
              (Quot.sound (FreeGroupRel.inv_right x [] []))
          change (jamesToFreeGroup P).toFun ((freeGroupToJames P).toFun fx) = fx
          rw [hinv1, monHom_inv (freeGroupToJames P) ((FreeGroup P).mul_inv _),
            monHom_inv (jamesToFreeGroup P) ((GroupComp (JamesMonoid P)).mul_inv _), htrue]
      rw [hgen]
  map_one := (jamesToFreeGroup P).map_one
  map_mul := (jamesToFreeGroup P).map_mul

/-! ### Part 6: Connectedness Theorem -/

private theorem jamesMonoid_connected_bijective (X : PointedGpd)
    (hconn : ∀ x : X.Obj, Nonempty (X.Hom X.pt x)) :
    Function.Bijective (groupCompEta (JamesMonoid (pi0 X))).toFun := by
  have hpi0 : ∀ p : (pi0 X).Carrier, p = (pi0 X).pt := by
    intro p
    refine Quot.inductionOn p (fun x => ?_)
    exact (Quot.sound (hconn x)).symm
  have hjames : ∀ a : (JamesMonoid (pi0 X)).Carrier, a = (JamesMonoid (pi0 X)).one := by
    intro a
    refine Quot.inductionOn a (fun l => ?_)
    induction l with
    | nil => rfl
    | cons p t ih =>
      rw [hpi0 p]
      exact (Quot.sound (JamesRel.del [] t)).trans ih
  rw [groupCompEta_bijective_iff]
  intro a
  refine ⟨(JamesMonoid (pi0 X)).one, ?_, ?_⟩
  · rw [hjames a, (JamesMonoid (pi0 X)).one_mul]
  · rw [hjames a, (JamesMonoid (pi0 X)).one_mul]

/-! ### Part 8: Negative Witness (`boolPointedGpd = S⁰`) -/

private def boolPi0ToNat (p : (pi0 boolPointedGpd).Carrier) : Nat :=
  Quot.lift (fun b : Bool => if b then 1 else 0) (fun a b h => by
    rcases h with ⟨hab⟩
    cases hab.down
    rfl) p

private theorem foldr_nat_add_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    List.foldr (fun x acc => f x + acc) 0 (l₁ ++ l₂) =
      List.foldr (fun x acc => f x + acc) 0 l₁ + List.foldr (fun x acc => f x + acc) 0 l₂ := by
  induction l₁ with
  | nil => simp
  | cons a t ih => simp only [List.cons_append, List.foldr_cons, ih, Nat.add_assoc]

private def jamesS0ToNatFun : (JamesMonoid (pi0 boolPointedGpd)).Carrier → Nat :=
  Quot.lift (List.foldr (fun p acc => boolPi0ToNat p + acc) 0) (fun a b h => by
    cases h with
    | ins u v =>
      rw [foldr_nat_add_append, foldr_nat_add_append, foldr_nat_add_append]
      simp only [List.foldr_cons, List.foldr_nil]
      rfl
    | del u v =>
      rw [foldr_nat_add_append, foldr_nat_add_append, foldr_nat_add_append]
      simp only [List.foldr_cons, List.foldr_nil]
      rfl)

private def natToJamesS0 (n : Nat) : (JamesMonoid (pi0 boolPointedGpd)).Carrier :=
  Quot.mk (JamesRel (pi0 boolPointedGpd))
    (List.replicate n (Quot.mk (pi0Rel boolPointedGpd) true))

private theorem list_replicate_add {α : Type} (m n : Nat) (x : α) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

private theorem natToJamesS0_add (m n : Nat) :
    natToJamesS0 (m + n) = (JamesMonoid (pi0 boolPointedGpd)).mul (natToJamesS0 m) (natToJamesS0 n) := by
  let tt : (pi0 boolPointedGpd).Carrier := Quot.mk (pi0Rel boolPointedGpd) (true : boolPointedGpd.Obj)
  change Quot.mk (JamesRel (pi0 boolPointedGpd)) (List.replicate (m + n) tt) =
    Quot.mk (JamesRel (pi0 boolPointedGpd)) (List.replicate m tt ++ List.replicate n tt)
  rw [list_replicate_add]

private def jamesS0EquivNat : MonEquiv (JamesMonoid (pi0 boolPointedGpd)) natAddMonoid where
  toFun := jamesS0ToNatFun
  invFun := natToJamesS0
  left_inv := fun a => by
    refine Quot.inductionOn a (fun l => ?_)
    induction l with
    | nil => rfl
    | cons p t ih =>
      refine Quot.inductionOn p (fun b => ?_)
      cases b with
      | false =>
        have hdel : Quot.mk (JamesRel (pi0 boolPointedGpd))
            (Quot.mk (pi0Rel boolPointedGpd) false :: t) =
            Quot.mk (JamesRel (pi0 boolPointedGpd)) t :=
          Quot.sound (JamesRel.del [] t)
        have hval : jamesS0ToNatFun (Quot.mk (JamesRel (pi0 boolPointedGpd))
            (Quot.mk (pi0Rel boolPointedGpd) false :: t)) =
            jamesS0ToNatFun (Quot.mk (JamesRel (pi0 boolPointedGpd)) t) := by
          rw [hdel]
        rw [hval, hdel]
        exact ih
      | true =>
        have hval : jamesS0ToNatFun (Quot.mk (JamesRel (pi0 boolPointedGpd))
            (Quot.mk (pi0Rel boolPointedGpd) true :: t)) =
            1 + jamesS0ToNatFun (Quot.mk (JamesRel (pi0 boolPointedGpd)) t) := rfl
        rw [hval, natToJamesS0_add]
        have hmul : Quot.mk (JamesRel (pi0 boolPointedGpd))
            (Quot.mk (pi0Rel boolPointedGpd) true :: t) =
            (JamesMonoid (pi0 boolPointedGpd)).mul (natToJamesS0 1)
              (Quot.mk (JamesRel (pi0 boolPointedGpd)) t) := rfl
        rw [hmul, ih]
  right_inv := fun n => by
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Nat.succ_eq_add_one, natToJamesS0_add]
      change jamesS0ToNatFun ((JamesMonoid (pi0 boolPointedGpd)).mul (natToJamesS0 k) (natToJamesS0 1)) =
        k + 1
      have hmul : jamesS0ToNatFun ((JamesMonoid (pi0 boolPointedGpd)).mul (natToJamesS0 k) (natToJamesS0 1)) =
          jamesS0ToNatFun (natToJamesS0 k) + jamesS0ToNatFun (natToJamesS0 1) := by
        exact foldr_mon_append (M := natAddMonoid) boolPi0ToNat _ _
      rw [hmul, ih]
      rfl
  map_one := rfl
  map_mul := fun a b => by
    refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_))
    exact foldr_mon_append (M := natAddMonoid) boolPi0ToNat x y

private def intAddGroup : GroupData where
  toMonoidData := intAddMonoid
  inv := Int.neg
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

private def groupCompS0ToInt :
    MonHom (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData intAddGroup.toMonoidData :=
  groupCompLift (JamesMonoid (pi0 boolPointedGpd)) intAddGroup
    { toFun := fun a => Int.ofNat (jamesS0EquivNat.toFun a)
      map_one := rfl
      map_mul := fun a b => by
        rw [jamesS0EquivNat.map_mul]
        let na : Nat := jamesS0EquivNat.toFun a
        let nb : Nat := jamesS0EquivNat.toFun b
        change ((na + nb : Nat) : Int) = (na : Int) + (nb : Int)
        omega }

private def intToGroupCompS0 (z : Int) : (GroupComp (JamesMonoid (pi0 boolPointedGpd))).Carrier :=
  match z with
  | Int.ofNat n =>
    (groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 n)
  | Int.negSucc n =>
    (GroupComp (JamesMonoid (pi0 boolPointedGpd))).inv
      ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 (n + 1)))

private theorem group_inv_mul (G : GroupData) (u v : G.Carrier) :
    G.inv (G.mul u v) = G.mul (G.inv v) (G.inv u) := by
  have h1 : G.mul (G.mul (G.inv v) (G.inv u)) (G.mul u v) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv u) u v, G.inv_mul, G.one_mul, G.inv_mul]
  calc
    G.inv (G.mul u v) = G.mul G.one (G.inv (G.mul u v)) := (G.one_mul _).symm
    _ = G.mul (G.mul (G.mul (G.inv v) (G.inv u)) (G.mul u v)) (G.inv (G.mul u v)) := by rw [h1]
    _ = G.mul (G.mul (G.inv v) (G.inv u)) (G.mul (G.mul u v) (G.inv (G.mul u v))) := G.mul_assoc _ _ _
    _ = G.mul (G.mul (G.inv v) (G.inv u)) G.one := by rw [G.mul_inv]
    _ = G.mul (G.inv v) (G.inv u) := G.mul_one _

private theorem group_inv_one (G : GroupData) : G.inv G.one = G.one := by
  calc
    G.inv G.one = G.mul G.one (G.inv G.one) := (G.one_mul _).symm
    _ = G.one := G.mul_inv G.one

private theorem intToGroupCompS0_neg_ofNat (n : Nat) :
    intToGroupCompS0 (-Int.ofNat n) =
      (GroupComp (JamesMonoid (pi0 boolPointedGpd))).inv
        ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 n)) := by
  let G := GroupComp (JamesMonoid (pi0 boolPointedGpd))
  let η := groupCompEta (JamesMonoid (pi0 boolPointedGpd))
  cases n with
  | zero =>
    change η.toFun (JamesMonoid (pi0 boolPointedGpd)).one =
      G.inv (η.toFun (JamesMonoid (pi0 boolPointedGpd)).one)
    rw [η.map_one, group_inv_one]
  | succ k =>
    rfl

private theorem int_ofNat_add_negSucc_le {a b : Nat} (h : b + 1 ≤ a) :
    Int.ofNat a + Int.negSucc b = Int.ofNat (a - (b + 1)) := by
  change (a : Int) + (-(b + 1 : Int)) = ((a - (b + 1) : Nat) : Int)
  omega

private theorem int_ofNat_add_negSucc_gt {a b : Nat} (h : a ≤ b) :
    Int.ofNat a + Int.negSucc b = Int.negSucc (b - a) := by
  change (a : Int) + (-(b + 1 : Int)) = -((b - a : Nat) + 1 : Int)
  omega

private theorem int_negSucc_add_ofNat_le {a b : Nat} (h : a + 1 ≤ b) :
    Int.negSucc a + Int.ofNat b = Int.ofNat (b - (a + 1)) := by
  change (-(a + 1 : Int)) + (b : Int) = ((b - (a + 1) : Nat) : Int)
  omega

private theorem int_negSucc_add_ofNat_gt {a b : Nat} (h : b ≤ a) :
    Int.negSucc a + Int.ofNat b = Int.negSucc (a - b) := by
  change (-(a + 1 : Int)) + (b : Int) = -((a - b : Nat) + 1 : Int)
  omega

private theorem intToGroupCompS0_add (z₁ z₂ : Int) :
    intToGroupCompS0 (z₁ + z₂) =
      (GroupComp (JamesMonoid (pi0 boolPointedGpd))).mul
        (intToGroupCompS0 z₁) (intToGroupCompS0 z₂) := by
  let G := GroupComp (JamesMonoid (pi0 boolPointedGpd))
  let η := groupCompEta (JamesMonoid (pi0 boolPointedGpd))
  have hnat : ∀ a b : Nat, η.toFun (natToJamesS0 (a + b)) =
      G.mul (η.toFun (natToJamesS0 a)) (η.toFun (natToJamesS0 b)) := by
    intro a b
    rw [natToJamesS0_add, η.map_mul]
  cases z₁ with
  | ofNat a =>
    cases z₂ with
    | ofNat b =>
      exact hnat a b
    | negSucc b =>
      by_cases hle : b + 1 ≤ a
      · have ha : a = (a - (b + 1)) + (b + 1) := (Nat.sub_add_cancel hle).symm
        rw [int_ofNat_add_negSucc_le hle]
        change η.toFun (natToJamesS0 (a - (b + 1))) =
          G.mul (η.toFun (natToJamesS0 a)) (G.inv (η.toFun (natToJamesS0 (b + 1))))
        calc
          η.toFun (natToJamesS0 (a - (b + 1)))
              = G.mul (η.toFun (natToJamesS0 (a - (b + 1)))) G.one := (G.mul_one _).symm
          _ = G.mul (η.toFun (natToJamesS0 (a - (b + 1))))
                (G.mul (η.toFun (natToJamesS0 (b + 1))) (G.inv (η.toFun (natToJamesS0 (b + 1))))) := by
              rw [G.mul_inv]
          _ = G.mul (G.mul (η.toFun (natToJamesS0 (a - (b + 1)))) (η.toFun (natToJamesS0 (b + 1))))
                (G.inv (η.toFun (natToJamesS0 (b + 1)))) := (G.mul_assoc _ _ _).symm
          _ = G.mul (η.toFun (natToJamesS0 ((a - (b + 1)) + (b + 1))))
                (G.inv (η.toFun (natToJamesS0 (b + 1)))) := by
              rw [← hnat]
          _ = G.mul (η.toFun (natToJamesS0 a)) (G.inv (η.toFun (natToJamesS0 (b + 1)))) := by
              rw [← ha]
      · have hlt : a ≤ b := by omega
        have hb : b + 1 = (b - a + 1) + a := by omega
        rw [int_ofNat_add_negSucc_gt hlt]
        change G.inv (η.toFun (natToJamesS0 (b - a + 1))) =
          G.mul (η.toFun (natToJamesS0 a)) (G.inv (η.toFun (natToJamesS0 (b + 1))))
        calc
          G.inv (η.toFun (natToJamesS0 (b - a + 1)))
              = G.mul G.one (G.inv (η.toFun (natToJamesS0 (b - a + 1)))) := (G.one_mul _).symm
          _ = G.mul (G.mul (η.toFun (natToJamesS0 a)) (G.inv (η.toFun (natToJamesS0 a))))
                (G.inv (η.toFun (natToJamesS0 (b - a + 1)))) := by
              rw [G.mul_inv]
          _ = G.mul (η.toFun (natToJamesS0 a))
                (G.mul (G.inv (η.toFun (natToJamesS0 a))) (G.inv (η.toFun (natToJamesS0 (b - a + 1))))) :=
              G.mul_assoc _ _ _
          _ = G.mul (η.toFun (natToJamesS0 a))
                (G.inv (G.mul (η.toFun (natToJamesS0 (b - a + 1))) (η.toFun (natToJamesS0 a)))) := by
              rw [← group_inv_mul]
          _ = G.mul (η.toFun (natToJamesS0 a)) (G.inv (η.toFun (natToJamesS0 ((b - a + 1) + a)))) := by
              rw [← hnat]
          _ = G.mul (η.toFun (natToJamesS0 a)) (G.inv (η.toFun (natToJamesS0 (b + 1)))) := by
              rw [← hb]
  | negSucc a =>
    cases z₂ with
    | ofNat b =>
      by_cases hle : a + 1 ≤ b
      · have hb : b = (a + 1) + (b - (a + 1)) := (Nat.add_sub_cancel' hle).symm
        rw [int_negSucc_add_ofNat_le hle]
        change η.toFun (natToJamesS0 (b - (a + 1))) =
          G.mul (G.inv (η.toFun (natToJamesS0 (a + 1)))) (η.toFun (natToJamesS0 b))
        calc
          η.toFun (natToJamesS0 (b - (a + 1)))
              = G.mul G.one (η.toFun (natToJamesS0 (b - (a + 1)))) := (G.one_mul _).symm
          _ = G.mul (G.mul (G.inv (η.toFun (natToJamesS0 (a + 1)))) (η.toFun (natToJamesS0 (a + 1))))
                (η.toFun (natToJamesS0 (b - (a + 1)))) := by
              rw [G.inv_mul]
          _ = G.mul (G.inv (η.toFun (natToJamesS0 (a + 1))))
                (G.mul (η.toFun (natToJamesS0 (a + 1))) (η.toFun (natToJamesS0 (b - (a + 1))))) :=
              G.mul_assoc _ _ _
          _ = G.mul (G.inv (η.toFun (natToJamesS0 (a + 1))))
                (η.toFun (natToJamesS0 ((a + 1) + (b - (a + 1))))) := by
              rw [← hnat]
          _ = G.mul (G.inv (η.toFun (natToJamesS0 (a + 1)))) (η.toFun (natToJamesS0 b)) := by
              rw [← hb]
      · have hlt : b ≤ a := by omega
        have ha : a + 1 = b + (a - b + 1) := by omega
        rw [int_negSucc_add_ofNat_gt hlt]
        change G.inv (η.toFun (natToJamesS0 (a - b + 1))) =
          G.mul (G.inv (η.toFun (natToJamesS0 (a + 1)))) (η.toFun (natToJamesS0 b))
        calc
          G.inv (η.toFun (natToJamesS0 (a - b + 1)))
              = G.mul (G.inv (η.toFun (natToJamesS0 (a - b + 1)))) G.one := (G.mul_one _).symm
          _ = G.mul (G.inv (η.toFun (natToJamesS0 (a - b + 1))))
                (G.mul (G.inv (η.toFun (natToJamesS0 b))) (η.toFun (natToJamesS0 b))) := by
              rw [G.inv_mul]
          _ = G.mul (G.mul (G.inv (η.toFun (natToJamesS0 (a - b + 1)))) (G.inv (η.toFun (natToJamesS0 b))))
                (η.toFun (natToJamesS0 b)) := (G.mul_assoc _ _ _).symm
          _ = G.mul (G.inv (G.mul (η.toFun (natToJamesS0 b)) (η.toFun (natToJamesS0 (a - b + 1)))))
                (η.toFun (natToJamesS0 b)) := by
              rw [← group_inv_mul]
          _ = G.mul (G.inv (η.toFun (natToJamesS0 (b + (a - b + 1))))) (η.toFun (natToJamesS0 b)) := by
              rw [← hnat]
          _ = G.mul (G.inv (η.toFun (natToJamesS0 (a + 1)))) (η.toFun (natToJamesS0 b)) := by
              rw [← ha]
    | negSucc b =>
      have hz : Int.negSucc a + Int.negSucc b = Int.negSucc (a + b + 1) := rfl
      have hsum : a + b + 1 + 1 = (b + 1) + (a + 1) := by omega
      rw [hz]
      change G.inv (η.toFun (natToJamesS0 (a + b + 1 + 1))) =
        G.mul (G.inv (η.toFun (natToJamesS0 (a + 1)))) (G.inv (η.toFun (natToJamesS0 (b + 1))))
      rw [hsum, hnat (b + 1) (a + 1), group_inv_mul]

private theorem groupCompS0_left_inv
    (x : (GroupComp (JamesMonoid (pi0 boolPointedGpd))).Carrier) :
    intToGroupCompS0 (groupCompS0ToInt.toFun x) = x := by
  refine Quot.inductionOn x (fun l => ?_)
  induction l with
  | nil =>
    change intToGroupCompS0 (groupCompS0ToInt.toFun
      (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.one) =
      (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.one
    rw [groupCompS0ToInt.map_one]
    change (groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun
      (JamesMonoid (pi0 boolPointedGpd)).one = _
    exact (groupCompEta (JamesMonoid (pi0 boolPointedGpd))).map_one
  | cons s t ih =>
    let s' : (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.Carrier :=
      Quot.mk (GroupCompRel (JamesMonoid (pi0 boolPointedGpd))) [s]
    let t' : (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.Carrier :=
      Quot.mk (GroupCompRel (JamesMonoid (pi0 boolPointedGpd))) t
    have hcons : Quot.mk (GroupCompRel (JamesMonoid (pi0 boolPointedGpd))) (s :: t) =
        (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.mul s' t' := rfl
    rw [hcons, groupCompS0ToInt.map_mul]
    let zs : Int := groupCompS0ToInt.toFun s'
    let zt : Int := groupCompS0ToInt.toFun t'
    change intToGroupCompS0 (zs + zt) =
      (GroupComp (JamesMonoid (pi0 boolPointedGpd))).mul s' t'
    rw [intToGroupCompS0_add, ih]
    congr 1
    cases s with
    | mk a b =>
      cases b with
      | true =>
        change (groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun
          (jamesS0EquivNat.invFun (jamesS0EquivNat.toFun a)) =
          (groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun a
        rw [jamesS0EquivNat.left_inv a]
      | false =>
        have hmul : groupCompS0ToInt.toFun
            ((GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.mul
              ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun a) s') =
            groupCompS0ToInt.toFun
              (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.one := by
          change groupCompS0ToInt.toFun
              ((GroupComp (JamesMonoid (pi0 boolPointedGpd))).mul
                ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun a)
                ((GroupComp (JamesMonoid (pi0 boolPointedGpd))).inv
                  ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun a))) = _
          rw [(GroupComp (JamesMonoid (pi0 boolPointedGpd))).mul_inv]
        rw [groupCompS0ToInt.map_mul, groupCompS0ToInt.map_one] at hmul
        dsimp only [intAddGroup, intAddMonoid] at hmul
        have hpos : groupCompS0ToInt.toFun
            ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun a) =
            Int.ofNat (jamesS0EquivNat.toFun a) := rfl
        let na : Nat := jamesS0EquivNat.toFun a
        have hneg : zs = -Int.ofNat na := by
          change Int.add (groupCompS0ToInt.toFun
            ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun a)) zs = (0 : Int) at hmul
          rw [hpos] at hmul
          change (na : Int) + zs = 0 at hmul
          change zs = -(na : Int)
          omega
        change intToGroupCompS0 zs = s'
        rw [hneg, intToGroupCompS0_neg_ofNat na]
        change (GroupComp (JamesMonoid (pi0 boolPointedGpd))).inv
          ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun
            (jamesS0EquivNat.invFun (jamesS0EquivNat.toFun a))) = _
        rw [jamesS0EquivNat.left_inv a]
        rfl

private def groupCompS0EquivInt :
    MonEquiv (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData intAddMonoid where
  toFun := groupCompS0ToInt.toFun
  invFun := intToGroupCompS0
  left_inv := groupCompS0_left_inv
  right_inv := fun z => by
    cases z with
    | ofNat n =>
      change groupCompS0ToInt.toFun
        ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 n)) = Int.ofNat n
      have h : groupCompS0ToInt.toFun
          ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 n)) =
          Int.ofNat (jamesS0EquivNat.toFun (natToJamesS0 n)) := rfl
      have hr : jamesS0EquivNat.toFun (natToJamesS0 n) = n := jamesS0EquivNat.right_inv n
      rw [h, hr]
    | negSucc n =>
      have hmul : groupCompS0ToInt.toFun
          ((GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.mul
            ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 (n + 1)))
            ((GroupComp (JamesMonoid (pi0 boolPointedGpd))).inv
              ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 (n + 1))))) =
          groupCompS0ToInt.toFun
            (GroupComp (JamesMonoid (pi0 boolPointedGpd))).toMonoidData.one := by
        rw [(GroupComp (JamesMonoid (pi0 boolPointedGpd))).mul_inv]
      rw [groupCompS0ToInt.map_mul, groupCompS0ToInt.map_one] at hmul
      dsimp only [intAddGroup, intAddMonoid] at hmul
      have hpos : (groupCompS0ToInt.toFun
          ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 (n + 1))) : Int) =
          Int.ofNat (n + 1) :=
        congrArg Int.ofNat (jamesS0EquivNat.right_inv (n + 1))
      let y : Int := groupCompS0ToInt.toFun
        ((GroupComp (JamesMonoid (pi0 boolPointedGpd))).inv
          ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun (natToJamesS0 (n + 1))))
      have hy : (Int.ofNat (n + 1) : Int) + y = (0 : Int) := by
        change Int.add (groupCompS0ToInt.toFun _) y = (0 : Int) at hmul
        rw [hpos] at hmul
        exact hmul
      change y = Int.negSucc n
      change ((n + 1 : Nat) : Int) + y = 0 at hy
      change y = -((n : Int) + 1)
      omega
  map_one := groupCompS0ToInt.map_one
  map_mul := groupCompS0ToInt.map_mul

/-! ### Main Theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_80054.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X a b f
    exact ⟨(FreeMonGpd X).inv_comp f, (FreeMonGpd X).comp_inv f⟩
  · exact james_universal
  · exact groupComp_universal
  · exact groupCompEta_bijective_iff
  · intro P
    exact ⟨groupCompJamesEquivFreeGroup P⟩
  · exact jamesMonoid_connected_bijective
  · refine ⟨⟨ListHom.cons (1 : Int) ListHom.nil, fun h => ?_⟩,
      jamesMonoid_connected_bijective bzPointedGpd (fun _ => ⟨(0 : Int)⟩)⟩
    cases h
  · refine ⟨⟨jamesS0EquivNat⟩, ⟨groupCompS0EquivInt⟩, fun hsurj => ?_⟩
    rcases hsurj (intToGroupCompS0 (-1 : Int)) with ⟨m, hm⟩
    have h1 := congrArg groupCompS0ToInt.toFun hm
    have h2 : groupCompS0ToInt.toFun (intToGroupCompS0 (-1 : Int)) = (-1 : Int) := by
      exact groupCompS0EquivInt.right_inv (-1 : Int)
    have h3 : groupCompS0ToInt.toFun
        ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun m) =
        Int.ofNat (jamesS0EquivNat.toFun m) := rfl
    change groupCompS0ToInt.toFun
        ((groupCompEta (JamesMonoid (pi0 boolPointedGpd))).toFun m) =
        groupCompS0ToInt.toFun (intToGroupCompS0 (-1 : Int)) at h1
    rw [h2, h3] at h1
    cases h1
