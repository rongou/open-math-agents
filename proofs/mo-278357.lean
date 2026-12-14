import OMAStatements.S_mo_278357
import Mathlib

-- Problem: mo-278357
-- Upstream: https://mathoverflow.net/questions/278357
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.dne : ∀ x y : OMA.S_mo_278357.Diamond, x = y →
    (@OMA.S_mo_278357.Diamond.rec (fun _ => Nat) 0 1 2 3 4 x) =
      (@OMA.S_mo_278357.Diamond.rec (fun _ => Nat) 0 1 2 3 4 y) :=
  fun _ _ h => congrArg _ h

open OMA.S_mo_278357 in
theorem OMA.y1 (M : Multicategory) (X : M.Obj) (P : MulPsh M) :
    Nonempty (TypeIso (MulPshHom (repPsh M X) P) (P.obj [X])) := by
  have hG : ∀ G : List M.Obj, [] ++ (G ++ []) = G := by intro G; simp
  have hcong : ∀ {L1 L2 R1 R2 D : List M.Obj} {a : M.Obj} (hL : L1 = L2) (hR : R1 = R2)
      (u1 : P.obj (L1 ++ a :: R1)) (u2 : P.obj (L2 ++ a :: R2)) (f : M.Hom D a),
      HEq u1 u2 → HEq (P.act u1 f) (P.act u2 f) := by
    intro L1 L2 R1 R2 D a hL hR u1 u2 f hu; cases hL; cases hR; cases hu; rfl
  have happ : ∀ (φ : MulPshHom (repPsh M X) P) {G1 G2 : List M.Obj} (h : G1 = G2)
      (u1 : M.Hom G1 X) (u2 : M.Hom G2 X), HEq u1 u2 → HEq (φ.app G1 u1) (φ.app G2 u2) := by
    intro φ G1 G2 h u1 u2 hu; cases h; cases hu; rfl
  have hext : ∀ (φ ψ : MulPshHom (repPsh M X) P), φ.app = ψ.app → φ = ψ := by
    intro φ ψ h
    obtain ⟨a, n⟩ := φ
    obtain ⟨a', n'⟩ := ψ
    have h' : a = a' := h
    subst h'; rfl
  refine ⟨{ toFun := fun φ => φ.app [X] (M.id X)
            invFun := fun p =>
              { app := fun G f => cast (congrArg P.obj (hG G)) (P.act (ΓL := []) (ΓR := []) p f)
                nat := ?_ }
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro L R D a g f
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have h := P.act_subst_seq (ΔL := []) (ΔR := []) p g f
    refine h.symm.trans ?_
    refine hcong (List.nil_append _) (List.append_nil _) _ _ f ?_
    first
      | exact (eqRec_heq _ _).trans (cast_heq _ _).symm
      | (simp only [eqRec_heq_iff, heq_eqRec_iff, cast_heq_iff_heq, heq_cast_iff_heq]; exact HEq.rfl)
      | simp only [eqRec_heq_iff, heq_eqRec_iff, cast_heq_iff_heq, heq_cast_iff_heq]
  · intro φ
    apply hext
    funext G f
    apply eq_of_heq
    show HEq (cast (congrArg P.obj (hG G)) (P.act (ΓL := []) (ΓR := []) (φ.app [X] (M.id X)) f)) (φ.app G f)
    refine (cast_heq _ _).trans ?_
    have hn := φ.nat (ΓL := []) (ΓR := []) (M.id X) f
    refine (heq_of_eq hn).symm.trans ?_
    exact happ φ (hG G) _ _ (M.subst_id_left f)
  · intro p
    apply eq_of_heq
    show HEq (cast (congrArg P.obj (hG [X])) (P.act (ΓL := []) (ΓR := []) p (M.id X))) p
    refine (cast_heq _ _).trans ?_
    exact heq_of_eq (P.act_id (ΓL := []) (ΓR := []) p)

open OMA.S_mo_278357 in
theorem OMA.y3 (M : Multicategory) (X : M.Obj) (Q : CtxCopsh M) :
    Nonempty (TypeIso (CtxCopshHom (repCtxCopsh M X) Q) (Q.obj [] [] X)) := by
  have hty : ∀ (L R : List M.Obj) (b : M.Obj), Q.obj (L ++ []) ([] ++ R) b = Q.obj L R b := by
    intro L R b; simp
  have hqc : ∀ {DL DR L1 L2 R1 R2 : List M.Obj} {b c : M.Obj} (g : M.Hom (DL ++ (b :: DR)) c)
      (hL : L1 = L2) (hR : R1 = R2)
      (q1 : Q.obj L1 R1 b) (q2 : Q.obj L2 R2 b), HEq q1 q2 → HEq (Q.post g q1) (Q.post g q2) := by
    intro DL DR L1 L2 R1 R2 b c g hL hR q1 q2 h; cases hL; cases hR; cases h; rfl
  have hpc : ∀ {DL DR L R : List M.Obj} {b c : M.Obj} (g1 g2 : M.Hom (DL ++ (b :: DR)) c)
      (q : Q.obj L R b), HEq g1 g2 → HEq (Q.post g1 q) (Q.post g2 q) := by
    intro DL DR L R b c g1 g2 q h; cases h; rfl
  have hpl : ∀ {L0 L1 L2 R1 R2 D : List M.Obj} {a b : M.Obj} (f : M.Hom D a)
      (hL : L1 = L2) (hR : R1 = R2)
      (u1 : Q.obj (L0 ++ (a :: L1)) R1 b) (u2 : Q.obj (L0 ++ (a :: L2)) R2 b),
      HEq u1 u2 → HEq (Q.preL u1 f) (Q.preL u2 f) := by
    intro L0 L1 L2 R1 R2 D a b f hL hR u1 u2 h; cases hL; cases hR; cases h; rfl
  have hpr : ∀ {R0 L1 L2 R1 R2 D : List M.Obj} {a b : M.Obj} (f : M.Hom D a)
      (hL : L1 = L2) (hR : R1 = R2)
      (u1 : Q.obj L1 (R1 ++ (a :: R0)) b) (u2 : Q.obj L2 (R2 ++ (a :: R0)) b),
      HEq u1 u2 → HEq (Q.preR u1 f) (Q.preR u2 f) := by
    intro R0 L1 L2 R1 R2 D a b f hL hR u1 u2 h; cases hL; cases hR; cases h; rfl
  have happ : ∀ (φ : CtxCopshHom (repCtxCopsh M X) Q) {L1 L2 R1 R2 : List M.Obj} {b : M.Obj}
      (hL : L1 = L2) (hR : R1 = R2)
      (u1 : M.Hom (L1 ++ (X :: R1)) b) (u2 : M.Hom (L2 ++ (X :: R2)) b),
      HEq u1 u2 → HEq (φ.app L1 R1 b u1) (φ.app L2 R2 b u2) := by
    intro φ L1 L2 R1 R2 b hL hR u1 u2 h; cases hL; cases hR; cases h; rfl
  have hext : ∀ (φ ψ : CtxCopshHom (repCtxCopsh M X) Q), φ.app = ψ.app → φ = ψ := by
    intro φ ψ h
    obtain ⟨a, n1, n2, n3⟩ := φ
    obtain ⟨a', n1', n2', n3'⟩ := ψ
    have h' : a = a' := h
    subst h'; rfl
  refine ⟨{ toFun := fun φ => φ.app [] [] X (M.id X)
            invFun := fun q =>
              { app := fun L R b f => cast (hty L R b)
                  (Q.post (ΔL := L) (ΔR := R) (ΓL := []) (ΓR := []) f q)
                nat_post := ?_
                nat_preL := ?_
                nat_preR := ?_ }
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro DL DR L R b c g f
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have h := Q.post_post (ΘL := DL) (ΘR := DR) (ΔL := L) (ΔR := R) (ΓL := []) (ΓR := []) g f q
    refine HEq.trans ?_ (h.symm.trans
      (hqc g (List.append_nil _) (List.nil_append _) _ _ (cast_heq _ _).symm))
    first
      | exact HEq.rfl
      | (refine hpc _ _ q ?_
         simp only [repCtxCopsh, eqRec_heq_iff, heq_eqRec_iff]
         exact HEq.rfl)
  · intro L1 L2 R D a b q' f
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have h := Q.preL_post (ΔL1 := L1) (ΔL2 := L2) (ΔR := R) (ΓL := []) (ΓR := []) q' q f
    refine HEq.trans ?_ (h.symm.trans
      (hpl f (List.append_nil _) (List.nil_append _) _ _ ?_))
    · first
        | exact HEq.rfl
        | (refine hpc _ _ q ?_
           simp only [repCtxCopsh, eqRec_heq_iff, heq_eqRec_iff]
           exact HEq.rfl)
    · first
        | exact (eqRec_heq _ _).trans (cast_heq _ _).symm
        | (simp only [eqRec_heq_iff, heq_eqRec_iff, cast_heq_iff_heq, heq_cast_iff_heq]; exact HEq.rfl)
        | simp only [eqRec_heq_iff, heq_eqRec_iff, cast_heq_iff_heq, heq_cast_iff_heq]
  · intro L R1 R2 D a b q' f
    apply eq_of_heq
    refine (cast_heq _ _).trans ?_
    have h := Q.preR_post (ΔL := L) (ΔR1 := R1) (ΔR2 := R2) (ΓL := []) (ΓR := []) q' q f
    refine HEq.trans ?_ (h.symm.trans
      (hpr f (List.append_nil _) (List.nil_append _) _ _ ?_))
    · first
        | exact HEq.rfl
        | (refine hpc _ _ q ?_
           simp only [repCtxCopsh, eqRec_heq_iff, heq_eqRec_iff]
           exact HEq.rfl)
    · first
        | exact (eqRec_heq _ _).trans (cast_heq _ _).symm
        | (simp only [eqRec_heq_iff, heq_eqRec_iff, cast_heq_iff_heq, heq_cast_iff_heq]; exact HEq.rfl)
        | simp only [eqRec_heq_iff, heq_eqRec_iff, cast_heq_iff_heq, heq_cast_iff_heq]
  · intro φ
    apply hext
    funext L R b f
    apply eq_of_heq
    show HEq (cast _ (Q.post (ΔL := L) (ΔR := R) (ΓL := []) (ΓR := []) f
      (φ.app [] [] X (M.id X)))) (φ.app L R b f)
    refine (cast_heq _ _).trans ?_
    have hn := φ.nat_post (ΔL := L) (ΔR := R) (ΓL := []) (ΓR := []) f (M.id X)
    refine (heq_of_eq hn).symm.trans ?_
    refine happ φ (List.append_nil _) (List.nil_append _) _ _ ?_
    have hid : HEq (M.subst (ΓL := L) (ΓR := R) f (M.id X)) f := heq_of_eq (M.subst_id_right f)
    have hrec : ∀ {A B : List M.Obj} (e : A = B) (u : M.Hom A b),
        HEq (@Eq.rec (List M.Obj) A (fun L _ => M.Hom L b) u B e) u := by
      intro A B e u; cases e; rfl
    first
      | exact (hrec _ _).trans hid
      | exact rec_heq_of_heq _ hid
      | (dsimp only [repCtxCopsh]; exact (hrec _ _).trans hid)
      | (dsimp only [repCtxCopsh]; exact rec_heq_of_heq _ hid)
      | (dsimp only [repCtxCopsh]; apply rec_heq_of_heq; exact hid)
  · intro q
    apply eq_of_heq
    show HEq (cast (hty [] [] X) (Q.post (ΔL := []) (ΔR := []) (ΓL := []) (ΓR := []) (M.id X) q)) q
    refine (cast_heq _ _).trans ?_
    exact Q.post_id q

open OMA.S_mo_278357 in
theorem OMA.p2a : Nonempty (NaiveCopshIso (repNaiveCopsh diamondMul Diamond.top)
    (naiveCoprodCopsh diamondMul Diamond.a Diamond.b)) := by
  have hrep : ∀ (x : Diamond), Diamond.meet x x = x →
      ∀ k : Nat, Diamond.meetList (List.replicate (k+1) x) = x := by
    intro x hx k
    induction k with
    | zero =>
      show Diamond.meet x Diamond.top = x
      cases x <;> rfl
    | succ k ih =>
      show Diamond.meet x (Diamond.meetList (List.replicate (k+1) x)) = x
      rw [ih]; exact hx
  have htop : ∀ n : Nat, Diamond.meetList (List.replicate n Diamond.top) = Diamond.top := by
    intro n
    cases n with
    | zero => rfl
    | succ k => exact hrep _ rfl k
  have hle : ∀ x : Diamond, Diamond.le x Diamond.top := by intro x; cases x <;> rfl
  have htopC : ∀ C : Diamond, Diamond.le Diamond.top C → C = Diamond.top := by
    intro C h
    cases C <;> first | rfl | exact absurd (OMA.dne _ _ h) (by decide)
  have hs : ∀ (G : List Diamond) (y : Diamond) (p q : diamondMul.Hom G y), p = q := by
    intro G y p q; cases p; cases q; rfl
  refine ⟨⟨fun n C => { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }⟩⟩
  · intro h m l hml
    have h1 : Diamond.le (Diamond.meetList (List.replicate n Diamond.top)) C := h.down
    rw [htop] at h1
    have h2 := htopC C h1
    subst h2
    exact PLift.up (hle _)
  · intro g
    cases n with
    | zero =>
      have h0 : Diamond.le Diamond.top C := (g 0 0 rfl).down
      exact PLift.up h0
    | succ k =>
      have ha : Diamond.le (Diamond.meetList (List.replicate (k+1) Diamond.a ++ [])) C :=
        (g (k+1) 0 rfl).down
      have hb : Diamond.le (Diamond.meetList ([] ++ List.replicate (k+1) Diamond.b)) C :=
        (g 0 (k+1) (Nat.zero_add _)).down
      rw [List.append_nil, hrep _ rfl k] at ha
      rw [List.nil_append, hrep _ rfl k] at hb
      have hC : C = Diamond.top := by
        cases C <;> first | rfl | exact absurd (OMA.dne _ _ ha) (by decide) | exact absurd (OMA.dne _ _ hb) (by decide)
      subst hC
      exact PLift.up (hle _)
  · intro x
    exact hs _ _ _ _
  · intro g
    funext m l h
    exact hs _ _ _ _

open OMA.S_mo_278357 in
theorem OMA.p4a : Nonempty (CtxCopshIso (repCtxCopsh boolMul true)
    (coprodCtxCopsh boolMul false true)) := by
  have hf : ∀ (L R : List Bool), boolMeetList (L ++ false :: R) = false := by
    intro L R
    induction L with
    | nil => rfl
    | cons x xs ih =>
      show (x && boolMeetList (xs ++ false :: R)) = false
      rw [ih]; cases x <;> rfl
  have hs : ∀ {G : List Bool} {y : Bool} (p q : boolMul.Hom G y), p = q := by
    intro G y p q; cases p; cases q; rfl
  have hs2 : ∀ {G1 G2 : List Bool} {y : Bool} (p q : boolMul.Hom G1 y × boolMul.Hom G2 y),
      p = q := by
    intro G1 G2 y p q
    obtain ⟨⟨_⟩, ⟨_⟩⟩ := p
    obtain ⟨⟨_⟩, ⟨_⟩⟩ := q
    rfl
  refine ⟨{ toHom := { app := fun L R b q => (PLift.up (Or.inl (hf L R)), q)
                       nat_post := ?_, nat_preL := ?_, nat_preR := ?_ }
            invHom := { app := fun L R b q => q.2
                        nat_post := ?_, nat_preL := ?_, nat_preR := ?_ }
            left_inv := ?_, right_inv := ?_ }⟩
  · intros; exact hs2 _ _
  · intros; exact hs2 _ _
  · intros; exact hs2 _ _
  · intros; exact hs _ _
  · intros; exact hs _ _
  · intros; exact hs _ _
  · intros; exact hs _ _
  · intros; exact hs2 _ _

open OMA.S_mo_278357 in
theorem OMA.solution : type_of% @OMA.S_mo_278357.main := by
  refine ⟨OMA.y1, ?_, ⟨OMA.p2a, ?_⟩, OMA.y3, ?_, OMA.p4a, ?_⟩
  · intro M A B P ⟨iso⟩ G
    exact ⟨⟨iso.toHom.app G, iso.invHom.app G, iso.left_inv G, iso.right_inv G⟩⟩
  · rintro ⟨f⟩
    have h : Diamond.le (Diamond.meetList [Diamond.top, Diamond.c]) Diamond.bot :=
      (f.invFun (PLift.up rfl, PLift.up rfl)).down
    exact absurd (OMA.dne _ _ h) (by decide)
  · intro M A B S ⟨iso⟩
    refine ⟨fun L R D => ⟨⟨iso.toHom.app L R D, iso.invHom.app L R D, iso.left_inv L R D,
      iso.right_inv L R D⟩⟩, fun C D => ⟨⟨iso.toHom.app [] [C] D, iso.invHom.app [] [C] D,
      iso.left_inv [] [C] D, iso.right_inv [] [C] D⟩⟩⟩
  · rintro S ⟨iso⟩
    have h1 : Diamond.le (Diamond.meetList [S, Diamond.c]) Diamond.bot :=
      (iso.invHom.app [] [Diamond.c] Diamond.bot (PLift.up rfl, PLift.up rfl)).down
    have h2 := iso.toHom.app [] [] S (diamondMul.id S)
    have h3 : Diamond.le (Diamond.meetList [Diamond.a]) S := h2.1.down
    have h4 : Diamond.le (Diamond.meetList [Diamond.b]) S := h2.2.down
    cases S <;> first | exact absurd (OMA.dne _ _ h1) (by decide) | exact absurd (OMA.dne _ _ h3) (by decide) | exact absurd (OMA.dne _ _ h4) (by decide)
