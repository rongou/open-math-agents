import OMAStatements.S_mo_450027

namespace OMA.P_mo_450027

universe u

open OMA.S_mo_450027

/-! ## Section 1: Abelian Category Helpers and Part 1 (Annihilator Galois Connection) -/

private theorem ab_add_zero (A : AbCat.{u}) {X Y : A.Obj} (f : A.Hom X Y) :
    A.add f (A.zero X Y) = f := by
  rw [A.add_comm, A.zero_add]

private theorem ab_add_right_neg (A : AbCat.{u}) {X Y : A.Obj} (f : A.Hom X Y) :
    A.add f (A.neg f) = A.zero X Y := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_neg_zero (A : AbCat.{u}) (X Y : A.Obj) :
    A.neg (A.zero X Y) = A.zero X Y := by
  have h := A.add_left_neg (A.zero X Y)
  rw [ab_add_zero] at h
  exact h

private theorem ab_add_left_cancel (A : AbCat.{u}) {X Y : A.Obj} {f g h : A.Hom X Y}
    (heq : A.add f g = A.add f h) : g = h := by
  have h1 := congrArg (A.add (A.neg f)) heq
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_comp_zero_right (A : AbCat.{u}) {X Y Z : A.Obj} (g : A.Hom Y Z) :
    A.comp g (A.zero X Y) = A.zero X Z := by
  have h := A.comp_add_right g (A.zero X Y) (A.zero X Y)
  rw [A.zero_add] at h
  have h' : A.add (A.comp g (A.zero X Y)) (A.zero X Z) =
            A.add (A.comp g (A.zero X Y)) (A.comp g (A.zero X Y)) := by
    rw [ab_add_zero]; exact h
  exact (ab_add_left_cancel A h').symm

private theorem ab_comp_zero_left (A : AbCat.{u}) {X Y Z : A.Obj} (f : A.Hom X Y) :
    A.comp (A.zero Y Z) f = A.zero X Z := by
  have h := A.comp_add_left (A.zero Y Z) (A.zero Y Z) f
  rw [A.zero_add] at h
  have h' : A.add (A.comp (A.zero Y Z) f) (A.zero X Z) =
            A.add (A.comp (A.zero Y Z) f) (A.comp (A.zero Y Z) f) := by
    rw [ab_add_zero]; exact h
  exact (ab_add_left_cancel A h').symm

private theorem ab_comp_neg_right (A : AbCat.{u}) {X Y Z : A.Obj}
    (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp g (A.neg f) = A.neg (A.comp g f) := by
  apply ab_add_left_cancel A (f := A.comp g f)
  rw [← A.comp_add_right, ab_add_right_neg, ab_comp_zero_right, ab_add_right_neg]

private theorem ab_comp_neg_left (A : AbCat.{u}) {X Y Z : A.Obj}
    (g : A.Hom Y Z) (f : A.Hom X Y) :
    A.comp (A.neg g) f = A.neg (A.comp g f) := by
  apply ab_add_left_cancel A (f := A.comp g f)
  rw [← A.comp_add_left, ab_add_right_neg, ab_comp_zero_left, ab_add_right_neg]

private def rightAnnIdeal {A : AbCat.{u}} (I : CatIdeal A) : CatIdeal A where
  mem := rightAnnMem I
  zero_mem _ _ _ phi _ := ab_comp_zero_right A phi
  add_mem hf hg Z phi hphi := by
    rw [A.comp_add_right, hf Z phi hphi, hg Z phi hphi, A.zero_add]
  neg_mem hf Z phi hphi := by
    rw [ab_comp_neg_right, hf Z phi hphi, ab_neg_zero]
  comp_left g hf Z phi hphi := by
    rw [← A.comp_assoc]
    exact hf Z (A.comp phi g) (I.comp_right g hphi)
  comp_right f hg Z phi hphi := by
    rw [← A.comp_assoc, hg Z phi hphi, ab_comp_zero_left]

private def leftAnnIdeal {A : AbCat.{u}} (J : CatIdeal A) : CatIdeal A where
  mem := leftAnnMem J
  zero_mem _ _ _ psi _ := ab_comp_zero_left A psi
  add_mem hf hg X psi hpsi := by
    rw [A.comp_add_left, hf X psi hpsi, hg X psi hpsi, A.zero_add]
  neg_mem hf X psi hpsi := by
    rw [ab_comp_neg_left, hf X psi hpsi, ab_neg_zero]
  comp_left g hf X psi hpsi := by
    rw [A.comp_assoc, hf X psi hpsi, ab_comp_zero_right]
  comp_right f hg X psi hpsi := by
    rw [A.comp_assoc]
    exact hg X (A.comp f psi) (J.comp_left f hpsi)

private theorem part1_proof (A : AbCat.{u}) :
    (∀ (I : CatIdeal A), ∃ R : CatIdeal A, ∀ X Y f, R.mem X Y f ↔ rightAnnMem I X Y f) ∧
    (∀ (J : CatIdeal A), ∃ L : CatIdeal A, ∀ X Y f, L.mem X Y f ↔ leftAnnMem J X Y f) ∧
    (∀ (I J : CatIdeal A),
      IsIdealOrthPair I J ↔
        ((∀ X Y psi, J.mem X Y psi ↔ rightAnnMem I X Y psi) ∧
         (∀ Y Z phi, I.mem Y Z phi ↔ leftAnnMem J Y Z phi))) ∧
    (∀ (I : CatIdeal A),
      ∃ (Ibar Jbar : CatIdeal A),
        IsIdealOrthPair Ibar Jbar ∧
        IdealSub I Ibar ∧
        (∀ X Y psi, Jbar.mem X Y psi ↔ rightAnnMem I X Y psi)) := by
  refine ⟨fun I => ⟨rightAnnIdeal I, fun _ _ _ => Iff.rfl⟩,
          fun J => ⟨leftAnnIdeal J, fun _ _ _ => Iff.rfl⟩, ?_, ?_⟩
  · intro I J
    constructor
    · rintro ⟨hprod, hJmax, hImax⟩
      refine ⟨fun X Y psi => ⟨fun hpsi Z phi hphi => hprod X Y Z phi psi hphi hpsi,
                              fun hpsi => hJmax (rightAnnIdeal I) (fun _ _ _ phi' psi' hphi' hpsi' => hpsi' _ phi' hphi') X Y psi hpsi⟩,
              fun Y Z phi => ⟨fun hphi X psi hpsi => hprod X Y Z phi psi hphi hpsi,
                              fun hphi => hImax (leftAnnIdeal J) (fun _ _ _ phi' psi' hphi' hpsi' => hphi' _ psi' hpsi') Y Z phi hphi⟩⟩
    · rintro ⟨hJ, hI⟩
      refine ⟨fun X Y Z phi psi hphi hpsi => ((hJ X Y psi).mp hpsi) Z phi hphi,
              fun J' hJ' X Y psi hpsi => (hJ X Y psi).mpr (fun Z phi hphi => hJ' X Y Z phi psi hphi hpsi),
              fun I' hI' Y Z phi hphi => (hI Y Z phi).mpr (fun X psi hpsi => hI' X Y Z phi psi hphi hpsi)⟩
  · intro I
    let Jbar := rightAnnIdeal I
    let Ibar := leftAnnIdeal Jbar
    have hsub : IdealSub I Ibar := fun Y Z phi hphi X psi hpsi => hpsi Z phi hphi
    have hprod : IdealProdZero Ibar Jbar := fun X Y Z phi psi hphi hpsi => hphi X psi hpsi
    refine ⟨Ibar, Jbar, ⟨hprod, ?_, ?_⟩, hsub, fun _ _ _ => Iff.rfl⟩
    · intro J' hJ' X Y psi hpsi Z phi hphi
      exact hJ' X Y Z phi psi (hsub Y Z phi hphi) hpsi
    · intro I' hI' Y Z phi hphi X psi hpsi
      exact hI' X Y Z phi psi hphi hpsi

/-! ## Section 2: Part 2 (Torsion Pairs, Factorization, Idempotence, and Exact Converse) -/

private theorem tp_zeroObj_T {A : AbCat.{u}} (P : TorsionPair A) : P.T A.zeroObj :=
  P.T_max A.zeroObj (fun _ _ f => A.zeroObj_hom_unique f)

private theorem tp_zeroObj_F {A : AbCat.{u}} (P : TorsionPair A) : P.F A.zeroObj :=
  P.F_max A.zeroObj (fun _ _ f => A.hom_zeroObj_unique f)

private theorem tp_biprod_T {A : AbCat.{u}} (P : TorsionPair A) {X Y : A.Obj}
    (hX : P.T X) (hY : P.T Y) : P.T (A.biprod X Y) := by
  apply P.T_max
  intro Z hZ f
  have h1 : A.comp f (A.inl X Y) = A.zero X Z := P.hom_zero X Z hX hZ _
  have h2 : A.comp f (A.inr X Y) = A.zero Y Z := P.hom_zero Y Z hY hZ _
  calc f = A.comp f (A.id (A.biprod X Y)) := (A.comp_id f).symm
    _ = A.comp f (A.add (A.comp (A.inl X Y) (A.fst X Y)) (A.comp (A.inr X Y) (A.snd X Y))) := by
        rw [A.biprod_id]
    _ = A.add (A.comp (A.comp f (A.inl X Y)) (A.fst X Y))
              (A.comp (A.comp f (A.inr X Y)) (A.snd X Y)) := by
        rw [A.comp_add_right, A.comp_assoc, A.comp_assoc]
    _ = A.add (A.comp (A.zero X Z) (A.fst X Y)) (A.comp (A.zero Y Z) (A.snd X Y)) := by
        rw [h1, h2]
    _ = A.zero (A.biprod X Y) Z := by
        rw [ab_comp_zero_left, ab_comp_zero_left, A.zero_add]

private theorem tp_biprod_F {A : AbCat.{u}} (P : TorsionPair A) {X Y : A.Obj}
    (hX : P.F X) (hY : P.F Y) : P.F (A.biprod X Y) := by
  apply P.F_max
  intro W hW f
  have h1 : A.comp (A.fst X Y) f = A.zero W X := P.hom_zero W X hW hX _
  have h2 : A.comp (A.snd X Y) f = A.zero W Y := P.hom_zero W Y hW hY _
  calc f = A.comp (A.id (A.biprod X Y)) f := (A.id_comp f).symm
    _ = A.comp (A.add (A.comp (A.inl X Y) (A.fst X Y)) (A.comp (A.inr X Y) (A.snd X Y))) f := by
        rw [A.biprod_id]
    _ = A.add (A.comp (A.inl X Y) (A.comp (A.fst X Y) f))
              (A.comp (A.inr X Y) (A.comp (A.snd X Y) f)) := by
        rw [A.comp_add_left, A.comp_assoc, A.comp_assoc]
    _ = A.add (A.comp (A.inl X Y) (A.zero W X)) (A.comp (A.inr X Y) (A.zero W Y)) := by
        rw [h1, h2]
    _ = A.zero W (A.biprod X Y) := by
        rw [ab_comp_zero_right, ab_comp_zero_right, A.zero_add]

private def factorIdeal {A : AbCat.{u}} (C : A.Obj -> Prop)
    (h0 : C A.zeroObj) (hbip : ∀ {X Y}, C X -> C Y -> C (A.biprod X Y)) : CatIdeal A where
  mem _ _ f := FactorsThrough C f
  zero_mem X Y := ⟨A.zeroObj, A.zero A.zeroObj Y, A.zero X A.zeroObj, h0, (ab_comp_zero_right A _).symm⟩
  add_mem {X Y f g} hf hg := by
    rcases hf with ⟨T1, a1, b1, hT1, rfl⟩
    rcases hg with ⟨T2, a2, b2, hT2, rfl⟩
    refine ⟨A.biprod T1 T2,
            A.add (A.comp a1 (A.fst T1 T2)) (A.comp a2 (A.snd T1 T2)),
            A.add (A.comp (A.inl T1 T2) b1) (A.comp (A.inr T1 T2) b2),
            hbip hT1 hT2, ?_⟩
    rw [A.comp_add_left, A.comp_add_right, A.comp_add_right]
    rw [A.comp_assoc, ← A.comp_assoc (A.fst T1 T2), A.fst_inl, A.id_comp]
    rw [A.comp_assoc, ← A.comp_assoc (A.fst T1 T2), A.fst_inr, ab_comp_zero_left, ab_comp_zero_right, ab_add_zero]
    rw [A.comp_assoc, ← A.comp_assoc (A.snd T1 T2), A.snd_inl, ab_comp_zero_left, ab_comp_zero_right, A.zero_add]
    rw [A.comp_assoc, ← A.comp_assoc (A.snd T1 T2), A.snd_inr, A.id_comp]
  neg_mem {X Y f} hf := by
    rcases hf with ⟨T, a, b, hT, rfl⟩
    exact ⟨T, A.neg a, b, hT, (ab_comp_neg_left A a b).symm⟩
  comp_left g hf := by
    rcases hf with ⟨T, a, b, hT, rfl⟩
    exact ⟨T, A.comp g a, b, hT, (A.comp_assoc g a b).symm⟩
  comp_right f hg := by
    rcases hg with ⟨T, a, b, hT, rfl⟩
    exact ⟨T, a, A.comp b f, hT, A.comp_assoc a b f⟩

private theorem genByObjId_eq_factor {A : AbCat.{u}} (C : A.Obj -> Prop)
    (h0 : C A.zeroObj) (hbip : ∀ {X Y}, C X -> C Y -> C (A.biprod X Y))
    (X Y : A.Obj) (f : A.Hom X Y) :
    (genByObjId C).mem X Y f ↔ FactorsThrough C f := by
  constructor
  · intro hf
    exact hf (factorIdeal C h0 hbip) (fun T hT => ⟨T, A.id T, A.id T, hT, (A.id_comp (A.id T)).symm⟩)
  · rintro ⟨T, a, b, hT, rfl⟩ K hK
    have h1 : K.mem T Y (A.comp a (A.id T)) := K.comp_left a (hK T hT)
    rw [A.comp_id] at h1
    exact K.comp_right b h1

private theorem genByObjId_idempotent {A : AbCat.{u}} (C : A.Obj -> Prop)
    (h0 : C A.zeroObj) (hbip : ∀ {X Y}, C X -> C Y -> C (A.biprod X Y)) :
    IdealEq (idealProd (genByObjId C) (genByObjId C)) (genByObjId C) := by
  intro X Z h
  constructor
  · intro hh
    exact hh (genByObjId C) (fun _ _ _ phi psi hphi _ => (genByObjId C).comp_right psi hphi)
  · intro hh
    rcases (genByObjId_eq_factor C h0 hbip X Z h).mp hh with ⟨T, a, b, hT, rfl⟩
    intro K hK
    have ha : (genByObjId C).mem T Z a :=
      (genByObjId_eq_factor C h0 hbip T Z a).mpr ⟨T, a, A.id T, hT, (A.comp_id a).symm⟩
    have hb : (genByObjId C).mem X T b :=
      (genByObjId_eq_factor C h0 hbip X T b).mpr ⟨T, A.id T, b, hT, (A.id_comp b).symm⟩
    exact hK X T Z a b ha hb

private theorem part2_proof (A : AbCat.{u}) :
    (∀ (P : TorsionPair A),
      IsIdealOrthPair (genByObjId P.F) (genByObjId P.T) ∧
      (∀ X Y (f : A.Hom X Y), (genByObjId P.T).mem X Y f ↔ FactorsThrough P.T f) ∧
      (∀ X Y (f : A.Hom X Y), (genByObjId P.F).mem X Y f ↔ FactorsThrough P.F f) ∧
      IdealEq (idealProd (genByObjId P.T) (genByObjId P.T)) (genByObjId P.T) ∧
      IdealEq (idealProd (genByObjId P.F) (genByObjId P.F)) (genByObjId P.F) ∧
      (∀ X : A.Obj, (genByObjId P.T).mem X X (A.id X) ↔ P.T X) ∧
      (∀ X : A.Obj, (genByObjId P.F).mem X X (A.id X) ↔ P.F X)) ∧
    (∀ (I J : CatIdeal A),
      IsIdealOrthPair I J ->
      ((∃ P : TorsionPair A, IdealEq I (genByObjId P.F) ∧ IdealEq J (genByObjId P.T)) ↔
       (∀ X : A.Obj, ∃ (K Q : A.Obj) (i : A.Hom K X) (q : A.Hom X Q),
         IsShortExact i q ∧ J.mem K K (A.id K) ∧ I.mem Q Q (A.id Q)))) := by
  have hpart2a : ∀ (P : TorsionPair A),
      IsIdealOrthPair (genByObjId P.F) (genByObjId P.T) ∧
      (∀ X Y (f : A.Hom X Y), (genByObjId P.T).mem X Y f ↔ FactorsThrough P.T f) ∧
      (∀ X Y (f : A.Hom X Y), (genByObjId P.F).mem X Y f ↔ FactorsThrough P.F f) ∧
      IdealEq (idealProd (genByObjId P.T) (genByObjId P.T)) (genByObjId P.T) ∧
      IdealEq (idealProd (genByObjId P.F) (genByObjId P.F)) (genByObjId P.F) ∧
      (∀ X : A.Obj, (genByObjId P.T).mem X X (A.id X) ↔ P.T X) ∧
      (∀ X : A.Obj, (genByObjId P.F).mem X X (A.id X) ↔ P.F X) := by
    intro P
    have hTfac := genByObjId_eq_factor P.T (tp_zeroObj_T P) (fun h1 h2 => tp_biprod_T P h1 h2)
    have hFfac := genByObjId_eq_factor P.F (tp_zeroObj_F P) (fun h1 h2 => tp_biprod_F P h1 h2)
    have horth : IsIdealOrthPair (genByObjId P.F) (genByObjId P.T) := by
      refine ⟨?_, ?_, ?_⟩
      · intro X Y Z phi psi hphi hpsi
        rcases (hFfac Y Z phi).mp hphi with ⟨F0, aF, bF, hF0, rfl⟩
        rcases (hTfac X Y psi).mp hpsi with ⟨T0, aT, bT, hT0, rfl⟩
        have hmid : A.comp bF aT = A.zero T0 F0 := P.hom_zero T0 F0 hT0 hF0 _
        rw [A.comp_assoc, ← A.comp_assoc bF aT bT, hmid, ab_comp_zero_left, ab_comp_zero_right]
      · intro J' hJ' X Y f hf
        rcases P.decomp Y with ⟨tY, fY, iY, qY, htY, hfY, _, hker, _⟩
        have hqF : (genByObjId P.F).mem Y fY qY :=
          (hFfac Y fY qY).mpr ⟨fY, A.id fY, qY, hfY, (A.id_comp qY).symm⟩
        have hqf : A.comp qY f = A.zero X fY := hJ' X Y fY qY f hqF hf
        rcases hker X f hqf with ⟨u, hu, _⟩
        exact (hTfac X Y f).mpr ⟨tY, iY, u, htY, hu.symm⟩
      · intro I' hI' Y Z g hg
        rcases P.decomp Y with ⟨tY, fY, iY, qY, htY, hfY, _, _, hcoker⟩
        have hiT : (genByObjId P.T).mem tY Y iY :=
          (hTfac tY Y iY).mpr ⟨tY, iY, A.id tY, htY, (A.comp_id iY).symm⟩
        have hgi : A.comp g iY = A.zero tY Z := hI' tY Y Z g iY hg hiT
        rcases hcoker Z g hgi with ⟨v, hv, _⟩
        exact (hFfac Y Z g).mpr ⟨fY, v, qY, hfY, hv.symm⟩
    refine ⟨horth, hTfac, hFfac,
            genByObjId_idempotent P.T (tp_zeroObj_T P) (fun h1 h2 => tp_biprod_T P h1 h2),
            genByObjId_idempotent P.F (tp_zeroObj_F P) (fun h1 h2 => tp_biprod_F P h1 h2), ?_, ?_⟩
    · intro X
      constructor
      · intro hid
        rcases (hTfac X X (A.id X)).mp hid with ⟨T0, a, b, hT0, heq⟩
        apply P.T_max
        intro Y hY f
        have hfa : A.comp f a = A.zero T0 Y := P.hom_zero T0 Y hT0 hY _
        calc f = A.comp f (A.id X) := (A.comp_id f).symm
          _ = A.comp f (A.comp a b) := by rw [heq]
          _ = A.comp (A.comp f a) b := (A.comp_assoc f a b).symm
          _ = A.zero X Y := by rw [hfa, ab_comp_zero_left]
      · intro hX K hK
        exact hK X hX
    · intro X
      constructor
      · intro hid
        rcases (hFfac X X (A.id X)).mp hid with ⟨F0, a, b, hF0, heq⟩
        apply P.F_max
        intro W hW f
        have hbf : A.comp b f = A.zero W F0 := P.hom_zero W F0 hW hF0 _
        calc f = A.comp (A.id X) f := (A.id_comp f).symm
          _ = A.comp (A.comp a b) f := by rw [heq]
          _ = A.comp a (A.comp b f) := A.comp_assoc a b f
          _ = A.zero W X := by rw [hbf, ab_comp_zero_right]
      · intro hX K hK
        exact hK X hX
  refine ⟨hpart2a, ?_⟩
  intro I J horth
  constructor
  · rintro ⟨P, hIeq, hJeq⟩ X
    rcases P.decomp X with ⟨tX, fX, i, q, htX, hfX, hses⟩
    refine ⟨tX, fX, i, q, hses, ?_, ?_⟩
    · exact (hJeq tX tX (A.id tX)).mpr (fun K hK => hK tX htX)
    · exact (hIeq fX fX (A.id fX)).mpr (fun K hK => hK fX hfX)
  · intro hdecomp
    let P : TorsionPair A := {
      T := fun X => J.mem X X (A.id X)
      F := fun Y => I.mem Y Y (A.id Y)
      hom_zero := fun X Y hX hY f => by
        have h1 : A.comp (A.id Y) (A.comp f (A.id X)) = A.zero X Y :=
          horth.1 X Y Y (A.id Y) (A.comp f (A.id X)) hY (J.comp_left f hX)
        rw [A.id_comp, A.comp_id] at h1
        exact h1
      T_max := fun X hX => by
        rcases hdecomp X with ⟨K, Q, i, q, ⟨_, hker, _⟩, hK, hQ⟩
        have hq0 : q = A.zero X Q := hX Q hQ q
        have hqid : A.comp q (A.id X) = A.zero X Q := by rw [hq0, ab_comp_zero_left]
        rcases hker X (A.id X) hqid with ⟨u, hu, _⟩
        have h1 : J.mem X X (A.comp i (A.comp (A.id K) u)) :=
          J.comp_left i (J.comp_right u hK)
        rw [A.id_comp, hu] at h1
        exact h1
      F_max := fun Y hY => by
        rcases hdecomp Y with ⟨K, Q, i, q, ⟨_, _, hcoker⟩, hK, hQ⟩
        have hi0 : i = A.zero K Y := hY K hK i
        have hiid : A.comp (A.id Y) i = A.zero K Y := by rw [hi0, ab_comp_zero_right]
        rcases hcoker Y (A.id Y) hiid with ⟨v, hv, _⟩
        have h1 : I.mem Y Y (A.comp v (A.comp (A.id Q) q)) :=
          I.comp_left v (I.comp_right q hQ)
        rw [A.id_comp, hv] at h1
        exact h1
      decomp := fun X => by
        rcases hdecomp X with ⟨K, Q, i, q, hses, hK, hQ⟩
        exact ⟨K, Q, i, q, hK, hQ, hses⟩
    }
    have hPorth := (hpart2a P).1
    have hIFsub : IdealSub (genByObjId P.F) I := fun X Y f hf => hf I (fun T hT => hT)
    have hJTsub : IdealSub (genByObjId P.T) J := fun X Y f hf => hf J (fun T hT => hT)
    have hIsubF : IdealSub I (genByObjId P.F) :=
      hPorth.2.2 I (fun X Y Z phi psi hphi hpsi => horth.1 X Y Z phi psi hphi (hJTsub X Y psi hpsi))
    have hJsubT : IdealSub J (genByObjId P.T) :=
      hPorth.2.1 J (fun X Y Z phi psi hphi hpsi => horth.1 X Y Z phi psi (hIFsub Y Z phi hphi) hpsi)
    exact ⟨P, fun X Y f => ⟨hIsubF X Y f, hIFsub X Y f⟩, fun X Y f => ⟨hJsubT X Y f, hJTsub X Y f⟩⟩

/-! ## Section 3: Module Categories Mod(R), r-Annihilation Ideal Pairs, and Separation -/

private theorem rm_add_zero {R : CommRingData} (M : RMod R) (x : M.carrier) :
    M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

private theorem rm_add_right_neg {R : CommRingData} (M : RMod R) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

private theorem rm_add_left_cancel {R : CommRingData} (M : RMod R) {x y z : M.carrier}
    (h : M.add x y = M.add x z) : y = z := by
  have h1 := congrArg (M.add (M.neg x)) h
  rw [← M.add_assoc, ← M.add_assoc, M.add_left_neg, M.zero_add, M.zero_add] at h1
  exact h1

private theorem rm_neg_zero {R : CommRingData} (M : RMod R) :
    M.neg M.zero = M.zero := by
  have h := M.add_left_neg M.zero
  rw [rm_add_zero] at h
  exact h

private theorem rm_neg_add {R : CommRingData} (M : RMod R) (x y : M.carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply rm_add_left_cancel M (x := M.add x y)
  rw [rm_add_right_neg]
  calc M.zero = M.add M.zero M.zero := (M.zero_add M.zero).symm
    _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by rw [rm_add_right_neg, rm_add_right_neg]
    _ = M.add x (M.add (M.neg x) (M.add y (M.neg y))) := M.add_assoc _ _ _
    _ = M.add x (M.add y (M.add (M.neg x) (M.neg y))) := by
        rw [← M.add_assoc (M.neg x) y, M.add_comm (M.neg x) y, M.add_assoc y (M.neg x)]
    _ = M.add (M.add x y) (M.add (M.neg x) (M.neg y)) := (M.add_assoc _ _ _).symm

private theorem rm_neg_neg {R : CommRingData} (M : RMod R) (x : M.carrier) :
    M.neg (M.neg x) = x := by
  apply rm_add_left_cancel M (x := M.neg x)
  rw [rm_add_right_neg, M.add_left_neg]

private theorem rm_sub_eq_zero {R : CommRingData} (M : RMod R) {x y : M.carrier}
    (h : M.add x (M.neg y) = M.zero) : x = y := by
  have h1 := congrArg (fun t => M.add t y) h
  rw [M.add_assoc, M.add_left_neg, rm_add_zero, M.zero_add] at h1
  exact h1

private theorem rm_smul_zero {R : CommRingData} (M : RMod R) (r : R.α) :
    M.smul r M.zero = M.zero := by
  have h := M.smul_add r M.zero M.zero
  rw [M.zero_add] at h
  have h' : M.add (M.smul r M.zero) M.zero = M.add (M.smul r M.zero) (M.smul r M.zero) := by
    rw [rm_add_zero]; exact h
  exact (rm_add_left_cancel M h').symm

private theorem rm_zero_smul {R : CommRingData} (M : RMod R) (x : M.carrier) :
    M.smul R.zero x = M.zero := by
  have h := M.add_smul R.zero R.zero x
  rw [R.zero_add] at h
  have h' : M.add (M.smul R.zero x) M.zero = M.add (M.smul R.zero x) (M.smul R.zero x) := by
    rw [rm_add_zero]; exact h
  exact (rm_add_left_cancel M h').symm

private theorem rm_smul_neg {R : CommRingData} (M : RMod R) (r : R.α) (x : M.carrier) :
    M.smul r (M.neg x) = M.neg (M.smul r x) := by
  apply rm_add_left_cancel M (x := M.smul r x)
  rw [← M.smul_add, rm_add_right_neg, rm_smul_zero, rm_add_right_neg]

private theorem rm_neg_smul {R : CommRingData} (M : RMod R) (r : R.α) (x : M.carrier) :
    M.smul (R.neg r) x = M.neg (M.smul r x) := by
  apply rm_add_left_cancel M (x := M.smul r x)
  rw [← M.add_smul, R.add_comm, R.add_left_neg, rm_zero_smul, rm_add_right_neg]

private theorem rm_hom_ext {R : CommRingData} {M N : RMod R} {f g : RModHom M N}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; simp only [RModHom.mk.injEq]; exact funext h

private theorem rm_hom_map_zero {R : CommRingData} {M N : RMod R} (f : RModHom M N) :
    f.toFun M.zero = N.zero := by
  have h := f.map_add M.zero M.zero
  rw [M.zero_add] at h
  have h' : N.add (f.toFun M.zero) N.zero = N.add (f.toFun M.zero) (f.toFun M.zero) := by
    rw [rm_add_zero]; exact h
  exact (rm_add_left_cancel N h').symm

private theorem rm_hom_map_neg {R : CommRingData} {M N : RMod R} (f : RModHom M N) (x : M.carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply rm_add_left_cancel N (x := f.toFun x)
  rw [← f.map_add, rm_add_right_neg, rm_hom_map_zero, rm_add_right_neg]

private def zeroRMod (R : CommRingData) : RMod R where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl
  mul_smul _ _ _ := rfl
  one_smul _ := rfl

private def biprodRMod {R : CommRingData} (M N : RMod R) : RMod R where
  carrier := M.carrier × N.carrier
  zero := (M.zero, N.zero)
  add p q := (M.add p.1 q.1, N.add p.2 q.2)
  neg p := (M.neg p.1, N.neg p.2)
  smul r p := (M.smul r p.1, N.smul r p.2)
  add_assoc p q s := Prod.ext (M.add_assoc p.1 q.1 s.1) (N.add_assoc p.2 q.2 s.2)
  zero_add p := Prod.ext (M.zero_add p.1) (N.zero_add p.2)
  add_comm p q := Prod.ext (M.add_comm p.1 q.1) (N.add_comm p.2 q.2)
  add_left_neg p := Prod.ext (M.add_left_neg p.1) (N.add_left_neg p.2)
  smul_add r p q := Prod.ext (M.smul_add r p.1 q.1) (N.smul_add r p.2 q.2)
  add_smul r s p := Prod.ext (M.add_smul r s p.1) (N.add_smul r s p.2)
  mul_smul r s p := Prod.ext (M.mul_smul r s p.1) (N.mul_smul r s p.2)
  one_smul p := Prod.ext (M.one_smul p.1) (N.one_smul p.2)

private def kerRMod {R : CommRingData} {M N : RMod R} (f : RModHom M N) : RMod R where
  carrier := {x : M.carrier // f.toFun x = N.zero}
  zero := ⟨M.zero, rm_hom_map_zero f⟩
  add a b := ⟨M.add a.1 b.1, by rw [f.map_add, a.2, b.2, N.zero_add]⟩
  neg a := ⟨M.neg a.1, by rw [rm_hom_map_neg, a.2, rm_neg_zero]⟩
  smul r a := ⟨M.smul r a.1, by rw [f.map_smul, a.2, rm_smul_zero]⟩
  add_assoc a b c := Subtype.ext (M.add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (M.zero_add a.1)
  add_comm a b := Subtype.ext (M.add_comm a.1 b.1)
  add_left_neg a := Subtype.ext (M.add_left_neg a.1)
  smul_add r a b := Subtype.ext (M.smul_add r a.1 b.1)
  add_smul r s a := Subtype.ext (M.add_smul r s a.1)
  mul_smul r s a := Subtype.ext (M.mul_smul r s a.1)
  one_smul a := Subtype.ext (M.one_smul a.1)

private def cokerRel {R : CommRingData} {M N : RMod R} (f : RModHom M N)
    (y1 y2 : N.carrier) : Prop :=
  ∃ x : M.carrier, f.toFun x = N.add y1 (N.neg y2)

private theorem cokerRel_refl {R : CommRingData} {M N : RMod R} (f : RModHom M N) (y : N.carrier) :
    cokerRel f y y :=
  ⟨M.zero, by rw [rm_hom_map_zero, rm_add_right_neg]⟩

private theorem cokerRel_symm {R : CommRingData} {M N : RMod R} (f : RModHom M N)
    {y1 y2 : N.carrier} (h : cokerRel f y1 y2) : cokerRel f y2 y1 := by
  rcases h with ⟨x, hx⟩
  refine ⟨M.neg x, ?_⟩
  rw [rm_hom_map_neg, hx, rm_neg_add, rm_neg_neg, N.add_comm]

private theorem cokerRel_trans {R : CommRingData} {M N : RMod R} (f : RModHom M N)
    {y1 y2 y3 : N.carrier} (h1 : cokerRel f y1 y2) (h2 : cokerRel f y2 y3) :
    cokerRel f y1 y3 := by
  rcases h1 with ⟨x1, hx1⟩
  rcases h2 with ⟨x2, hx2⟩
  refine ⟨M.add x1 x2, ?_⟩
  rw [f.map_add, hx1, hx2, N.add_assoc, ← N.add_assoc (N.neg y2) y2, N.add_left_neg, N.zero_add]

private def cokerSetoid {R : CommRingData} {M N : RMod R} (f : RModHom M N) : Setoid N.carrier where
  r := cokerRel f
  iseqv := ⟨cokerRel_refl f, cokerRel_symm f, cokerRel_trans f⟩

private theorem cokerRel_of_quot_eq {R : CommRingData} {M N : RMod R} (f : RModHom M N)
    {y1 y2 : N.carrier} (h : Quot.mk (cokerRel f) y1 = Quot.mk (cokerRel f) y2) :
    cokerRel f y1 y2 :=
  @Quotient.exact N.carrier (cokerSetoid f) y1 y2 h

private theorem cokerRel_add {R : CommRingData} {M N : RMod R} (f : RModHom M N)
    {a1 a2 b1 b2 : N.carrier} (ha : cokerRel f a1 a2) (hb : cokerRel f b1 b2) :
    cokerRel f (N.add a1 b1) (N.add a2 b2) := by
  rcases ha with ⟨xa, hxa⟩
  rcases hb with ⟨xb, hxb⟩
  refine ⟨M.add xa xb, ?_⟩
  rw [f.map_add, hxa, hxb, rm_neg_add]
  calc N.add (N.add a1 (N.neg a2)) (N.add b1 (N.neg b2))
      = N.add a1 (N.add (N.neg a2) (N.add b1 (N.neg b2))) := N.add_assoc _ _ _
    _ = N.add a1 (N.add b1 (N.add (N.neg a2) (N.neg b2))) := by
        rw [← N.add_assoc (N.neg a2) b1, N.add_comm (N.neg a2) b1, N.add_assoc b1 (N.neg a2)]
    _ = N.add (N.add a1 b1) (N.add (N.neg a2) (N.neg b2)) := (N.add_assoc _ _ _).symm

private def cokerAdd {R : CommRingData} {M N : RMod R} (f : RModHom M N) :
    Quot (cokerRel f) -> Quot (cokerRel f) -> Quot (cokerRel f) :=
  @Quotient.lift₂ N.carrier N.carrier (Quot (cokerRel f)) (cokerSetoid f) (cokerSetoid f)
    (fun y1 y2 => Quot.mk (cokerRel f) (N.add y1 y2))
    (fun _ _ _ _ h1 h2 => Quot.sound (cokerRel_add f h1 h2))

private def cokerRMod {R : CommRingData} {M N : RMod R} (f : RModHom M N) : RMod R where
  carrier := Quot (cokerRel f)
  zero := Quot.mk (cokerRel f) N.zero
  add := cokerAdd f
  neg := Quot.lift (fun y => Quot.mk (cokerRel f) (N.neg y)) (fun y1 y2 h => by
    rcases h with ⟨x, hx⟩
    apply Quot.sound
    refine ⟨M.neg x, ?_⟩
    rw [rm_hom_map_neg, hx, rm_neg_add])
  smul r := Quot.lift (fun y => Quot.mk (cokerRel f) (N.smul r y)) (fun y1 y2 h => by
    rcases h with ⟨x, hx⟩
    apply Quot.sound
    refine ⟨M.smul r x, ?_⟩
    rw [f.map_smul, hx, N.smul_add, rm_smul_neg])
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y =>
        induction c using Quot.ind with
        | _ z => exact congrArg (Quot.mk (cokerRel f)) (N.add_assoc x y z)
  zero_add a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (cokerRel f)) (N.zero_add x)
  add_comm a b := by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact congrArg (Quot.mk (cokerRel f)) (N.add_comm x y)
  add_left_neg a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (cokerRel f)) (N.add_left_neg x)
  smul_add r a b := by
    induction a using Quot.ind with
    | _ x =>
      induction b using Quot.ind with
      | _ y => exact congrArg (Quot.mk (cokerRel f)) (N.smul_add r x y)
  add_smul r s a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (cokerRel f)) (N.add_smul r s x)
  mul_smul r s a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (cokerRel f)) (N.mul_smul r s x)
  one_smul a := by
    induction a using Quot.ind with
    | _ x => exact congrArg (Quot.mk (cokerRel f)) (N.one_smul x)

private abbrev modCat (R : CommRingData) : AbCat.{0} where
  Obj := RMod R
  Hom M N := RModHom M N
  zero M N := {
    toFun := fun _ => N.zero
    map_add := fun _ _ => (N.zero_add N.zero).symm
    map_smul := fun r _ => (rm_smul_zero N r).symm
  }
  add {M N} f g := {
    toFun := fun x => N.add (f.toFun x) (g.toFun x)
    map_add := fun x y => by
      rw [f.map_add, g.map_add]
      calc N.add (N.add (f.toFun x) (f.toFun y)) (N.add (g.toFun x) (g.toFun y))
          = N.add (f.toFun x) (N.add (f.toFun y) (N.add (g.toFun x) (g.toFun y))) := N.add_assoc _ _ _
        _ = N.add (f.toFun x) (N.add (g.toFun x) (N.add (f.toFun y) (g.toFun y))) := by
            rw [← N.add_assoc (f.toFun y) (g.toFun x), N.add_comm (f.toFun y) (g.toFun x), N.add_assoc (g.toFun x)]
        _ = N.add (N.add (f.toFun x) (g.toFun x)) (N.add (f.toFun y) (g.toFun y)) := (N.add_assoc _ _ _).symm
    map_smul := fun r x => by rw [f.map_smul, g.map_smul, N.smul_add]
  }
  neg {M N} f := {
    toFun := fun x => N.neg (f.toFun x)
    map_add := fun x y => by rw [f.map_add, rm_neg_add]
    map_smul := fun r x => by rw [f.map_smul, rm_smul_neg]
  }
  add_assoc f g h := rm_hom_ext (fun x => _root_.OMA.S_mo_450027.RMod.add_assoc _ _ _ _)
  zero_add f := rm_hom_ext (fun x => _root_.OMA.S_mo_450027.RMod.zero_add _ _)
  add_comm f g := rm_hom_ext (fun x => _root_.OMA.S_mo_450027.RMod.add_comm _ _ _)
  add_left_neg f := rm_hom_ext (fun x => _root_.OMA.S_mo_450027.RMod.add_left_neg _ _)
  id M := { toFun := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  comp g f := {
    toFun := fun x => g.toFun (f.toFun x)
    map_add := fun x y => by rw [f.map_add, g.map_add]
    map_smul := fun r x => by rw [f.map_smul, g.map_smul]
  }
  id_comp f := rm_hom_ext (fun _ => rfl)
  comp_id f := rm_hom_ext (fun _ => rfl)
  comp_assoc _ _ _ := rm_hom_ext (fun _ => rfl)
  comp_add_left _ _ _ := rm_hom_ext (fun _ => rfl)
  comp_add_right g f1 f2 := rm_hom_ext (fun x => g.map_add (f1.toFun x) (f2.toFun x))
  zeroObj := zeroRMod R
  hom_zeroObj_unique _ := rm_hom_ext (fun _ => rfl)
  zeroObj_hom_unique f := rm_hom_ext (fun x => by
    have hx : x = (zeroRMod R).zero := rfl
    rw [hx, rm_hom_map_zero])
  biprod M N := biprodRMod M N
  inl M N := {
    toFun := fun x => (x, N.zero)
    map_add := fun _ _ => Prod.ext rfl (N.zero_add N.zero).symm
    map_smul := fun r _ => Prod.ext rfl (rm_smul_zero N r).symm
  }
  inr M N := {
    toFun := fun y => (M.zero, y)
    map_add := fun _ _ => Prod.ext (M.zero_add M.zero).symm rfl
    map_smul := fun r _ => Prod.ext (rm_smul_zero M r).symm rfl
  }
  fst M N := { toFun := Prod.fst, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  snd M N := { toFun := Prod.snd, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  fst_inl _ _ := rm_hom_ext (fun _ => rfl)
  snd_inr _ _ := rm_hom_ext (fun _ => rfl)
  fst_inr _ _ := rm_hom_ext (fun _ => rfl)
  snd_inl _ _ := rm_hom_ext (fun _ => rfl)
  biprod_id M N := rm_hom_ext (fun p => Prod.ext (rm_add_zero M p.1) (N.zero_add p.2))
  kerObj f := kerRMod f
  kerIncl _ := { toFun := Subtype.val, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  ker_comp _ := rm_hom_ext (fun a => a.2)
  kerLift f g hg := {
    toFun := fun w => ⟨g.toFun w, congrArg (fun h => h.toFun w) hg⟩
    map_add := fun x y => Subtype.ext (g.map_add x y)
    map_smul := fun r x => Subtype.ext (g.map_smul r x)
  }
  kerLift_spec _ _ _ := rm_hom_ext (fun _ => rfl)
  kerLift_uniq _ _ _ h := rm_hom_ext (fun w => Subtype.ext (congrArg (fun k => k.toFun w) h))
  cokerObj f := cokerRMod f
  cokerProj f := {
    toFun := Quot.mk (cokerRel f)
    map_add := fun _ _ => rfl
    map_smul := fun _ _ => rfl
  }
  coker_comp {M N} f := rm_hom_ext (fun x => Quot.sound ⟨x, by rw [rm_neg_zero, rm_add_zero]⟩)
  cokerDesc {M N W} f g hg := {
    toFun := Quot.lift g.toFun (fun y1 y2 hr => by
      rcases hr with ⟨x, hx⟩
      have hfx : g.toFun (f.toFun x) = W.zero := congrArg (fun h => h.toFun x) hg
      rw [hx, g.map_add, rm_hom_map_neg] at hfx
      exact rm_sub_eq_zero W hfx)
    map_add := fun a b => by
      induction a using Quot.ind with
      | _ y1 =>
        induction b using Quot.ind with
        | _ y2 => exact g.map_add y1 y2
    map_smul := fun r a => by
      induction a using Quot.ind with
      | _ y => exact g.map_smul r y
  }
  cokerDesc_spec _ _ _ := rm_hom_ext (fun _ => rfl)
  cokerDesc_uniq _ _ _ h := rm_hom_ext (fun q => by
    induction q using Quot.ind with
    | _ y => exact congrArg (fun k => k.toFun y) h)
  coim_to_im_iso {M N} f := by
    let ki : RModHom (kerRMod f) M := { toFun := Subtype.val, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    let cp : RModHom N (cokerRMod f) := { toFun := Quot.mk (cokerRel f), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    have hker_eq : ∀ {x1 x2 : M.carrier}, f.toFun x1 = f.toFun x2 ->
        Quot.mk (cokerRel ki) x1 = Quot.mk (cokerRel ki) x2 := by
      intro x1 x2 hfeq
      apply Quot.sound
      refine ⟨⟨M.add x1 (M.neg x2), ?_⟩, rfl⟩
      rw [f.map_add, rm_hom_map_neg, hfeq, rm_add_right_neg]
    have him_ex : ∀ (y : (kerRMod cp).carrier), ∃ x : M.carrier, f.toFun x = y.1 := by
      intro y
      have hr := cokerRel_of_quot_eq f y.2
      rcases hr with ⟨x, hx⟩
      rw [rm_neg_zero, rm_add_zero] at hx
      exact ⟨x, hx⟩
    let phi : RModHom (cokerRMod ki) (kerRMod cp) := {
      toFun := Quot.lift
        (fun x => ⟨f.toFun x, Quot.sound ⟨x, by rw [rm_neg_zero, rm_add_zero]⟩⟩)
        (fun x1 x2 hr => by
          rcases hr with ⟨⟨k, hk⟩, hkeq⟩
          apply Subtype.ext
          dsimp only
          have h1 : f.toFun (M.add x1 (M.neg x2)) = N.zero := by rw [← hkeq]; exact hk
          rw [f.map_add, rm_hom_map_neg] at h1
          exact rm_sub_eq_zero N h1)
      map_add := fun a b => by
        induction a using Quot.ind with
        | _ x1 =>
          induction b using Quot.ind with
          | _ x2 => exact Subtype.ext (f.map_add x1 x2)
      map_smul := fun r a => by
        induction a using Quot.ind with
        | _ x => exact Subtype.ext (f.map_smul r x)
    }
    let psi : RModHom (kerRMod cp) (cokerRMod ki) := {
      toFun := fun y => Quot.mk (cokerRel ki) (Classical.choose (him_ex y))
      map_add := fun y1 y2 => by
        apply hker_eq
        rw [Classical.choose_spec (him_ex ((kerRMod cp).add y1 y2)),
            f.map_add, Classical.choose_spec (him_ex y1), Classical.choose_spec (him_ex y2)]
        rfl
      map_smul := fun r y => by
        apply hker_eq
        rw [Classical.choose_spec (him_ex ((kerRMod cp).smul r y)),
            f.map_smul, Classical.choose_spec (him_ex y)]
        rfl
    }
    refine ⟨phi, psi, rm_hom_ext (fun _ => rfl), ?_, ?_⟩
    · apply rm_hom_ext; intro q
      induction q using Quot.ind with
      | _ x => exact hker_eq (Classical.choose_spec (him_ex (phi.toFun (Quot.mk (cokerRel ki) x))))
    · apply rm_hom_ext; intro y
      exact Subtype.ext (Classical.choose_spec (him_ex y))

private def isoModCat (R : CommRingData) : IsModCat R (modCat R) where
  objEquiv := Equiv.refl (RMod R)
  homEquiv M N := Equiv.refl (RModHom M N)
  map_comp _ _ _ := rfl
  map_id _ _ := rfl
  map_zero _ _ _ := rfl
  map_add _ _ _ := rfl

private def mulByR (R : CommRingData) (r : R.α) (M : RMod R) : RModHom M M where
  toFun x := M.smul r x
  map_add x y := M.smul_add r x y
  map_smul s x := by rw [← M.mul_smul, R.mul_comm r s, M.mul_smul]

private def regMod (R : CommRingData) : RMod R where
  carrier := R.α
  zero := R.zero
  add := R.add
  neg := R.neg
  smul := R.mul
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_comm := R.add_comm
  add_left_neg := R.add_left_neg
  smul_add := R.left_distrib
  add_smul r s x := by rw [R.mul_comm, R.left_distrib, R.mul_comm x r, R.mul_comm x s]
  mul_smul := R.mul_assoc
  one_smul := R.one_mul

private def annKerIdeal (R : CommRingData) (r : R.α) : CatIdeal (modCat R) where
  mem M N g := ∀ x : M.carrier, M.smul r x = M.zero -> g.toFun x = N.zero
  zero_mem _ _ _ _ := rfl
  add_mem {M N} {f g} hf hg x hx := by
    change N.add (f.toFun x) (g.toFun x) = N.zero
    rw [hf x hx, hg x hx, N.zero_add]
  neg_mem {M N} {f} hf x hx := by
    change N.neg (f.toFun x) = N.zero
    rw [hf x hx, rm_neg_zero]
  comp_left {M N P} {f} g hf x hx := by
    change g.toFun (f.toFun x) = P.zero
    rw [hf x hx, rm_hom_map_zero]
  comp_right {L M N} {g} f hg x hx := by
    change g.toFun (f.toFun x) = N.zero
    apply hg (f.toFun x)
    rw [← f.map_smul, hx, rm_hom_map_zero]

private def annImIdeal (R : CommRingData) (r : R.α) : CatIdeal (modCat R) where
  mem M N f := ∀ x : M.carrier, N.smul r (f.toFun x) = N.zero
  zero_mem _ N _ := rm_smul_zero N r
  add_mem {M N} {f g} hf hg x := by
    change N.smul r (N.add (f.toFun x) (g.toFun x)) = N.zero
    rw [N.smul_add, hf x, hg x, N.zero_add]
  neg_mem {M N} {f} hf x := by
    change N.smul r (N.neg (f.toFun x)) = N.zero
    rw [rm_smul_neg, hf x, rm_neg_zero]
  comp_left {M N P} {f} g hf x := by
    change P.smul r (g.toFun (f.toFun x)) = P.zero
    rw [← g.map_smul, hf x, rm_hom_map_zero]
  comp_right {L M N} {g} f hg x := hg (f.toFun x)

private theorem annPair_orth (R : CommRingData) (r : R.α) :
    IsIdealOrthPair (annKerIdeal R r) (annImIdeal R r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z phi psi hphi hpsi
    apply rm_hom_ext; intro x
    exact hphi (psi.toFun x) (hpsi x)
  · intro J' hJ' X Y f hf x
    have hmu : (annKerIdeal R r).mem Y Y (mulByR R r Y) := fun y hy => hy
    have hcomp := hJ' X Y Y (mulByR R r Y) f hmu hf
    exact congrArg (fun h => h.toFun x) hcomp
  · intro I' hI' Y Z g hg y hy
    let K := kerRMod (mulByR R r Y)
    let incl : RModHom K Y := { toFun := Subtype.val, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    have hincl : (annImIdeal R r).mem K Y incl := fun a => a.2
    have hcomp := hI' K Y Z g incl hg hincl
    exact congrArg (fun h => h.toFun ⟨y, hy⟩) hcomp

-- Concrete ring witness: Z/4Z with r = 2
private def ZMod4Ring : CommRingData where
  α := Fin 4
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % 4, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(4 - a.val) % 4, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 4, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp only
    omega
  zero_add a := by
    apply Fin.ext; dsimp only
    rw [Nat.zero_add]
    exact Nat.mod_eq_of_lt a.isLt
  add_comm a b := by
    apply Fin.ext; dsimp only
    rw [Nat.add_comm]
  add_left_neg a := by
    apply Fin.ext; dsimp only
    have := a.isLt
    omega
  mul_assoc a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul a := by
    apply Fin.ext; dsimp only
    rw [Nat.one_mul]; exact Nat.mod_eq_of_lt a.isLt
  mul_comm a b := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_comm]
  left_distrib a b c := by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, ← Nat.add_mod, Nat.mul_add]

/-! ## Section 4: Part 4 (Classical Torsion Pair in Ab = Mod(Z)) and Main Theorem -/

private def abTor (M : RMod ZRing) : Prop :=
  ∀ x : M.carrier, ∃ n : Nat, 0 < n ∧ M.smul (Int.ofNat n) x = M.zero

private def abTF (M : RMod ZRing) : Prop :=
  ∀ (x : M.carrier) (n : Nat), 0 < n -> M.smul (Int.ofNat n) x = M.zero -> x = M.zero

private def zNat (n : Nat) : ZRing.α := Int.ofNat n

private def torSubMod (M : RMod ZRing) : RMod ZRing where
  carrier := {x : M.carrier // ∃ n : Nat, 0 < n ∧ M.smul (zNat n) x = M.zero}
  zero := ⟨M.zero, 1, Nat.zero_lt_one, rm_smul_zero M ZRing.one⟩
  add a b := ⟨M.add a.1 b.1, by
    rcases a.2 with ⟨na, hna, ha⟩
    rcases b.2 with ⟨nb, hnb, hb⟩
    refine ⟨na * nb, Nat.mul_pos hna hnb, ?_⟩
    rw [M.smul_add]
    have h1 : M.smul (zNat (na * nb)) a.1 = M.zero := by
      have hm : zNat (na * nb) = ZRing.mul (zNat nb) (zNat na) := by
        change Int.ofNat (na * nb) = Int.ofNat nb * Int.ofNat na
        rw [Nat.mul_comm]; rfl
      rw [hm, M.mul_smul, ha, rm_smul_zero]
    have h2 : M.smul (zNat (na * nb)) b.1 = M.zero := by
      have hm : zNat (na * nb) = ZRing.mul (zNat na) (zNat nb) := by
        rfl
      rw [hm, M.mul_smul, hb, rm_smul_zero]
    rw [h1, h2, M.zero_add]⟩
  neg a := ⟨M.neg a.1, by
    rcases a.2 with ⟨n, hn, ha⟩
    exact ⟨n, hn, by rw [rm_smul_neg, ha, rm_neg_zero]⟩⟩
  smul r a := ⟨M.smul r a.1, by
    rcases a.2 with ⟨n, hn, ha⟩
    refine ⟨n, hn, ?_⟩
    rw [← M.mul_smul, ZRing.mul_comm, M.mul_smul, ha, rm_smul_zero]⟩
  add_assoc a b c := Subtype.ext (M.add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (M.zero_add a.1)
  add_comm a b := Subtype.ext (M.add_comm a.1 b.1)
  add_left_neg a := Subtype.ext (M.add_left_neg a.1)
  smul_add r a b := Subtype.ext (M.smul_add r a.1 b.1)
  add_smul r s a := Subtype.ext (M.add_smul r s a.1)
  mul_smul r s a := Subtype.ext (M.mul_smul r s a.1)
  one_smul a := Subtype.ext (M.one_smul a.1)

private def torIncl (M : RMod ZRing) : RModHom (torSubMod M) M where
  toFun := Subtype.val
  map_add _ _ := rfl
  map_smul _ _ := rfl

private def abTorsionPair : TorsionPair (modCat ZRing) where
  T := abTor
  F := abTF
  hom_zero M N hM hN f := by
    apply rm_hom_ext; intro x
    rcases hM x with ⟨n, hn, hnx⟩
    apply hN (f.toFun x) n hn
    change N.smul (zNat n) (f.toFun x) = N.zero
    have hnx' : M.smul (zNat n) x = M.zero := hnx
    rw [← f.map_smul, hnx', rm_hom_map_zero]
  T_max M hM := by
    let Q := cokerRMod (torIncl M)
    let q : RModHom M Q := { toFun := Quot.mk (cokerRel (torIncl M)), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    have hQ : abTF Q := by
      intro y n hn hny
      induction y using Quot.ind with
      | _ x =>
        have hrel := cokerRel_of_quot_eq (torIncl M) hny
        rcases hrel with ⟨⟨t, m, hm, hmt⟩, hteq⟩
        rw [rm_neg_zero, rm_add_zero] at hteq
        have hmn : 0 < m * n := Nat.mul_pos hm hn
        have hx0 : M.smul (zNat (m * n)) x = M.zero := by
          have hmul : zNat (m * n) = ZRing.mul (zNat m) (zNat n) := rfl
          rw [hmul, M.mul_smul]
          exact hteq ▸ hmt
        exact Quot.sound ⟨⟨x, m * n, hmn, hx0⟩, by rw [rm_neg_zero, rm_add_zero]; rfl⟩
    have hq0 : q = (modCat ZRing).zero M Q := hM Q hQ q
    intro x
    have hqx : Quot.mk (cokerRel (torIncl M)) x = Quot.mk (cokerRel (torIncl M)) M.zero :=
      congrArg (fun h => h.toFun x) hq0
    rcases cokerRel_of_quot_eq (torIncl M) hqx with ⟨⟨t, ht⟩, hteq⟩
    rw [rm_neg_zero, rm_add_zero] at hteq
    dsimp only [torIncl] at hteq
    rw [← hteq]
    exact ht
  F_max N hN := by
    have hT : abTor (torSubMod N) := fun a => by
      rcases a.2 with ⟨n, hn, ha⟩
      exact ⟨n, hn, Subtype.ext ha⟩
    have hi0 : torIncl N = (modCat ZRing).zero (torSubMod N) N := hN (torSubMod N) hT (torIncl N)
    intro x n hn hnx
    exact congrArg (fun h => h.toFun ⟨x, n, hn, hnx⟩) hi0
  decomp M := by
    let K := torSubMod M
    let i := torIncl M
    let Q := cokerRMod i
    let q : RModHom M Q := { toFun := Quot.mk (cokerRel i), map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
    have hK : abTor K := fun a => by
      rcases a.2 with ⟨n, hn, ha⟩
      exact ⟨n, hn, Subtype.ext ha⟩
    have hQ : abTF Q := by
      intro y n hn hny
      induction y using Quot.ind with
      | _ x =>
        have hrel := cokerRel_of_quot_eq i hny
        rcases hrel with ⟨⟨t, m, hm, hmt⟩, hteq⟩
        rw [rm_neg_zero, rm_add_zero] at hteq
        have hmn : 0 < m * n := Nat.mul_pos hm hn
        have hx0 : M.smul (zNat (m * n)) x = M.zero := by
          have hmul : zNat (m * n) = ZRing.mul (zNat m) (zNat n) := rfl
          rw [hmul, M.mul_smul]
          exact hteq ▸ hmt
        exact Quot.sound ⟨⟨x, m * n, hmn, hx0⟩, by rw [rm_neg_zero, rm_add_zero]; rfl⟩
    refine ⟨K, Q, i, q, hK, hQ, ?_, ?_, ?_⟩
    · exact rm_hom_ext (fun a => Quot.sound ⟨a, by rw [rm_neg_zero, rm_add_zero]⟩)
    · intro W g hg
      have hgw : ∀ w : W.carrier, ∃ n : Nat, 0 < n ∧ M.smul (Int.ofNat n) (g.toFun w) = M.zero := by
        intro w
        have hrel := cokerRel_of_quot_eq i (congrArg (fun h => h.toFun w) hg)
        rcases hrel with ⟨⟨t, ht⟩, hteq⟩
        rw [rm_neg_zero, rm_add_zero] at hteq
        dsimp only [i, torIncl] at hteq
        rw [← hteq]; exact ht
      let u : RModHom W K := {
        toFun := fun w => ⟨g.toFun w, hgw w⟩
        map_add := fun x y => Subtype.ext (g.map_add x y)
        map_smul := fun r x => Subtype.ext (g.map_smul r x)
      }
      exact ⟨u, rm_hom_ext (fun _ => rfl), fun u' hu' => rm_hom_ext (fun w => Subtype.ext (congrArg (fun h => h.toFun w) hu'))⟩
    · intro W g hg
      let v : RModHom Q W := {
        toFun := Quot.lift g.toFun (fun y1 y2 hr => by
          rcases hr with ⟨a, ha⟩
          have hga : g.toFun (i.toFun a) = W.zero := congrArg (fun h => h.toFun a) hg
          rw [ha, g.map_add, rm_hom_map_neg] at hga
          exact rm_sub_eq_zero W hga)
        map_add := fun a b => by
          induction a using Quot.ind with
          | _ y1 =>
            induction b using Quot.ind with
            | _ y2 => exact g.map_add y1 y2
        map_smul := fun r a => by
          induction a using Quot.ind with
          | _ y => exact g.map_smul r y
      }
      exact ⟨v, rm_hom_ext (fun _ => rfl), fun v' hv' => rm_hom_ext (fun q0 => by
        induction q0 using Quot.ind with
        | _ y => exact congrArg (fun h => h.toFun y) hv')⟩

private def intMod2 (k : Int) : Fin 2 :=
  ⟨(k % 2).toNat, by omega⟩

private theorem intMod2_add (x y : Int) :
    (intMod2 (x + y)).val = ((intMod2 x).val + (intMod2 y).val) % 2 := by
  dsimp only [intMod2]; omega

private theorem intMod2_mul (r x : Int) :
    (intMod2 (r * x)).val = (intMod2 (r * Int.ofNat (intMod2 x).val)).val := by
  dsimp only [intMod2]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hx with hx0 | hx1
  · have h2 : (r * x) % 2 = 0 := by rw [Int.mul_emod, hx0, Int.mul_zero]; rfl
    have h3 : (x % 2).toNat = 0 := by omega
    rw [h2, h3]
    change (0 : Int).toNat = (r * 0 % 2).toNat
    rw [Int.mul_zero]; rfl
  · have h2 : (r * x) % 2 = r % 2 := by rw [Int.mul_emod, hx1, Int.mul_one, Int.emod_emod]
    have h3 : (x % 2).toNat = 1 := by omega
    rw [h2, h3]
    change (r % 2).toNat = (r * 1 % 2).toNat
    rw [Int.mul_one]

private def ZMod2Mod : RMod ZRing where
  carrier := Fin 2
  zero := ⟨0, by omega⟩
  add a b := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by omega)⟩
  neg a := a
  smul r a := intMod2 (ZRing.mul r (zNat a.val))
  add_assoc a b c := by apply Fin.ext; dsimp only; omega
  zero_add a := by apply Fin.ext; dsimp only; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt a.isLt
  add_comm a b := by apply Fin.ext; dsimp only; rw [Nat.add_comm]
  add_left_neg a := by apply Fin.ext; dsimp only; omega
  smul_add r a b := by
    let r' : Int := r
    apply Fin.ext; dsimp only [intMod2]
    match a, b with
    | ⟨0, _⟩, ⟨0, _⟩ => change (r' * 0 % 2).toNat = ((r' * 0 % 2).toNat + (r' * 0 % 2).toNat) % 2; simp
    | ⟨0, _⟩, ⟨1, _⟩ => change (r' * 1 % 2).toNat = ((r' * 0 % 2).toNat + (r' * 1 % 2).toNat) % 2; simp; omega
    | ⟨1, _⟩, ⟨0, _⟩ => change (r' * 1 % 2).toNat = ((r' * 1 % 2).toNat + (r' * 0 % 2).toNat) % 2; simp; omega
    | ⟨1, _⟩, ⟨1, _⟩ => simp only [ZRing, zNat]; change (r' * Int.ofNat ((1 + 1) % 2) % 2).toNat = ((r' * 1 % 2).toNat + (r' * 1 % 2).toNat) % 2; simp; omega
  add_smul r s a := by
    let r' : Int := r; let s' : Int := s
    apply Fin.ext; dsimp only [intMod2]
    match a with
    | ⟨0, _⟩ => change ((r' + s') * 0 % 2).toNat = ((r' * 0 % 2).toNat + (s' * 0 % 2).toNat) % 2; simp
    | ⟨1, _⟩ => change ((r' + s') * 1 % 2).toNat = ((r' * 1 % 2).toNat + (s' * 1 % 2).toNat) % 2; simp; omega
  mul_smul r s a := by
    let r' : Int := r; let s' : Int := s
    apply Fin.ext
    match a with
    | ⟨0, _⟩ =>
      change (intMod2 ((r' * s') * 0)).val = (intMod2 (r' * Int.ofNat (intMod2 (s' * 0)).val)).val
      simp [intMod2]
    | ⟨1, _⟩ =>
      change (intMod2 ((r' * s') * 1)).val = (intMod2 (r' * Int.ofNat (intMod2 (s' * 1)).val)).val
      rw [Int.mul_one, Int.mul_one]
      exact intMod2_mul r' s'
  one_smul a := by
    apply Fin.ext; dsimp only [intMod2]
    match a with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

private def projZToZ2 : RModHom (regMod ZRing) ZMod2Mod where
  toFun k := intMod2 (k : Int)
  map_add x y := Fin.ext (intMod2_add (x : Int) (y : Int))
  map_smul r x := Fin.ext (intMod2_mul r x)

theorem main_proof : type_of% @OMA.S_mo_450027.main := by
  refine ⟨part1_proof, part2_proof, ?_⟩
  refine ⟨modCat, isoModCat, ?_, ?_, ?_⟩
  · -- Part 3a: r-annihilation ideal pair & non-torsion separation when r != 0, r^2 = 0
    intro R r
    refine ⟨annKerIdeal R r, annImIdeal R r, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, annPair_orth R r, ?_⟩
    rintro ⟨hr0, hr2⟩
    let M0 := regMod R
    let mu := mulByR R r M0
    have hmu_ne : mu ≠ (modCat R).zero M0 M0 := by
      intro heq
      have h1 : R.mul r R.one = R.zero := congrArg (fun h => h.toFun R.one) heq
      rw [R.mul_comm, R.one_mul] at h1
      exact hr0 h1
    have hmu_Ir : (annKerIdeal R r).mem M0 M0 mu := fun x hx => hx
    have hmu_Jr : (annImIdeal R r).mem M0 M0 mu := fun x => by
      let x' : R.α := x
      change R.mul r (R.mul r x') = R.zero
      rw [← R.mul_assoc, hr2]
      exact rm_zero_smul (regMod R) x'
    have hIr_ne_zero : ¬ IdealEq (annKerIdeal R r) (zeroIdeal (modCat R)) := fun heq =>
      hmu_ne ((heq M0 M0 mu).mp hmu_Ir)
    have hJr_ne_zero : ¬ IdealEq (annImIdeal R r) (zeroIdeal (modCat R)) := fun heq =>
      hmu_ne ((heq M0 M0 mu).mp hmu_Jr)
    have hIr_ne_top : ¬ IdealEq (annKerIdeal R r) (topIdeal (modCat R)) := fun heq => by
      have hid : (annKerIdeal R r).mem M0 M0 ((modCat R).id M0) := (heq M0 M0 _).mpr trivial
      exact hr0 (hid r hr2)
    have hJr_ne_top : ¬ IdealEq (annImIdeal R r) (topIdeal (modCat R)) := fun heq => by
      have hid : (annImIdeal R r).mem M0 M0 ((modCat R).id M0) := (heq M0 M0 _).mpr trivial
      have h1 : R.mul r R.one = R.zero := hid R.one
      rw [R.mul_comm, R.one_mul] at h1
      exact hr0 h1
    have hIr_sub_Jr : IdealSub (annKerIdeal R r) (annImIdeal R r) := by
      intro X Y g hg x
      rw [← g.map_smul]
      apply hg (X.smul r x)
      rw [← X.mul_smul, hr2, rm_zero_smul]
    have hIr_sq_zero : IdealEq (idealProd (annKerIdeal R r) (annKerIdeal R r)) (zeroIdeal (modCat R)) := by
      intro X Z h
      constructor
      · intro hh
        exact hh (zeroIdeal (modCat R)) (fun X' Y' Z' phi psi hphi hpsi =>
          (annPair_orth R r).1 X' Y' Z' phi psi hphi (hIr_sub_Jr X' Y' psi hpsi))
      · intro hh
        rw [hh]
        exact (idealProd (annKerIdeal R r) (annKerIdeal R r)).zero_mem X Z
    have hIdGen_zero : IdealEq (genByObjId (fun M => (annKerIdeal R r).mem M M ((modCat R).id M))) (zeroIdeal (modCat R)) := by
      intro X Y f
      constructor
      · intro hf
        apply hf (zeroIdeal (modCat R))
        intro M hM
        apply rm_hom_ext; intro x
        have hrx : M.smul r x = M.zero := by
          apply hM (M.smul r x)
          rw [← M.mul_smul, hr2, rm_zero_smul]
        exact hM x hrx
      · intro hf
        rw [hf]
        exact (genByObjId _).zero_mem X Y
    have hnoTP : ¬ ∃ P : TorsionPair (modCat R),
        IdealEq (annKerIdeal R r) (genByObjId P.F) ∧ IdealEq (annImIdeal R r) (genByObjId P.T) := by
      rintro ⟨P, hIF, _⟩
      have hidem := (part2_proof (modCat R)).1 P |>.2.2.2.2.1
      have hmu_F : (genByObjId P.F).mem M0 M0 mu := (hIF M0 M0 mu).mp hmu_Ir
      have hmu_FF : (idealProd (genByObjId P.F) (genByObjId P.F)).mem M0 M0 mu :=
        (hidem M0 M0 mu).mpr hmu_F
      have hmu_II : (idealProd (annKerIdeal R r) (annKerIdeal R r)).mem M0 M0 mu := by
        intro K hK
        exact hmu_FF K (fun X' Y' Z' phi psi hphi hpsi =>
          hK X' Y' Z' phi psi ((hIF Y' Z' phi).mpr hphi) ((hIF X' Y' psi).mpr hpsi))
      exact hmu_ne ((hIr_sq_zero M0 M0 mu).mp hmu_II)
    exact ⟨hIr_ne_zero, hJr_ne_zero, hIr_ne_top, hJr_ne_top, hIr_sq_zero, hIdGen_zero, hnoTP⟩
  · -- Part 3b: Concrete square-zero ring witness Z/4Z with r = 2
    exact ⟨ZMod4Ring, ⟨2, by omega⟩, (fun h => by cases h), rfl⟩
  · -- Part 4: Positive non-trivial torsion-pair witness in Ab = Mod(Z)
    refine ⟨abTorsionPair, fun _ => Iff.rfl, fun _ => Iff.rfl, ?_, ?_, ?_, ?_, ?_⟩
    · -- genByObjId F != 0 (witnessed by id_Z)
      intro heq
      have hZ_F : abTF (regMod ZRing) := fun x n hn hnx => by
        dsimp only [regMod, ZRing] at hnx
        have : Int.ofNat n ≠ 0 := fun h => by cases h; omega
        exact (Int.mul_eq_zero.mp hnx).resolve_left this
      have hid_F : (genByObjId abTorsionPair.F).mem (regMod ZRing) (regMod ZRing) ((modCat ZRing).id (regMod ZRing)) :=
        fun K hK => hK (regMod ZRing) hZ_F
      have h0 := (heq (regMod ZRing) (regMod ZRing) _).mp hid_F
      have h10 : (1 : Int) = 0 := congrArg (fun h => h.toFun (1 : Int)) h0
      omega
    · -- genByObjId T != 0 (witnessed by id_{Z/2Z})
      intro heq
      have hZ2_T : abTor ZMod2Mod := fun a => ⟨2, by omega, by
        apply Fin.ext; dsimp only [ZMod2Mod]
        match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simp [intMod2, ZRing, zNat]⟩
      have hid_T : (genByObjId abTorsionPair.T).mem ZMod2Mod ZMod2Mod ((modCat ZRing).id ZMod2Mod) :=
        fun K hK => hK ZMod2Mod hZ2_T
      have h0 := (heq ZMod2Mod ZMod2Mod _).mp hid_T
      have h10 : (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := congrArg (fun h => h.toFun ⟨1, by omega⟩) h0
      cases h10
    · -- genByObjId F != top (witnessed by id_{Z/2Z} not in I_F)
      intro heq
      have hid_F : (genByObjId abTorsionPair.F).mem ZMod2Mod ZMod2Mod ((modCat ZRing).id ZMod2Mod) :=
        (heq ZMod2Mod ZMod2Mod _).mpr trivial
      have hZ2_F : abTF ZMod2Mod := ((part2_proof (modCat ZRing)).1 abTorsionPair).2.2.2.2.2.2 ZMod2Mod |>.mp hid_F
      have h10 : (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := hZ2_F ⟨1, by omega⟩ 2 (by omega) (Fin.ext rfl)
      cases h10
    · -- genByObjId T != top (witnessed by id_Z not in I_T)
      intro heq
      have hid_T : (genByObjId abTorsionPair.T).mem (regMod ZRing) (regMod ZRing) ((modCat ZRing).id (regMod ZRing)) :=
        (heq (regMod ZRing) (regMod ZRing) _).mpr trivial
      have hZ_T : abTor (regMod ZRing) := ((part2_proof (modCat ZRing)).1 abTorsionPair).2.2.2.2.2.1 (regMod ZRing) |>.mp hid_T
      rcases hZ_T (1 : Int) with ⟨n, hn, hn1⟩
      change Int.ofNat n * (1 : Int) = 0 at hn1
      rw [Int.mul_one] at hn1
      cases hn1; omega
    · -- idealInter (genByObjId F) (genByObjId T) != 0 (witnessed by projZToZ2 : Z -> Z/2Z)
      intro heq
      have hZ_F : abTF (regMod ZRing) := fun x n hn hnx => by
        dsimp only [regMod, ZRing] at hnx
        have : Int.ofNat n ≠ 0 := fun h => by cases h; omega
        exact (Int.mul_eq_zero.mp hnx).resolve_left this
      have hZ2_T : abTor ZMod2Mod := fun a => ⟨2, by omega, by
        apply Fin.ext; dsimp only [ZMod2Mod]
        match a with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => simp [intMod2, ZRing, zNat]⟩
      have hmemF : (genByObjId abTorsionPair.F).mem (regMod ZRing) ZMod2Mod projZToZ2 := by
        intro K hK
        have h1 := K.comp_left projZToZ2 (hK (regMod ZRing) hZ_F)
        exact h1
      have hmemT : (genByObjId abTorsionPair.T).mem (regMod ZRing) ZMod2Mod projZToZ2 := by
        intro K hK
        have h1 := K.comp_right projZToZ2 (hK ZMod2Mod hZ2_T)
        exact h1
      have h0 := (heq (regMod ZRing) ZMod2Mod projZToZ2).mp ⟨hmemF, hmemT⟩
      have h10 : (⟨1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ := congrArg (fun h => h.toFun (1 : Int)) h0
      cases h10

end OMA.P_mo_450027

theorem OMA.solution : type_of% @OMA.S_mo_450027.main :=
  OMA.P_mo_450027.main_proof
