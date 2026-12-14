import OMAStatements.S_mo_417992

namespace OMA.P_mo_417992

open OMA.S_mo_417992

private theorem pshHom_ext {C : SmallCat} {F G : Presheaf C} {f g : PShHom F G}
    (h : ∀ (U : C.Obj) (x : F.val U), f.app U x = g.app U x) : f = g := by
  cases f with
  | mk fa fn =>
    cases g with
    | mk ga gn =>
      have happ : fa = ga := funext fun U => funext fun x => h U x
      subst happ
      rfl

private theorem sieve_ext {C : SmallCat} {X : C.Obj} {R S : Sieve C X}
    (h : ∀ (U : C.Obj) (f : C.Hom U X), R.mem U f ↔ S.mem U f) : R = S := by
  cases R with
  | mk Rm Rd =>
    cases S with
    | mk Sm Sd =>
      have hmem : Rm = Sm := funext fun U => funext fun f => propext (h U f)
      subst hmem
      rfl

private theorem matchingFamily_ext {C : SmallCat} {F : Presheaf C} {X : C.Obj} {R : Sieve C X}
    {m1 m2 : MatchingFamily F R}
    (h : ∀ (U : C.Obj) (f : C.Hom U X) (hf : R.mem U f), m1.sec f hf = m2.sec f hf) :
    m1 = m2 := by
  cases m1 with
  | mk s1 c1 =>
    cases m2 with
    | mk s2 c2 =>
      have hs : @s1 = @s2 := funext fun U => funext fun f => funext fun hf => h U f hf
      subst hs
      rfl

private theorem descentDatum_ext {C : SmallCat} {F : Presheaf C} {X : C.Obj}
    {K : PreHypercover C X} {d1 d2 : DescentDatum F K}
    (h : ∀ (U : C.Obj) (y : K.K0.val U), d1.mor.app U y = d2.mor.app U y) :
    d1 = d2 := by
  cases d1 with
  | mk m1 c1 =>
    cases d2 with
    | mk m2 c2 =>
      have hm : m1 = m2 := pshHom_ext h
      subst hm
      rfl

private theorem sieve_covers_mono {C : SmallCat} {J : GrothendieckTopology C} {X : C.Obj}
    {R S : Sieve C X} (hR : J.Covers X R) (hsub : SieveSub R S) : J.Covers X S := by
  refine J.trans_mem R S hR ?_
  intro Y f hf
  have hmax : pullbackSieve S f = maxSieve C Y := by
    apply sieve_ext
    intro U g
    constructor
    · intro _; trivial
    · intro _
      exact hsub U (C.comp g f) (R.down_closed f g hf)
  rw [hmax]
  exact J.max_mem Y

private theorem sheaf_separated {C : SmallCat} {J : GrothendieckTopology C} {F : Presheaf C}
    (hF : IsSheaf J F) {X : C.Obj} {R : Sieve C X} (hR : J.Covers X R)
    {α β : F.val X}
    (h : ∀ (U : C.Obj) (f : C.Hom U X), R.mem U f → F.map f α = F.map f β) :
    α = β := by
  apply (hF X R hR).1
  apply matchingFamily_ext
  intro U f hf
  exact h U f hf

private theorem part1 (C : SmallCat) (X : C.Obj) (R : Sieve C X) :
    IsPullback (sieveIncl R) (sieveIncl R) (sieveFst R) (sieveSnd R) ∧
    pshComp (sieveDiag R) (sieveFst R) = pshId (sieveToPSh R) ∧
    pshComp (sieveFst R) (sieveDiag R) = pshId (sieveFiberProd R) := by
  refine ⟨⟨?_, ?_⟩, rfl, ?_⟩
  · apply pshHom_ext
    intro U p
    exact p.2
  · intro Q q1 q2 hq
    have hq_pt : ∀ (U : C.Obj) (x : Q.val U), (q1.app U x).1 = (q2.app U x).1 :=
      fun U x => congrFun (congrFun (congrArg PShHom.app hq) U) x
    let u : PShHom Q (sieveFiberProd R) :=
      { app := fun U x => ⟨(q1.app U x, q2.app U x), hq_pt U x⟩
        naturality := fun {U V} f x => by
          apply Subtype.ext
          apply Prod.ext
          · exact q1.naturality f x
          · exact q2.naturality f x }
    refine ⟨u, ⟨rfl, rfl⟩, ?_⟩
    intro v hv1 hv2
    apply pshHom_ext
    intro U x
    apply Subtype.ext
    apply Prod.ext
    · exact congrFun (congrFun (congrArg PShHom.app hv1) U) x
    · exact congrFun (congrFun (congrArg PShHom.app hv2) U) x
  · apply pshHom_ext
    intro U p
    rcases p with ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact Subtype.ext hab

private theorem part2 (C : SmallCat) (J : GrothendieckTopology C) (X : C.Obj)
    (R D1 : Sieve C X) (hR : J.Covers X R) (_hsub : SieveSub D1 R) :
    (∀ (U : C.Obj) (f : C.Hom U X), R.mem U f → J.Covers U (pullbackSieve D1 f)) ↔
      J.Covers X D1 := by
  constructor
  · intro h
    exact J.trans_mem R D1 hR (fun {Y} f hf => h Y f hf)
  · intro hD U f _
    exact J.pullback_mem D1 f hD

private theorem part3 (C : SmallCat) (J : GrothendieckTopology C) (F : Presheaf C)
    (X : C.Obj) (K : PreHypercover C X)
    (hF : IsSheaf J F) (hK : IsSieveHypercover J K) :
    Function.Injective (hyperRes F K) ∧
    Function.Bijective (forgetRefinement F K) ∧
    (Function.Bijective (hyperRes F K) ↔ Function.Bijective (hyperRes F (cechNerve K))) := by
  have hinj : Function.Injective (hyperRes F K) := by
    intro α β hαβ
    apply sheaf_separated hF hK.1
    intro U f hf
    rcases hf with ⟨y, rfl⟩
    exact congrFun (congrFun (congrArg (fun d => d.mor.app) hαβ) U) y
  have hbij_forget : Function.Bijective (forgetRefinement F K) := by
    constructor
    · intro d1 d2 h12
      apply descentDatum_ext
      intro U y
      exact congrFun (congrFun (congrArg (fun d => d.mor.app) h12) U) y
    · intro d
      refine ⟨⟨d.mor, ?_⟩, rfl⟩
      intro U p
      rcases p with ⟨⟨y0, y1⟩, heq⟩
      apply sheaf_separated hF (hK.2 U y0 y1 heq)
      intro V h hh
      rcases hh with ⟨z, h0, h1⟩
      calc
        F.map h (d.mor.app U y0) = d.mor.app V (K.K0.map h y0) := (d.mor.naturality h y0).symm
        _ = d.mor.app V (K.d0.app V z) := congrArg (d.mor.app V) h0.symm
        _ = d.mor.app V (K.d1.app V z) := d.cocycle V z
        _ = d.mor.app V (K.K0.map h y1) := congrArg (d.mor.app V) h1
        _ = F.map h (d.mor.app U y1) := d.mor.naturality h y1
  refine ⟨hinj, hbij_forget, ?_⟩
  have hcomp : hyperRes F K = forgetRefinement F K ∘ hyperRes F (cechNerve K) := rfl
  constructor
  · intro hKbij
    constructor
    · intro α β h
      exact hKbij.1 (congrArg (forgetRefinement F K) h)
    · intro d
      rcases hKbij.2 (forgetRefinement F K d) with ⟨α, hα⟩
      exact ⟨α, hbij_forget.1 hα⟩
  · intro hCbij
    rw [hcomp]
    exact Function.Bijective.comp hbij_forget hCbij

private theorem part4 (C : SmallCat) (J : GrothendieckTopology C) (F : Presheaf C)
    (X : C.Obj) (R : Sieve C X) (D1 : Presheaf C) (d0 d1 : PShHom D1 (sieveToPSh R))
    (heq : ∀ (U : C.Obj) (z : D1.val U), (d0.app U z).1 = (d1.app U z).1)
    (hF : IsSheaf J F)
    (hK : IsSieveHypercover J (⟨sieveToPSh R, sieveIncl R, D1, d0, d1, heq⟩ : PreHypercover C X)) :
    Function.Bijective (hyperRes F (⟨sieveToPSh R, sieveIncl R, D1, d0, d1, heq⟩ : PreHypercover C X)) := by
  let K : PreHypercover C X := ⟨sieveToPSh R, sieveIncl R, D1, d0, d1, heq⟩
  have himg : imageSieve0 K = R := by
    apply sieve_ext
    intro U f
    constructor
    · rintro ⟨⟨g, hg⟩, hgf⟩
      dsimp only [K, sieveIncl] at hgf
      rw [← hgf]
      exact hg
    · intro hf
      exact ⟨⟨f, hf⟩, rfl⟩
  have hR : J.Covers X R := by
    rw [← himg]
    exact hK.1
  constructor
  · exact (part3 C J F X K hF hK).1
  · intro d
    let m : MatchingFamily F R :=
      { sec := fun {U} f hf => d.mor.app U ⟨f, hf⟩
        compat := fun {U V} f g hf => (d.mor.naturality g ⟨f, hf⟩).symm }
    rcases (hF X R hR).2 m with ⟨α, hα⟩
    refine ⟨α, ?_⟩
    apply descentDatum_ext
    intro U y
    exact congrFun (congrArg (fun mf => mf.sec y.1) hα) y.2

private theorem part5 (C : SmallCat) (J : GrothendieckTopology C) (X : C.Obj)
    (R : MapFamily C X) (hR : IsLocalCoverFamily J R) :
    IsSieveHypercover J (herrHypercover R) := by
  constructor
  · have h0 : imageSieve0 (herrHypercover R) = genSieve R := by
      apply sieve_ext
      intro U f
      constructor
      · rintro ⟨⟨T, u, g, hu⟩, hgu⟩
        exact ⟨T, u, g, hu, hgu⟩
      · rintro ⟨T, u, g, hu, hgu⟩
        exact ⟨⟨T, u, g, hu⟩, hgu⟩
    rw [h0]
    exact hR.1
  · intro U y0 y1 heq
    have hcov : J.Covers U (genSieve (fun W h => R W (C.comp h (C.comp y0.factor y0.cover)))) :=
      hR.2 y0.target U y0.cover y0.factor y0.in_R
    apply sieve_covers_mono hcov
    intro W h hh
    rcases hh with ⟨V, h1, h2, hRV, hh12⟩
    have heqV : C.comp (C.comp h1 y0.factor) y0.cover = C.comp (C.comp h1 y1.factor) y1.cover := by
      rw [C.comp_assoc, C.comp_assoc]
      exact congrArg (C.comp h1) heq
    have hRV' : R V (C.comp (C.comp h1 y0.factor) y0.cover) := by
      rw [C.comp_assoc]
      exact hRV
    let z : HerrK1Elem R W :=
      ⟨V, (herrK0 R).map h1 y0, (herrK0 R).map h1 y1, h2, heqV, hRV'⟩
    refine ⟨z, ?_, ?_⟩
    · cases y0 with
      | mk T0 u0 g0 hu0 =>
        dsimp only [herrHypercover, herrK0, z]
        rw [← C.comp_assoc, hh12]
    · cases y1 with
      | mk T1 u1 g1 hu1 =>
        dsimp only [herrHypercover, herrK0, z]
        rw [← C.comp_assoc, hh12]

private theorem part6 :
    (¬ ∀ (U V : Open2) (f : Open2Cat.Hom U Open2.full) (g : Open2Cat.Hom V U),
      herrCoverFull U f → herrCoverFull V (Open2Cat.comp g f)) ∧
    IsLocalCoverFamily open2Top herrCoverFull ∧
    IsSheaf open2Top natLocConst ∧
    Function.Bijective (hyperRes natLocConst (herrHypercover herrCoverFull)) ∧
    ¬ Function.Bijective (hyperRes badPresheaf (herrHypercover herrCoverFull)) ∧
    ¬ IsSheaf open2Top badPresheaf ∧
    ¬ IsLocalCoverFamily open2Top badCoverFull ∧
    ¬ Function.Injective (hyperRes natLocConst (herrHypercover badCoverFull)) := by
  have hnot_sieve :
      ¬ ∀ (U V : Open2) (f : Open2Cat.Hom U Open2.full) (g : Open2Cat.Hom V U),
        herrCoverFull U f → herrCoverFull V (Open2Cat.comp g f) := by
    intro h
    have h1 := h .left .empty ⟨fun _ _ => trivial⟩ ⟨fun _ hc => False.elim hc⟩ (Or.inl rfl)
    rcases h1 with h1 | h1 <;> cases h1
  have hloc : IsLocalCoverFamily open2Top herrCoverFull := by
    constructor
    · intro b _
      cases b with
      | false =>
        exact ⟨.left, ⟨fun _ _ => trivial⟩, rfl,
          ⟨.left, ⟨fun _ _ => trivial⟩, Open2Cat.id .left, Or.inl rfl, rfl⟩⟩
      | true =>
        exact ⟨.right, ⟨fun _ _ => trivial⟩, rfl,
          ⟨.right, ⟨fun _ _ => trivial⟩, Open2Cat.id .right, Or.inr rfl, rfl⟩⟩
    · intro T S u g hT b hb
      rcases hT with rfl | rfl
      · have hbf : b = false := g.down b hb
        subst hbf
        refine ⟨.left, ⟨fun c hc => hc ▸ hb⟩, rfl, ?_⟩
        exact ⟨.left, ⟨fun c hc => hc ▸ hb⟩, Open2Cat.id .left, Or.inl rfl, rfl⟩
      · have hbt : b = true := g.down b hb
        subst hbt
        refine ⟨.right, ⟨fun c hc => hc ▸ hb⟩, rfl, ?_⟩
        exact ⟨.right, ⟨fun c hc => hc ▸ hb⟩, Open2Cat.id .right, Or.inr rfl, rfl⟩
  have hsheaf : IsSheaf open2Top natLocConst := by
    intro X R hR
    constructor
    · intro α β hαβ
      funext b hb
      rcases hR b hb with ⟨U, f, hUb, hRf⟩
      have hsec := congrFun (congrArg (fun mf => mf.sec f) hαβ) hRf
      exact congrFun (congrFun hsec b) hUb
    · intro m
      have hleft : ∀ (hXf : X.contains false), R.mem .left (⟨fun c (hc : c = false) => hc ▸ hXf⟩ : Open2Cat.Hom .left X) := by
        intro hXf
        rcases hR false hXf with ⟨U, f, hUf, hRf⟩
        exact R.down_closed f (⟨fun c (hc : c = false) => hc ▸ hUf⟩ : Open2Cat.Hom .left U) hRf
      have hright : ∀ (hXt : X.contains true), R.mem .right (⟨fun c (hc : c = true) => hc ▸ hXt⟩ : Open2Cat.Hom .right X) := by
        intro hXt
        rcases hR true hXt with ⟨U, f, hUt, hRf⟩
        exact R.down_closed f (⟨fun c (hc : c = true) => hc ▸ hUt⟩ : Open2Cat.Hom .right U) hRf
      let α : natLocConst.val X := fun b hb =>
        match b, hb with
        | false, hbf => m.sec (⟨fun c (hc : c = false) => hc ▸ hbf⟩ : Open2Cat.Hom .left X) (hleft hbf) false rfl
        | true, hbt => m.sec (⟨fun c (hc : c = true) => hc ▸ hbt⟩ : Open2Cat.Hom .right X) (hright hbt) true rfl
      refine ⟨α, ?_⟩
      apply matchingFamily_ext
      intro U f hf
      funext b hb
      cases b with
      | false =>
        have hcomp := m.compat f (⟨fun c (hc : c = false) => hc ▸ hb⟩ : Open2Cat.Hom .left U) hf
        exact (congrFun (congrFun hcomp false) rfl).symm
      | true =>
        have hcomp := m.compat f (⟨fun c (hc : c = true) => hc ▸ hb⟩ : Open2Cat.Hom .right U) hf
        exact (congrFun (congrFun hcomp true) rfl).symm
  have hhyp : IsSieveHypercover open2Top (herrHypercover herrCoverFull) :=
    part5 Open2Cat open2Top Open2.full herrCoverFull hloc
  have hbij_nat : Function.Bijective (hyperRes natLocConst (herrHypercover herrCoverFull)) := by
    constructor
    · exact (part3 Open2Cat open2Top natLocConst Open2.full (herrHypercover herrCoverFull)
        hsheaf hhyp).1
    · intro d
      let yL : HerrK0Elem herrCoverFull .left :=
        ⟨.left, ⟨fun _ _ => trivial⟩, Open2Cat.id .left, Or.inl rfl⟩
      let yR : HerrK0Elem herrCoverFull .right :=
        ⟨.right, ⟨fun _ _ => trivial⟩, Open2Cat.id .right, Or.inr rfl⟩
      let α : natLocConst.val .full := fun b _ =>
        match b with
        | false => d.mor.app .left yL false rfl
        | true => d.mor.app .right yR true rfl
      refine ⟨α, ?_⟩
      apply descentDatum_ext
      intro U y
      cases y with
      | mk T u g hT =>
        funext b hb
        rcases hT with rfl | rfl
        · have hbf : b = false := g.down b hb
          subst hbf
          have hnat := d.mor.naturality g yL
          exact (congrFun (congrFun hnat false) hb).symm
        · have hbt : b = true := g.down b hb
          subst hbt
          have hnat := d.mor.naturality g yR
          exact (congrFun (congrFun hnat true) hb).symm
  have hnot_bij_bad : ¬ Function.Bijective (hyperRes badPresheaf (herrHypercover herrCoverFull)) := by
    intro hbij
    let d : DescentDatum badPresheaf (herrHypercover herrCoverFull) :=
      { mor :=
          { app := fun U y =>
              match U with
              | .empty => ()
              | .left => match y.target with | .left => false | _ => true
              | .right => match y.target with | .left => false | _ => true
              | .full => match y.target with | .left => false | _ => true
            naturality := fun {U V} f y => by
              cases U <;> cases V
              all_goals first
                | rfl
                | exact False.elim (f.down false rfl)
                | exact False.elim (f.down true rfl)
                | exact False.elim (f.down false trivial)
                | exact False.elim (Bool.noConfusion (f.down false rfl))
                | exact False.elim (Bool.noConfusion (f.down true rfl))
                | exact False.elim (Bool.noConfusion (f.down false trivial))
                | exact False.elim (Bool.noConfusion (f.down true trivial)) }
        cocycle := fun U z => by
          cases U with
          | empty => rfl
          | left =>
            have h0 := z.left0.in_R
            have h1 := z.right0.in_R
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · dsimp only [herrHypercover, herrK0]; rw [h0, h1]
            · have hf : z.right0.target.contains false :=
                z.right0.factor.down false (z.proj.down false rfl)
              rw [h1] at hf
              exact False.elim (Bool.noConfusion hf)
            · have hf : z.left0.target.contains false :=
                z.left0.factor.down false (z.proj.down false rfl)
              rw [h0] at hf
              exact False.elim (Bool.noConfusion hf)
            · dsimp only [herrHypercover, herrK0]; rw [h0, h1]
          | right =>
            have h0 := z.left0.in_R
            have h1 := z.right0.in_R
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
            · dsimp only [herrHypercover, herrK0]; rw [h0, h1]
            · have ht : z.left0.target.contains true :=
                z.left0.factor.down true (z.proj.down true rfl)
              rw [h0] at ht
              exact False.elim (Bool.noConfusion ht)
            · have ht : z.right0.target.contains true :=
                z.right0.factor.down true (z.proj.down true rfl)
              rw [h1] at ht
              exact False.elim (Bool.noConfusion ht)
            · dsimp only [herrHypercover, herrK0]; rw [h0, h1]
          | full =>
            have h0 := z.left0.in_R
            rcases h0 with h0 | h0
            · have ht : z.left0.target.contains true :=
                z.left0.factor.down true (z.proj.down true trivial)
              rw [h0] at ht
              exact False.elim (Bool.noConfusion ht)
            · have hf : z.left0.target.contains false :=
                z.left0.factor.down false (z.proj.down false trivial)
              rw [h0] at hf
              exact False.elim (Bool.noConfusion hf) }
    rcases hbij.2 d with ⟨α, hα⟩
    let yL : HerrK0Elem herrCoverFull .left :=
      ⟨.left, ⟨fun _ _ => trivial⟩, Open2Cat.id .left, Or.inl rfl⟩
    let yR : HerrK0Elem herrCoverFull .right :=
      ⟨.right, ⟨fun _ _ => trivial⟩, Open2Cat.id .right, Or.inr rfl⟩
    have hL : α = false := congrFun (congrFun (congrArg (fun x => x.mor.app) hα) .left) yL
    have hR : α = true := congrFun (congrFun (congrArg (fun x => x.mor.app) hα) .right) yR
    exact Bool.noConfusion (hL.symm.trans hR)
  have hnot_sheaf_bad : ¬ IsSheaf open2Top badPresheaf := by
    intro hbad
    let R := genSieve herrCoverFull
    let m : MatchingFamily badPresheaf R :=
      { sec := fun {U} _ hU =>
          match U with
          | .empty => ()
          | .left => false
          | .right => true
          | .full => False.elim (by
              rcases hU with ⟨T, _, g, hT, _⟩
              rcases hT with rfl | rfl
              · exact Bool.noConfusion (g.down true trivial)
              · exact Bool.noConfusion (g.down false trivial))
        compat := fun {U V} _ g hU => by
          cases U <;> cases V
          all_goals first
            | rfl
            | exact False.elim (g.down false rfl)
            | exact False.elim (g.down true rfl)
            | exact False.elim (g.down false trivial)
            | exact False.elim (Bool.noConfusion (g.down false rfl))
            | exact False.elim (Bool.noConfusion (g.down true rfl))
            | exact False.elim (Bool.noConfusion (g.down false trivial))
            | exact False.elim (Bool.noConfusion (g.down true trivial))
            | exact False.elim (by
                rcases hU with ⟨T, _, k, hT, _⟩
                rcases hT with rfl | rfl
                · exact Bool.noConfusion (k.down true trivial)
                · exact Bool.noConfusion (k.down false trivial)) }
    rcases (hbad .full R hloc.1).2 m with ⟨α, hα⟩
    have hLf : R.mem .left ⟨fun _ _ => trivial⟩ :=
      ⟨.left, ⟨fun _ _ => trivial⟩, Open2Cat.id .left, Or.inl rfl, rfl⟩
    have hRf : R.mem .right ⟨fun _ _ => trivial⟩ :=
      ⟨.right, ⟨fun _ _ => trivial⟩, Open2Cat.id .right, Or.inr rfl, rfl⟩
    have hL : α = false := congrFun (congrArg (fun mf => mf.sec ⟨fun _ _ => trivial⟩) hα) hLf
    have hR : α = true := congrFun (congrArg (fun mf => mf.sec ⟨fun _ _ => trivial⟩) hα) hRf
    exact Bool.noConfusion (hL.symm.trans hR)
  have hnot_loc_bad : ¬ IsLocalCoverFamily open2Top badCoverFull := by
    intro h
    rcases h.1 true trivial with ⟨U, _, hUt, ⟨T, _, g, hT, _⟩⟩
    rw [hT] at g
    exact Bool.noConfusion (g.down true hUt)
  have hnot_inj_bad : ¬ Function.Injective (hyperRes natLocConst (herrHypercover badCoverFull)) := by
    intro hinj
    let α0 : natLocConst.val .full := fun _ _ => 0
    let α1 : natLocConst.val .full := fun b _ => if b then 1 else 0
    have heq : hyperRes natLocConst (herrHypercover badCoverFull) α0 =
        hyperRes natLocConst (herrHypercover badCoverFull) α1 := by
      apply descentDatum_ext
      intro U y
      funext b hb
      have hT : y.target = .left := y.in_R
      have hbf : b = false := by
        have h := y.factor.down b hb
        rw [hT] at h
        exact h
      subst hbf
      rfl
    have h01 := hinj heq
    have hval := congrFun (congrFun h01 true) trivial
    exact Nat.zero_ne_one hval
  exact ⟨hnot_sieve, hloc, hsheaf, hbij_nat, hnot_bij_bad, hnot_sheaf_bad,
    hnot_loc_bad, hnot_inj_bad⟩

end OMA.P_mo_417992

theorem OMA.solution : type_of% @OMA.S_mo_417992.main :=
  ⟨OMA.P_mo_417992.part1,
   OMA.P_mo_417992.part2,
   OMA.P_mo_417992.part3,
   OMA.P_mo_417992.part4,
   OMA.P_mo_417992.part5,
   OMA.P_mo_417992.part6⟩
