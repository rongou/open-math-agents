import OMAStatements.S_mo_421133

open OMA.S_mo_421133

/-! ### Part 1 & 2 Helpers -/

private theorem localAlgHom_ext_thm {F : CommARing} {A B : LocalAlg F} {f g : LocalAlgHom A B}
    (h : ∀ x : A.ring.Carrier, f.hom.toFun x = g.hom.toFun x) : f = g := by
  cases f with | mk hf cs1 cr1 =>
  cases g with | mk hg cs2 cr2 =>
  cases hf with | mk tf1 mo1 ma1 mm1 =>
  cases hg with | mk tf2 mo2 ma2 mm2 =>
  have hfn : tf1 = tf2 := funext h
  subst hfn
  rfl

private theorem proTrans_refl {F : CommARing} (A : ProArtinSystem F) (n : Nat) :
    proTrans A (Nat.le_refl n) = localAlgHomId (A.obj n).toLocalAlg := by
  cases n with
  | zero => rfl
  | succ n =>
    dsimp only [proTrans]
    rw [dif_neg (Nat.not_succ_le_self n)]

private theorem proTrans_step {F : CommARing} (A : ProArtinSystem F) {m n : Nat} (h : m ≤ n) :
    proTrans A (Nat.le_trans h (Nat.le_succ n)) =
    localAlgHomComp (proTrans A h) (A.trans n) := by
  dsimp only [proTrans]
  rw [dif_pos h]

private theorem proTrans_succ {F : CommARing} (A : ProArtinSystem F) (n : Nat) :
    proTrans A (Nat.le_succ n) = A.trans n := by
  rw [proTrans_step A (Nat.le_refl n), proTrans_refl]
  apply localAlgHom_ext_thm; intro x; rfl

private theorem proj_trans {F : CommARing} (R : CompleteNoethLocal F) {m n : Nat} (h : m ≤ n) :
    localAlgHomComp (proTrans R.pro h) (R.proj n) = R.proj m := by
  induction n generalizing m with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    rw [proTrans_refl]
    apply localAlgHom_ext_thm; intro x; rfl
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [proTrans_step R.pro hmn]
      apply localAlgHom_ext_thm; intro x
      dsimp only [localAlgHomComp]
      have h1 := congrArg (fun f : LocalAlgHom R.alg (R.pro.obj n).toLocalAlg =>
        (proTrans R.pro hmn).hom.toFun (f.hom.toFun x)) (R.proj_compat n)
      dsimp only [localAlgHomComp] at h1
      rw [h1]
      exact congrArg (fun f : LocalAlgHom R.alg (R.pro.obj m).toLocalAlg => f.hom.toFun x) (ih hmn)
    · have hm : m = n + 1 := by omega
      subst hm
      rw [proTrans_refl]
      apply localAlgHom_ext_thm; intro x; rfl

private theorem alg_eq_of_proj_eq {F : CommARing} (S : CompleteNoethLocal F)
    {u v : S.alg.ring.Carrier}
    (h : ∀ m : Nat, (S.proj m).hom.toFun u = (S.proj m).hom.toFun v) : u = v := by
  let y : ∀ n : Nat, (S.pro.obj n).ring.Carrier := fun n => (S.proj n).hom.toFun v
  have hy : ∀ n : Nat, (S.pro.trans n).hom.toFun (y (n + 1)) = y n := fun n =>
    congrArg (fun f : LocalAlgHom S.alg (S.pro.obj n).toLocalAlg => f.hom.toFun v) (S.proj_compat n)
  obtain ⟨w, _, hw_uniq⟩ := S.complete y hy
  have hu : u = w := hw_uniq u h
  have hv : v = w := hw_uniq v (fun _ => rfl)
  rw [hu, hv]

private noncomputable def phiMorRep {F : CommARing} {R S : CompleteNoethLocal F}
    (f : LocalAlgHom R.alg S.alg) : ProMor (phiObj R) (phiObj S) where
  idx m := Classical.choose (R.lift_cont (S.pro.obj m) (localAlgHomComp (S.proj m) f))
  map m := Classical.choose (Classical.choose_spec
    (R.lift_cont (S.pro.obj m) (localAlgHomComp (S.proj m) f)))
  compat m1 m2 hm := by
    let idx1 := Classical.choose (R.lift_cont (S.pro.obj m1) (localAlgHomComp (S.proj m1) f))
    let idx2 := Classical.choose (R.lift_cont (S.pro.obj m2) (localAlgHomComp (S.proj m2) f))
    let K := Nat.max idx1 idx2
    have h1 : idx1 ≤ K := Nat.le_max_left idx1 idx2
    have h2 : idx2 ≤ K := Nat.le_max_right idx1 idx2
    refine ⟨K, h1, h2, ?_⟩
    apply localAlgHom_ext_thm; intro y
    obtain ⟨x, hx⟩ := R.proj_surj K y
    rw [← hx]
    change (proTrans S.pro hm).hom.toFun
        ((Classical.choose (Classical.choose_spec
          (R.lift_cont (S.pro.obj m2) (localAlgHomComp (S.proj m2) f)))).hom.toFun
          ((proTrans R.pro h2).hom.toFun ((R.proj K).hom.toFun x))) =
      (Classical.choose (Classical.choose_spec
        (R.lift_cont (S.pro.obj m1) (localAlgHomComp (S.proj m1) f)))).hom.toFun
        ((proTrans R.pro h1).hom.toFun ((R.proj K).hom.toFun x))
    have hspec1 := Classical.choose_spec (Classical.choose_spec
      (R.lift_cont (S.pro.obj m1) (localAlgHomComp (S.proj m1) f)))
    have hspec2 := Classical.choose_spec (Classical.choose_spec
      (R.lift_cont (S.pro.obj m2) (localAlgHomComp (S.proj m2) f)))
    have hp1 : (proTrans R.pro h1).hom.toFun ((R.proj K).hom.toFun x) = (R.proj idx1).hom.toFun x :=
      congrArg (fun g : LocalAlgHom R.alg (R.pro.obj idx1).toLocalAlg => g.hom.toFun x) (proj_trans R h1)
    have hp2 : (proTrans R.pro h2).hom.toFun ((R.proj K).hom.toFun x) = (R.proj idx2).hom.toFun x :=
      congrArg (fun g : LocalAlgHom R.alg (R.pro.obj idx2).toLocalAlg => g.hom.toFun x) (proj_trans R h2)
    have hs1 : (Classical.choose (Classical.choose_spec
        (R.lift_cont (S.pro.obj m1) (localAlgHomComp (S.proj m1) f)))).hom.toFun
        ((R.proj idx1).hom.toFun x) = (S.proj m1).hom.toFun (f.hom.toFun x) :=
      congrArg (fun g : LocalAlgHom R.alg (S.pro.obj m1).toLocalAlg => g.hom.toFun x) hspec1
    have hs2 : (Classical.choose (Classical.choose_spec
        (R.lift_cont (S.pro.obj m2) (localAlgHomComp (S.proj m2) f)))).hom.toFun
        ((R.proj idx2).hom.toFun x) = (S.proj m2).hom.toFun (f.hom.toFun x) :=
      congrArg (fun g : LocalAlgHom R.alg (S.pro.obj m2).toLocalAlg => g.hom.toFun x) hspec2
    have hps := congrArg (fun g : LocalAlgHom S.alg (S.pro.obj m1).toLocalAlg =>
      g.hom.toFun (f.hom.toFun x)) (proj_trans S hm)
    dsimp only [localAlgHomComp] at hps
    rw [hp1, hp2, hs1, hs2, hps]

private theorem phiMorRep_spec {F : CommARing} {R S : CompleteNoethLocal F}
    (f : LocalAlgHom R.alg S.alg) (m : Nat) :
    localAlgHomComp ((phiMorRep f).map m) (R.proj ((phiMorRep f).idx m)) =
    localAlgHomComp (S.proj m) f :=
  Classical.choose_spec (Classical.choose_spec
    (R.lift_cont (S.pro.obj m) (localAlgHomComp (S.proj m) f)))

private theorem psiMorRep_compat {F : CommARing} {R S : CompleteNoethLocal F}
    (rep : ProMor (phiObj R) (phiObj S)) (x : R.alg.ring.Carrier) (m : Nat) :
    (S.pro.trans m).hom.toFun ((rep.map (m + 1)).hom.toFun ((R.proj (rep.idx (m + 1))).hom.toFun x)) =
    (rep.map m).hom.toFun ((R.proj (rep.idx m)).hom.toFun x) := by
  obtain ⟨K, h1, h2, hcompat⟩ := rep.compat m (m + 1) (Nat.le_succ m)
  have hc := congrArg (fun g : LocalAlgHom (R.pro.obj K).toLocalAlg (S.pro.obj m).toLocalAlg =>
    g.hom.toFun ((R.proj K).hom.toFun x)) hcompat
  dsimp only [localAlgHomComp, phiObj] at hc
  have hp1 := congrArg (fun g : LocalAlgHom R.alg (R.pro.obj (rep.idx m)).toLocalAlg =>
    g.hom.toFun x) (proj_trans R h1)
  have hp2 := congrArg (fun g : LocalAlgHom R.alg (R.pro.obj (rep.idx (m + 1))).toLocalAlg =>
    g.hom.toFun x) (proj_trans R h2)
  dsimp only [localAlgHomComp, phiObj] at hp1 hp2
  rw [hp1, hp2, proTrans_succ] at hc
  exact hc

private noncomputable def psiMorFun {F : CommARing} {R S : CompleteNoethLocal F}
    (rep : ProMor (phiObj R) (phiObj S)) (x : R.alg.ring.Carrier) : S.alg.ring.Carrier :=
  Classical.choose (S.complete
    (fun m => (rep.map m).hom.toFun ((R.proj (rep.idx m)).hom.toFun x))
    (psiMorRep_compat rep x))

private theorem psiMorFun_proj {F : CommARing} {R S : CompleteNoethLocal F}
    (rep : ProMor (phiObj R) (phiObj S)) (x : R.alg.ring.Carrier) (m : Nat) :
    (S.proj m).hom.toFun (psiMorFun rep x) =
    (rep.map m).hom.toFun ((R.proj (rep.idx m)).hom.toFun x) :=
  (Classical.choose_spec (S.complete
    (fun k => (rep.map k).hom.toFun ((R.proj (rep.idx k)).hom.toFun x))
    (psiMorRep_compat rep x))).1 m

private noncomputable def psiMorRep {F : CommARing} {R S : CompleteNoethLocal F}
    (rep : ProMor (phiObj R) (phiObj S)) : LocalAlgHom R.alg S.alg where
  hom :=
    { toFun := psiMorFun rep
      map_one := by
        apply alg_eq_of_proj_eq S; intro m
        rw [psiMorFun_proj, (R.proj (rep.idx m)).hom.map_one]
        have ho := (rep.map m).hom.map_one
        dsimp only [phiObj] at ho
        rw [ho, (S.proj m).hom.map_one]
      map_add := fun a b => by
        apply alg_eq_of_proj_eq S; intro m
        rw [psiMorFun_proj, (S.proj m).hom.map_add, psiMorFun_proj, psiMorFun_proj,
            (R.proj (rep.idx m)).hom.map_add]
        have ha := (rep.map m).hom.map_add ((R.proj (rep.idx m)).hom.toFun a)
          ((R.proj (rep.idx m)).hom.toFun b)
        dsimp only [phiObj] at ha
        exact ha
      map_mul := fun a b => by
        apply alg_eq_of_proj_eq S; intro m
        rw [psiMorFun_proj, (S.proj m).hom.map_mul, psiMorFun_proj, psiMorFun_proj,
            (R.proj (rep.idx m)).hom.map_mul]
        have hm := (rep.map m).hom.map_mul ((R.proj (rep.idx m)).hom.toFun a)
          ((R.proj (rep.idx m)).hom.toFun b)
        dsimp only [phiObj] at hm
        exact hm }
  comm_struct := fun c => by
    apply alg_eq_of_proj_eq S; intro m
    rw [psiMorFun_proj, (R.proj (rep.idx m)).comm_struct]
    have hc := (rep.map m).comm_struct c
    dsimp only [phiObj] at hc
    rw [hc, (S.proj m).comm_struct]
  comm_res := fun x => by
    dsimp only
    rw [← (S.proj 0).comm_res, psiMorFun_proj]
    have hr := (rep.map 0).comm_res ((R.proj (rep.idx 0)).hom.toFun x)
    dsimp only [phiObj] at hr
    rw [hr, (R.proj (rep.idx 0)).comm_res]

private noncomputable def phiEquiv {F : CommARing} (R S : CompleteNoethLocal F) :
    Equiv (LocalAlgHom R.alg S.alg) (ProHom (phiObj R) (phiObj S)) where
  toFun f := Quotient.mk (proSetoid (phiObj R) (phiObj S)) (phiMorRep f)
  invFun := Quotient.lift psiMorRep (fun rep1 rep2 hrel => by
    apply localAlgHom_ext_thm; intro x
    apply alg_eq_of_proj_eq S; intro m
    dsimp only [psiMorRep]
    rw [psiMorFun_proj, psiMorFun_proj]
    obtain ⟨K, hk1, hk2, heq⟩ := hrel m
    have hkx := congrArg (fun g : LocalAlgHom (R.pro.obj K).toLocalAlg (S.pro.obj m).toLocalAlg =>
      g.hom.toFun ((R.proj K).hom.toFun x)) heq
    have hp1 := congrArg (fun g : LocalAlgHom R.alg (R.pro.obj (rep1.idx m)).toLocalAlg =>
      g.hom.toFun x) (proj_trans R hk1)
    have hp2 := congrArg (fun g : LocalAlgHom R.alg (R.pro.obj (rep2.idx m)).toLocalAlg =>
      g.hom.toFun x) (proj_trans R hk2)
    dsimp only [localAlgHomComp, phiObj] at hp1 hp2 hkx
    rw [hp1, hp2] at hkx
    exact hkx)
  left_inv f := by
    apply localAlgHom_ext_thm; intro x
    apply alg_eq_of_proj_eq S; intro m
    change (S.proj m).hom.toFun (psiMorFun (phiMorRep f) x) = (S.proj m).hom.toFun (f.hom.toFun x)
    rw [psiMorFun_proj]
    have hx := congrArg (fun g : LocalAlgHom R.alg (S.pro.obj m).toLocalAlg => g.hom.toFun x)
      (phiMorRep_spec f m)
    exact hx
  right_inv alpha := by
    refine Quotient.inductionOn alpha (fun rep => ?_)
    apply Quotient.sound
    intro m
    let f := psiMorRep rep
    let rep' := phiMorRep f
    let K := Nat.max (rep'.idx m) (rep.idx m)
    have h1 : rep'.idx m ≤ K := Nat.le_max_left _ _
    have h2 : rep.idx m ≤ K := Nat.le_max_right _ _
    refine ⟨K, h1, h2, ?_⟩
    apply localAlgHom_ext_thm; intro y
    obtain ⟨x, hx⟩ := R.proj_surj K y
    rw [← hx]
    change (rep'.map m).hom.toFun ((proTrans R.pro h1).hom.toFun ((R.proj K).hom.toFun x)) =
      (rep.map m).hom.toFun ((proTrans R.pro h2).hom.toFun ((R.proj K).hom.toFun x))
    have hp1 := congrArg (fun g : LocalAlgHom R.alg (R.pro.obj (rep'.idx m)).toLocalAlg =>
      g.hom.toFun x) (proj_trans R h1)
    have hp2 := congrArg (fun g : LocalAlgHom R.alg (R.pro.obj (rep.idx m)).toLocalAlg =>
      g.hom.toFun x) (proj_trans R h2)
    dsimp only [localAlgHomComp] at hp1 hp2
    rw [hp1, hp2]
    have hs := congrArg (fun g : LocalAlgHom R.alg (S.pro.obj m).toLocalAlg => g.hom.toFun x)
      (phiMorRep_spec f m)
    dsimp only [localAlgHomComp] at hs
    have hm : (S.proj m).hom.toFun (f.hom.toFun x) =
        (rep.map m).hom.toFun ((R.proj (rep.idx m)).hom.toFun x) := psiMorFun_proj rep x m
    exact hs.trans hm

private theorem part1_full_faithful (F : CommARing) (R S : CompleteNoethLocal F) :
    ∃ E : Equiv (LocalAlgHom R.alg S.alg) (ProHom (phiObj R) (phiObj S)),
      ∀ f : LocalAlgHom R.alg S.alg, IsPhiMor f (E.toFun f) :=
  ⟨phiEquiv R S, fun f => ⟨phiMorRep f, rfl, fun m =>
    Classical.choose_spec (Classical.choose_spec
      (R.lift_cont (S.pro.obj m) (localAlgHomComp (S.proj m) f)))⟩⟩

private theorem localAlgHom_map_finSum {F : CommARing} {A B : LocalAlg F}
    (phi : LocalAlgHom A B) :
    ∀ (n : Nat) (f : Fin n → A.ring.Carrier),
      phi.hom.toFun (finSum A.ring f) = finSum B.ring (fun i => phi.hom.toFun (f i)) := by
  intro n
  induction n with
  | zero =>
    intro f
    dsimp only [finSum]
    have hz : A.ring.zero = A.ring.add (A.ring.neg A.ring.one) A.ring.one :=
      (A.ring.add_left_neg A.ring.one).symm
    have hneg : ∀ x : A.ring.Carrier, phi.hom.toFun (A.ring.neg x) = B.ring.neg (phi.hom.toFun x) := by
      intro x
      have h0 : B.ring.add (phi.hom.toFun (A.ring.neg x)) (phi.hom.toFun x) = B.ring.zero := by
        rw [← phi.hom.map_add, A.ring.add_left_neg]
        have h1 : B.ring.add (phi.hom.toFun A.ring.zero) (phi.hom.toFun A.ring.zero) = phi.hom.toFun A.ring.zero := by
          rw [← phi.hom.map_add, A.ring.zero_add]
        have h2 := congrArg (fun t => B.ring.add (B.ring.neg (phi.hom.toFun A.ring.zero)) t) h1
        rw [← B.ring.add_assoc, B.ring.add_left_neg, B.ring.zero_add] at h2
        exact h2
      have h3 := congrArg (fun t => B.ring.add t (B.ring.neg (phi.hom.toFun x))) h0
      rw [B.ring.zero_add, B.ring.add_assoc, B.ring.add_comm (phi.hom.toFun x),
          B.ring.add_left_neg, B.ring.add_comm _ B.ring.zero, B.ring.zero_add] at h3
      exact h3
    rw [hz, phi.hom.map_add, hneg, phi.hom.map_one, B.ring.add_left_neg]
  | succ n ih =>
    intro f
    dsimp only [finSum]
    rw [phi.hom.map_add, ih]

private theorem finSum_zero (R : CommARing) (n : Nat) :
    finSum R (fun _ : Fin n => R.zero) = R.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [finSum]
    rw [ih, R.zero_add]

private theorem part2_obstruction (F : CommARing) (R : CompleteNoethLocal F)
    (A : ProArtinSystem F) (iso : ProIso (phiObj R) A) (m : Nat)
    (hsurj : ∀ (L : Nat) (hmL : m ≤ L) (y : (A.obj m).ring.Carrier),
      ∃ z : (A.obj L).ring.Carrier, (proTrans A hmL).hom.toFun z = y)
    (hsq0 : ∀ x y : (A.obj m).ring.Carrier,
      (A.obj m).resMap.toFun x = F.zero →
      (A.obj m).resMap.toFun y = F.zero →
      (A.obj m).ring.mul x y = (A.obj m).ring.zero) :
    ∃ (e : Fin R.cotangDim → (A.obj m).ring.Carrier),
      (∀ i : Fin R.cotangDim, (A.obj m).resMap.toFun (e i) = F.zero) ∧
      (∀ x : (A.obj m).ring.Carrier, (A.obj m).resMap.toFun x = F.zero →
        ∃ c : Fin R.cotangDim → F.Carrier,
          x = finSum (A.obj m).ring
                (fun i => (A.obj m).ring.mul ((A.obj m).structMap.toFun (c i)) (e i))) := by
  obtain ⟨toRep, hto⟩ := Quotient.exists_rep iso.toPro
  obtain ⟨invRep, hinv⟩ := Quotient.exists_rep iso.invPro
  have hcomp := iso.right_inv
  rw [← hto, ← hinv] at hcomp
  have hrel : ProRel (proMorComp toRep invRep) (proMorId A) := Quotient.exact hcomp
  obtain ⟨K, h1, h2, heq⟩ := hrel m
  let N := toRep.idx m
  let phi : LocalAlgHom R.alg (A.obj m).toLocalAlg := localAlgHomComp (toRep.map m) (R.proj N)
  have hphi_surj : ∀ y : (A.obj m).ring.Carrier, ∃ r : R.alg.ring.Carrier, phi.hom.toFun r = y := by
    intro y
    obtain ⟨z, hz⟩ := hsurj K h2 y
    have heqz := congrArg (fun g : LocalAlgHom (A.obj K).toLocalAlg (A.obj m).toLocalAlg =>
      g.hom.toFun z) heq
    dsimp only [localAlgHomComp, proMorComp, proMorId, localAlgHomId] at heqz
    rw [hz] at heqz
    obtain ⟨r, hr⟩ := R.proj_surj N ((invRep.map N).hom.toFun ((proTrans A h1).hom.toFun z))
    refine ⟨r, ?_⟩
    dsimp only [phi, localAlgHomComp]
    rw [hr]
    exact heqz
  refine ⟨fun i => phi.hom.toFun (R.cotangGen i), fun i => ?_, fun x hx => ?_⟩
  · rw [phi.comm_res, R.cotangGen_in_m i]
  · obtain ⟨r, hr⟩ := hphi_surj x
    have hr0 : R.alg.resMap.toFun r = F.zero := by
      rw [← phi.comm_res, hr, hx]
    obtain ⟨c, k, a, b, hab, hspan⟩ := R.cotangSpan r hr0
    refine ⟨c, ?_⟩
    have hmap := congrArg phi.hom.toFun hspan
    rw [hr, phi.hom.map_add] at hmap
    have hlin : phi.hom.toFun (finSum R.alg.ring (fun i => R.alg.ring.mul (R.alg.structMap.toFun (c i)) (R.cotangGen i))) =
        finSum (A.obj m).ring (fun i => (A.obj m).ring.mul ((A.obj m).structMap.toFun (c i)) (phi.hom.toFun (R.cotangGen i))) := by
      rw [localAlgHom_map_finSum]
      congr 1
      funext i
      rw [phi.hom.map_mul, phi.comm_struct]
    have hquad : phi.hom.toFun (finSum R.alg.ring (fun j => R.alg.ring.mul (a j) (b j))) =
        (A.obj m).ring.zero := by
      rw [localAlgHom_map_finSum]
      have hterm : (fun j : Fin k => phi.hom.toFun (R.alg.ring.mul (a j) (b j))) =
          (fun _ : Fin k => (A.obj m).ring.zero) := by
        funext j
        rw [phi.hom.map_mul]
        exact hsq0 _ _ (by rw [phi.comm_res, (hab j).1]) (by rw [phi.comm_res, (hab j).2])
      rw [hterm, finSum_zero]
    rw [hlin, hquad, (A.obj m).ring.add_comm, (A.obj m).ring.zero_add] at hmap
    exact hmap

/-! ### Part 3 Helpers: F_2[[T]] -/

private def boolSum : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (boolSum n f) (f n)

private theorem boolSum_congr (n : Nat) {f g : Nat → Bool}
    (h : ∀ i, i < n → f i = g i) : boolSum n f = boolSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [boolSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem boolSum_zero (n : Nat) {f : Nat → Bool}
    (h : ∀ i, i < n → f i = false) : boolSum n f = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [boolSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    rfl

private theorem boolSum_add (n : Nat) (f g : Nat → Bool) :
    boolSum n (fun i => xor (f i) (g i)) = xor (boolSum n f) (boolSum n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [boolSum]
    rw [ih]
    cases boolSum n f <;> cases boolSum n g <;> cases f n <;> cases g n <;> rfl

private theorem boolSum_and_left (n : Nat) (a : Bool) (f : Nat → Bool) :
    boolSum n (fun i => a && f i) = (a && boolSum n f) := by
  induction n with
  | zero => cases a <;> rfl
  | succ n ih =>
    dsimp only [boolSum]
    rw [ih]
    cases a <;> cases boolSum n f <;> cases f n <;> rfl

private theorem boolSum_and_right (n : Nat) (f : Nat → Bool) (b : Bool) :
    boolSum n (fun i => f i && b) = (boolSum n f && b) := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    dsimp only [boolSum]
    rw [ih]
    cases b <;> cases boolSum n f <;> cases f n <;> rfl

private theorem boolSum_shift (n : Nat) (f : Nat → Bool) :
    boolSum (n + 1) f = xor (f 0) (boolSum n (fun i => f (i + 1))) := by
  induction n with
  | zero =>
    dsimp only [boolSum]
    cases f 0 <;> rfl
  | succ n ih =>
    change xor (boolSum (n + 1) f) (f (n + 1)) =
      xor (f 0) (xor (boolSum n (fun i => f (i + 1))) (f (n + 1)))
    rw [ih]
    cases f 0 <;> cases boolSum n (fun i => f (i + 1)) <;> cases f (n + 1) <;> rfl

private theorem boolSum_rev (n : Nat) (f : Nat → Bool) :
    boolSum n (fun i => f (n - 1 - i)) = boolSum n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [boolSum_shift]
    have h0 : n + 1 - 1 - 0 = n := by omega
    rw [h0]
    have htail : boolSum n (fun i => f (n + 1 - 1 - (i + 1))) = boolSum n (fun i => f (n - 1 - i)) :=
      boolSum_congr n (fun i _ => congrArg f (by omega))
    rw [htail, ih]
    dsimp only [boolSum]
    exact Bool.xor_comm (f n) (boolSum n f)

private theorem boolSum_single (n k : Nat) (hk : k < n) (f : Nat → Bool)
    (h0 : ∀ i, i < n → i ≠ k → f i = false) :
    boolSum n f = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only [boolSum]
    by_cases hkn : k = n
    · rw [hkn]
      rw [boolSum_zero n (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (by omega))]
      cases f n <;> rfl
    · have hkn_lt : k < n := by omega
      rw [ih hkn_lt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne)]
      rw [h0 n (Nat.lt_succ_self n) (by omega)]
      cases f k <;> rfl

private theorem boolSum_swap (n m : Nat) (g : Nat → Nat → Bool) :
    boolSum n (fun i => boolSum m (fun j => g i j)) =
    boolSum m (fun j => boolSum n (fun i => g i j)) := by
  induction n with
  | zero =>
    dsimp only [boolSum]
    exact (boolSum_zero m (fun _ _ => rfl)).symm
  | succ n ih =>
    dsimp only [boolSum]
    rw [ih, ← boolSum_add]

private theorem boolSum_diag_swap (n : Nat) (f : Nat → Nat → Nat → Bool) :
    boolSum (n + 1) (fun k => boolSum (k + 1) (fun i => f i (k - i) (n - k))) =
    boolSum (n + 1) (fun i => boolSum (n - i + 1) (fun j => f i j (n - i - j))) := by
  induction n generalizing f with
  | zero =>
    dsimp only [boolSum]
    rfl
  | succ n ih =>
    rw [boolSum_shift (n + 1) (fun i => boolSum (n + 1 - i + 1) (fun j => f i j (n + 1 - i - j)))]
    have hhead : boolSum (n + 1 - 0 + 1) (fun j => f 0 j (n + 1 - 0 - j)) =
        xor (boolSum (n + 1) (fun j => f 0 j (n + 1 - j))) (f 0 (n + 1) 0) := by
      have h1 : n + 1 - 0 + 1 = n + 2 := by omega
      rw [h1]
      dsimp only [boolSum]
      have h2 : n + 1 - 0 - (n + 1) = 0 := by omega
      rw [h2]
      exact congrArg (fun x => xor x (f 0 (n + 1) 0))
        (boolSum_congr (n + 1) (fun j _ => congrArg (f 0 j) (by omega)))
    have htail : boolSum (n + 1) (fun i => boolSum (n + 1 - (i + 1) + 1) (fun j => f (i + 1) j (n + 1 - (i + 1) - j))) =
        boolSum (n + 1) (fun i => boolSum (n - i + 1) (fun j => f (i + 1) j (n - i - j))) := by
      exact boolSum_congr (n + 1) (fun i _ => by
        have ha : n + 1 - (i + 1) + 1 = n - i + 1 := by omega
        rw [ha]
        exact boolSum_congr (n - i + 1) (fun j _ => by
          have hb : n + 1 - (i + 1) - j = n - i - j := by omega
          rw [hb]))
    rw [hhead, htail, ← ih (fun i j r => f (i + 1) j r)]
    rw [boolSum_shift (n + 1) (fun k => boolSum (k + 1) (fun i => f i (k - i) (n + 1 - k)))]
    have h0 : boolSum (0 + 1) (fun i => f i (0 - i) (n + 1 - 0)) = f 0 0 (n + 1) := by
      dsimp only [boolSum]; cases f 0 0 (n + 1) <;> rfl
    rw [h0]
    have hk : boolSum (n + 1) (fun k => boolSum (k + 1 + 1) (fun i => f i (k + 1 - i) (n + 1 - (k + 1)))) =
        boolSum (n + 1) (fun k => xor (f 0 (k + 1) (n - k)) (boolSum (k + 1) (fun i => f (i + 1) (k - i) (n - k)))) := by
      exact boolSum_congr (n + 1) (fun k _ => by
        rw [boolSum_shift (k + 1)]
        have ha : k + 1 - 0 = k + 1 := by omega
        have hb : n + 1 - (k + 1) = n - k := by omega
        rw [ha, hb]
        congr 1
        exact boolSum_congr (k + 1) (fun i _ => by
          have hc : k + 1 - (i + 1) = k - i := by omega
          rw [hc]))
    rw [hk, boolSum_add]
    have hf0 : boolSum (n + 1) (fun j => f 0 j (n + 1 - j)) =
        xor (f 0 0 (n + 1)) (boolSum n (fun j => f 0 (j + 1) (n - j))) := by
      rw [boolSum_shift]
      have ha : n + 1 - 0 = n + 1 := by omega
      rw [ha]
      congr 1
      exact boolSum_congr n (fun j _ => congrArg (f 0 (j + 1)) (by omega))
    have hf0_2 : boolSum (n + 1) (fun k => f 0 (k + 1) (n - k)) =
        xor (boolSum n (fun k => f 0 (k + 1) (n - k))) (f 0 (n + 1) 0) := by
      dsimp only [boolSum]
      have ha : n - n = 0 := by omega
      rw [ha]
    rw [hf0, hf0_2]
    cases f 0 0 (n + 1) <;>
    cases boolSum n (fun k => f 0 (k + 1) (n - k)) <;>
    cases f 0 (n + 1) 0 <;>
    cases boolSum (n + 1) (fun k => boolSum (k + 1) (fun i => f (i + 1) (k - i) (n - k))) <;>
    rfl

private def fpsMul (f g : Nat → Bool) (n : Nat) : Bool :=
  boolSum (n + 1) (fun i => f i && g (n - i))

private def fpsRing : CommARing where
  Carrier := Nat → Bool
  zero := fun _ => false
  one := fun n => decide (n = 0)
  add := fun f g n => xor (f n) (g n)
  neg := fun f => f
  mul := fpsMul
  add_assoc := fun a b c => by funext n; dsimp only; cases a n <;> cases b n <;> cases c n <;> rfl
  zero_add := fun a => by funext n; cases a n <;> rfl
  add_zero := fun a => by funext n; cases a n <;> rfl
  add_left_neg := fun a => by funext n; cases a n <;> rfl
  add_comm := fun a b => by funext n; cases a n <;> cases b n <;> rfl
  mul_assoc := fun a b c => by
    funext n
    dsimp only [fpsMul]
    have hL : boolSum (n + 1) (fun k => boolSum (k + 1) (fun i => a i && b (k - i)) && c (n - k)) =
        boolSum (n + 1) (fun k => boolSum (k + 1) (fun i => a i && b (k - i) && c (n - k))) :=
      boolSum_congr (n + 1) (fun k _ => (boolSum_and_right (k + 1) _ _).symm)
    have hR : boolSum (n + 1) (fun i => a i && boolSum (n - i + 1) (fun j => b j && c (n - i - j))) =
        boolSum (n + 1) (fun i => boolSum (n - i + 1) (fun j => a i && b j && c (n - i - j))) :=
      boolSum_congr (n + 1) (fun i _ => by
        rw [← boolSum_and_left]
        exact boolSum_congr (n - i + 1) (fun j _ => (Bool.and_assoc (a i) (b j) (c (n - i - j))).symm))
    rw [hL, hR]
    exact boolSum_diag_swap n (fun i j r => a i && b j && c r)
  one_mul := fun a => by
    funext n
    dsimp only [fpsMul]
    have h := boolSum_single (n + 1) 0 (Nat.zero_lt_succ n)
      (fun i => decide (i = 0) && a (n - i))
      (fun i _ hne => by
        have : decide (i = 0) = false := decide_eq_false hne
        rw [this]; rfl)
    rw [h]
    simp only [Nat.sub_zero, decide_true, Bool.true_and]
  mul_one := fun a => by
    funext n
    dsimp only [fpsMul]
    have h := boolSum_single (n + 1) n (Nat.lt_succ_self n)
      (fun i => a i && decide (n - i = 0))
      (fun i hi hne => by
        have hne' : n - i ≠ 0 := by omega
        have : decide (n - i = 0) = false := decide_eq_false hne'
        rw [this]; cases a i <;> rfl)
    rw [h]
    simp only [Nat.sub_self, decide_true, Bool.and_true]
  left_distrib := fun a b c => by
    funext n
    dsimp only [fpsMul]
    rw [← boolSum_add]
    exact boolSum_congr (n + 1) (fun i _ => by cases a i <;> cases b (n - i) <;> cases c (n - i) <;> rfl)
  right_distrib := fun a b c => by
    funext n
    dsimp only [fpsMul]
    rw [← boolSum_add]
    exact boolSum_congr (n + 1) (fun i _ => by cases a i <;> cases b i <;> cases c (n - i) <;> rfl)
  mul_comm := fun a b => by
    funext n
    dsimp only [fpsMul]
    rw [← boolSum_rev (n + 1) (fun i => a i && b (n - i))]
    exact boolSum_congr (n + 1) (fun i hi => by
      have ha : n + 1 - 1 - i = n - i := by omega
      have hb : n - (n - i) = i := by omega
      rw [ha, hb, Bool.and_comm])

private def fpsTruncRing (m : Nat) : CommARing where
  Carrier := Fin (m + 1) → Bool
  zero := fun _ => false
  one := fun k => decide (k.val = 0)
  add := fun f g k => xor (f k) (g k)
  neg := fun f => f
  mul := fun f g k =>
    boolSum (k.val + 1) (fun i =>
      if hi : i ≤ k.val then f ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ && g ⟨k.val - i, by omega⟩ else false)
  add_assoc := fun a b c => by funext k; dsimp only; cases a k <;> cases b k <;> cases c k <;> rfl
  zero_add := fun a => by funext k; cases a k <;> rfl
  add_zero := fun a => by funext k; cases a k <;> rfl
  add_left_neg := fun a => by funext k; cases a k <;> rfl
  add_comm := fun a b => by funext k; cases a k <;> cases b k <;> rfl
  mul_assoc := fun a b c => by
    funext k
    let a' : Nat → Bool := fun i => if h : i < m + 1 then a ⟨i, h⟩ else false
    let b' : Nat → Bool := fun i => if h : i < m + 1 then b ⟨i, h⟩ else false
    let c' : Nat → Bool := fun i => if h : i < m + 1 then c ⟨i, h⟩ else false
    have h1 : ∀ f g : Fin (m + 1) → Bool, ∀ j : Fin (m + 1),
        boolSum (j.val + 1) (fun i => if hi : i ≤ j.val then f ⟨i, Nat.lt_of_le_of_lt hi j.isLt⟩ && g ⟨j.val - i, by omega⟩ else false) =
        fpsMul (fun i => if h : i < m + 1 then f ⟨i, h⟩ else false)
               (fun i => if h : i < m + 1 then g ⟨i, h⟩ else false) j.val := by
      intro f g j
      apply boolSum_congr (j.val + 1); intro i hi
      have hij : i ≤ j.val := by omega
      dsimp only [fpsMul]
      rw [dif_pos hij, dif_pos (Nat.lt_of_le_of_lt hij j.isLt), dif_pos (by omega)]
    have ha1 : (fun i => if h : i < m + 1 then
        boolSum (i + 1) (fun r => if hr : r ≤ i then a ⟨r, by omega⟩ && b ⟨i - r, by omega⟩ else false) else false) =
        (fun i => if h : i < m + 1 then fpsMul a' b' i else false) := by
      funext i; by_cases hi : i < m + 1
      · rw [dif_pos hi, dif_pos hi]; exact h1 a b ⟨i, hi⟩
      · rw [dif_neg hi, dif_neg hi]
    have hL : boolSum (k.val + 1) (fun i =>
        if hi : i ≤ k.val then
          boolSum (i + 1) (fun r => if hr : r ≤ i then a ⟨r, by omega⟩ && b ⟨i - r, by omega⟩ else false) && c ⟨k.val - i, by omega⟩
        else false) = fpsMul (fpsMul a' b') c' k.val := by
      apply boolSum_congr (k.val + 1); intro i hi
      have hij : i ≤ k.val := by omega
      rw [dif_pos hij]
      have him : i < m + 1 := Nat.lt_of_le_of_lt hij k.isLt
      have hkm : k.val - i < m + 1 := by omega
      have := congrFun ha1 i
      rw [dif_pos him, dif_pos him] at this
      rw [this]
      dsimp only [c']
      rw [dif_pos hkm]
    have hR : boolSum (k.val + 1) (fun i =>
        if hi : i ≤ k.val then
          a ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ &&
          boolSum (k.val - i + 1) (fun r => if hr : r ≤ k.val - i then b ⟨r, by omega⟩ && c ⟨k.val - i - r, by omega⟩ else false)
        else false) = fpsMul a' (fpsMul b' c') k.val := by
      apply boolSum_congr (k.val + 1); intro i hi
      have hij : i ≤ k.val := by omega
      rw [dif_pos hij]
      have him : i < m + 1 := Nat.lt_of_le_of_lt hij k.isLt
      have hkm : k.val - i < m + 1 := by omega
      dsimp only [a']
      rw [dif_pos him, h1 b c ⟨k.val - i, hkm⟩]
    rw [hL, hR]
    exact congrFun (fpsRing.mul_assoc a' b' c') k.val
  one_mul := fun a => by
    funext k
    have h := boolSum_single (k.val + 1) 0 (Nat.zero_lt_succ k.val)
      (fun i => if hi : i ≤ k.val then decide (i = 0) && a ⟨k.val - i, by omega⟩ else false)
      (fun i hi hne => by
        have hij : i ≤ k.val := by omega
        rw [dif_pos hij]
        have : decide (i = 0) = false := decide_eq_false hne
        rw [this]; rfl)
    rw [h, dif_pos (Nat.zero_le k.val)]
    simp only [Nat.sub_zero, decide_true, Bool.true_and]
  mul_one := fun a => by
    funext k
    have h := boolSum_single (k.val + 1) k.val (Nat.lt_succ_self k.val)
      (fun i => if hi : i ≤ k.val then a ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ && decide (k.val - i = 0) else false)
      (fun i hi hne => by
        have hij : i ≤ k.val := by omega
        rw [dif_pos hij]
        have hne' : k.val - i ≠ 0 := by omega
        have : decide (k.val - i = 0) = false := decide_eq_false hne'
        rw [this]; cases a ⟨i, Nat.lt_of_le_of_lt hij k.isLt⟩ <;> rfl)
    rw [h, dif_pos (Nat.le_refl k.val)]
    simp only [Nat.sub_self, decide_true, Bool.and_true]
  left_distrib := fun a b c => by
    funext k
    rw [← boolSum_add]
    apply boolSum_congr (k.val + 1); intro i hi
    have hij : i ≤ k.val := by omega
    simp only [dif_pos hij]
    cases a ⟨i, Nat.lt_of_le_of_lt hij k.isLt⟩ <;>
    cases b ⟨k.val - i, by omega⟩ <;>
    cases c ⟨k.val - i, by omega⟩ <;> rfl
  right_distrib := fun a b c => by
    funext k
    rw [← boolSum_add]
    apply boolSum_congr (k.val + 1); intro i hi
    have hij : i ≤ k.val := by omega
    simp only [dif_pos hij]
    cases a ⟨i, Nat.lt_of_le_of_lt hij k.isLt⟩ <;>
    cases b ⟨i, Nat.lt_of_le_of_lt hij k.isLt⟩ <;>
    cases c ⟨k.val - i, by omega⟩ <;> rfl
  mul_comm := fun a b => by
    funext k
    rw [← boolSum_rev (k.val + 1) (fun i => if hi : i ≤ k.val then a ⟨i, Nat.lt_of_le_of_lt hi k.isLt⟩ && b ⟨k.val - i, by omega⟩ else false)]
    apply boolSum_congr (k.val + 1); intro i hi
    have hij : i ≤ k.val := by omega
    have hrev : k.val + 1 - 1 - i ≤ k.val := by omega
    rw [dif_pos hrev, dif_pos hij]
    have h1 : (⟨k.val + 1 - 1 - i, Nat.lt_of_le_of_lt hrev k.isLt⟩ : Fin (m + 1)) = ⟨k.val - i, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have h2 : (⟨k.val - (k.val + 1 - 1 - i), by omega⟩ : Fin (m + 1)) = ⟨i, Nat.lt_of_le_of_lt hij k.isLt⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [h1, h2, Bool.and_comm]

private theorem fpsTrunc_pow_vanish (m : Nat) (x : (fpsTruncRing m).Carrier)
    (hx0 : x ⟨0, Nat.zero_lt_succ m⟩ = false) :
    ∀ (p : Nat) (k : Fin (m + 1)), k.val < p → ringPow (fpsTruncRing m) x p k = false := by
  intro p
  induction p with
  | zero => intro k hk; omega
  | succ p ih =>
    intro k hk
    dsimp only [ringPow, fpsTruncRing]
    apply boolSum_zero (k.val + 1); intro i hi
    have hij : i ≤ k.val := by omega
    rw [dif_pos hij]
    by_cases hip : i < p
    · have h_ih : ringPow (fpsTruncRing m) x p ⟨i, Nat.lt_of_le_of_lt hij k.isLt⟩ = false :=
        ih ⟨i, Nat.lt_of_le_of_lt hij k.isLt⟩ hip
      dsimp only [fpsTruncRing] at h_ih
      rw [h_ih]; rfl
    · have hk0 : k.val - i = 0 := by omega
      have hidx : (⟨k.val - i, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext (by dsimp only; exact hk0)
      rw [hidx, hx0, Bool.and_false]

private def fpsTruncArtin (m : Nat) : LocalArtinAlg f2CommRing where
  ring := fpsTruncRing m
  structMap :=
    { toFun := fun c k => if k.val = 0 then c else false
      map_one := by funext k; dsimp only [fpsTruncRing, f2CommRing]; by_cases hk : k.val = 0 <;> simp [hk]
      map_add := fun a b => by funext k; dsimp only [fpsTruncRing, f2CommRing]; by_cases hk : k.val = 0 <;> simp [hk]
      map_mul := fun a b => by
        funext k
        dsimp only [fpsTruncRing, f2CommRing]
        by_cases hk : k.val = 0
        · have hk0 : k = ⟨0, Nat.zero_lt_succ m⟩ := by ext; exact hk
          subst hk0
          dsimp only [boolSum]
          rw [dif_pos (Nat.le_refl 0)]
          cases a <;> cases b <;> rfl
        · simp only [if_neg hk]
          symm
          apply boolSum_zero (k.val + 1); intro i hi
          have hij : i ≤ k.val := by omega
          rw [dif_pos hij]
          by_cases hi0 : i = 0
          · subst hi0
            have hki : k.val - 0 ≠ 0 := by omega
            dsimp only [f2CommRing] at a b
            have h0 : (if 0 = 0 then a else false) = a := if_pos rfl
            have h1 : (if k.val - 0 = 0 then b else false) = false := if_neg hki
            rw [h0, h1, Bool.and_false]
          · simp [hi0] }
  resMap :=
    { toFun := fun f => f ⟨0, Nat.zero_lt_succ m⟩
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun a b => by
        dsimp only [fpsTruncRing, f2CommRing, boolSum]
        rw [dif_pos (Nat.le_refl 0)]
        cases a ⟨0, Nat.zero_lt_succ m⟩ <;> cases b ⟨0, Nat.zero_lt_succ m⟩ <;> rfl }
  res_struct := fun c => rfl
  nilpotent := fun x hx => ⟨m + 1, by
    funext k
    exact fpsTrunc_pow_vanish m x hx (m + 1) k k.isLt⟩

private def fpsAlg : LocalAlg f2CommRing where
  ring := fpsRing
  structMap :=
    { toFun := fun c n => if n = 0 then c else false
      map_one := by funext n; cases n <;> rfl
      map_add := fun a b => by funext n; cases n <;> rfl
      map_mul := fun a b => by
        funext n
        dsimp only [fpsRing, f2CommRing, fpsMul]
        cases n with
        | zero => dsimp only [boolSum]; cases a <;> cases b <;> rfl
        | succ n =>
          symm
          apply boolSum_zero (n + 2); intro i _
          cases i with
          | zero => simp; cases a <;> rfl
          | succ i => rfl }
  resMap :=
    { toFun := fun f => f 0
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun a b => by dsimp only [fpsRing, f2CommRing, fpsMul, boolSum]; cases a 0 <;> cases b 0 <;> rfl }
  res_struct := fun c => rfl

private def fpsPro : ProArtinSystem f2CommRing where
  obj := fpsTruncArtin
  trans n :=
    { hom :=
        { toFun := fun f k => f ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
          map_one := rfl
          map_add := fun _ _ => rfl
          map_mul := fun _ _ => rfl }
      comm_struct := fun c => by funext k; rfl
      comm_res := fun f => rfl }

private def fpsProj (n : Nat) : LocalAlgHom fpsAlg (fpsPro.obj n).toLocalAlg where
  hom :=
    { toFun := fun f k => f k.val
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun a b => by
        funext k
        dsimp only [fpsAlg, fpsRing, fpsMul, fpsPro, fpsTruncArtin, fpsTruncRing]
        apply boolSum_congr (k.val + 1); intro i hi
        have hij : i ≤ k.val := by omega
        rw [dif_pos hij] }
  comm_struct := fun c => by funext k; rfl
  comm_res := fun f => rfl

private def fpsT : fpsAlg.ring.Carrier := fun n => decide (n = 1)

private theorem fpsT_pow (m : Nat) :
    ringPow fpsAlg.ring fpsT m = fun n => decide (n = m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext n
    dsimp only [ringPow]
    rw [ih]
    dsimp only [fpsAlg, fpsRing, fpsMul]
    by_cases hn : n = m + 1
    · subst hn
      rw [boolSum_single (m + 2) m (by omega)
        (fun i => decide (i = m) && fpsT (m + 1 - i))
        (fun i _ hne => by rw [decide_eq_false hne]; rfl)]
      dsimp only [fpsT]
      have h1 : m + 1 - m = 1 := by omega
      rw [h1]
      simp
    · rw [decide_eq_false hn]
      apply boolSum_zero (n + 1); intro i _
      by_cases him : i = m
      · rw [him]
        have h1 : n - m ≠ 1 := by omega
        simp [fpsT, h1]
      · rw [decide_eq_false him]; rfl

private def fpsShift (k : Nat) (f : Nat → Bool) : Nat → Bool := fun i => f (i + k)

private def fpsPad (m : Nat) (y : Fin (m + 1) → Bool) : Nat → Bool :=
  fun i => if h : i < m + 1 then y ⟨i, h⟩ else false

private theorem fps_decomp (m : Nat) (f : Nat → Bool) :
    f = fpsAlg.ring.add (fpsPad m (fun k => f k.val))
          (fpsAlg.ring.mul (ringPow fpsAlg.ring fpsT (m + 1)) (fpsShift (m + 1) f)) := by
  funext n
  rw [fpsT_pow (m + 1)]
  dsimp only [fpsAlg, fpsRing, fpsMul]
  by_cases hn : n < m + 1
  · have hpad : fpsPad m (fun k => f k.val) n = f n := dif_pos hn
    have hmul : boolSum (n + 1) (fun i => decide (i = m + 1) && fpsShift (m + 1) f (n - i)) = false :=
      boolSum_zero (n + 1) (fun i hi => by
        have hne : i ≠ m + 1 := by omega
        rw [decide_eq_false hne]; rfl)
    rw [hpad, hmul]
    cases f n <;> rfl
  · have hpad : fpsPad m (fun k => f k.val) n = false := dif_neg hn
    have hm1 : m + 1 < n + 1 := by omega
    have hmul := boolSum_single (n + 1) (m + 1) hm1
      (fun i => decide (i = m + 1) && fpsShift (m + 1) f (n - i))
      (fun i _ hne => by rw [decide_eq_false hne]; rfl)
    rw [hpad, hmul]
    have hsh : fpsShift (m + 1) f (n - (m + 1)) = f n := by
      dsimp only [fpsShift]; congr 1; omega
    rw [hsh, decide_eq_true rfl, Bool.true_and]
    cases f n <;> rfl

private theorem ringPow_hom_comm {R S : CommARing} (h : CommARingHom R S) (x : R.Carrier) (m : Nat) :
    h.toFun (ringPow R x m) = ringPow S (h.toFun x) m := by
  induction m with
  | zero => exact h.map_one
  | succ m ih =>
    dsimp only [ringPow]
    rw [h.map_mul, ih]

private def f2PowerSeries : CompleteNoethLocal f2CommRing where
  alg := fpsAlg
  pro := fpsPro
  proj := fpsProj
  proj_compat := fun _ => rfl
  proj_surj := fun n y => ⟨fpsPad n y, by
    funext k
    dsimp only [fpsProj, fpsPad]
    exact dif_pos k.isLt⟩
  complete := fun y hy => ⟨fun k => y k ⟨k, Nat.lt_succ_self k⟩, fun n => by
    funext k
    have hcompat : ∀ (d m n' : Nat) (h : m + d = n') (k' : Fin (n' + 1)),
        k'.val = m → y n' k' = y m ⟨m, Nat.lt_succ_self m⟩ := by
      intro d
      induction d with
      | zero =>
        intro m n' h k' hk'
        subst h
        have hkeq : k' = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk'
        rw [hkeq]
        rfl
      | succ d ih =>
        intro m n' h k' hk'
        subst h
        have hstep := congrFun (hy (m + d)) ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m d)⟩
        dsimp only [fpsPro] at hstep
        have hkeq : k' = ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m (d + 1))⟩ := Fin.ext hk'
        rw [hkeq]
        change y (m + d + 1) ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m (d + 1))⟩ = _
        rw [hstep]
        exact ih m (m + d) rfl ⟨m, Nat.lt_succ_of_le (Nat.le_add_right m d)⟩ rfl
    have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    exact (hcompat (n - k.val) k.val n (Nat.add_sub_of_le hk_le) k rfl).symm, fun x' hx' => by
    funext k
    have h := congrFun (hx' k) ⟨k, Nat.lt_succ_self k⟩
    exact h⟩
  lift_cont := fun Q g => by
    have hT0 : Q.resMap.toFun (g.hom.toFun fpsT) = false := by
      rw [g.comm_res]; rfl
    obtain ⟨m, hm⟩ := Q.nilpotent (g.hom.toFun fpsT) hT0
    have hm1 : ringPow Q.ring (g.hom.toFun fpsT) (m + 1) = Q.ring.zero := by
      dsimp only [ringPow]
      rw [hm]
      have hadd : Q.ring.add (Q.ring.mul (g.hom.toFun fpsT) Q.ring.zero)
          (Q.ring.mul (g.hom.toFun fpsT) Q.ring.zero) =
          Q.ring.mul (g.hom.toFun fpsT) Q.ring.zero := by
        rw [← Q.ring.left_distrib, Q.ring.zero_add]
      have h2 := congrArg (fun t => Q.ring.add (Q.ring.neg (Q.ring.mul (g.hom.toFun fpsT) Q.ring.zero)) t) hadd
      rw [← Q.ring.add_assoc, Q.ring.add_left_neg, Q.ring.zero_add] at h2
      exact (Q.ring.mul_comm _ _).trans h2
    have hkill : ∀ f : Nat → Bool, g.hom.toFun f = g.hom.toFun (fpsPad m (fun k => f k.val)) := by
      intro f
      have hz : Q.ring.mul Q.ring.zero (g.hom.toFun (fpsShift (m + 1) f)) = Q.ring.zero := by
        have hadd : Q.ring.add (Q.ring.mul Q.ring.zero (g.hom.toFun (fpsShift (m + 1) f)))
            (Q.ring.mul Q.ring.zero (g.hom.toFun (fpsShift (m + 1) f))) =
            Q.ring.mul Q.ring.zero (g.hom.toFun (fpsShift (m + 1) f)) := by
          rw [← Q.ring.right_distrib, Q.ring.zero_add]
        have h2 := congrArg (fun t => Q.ring.add (Q.ring.neg (Q.ring.mul Q.ring.zero (g.hom.toFun (fpsShift (m + 1) f)))) t) hadd
        rw [← Q.ring.add_assoc, Q.ring.add_left_neg, Q.ring.zero_add] at h2
        exact h2
      calc g.hom.toFun f
          = g.hom.toFun (fpsAlg.ring.add (fpsPad m (fun k => f k.val))
              (fpsAlg.ring.mul (ringPow fpsAlg.ring fpsT (m + 1)) (fpsShift (m + 1) f))) :=
            congrArg g.hom.toFun (fps_decomp m f)
        _ = Q.ring.add (g.hom.toFun (fpsPad m (fun k => f k.val)))
              (Q.ring.mul (g.hom.toFun (ringPow fpsAlg.ring fpsT (m + 1))) (g.hom.toFun (fpsShift (m + 1) f))) := by
            exact (g.hom.map_add _ _).trans (congrArg (Q.ring.add _) (g.hom.map_mul _ _))
        _ = Q.ring.add (g.hom.toFun (fpsPad m (fun k => f k.val))) Q.ring.zero := by
            rw [ringPow_hom_comm g.hom fpsT (m + 1), hm1, hz]
        _ = g.hom.toFun (fpsPad m (fun k => f k.val)) := Q.ring.add_zero _
    refine ⟨m, {
      hom :=
        { toFun := fun y => g.hom.toFun (fpsPad m y)
          map_one := by
            change g.hom.toFun (fpsPad m (fun k => fpsAlg.ring.one k.val)) = Q.ring.one
            rw [← hkill fpsAlg.ring.one, g.hom.map_one]
          map_add := fun a b => by
            have h1 : fpsPad m ((fpsPro.obj m).ring.add a b) =
                fpsAlg.ring.add (fpsPad m a) (fpsPad m b) := by
              funext i
              by_cases hi : i < m + 1
              · dsimp only [fpsPad, fpsPro, fpsTruncArtin, fpsTruncRing, fpsAlg, fpsRing]
                rw [dif_pos hi, dif_pos hi, dif_pos hi]
              · dsimp only [fpsPad, fpsPro, fpsTruncArtin, fpsTruncRing, fpsAlg, fpsRing]
                rw [dif_neg hi, dif_neg hi, dif_neg hi]
                rfl
            rw [h1]
            exact g.hom.map_add (fpsPad m a) (fpsPad m b)
          map_mul := fun a b => by
            have h1 : (fpsPro.obj m).ring.mul a b =
                (fun k : Fin (m + 1) => fpsAlg.ring.mul (fpsPad m a) (fpsPad m b) k.val) := by
              funext k
              dsimp only [fpsPro, fpsTruncArtin, fpsTruncRing, fpsAlg, fpsRing, fpsMul, fpsPad]
              apply boolSum_congr (k.val + 1); intro i hi
              have hij : i ≤ k.val := by omega
              rw [dif_pos hij, dif_pos (Nat.lt_of_le_of_lt hij k.isLt), dif_pos (by omega)]
            rw [h1, ← hkill (fpsAlg.ring.mul (fpsPad m a) (fpsPad m b))]
            exact g.hom.map_mul (fpsPad m a) (fpsPad m b) }
      comm_struct := fun c => by
        change g.hom.toFun (fpsPad m (fun k => fpsAlg.structMap.toFun c k.val)) = Q.structMap.toFun c
        rw [← hkill (fpsAlg.structMap.toFun c), g.comm_struct]
      comm_res := fun y =>
        (g.comm_res (fpsPad m y)).trans (by
          dsimp only [fpsAlg, fpsPad, fpsPro, fpsTruncArtin]
          rw [dif_pos (Nat.zero_lt_succ m)]) }, ?_⟩
    apply localAlgHom_ext_thm; intro f
    exact (hkill f).symm
  cotangDim := 1
  cotangGen := fun _ => fpsT
  cotangGen_in_m := fun _ => rfl
  cotangSpan := fun x hx => by
    refine ⟨fun _ => x 1, 1, fun _ => fpsT, fun _ => (fun k => if k = 0 then false else x (k + 1)),
      fun _ => ⟨rfl, rfl⟩, ?_⟩
    funext n
    dsimp only [finSum, fpsAlg, fpsRing, fpsMul]
    simp only [Bool.false_xor]
    cases n with
    | zero =>
      dsimp only [boolSum, fpsT]
      have hx0 : x 0 = false := hx
      rw [hx0]
      cases x 1 <;> rfl
    | succ n =>
      cases n with
      | zero =>
        dsimp only [boolSum, fpsT]
        cases x 1 <;> rfl
      | succ n =>
        have h1 : boolSum (n + 3) (fun i => (if i = 0 then x 1 else false) && fpsT (n + 2 - i)) = false := by
          apply boolSum_zero (n + 3); intro i _
          cases i with
          | zero => simp [fpsT]
          | succ i => rfl
        have h2 := boolSum_single (n + 3) 1 (by omega)
          (fun i => fpsT i && (if n + 2 - i = 0 then false else x (n + 2 - i + 1)))
          (fun i _ hne => by
            have : fpsT i = false := decide_eq_false hne
            rw [this]; rfl)
        rw [h1, h2]
        have ha : n + 2 - 1 ≠ 0 := by omega
        have hb : n + 2 - 1 + 1 = n + 2 := by omega
        simp only [fpsT, decide_true, Bool.true_and, if_neg ha, hb]
        cases x (n + 2) <;> rfl

private theorem part3_positive_witness :
    ∃ R : CompleteNoethLocal f2CommRing,
      R.cotangDim = 1 ∧
      (∀ n : Nat, ∃ x y : (R.pro.obj (n + 1)).ring.Carrier,
        x ≠ y ∧ (R.pro.trans n).hom.toFun x = (R.pro.trans n).hom.toFun y) ∧
      (∃ E : Equiv (LocalAlgHom R.alg R.alg) (ProHom R.pro R.pro),
        ∀ f : LocalAlgHom R.alg R.alg, IsPhiMor f (E.toFun f)) := by
  refine ⟨f2PowerSeries, rfl, fun n => ?_, part1_full_faithful f2CommRing f2PowerSeries f2PowerSeries⟩
  refine ⟨fun k => decide (k.val = n + 1), fun _ => false, ?_, ?_⟩
  · intro heq
    have h := congrFun heq ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    simp at h
  · funext k
    dsimp only [f2PowerSeries, fpsPro]
    exact decide_eq_false (Nat.ne_of_lt k.isLt)

/-! ### Part 4 Helpers: F_2[T_0, T_1, ...]/(T_i T_j) -/

private def sqZeroRing (n : Nat) : CommARing where
  Carrier := Bool × (Fin n → Bool)
  zero := (false, fun _ => false)
  one := (true, fun _ => false)
  add := fun p q => (xor p.1 q.1, fun i => xor (p.2 i) (q.2 i))
  neg := fun p => p
  mul := fun p q => (p.1 && q.1, fun i => xor (p.1 && q.2 i) (q.1 && p.2 i))
  add_assoc := fun a b c => Prod.ext
    (by dsimp only; cases a.1 <;> cases b.1 <;> cases c.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.2 i <;> cases b.2 i <;> cases c.2 i <;> rfl)
  zero_add := fun a => Prod.ext
    (by dsimp only; cases a.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.2 i <;> rfl)
  add_zero := fun a => Prod.ext
    (by dsimp only; cases a.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.2 i <;> rfl)
  add_left_neg := fun a => Prod.ext
    (by dsimp only; cases a.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.2 i <;> rfl)
  add_comm := fun a b => Prod.ext
    (by dsimp only; cases a.1 <;> cases b.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.2 i <;> cases b.2 i <;> rfl)
  mul_assoc := fun a b c => Prod.ext
    (by dsimp only; cases a.1 <;> cases b.1 <;> cases c.1 <;> rfl)
    (funext fun i => by
      dsimp only
      cases a.1 <;> cases b.1 <;> cases c.1 <;>
      cases a.2 i <;> cases b.2 i <;> cases c.2 i <;> rfl)
  one_mul := fun a => Prod.ext
    (by dsimp only; cases a.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.1 <;> cases a.2 i <;> rfl)
  mul_one := fun a => Prod.ext
    (by dsimp only; cases a.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.1 <;> cases a.2 i <;> rfl)
  left_distrib := fun a b c => Prod.ext
    (by dsimp only; cases a.1 <;> cases b.1 <;> cases c.1 <;> rfl)
    (funext fun i => by
      dsimp only
      cases a.1 <;> cases b.1 <;> cases c.1 <;>
      cases a.2 i <;> cases b.2 i <;> cases c.2 i <;> rfl)
  right_distrib := fun a b c => Prod.ext
    (by dsimp only; cases a.1 <;> cases b.1 <;> cases c.1 <;> rfl)
    (funext fun i => by
      dsimp only
      cases a.1 <;> cases b.1 <;> cases c.1 <;>
      cases a.2 i <;> cases b.2 i <;> cases c.2 i <;> rfl)
  mul_comm := fun a b => Prod.ext
    (by dsimp only; cases a.1 <;> cases b.1 <;> rfl)
    (funext fun i => by dsimp only; cases a.1 <;> cases b.1 <;> cases a.2 i <;> cases b.2 i <;> rfl)

private def sqZeroArtin (n : Nat) : LocalArtinAlg f2CommRing where
  ring := sqZeroRing n
  structMap :=
    { toFun := fun c => (c, fun _ => false)
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun a b => Prod.ext rfl (funext fun _ => by cases a <;> cases b <;> rfl) }
  resMap :=
    { toFun := fun p => p.1
      map_one := rfl
      map_add := fun _ _ => rfl
      map_mul := fun _ _ => rfl }
  res_struct := fun _ => rfl
  nilpotent := fun x hx => ⟨2, by
    dsimp only [ringPow, sqZeroRing] at hx ⊢
    rw [hx]
    exact Prod.ext rfl (funext fun i => by cases x.2 i <;> rfl)⟩

private def infSquareZeroPro : ProArtinSystem f2CommRing where
  obj := sqZeroArtin
  trans _ :=
    { hom :=
        { toFun := fun p => (p.1, fun i => p.2 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
          map_one := rfl
          map_add := fun _ _ => rfl
          map_mul := fun _ _ => rfl }
      comm_struct := fun _ => rfl
      comm_res := fun _ => rfl }

private def finVecToFin : ∀ (n : Nat), Equiv (Fin n → Bool) (Fin (2 ^ n))
  | 0 =>
    { toFun := fun _ => ⟨0, by decide⟩
      invFun := fun _ => Fin.elim0
      left_inv := fun _ => funext fun x => Fin.elim0 x
      right_inv := fun k => by ext; have := k.isLt; omega }
  | n + 1 =>
    let e := finVecToFin n
    { toFun := fun v =>
        let rest := (e.toFun (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val
        if v ⟨n, Nat.lt_succ_self n⟩ then
          ⟨rest + 2 ^ n, by
            have h1 := (e.toFun (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
            have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
              rw [Nat.pow_succ]; omega
            omega⟩
        else
          ⟨rest, by
            have h1 := (e.toFun (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
            have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
              rw [Nat.pow_succ]; omega
            omega⟩
      invFun := fun k i =>
        if hi : i.val < n then
          e.invFun ⟨k.val % (2 ^ n), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ⟨i.val, hi⟩
        else
          decide (2 ^ n ≤ k.val)
      left_inv := fun v => by
        funext i
        dsimp only
        have hlt := (e.toFun (fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).isLt
        let idx : Fin (2 ^ (n + 1)) :=
          if v ⟨n, Nat.lt_succ_self n⟩ = true then
            ⟨(e.toFun (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val + 2 ^ n,
              by
                have h1 := (e.toFun (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
                have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
                omega⟩
          else
            ⟨(e.toFun (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).val,
              by
                have h1 := (e.toFun (fun i : Fin n => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)).isLt
                have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
                omega⟩
        change (if hi : i.val < n then
            e.invFun ⟨idx.val % 2 ^ n, Nat.mod_lt idx.val (Nat.pow_pos (by decide))⟩ ⟨i.val, hi⟩
          else
            decide (2 ^ n ≤ idx.val)) = v i
        by_cases hi : i.val < n
        · rw [dif_pos hi]
          have hmod : idx.val % 2 ^ n =
              (e.toFun (fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)).val := by
            dsimp only [idx]
            by_cases hlast : v ⟨n, Nat.lt_succ_self n⟩ = true
            · simp only [if_pos hlast]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
            · simp only [if_neg hlast]
              exact Nat.mod_eq_of_lt hlt
          have hfin : (⟨idx.val % 2 ^ n, Nat.mod_lt idx.val (Nat.pow_pos (by decide))⟩ : Fin (2 ^ n)) =
              e.toFun (fun j : Fin n => v ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) := by
            ext; exact hmod
          rw [hfin, e.left_inv]
        · rw [dif_neg hi]
          have hival : i.val = n := Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi)
          have hin : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hival
          rw [hin]
          dsimp only [idx]
          by_cases hlast : v ⟨n, Nat.lt_succ_self n⟩ = true
          · simp only [hlast, ite_true]
            exact decide_eq_true (Nat.le_add_left _ _)
          · have hfalse : v ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr hlast
            simp only [hfalse, Bool.false_eq_true, ite_false]
            exact decide_eq_false (Nat.not_le.mpr hlt)
      right_inv := fun k => by
        dsimp only
        have hsub : (fun i : Fin n =>
            if hi : i.val < n then
              e.invFun ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ⟨i.val, hi⟩
            else decide (2 ^ n ≤ k.val)) =
            e.invFun ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ := by
          funext i; rw [dif_pos i.isLt]
        have hrv : (e.toFun (e.invFun ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).val =
            k.val % 2 ^ n := congrArg Fin.val (e.right_inv _)
        simp only [dif_neg (Nat.lt_irrefl n), hsub]
        ext
        by_cases hk : 2 ^ n ≤ k.val
        · simp only [decide_eq_true hk, ite_true, hrv]
          have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
          have hlt := k.isLt
          have hmod : k.val % 2 ^ n = k.val - 2 ^ n := by
            rw [Nat.mod_eq_sub_mod hk, Nat.mod_eq_of_lt (by omega)]
          omega
        · simp only [decide_eq_false hk, Bool.false_eq_true, ite_false, hrv]
          exact Nat.mod_eq_of_lt (Nat.not_le.mp hk) }

private def sqZeroCarrierEquiv (n : Nat) :
    Equiv ((infSquareZeroPro.obj n).ring.Carrier) (Fin (2 ^ (n + 1))) where
  toFun p :=
    let rest := (finVecToFin n).toFun p.2
    if p.1 then
      ⟨rest.val + 2 ^ n, by
        have h1 := rest.isLt
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        omega⟩
    else
      ⟨rest.val, by
        have h1 := rest.isLt
        have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
        omega⟩
  invFun k :=
    (decide (2 ^ n ≤ k.val),
     (finVecToFin n).invFun ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
  left_inv p := by
    dsimp only
    have hlt := ((finVecToFin n).toFun p.2).isLt
    cases hp : p.1
    · simp only [Bool.false_eq_true, ite_false]
      apply Prod.ext
      · dsimp only
        rw [hp]
        exact decide_eq_false (Nat.not_le.mpr hlt)
      · dsimp only
        have hfin : (⟨((finVecToFin n).toFun p.2).val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ n)) =
            (finVecToFin n).toFun p.2 := by ext; dsimp only; exact Nat.mod_eq_of_lt hlt
        rw [hfin, (finVecToFin n).left_inv]
    · simp only [ite_true]
      apply Prod.ext
      · dsimp only
        rw [hp]
        exact decide_eq_true (Nat.le_add_left _ _)
      · dsimp only
        have hfin : (⟨(((finVecToFin n).toFun p.2).val + 2 ^ n) % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ : Fin (2 ^ n)) =
            (finVecToFin n).toFun p.2 := by
          ext; dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hfin, (finVecToFin n).left_inv]
  right_inv k := by
    dsimp only
    have hrv : ((finVecToFin n).toFun ((finVecToFin n).invFun
        ⟨k.val % 2 ^ n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)).val = k.val % 2 ^ n :=
      congrArg Fin.val ((finVecToFin n).right_inv _)
    ext
    by_cases hk : 2 ^ n ≤ k.val
    · simp only [decide_eq_true hk, ite_true, hrv]
      have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have hlt := k.isLt
      have hmod : k.val % 2 ^ n = k.val - 2 ^ n := by
        rw [Nat.mod_eq_sub_mod hk, Nat.mod_eq_of_lt (by omega)]
      omega
    · simp only [decide_eq_false hk, Bool.false_eq_true, ite_false, hrv]
      exact Nat.mod_eq_of_lt (Nat.not_le.mp hk)

private theorem no_surj_fin : ∀ (n m : Nat), n < m →
    ∀ f : Fin n → Fin m, ¬ (∀ y : Fin m, ∃ x : Fin n, f x = y) := by
  intro n
  induction n with
  | zero =>
    intro m hm f hsurj
    obtain ⟨x, _⟩ := hsurj ⟨0, hm⟩
    exact Fin.elim0 x
  | succ n ih =>
    intro m hm f hsurj
    let y0 := f ⟨n, Nat.lt_succ_self n⟩
    let g : Fin n → Fin (m - 1) := fun i =>
      let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      if hlt : y.val < y0.val then
        ⟨y.val, by have := y0.isLt; omega⟩
      else if hgt : y0.val < y.val then
        ⟨y.val - 1, by have := y.isLt; omega⟩
      else
        ⟨0, by omega⟩
    apply ih (m - 1) (by omega) g
    intro z
    have hzlt := z.isLt
    let y : Fin m := if hz : z.val < y0.val then
      ⟨z.val, by have := y0.isLt; omega⟩
    else
      ⟨z.val + 1, by omega⟩
    have hy_val : y.val = if z.val < y0.val then z.val else z.val + 1 := by
      dsimp only [y]
      by_cases hz : z.val < y0.val
      · rw [dif_pos hz, if_pos hz]
      · rw [dif_neg hz, if_neg hz]
    have hy_ne : y ≠ y0 := by
      intro heq
      have hv := congrArg Fin.val heq
      rw [hy_val] at hv
      by_cases hz : z.val < y0.val
      · rw [if_pos hz] at hv; omega
      · rw [if_neg hz] at hv; omega
    obtain ⟨x, hx⟩ := hsurj y
    have hxn : x.val < n :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp x.isLt) (fun heq =>
        hy_ne (by rw [← hx]; exact congrArg f (Fin.ext heq)))
    refine ⟨⟨x.val, hxn⟩, ?_⟩
    have hfx : (f ⟨x.val, Nat.lt_succ_of_lt hxn⟩).val = y.val :=
      congrArg Fin.val (by
        have hx' : (⟨x.val, Nat.lt_succ_of_lt hxn⟩ : Fin (n + 1)) = x := by ext; rfl
        rw [hx']; exact hx)
    ext
    dsimp only [g]
    by_cases hlt : (f ⟨x.val, Nat.lt_succ_of_lt hxn⟩).val < y0.val
    · rw [dif_pos hlt]
      dsimp only
      rw [hfx, hy_val]
      have hz : z.val < y0.val := by rw [hfx, hy_val] at hlt; by_cases h : z.val < y0.val <;> simp_all; omega
      rw [if_pos hz]
    · have hne : (f ⟨x.val, Nat.lt_succ_of_lt hxn⟩).val ≠ y0.val := by
        rw [hfx]; intro heq; exact hy_ne (Fin.ext heq)
      have hgt : y0.val < (f ⟨x.val, Nat.lt_succ_of_lt hxn⟩).val := by omega
      rw [dif_neg hlt, dif_pos hgt]
      dsimp only
      rw [hfx, hy_val]
      have hnz : ¬ z.val < y0.val := by rw [hfx, hy_val] at hgt; by_cases h : z.val < y0.val <;> simp_all
      rw [if_neg hnz]
      omega

private theorem infSquareZero_trans_surj (m : Nat) :
    ∀ (L : Nat) (hmL : m ≤ L) (y : (infSquareZeroPro.obj m).ring.Carrier),
      ∃ z : (infSquareZeroPro.obj L).ring.Carrier,
        (proTrans infSquareZeroPro hmL).hom.toFun z = y := by
  intro L hmL
  induction L generalizing m with
  | zero =>
    intro y
    have hm : m = 0 := Nat.eq_zero_of_le_zero hmL
    subst hm
    refine ⟨y, ?_⟩
    rw [proTrans_refl]
    rfl
  | succ L ih =>
    intro y
    by_cases hmL' : m ≤ L
    · obtain ⟨w, hw⟩ := ih m hmL' y
      let z : (infSquareZeroPro.obj (L + 1)).ring.Carrier :=
        (w.1, fun i => if hi : i.val < L then w.2 ⟨i.val, hi⟩ else false)
      refine ⟨z, ?_⟩
      rw [proTrans_step infSquareZeroPro hmL']
      dsimp only [localAlgHomComp]
      have htr : (infSquareZeroPro.trans L).hom.toFun z = w :=
        Prod.ext rfl (funext fun i => by dsimp only [infSquareZeroPro, z]; rw [dif_pos i.isLt])
      rw [htr, hw]
    · have hm : m = L + 1 := by omega
      subst hm
      refine ⟨y, ?_⟩
      rw [proTrans_refl]
      rfl

private theorem part4_negative_witness :
    ∃ A : ProArtinSystem f2CommRing,
      (∀ n : Nat, ∃ _ : Equiv (A.obj n).ring.Carrier (Fin (2 ^ (n + 1))),
        (∀ x y : (A.obj n).ring.Carrier,
          (A.obj n).resMap.toFun x = false →
          (A.obj n).resMap.toFun y = false →
          (A.obj n).ring.mul x y = (A.obj n).ring.zero)) ∧
      (¬ ∃ (R : CompleteNoethLocal f2CommRing), Nonempty (ProIso (phiObj R) A)) := by
  refine ⟨infSquareZeroPro, fun n => ⟨sqZeroCarrierEquiv n, fun x y hx hy => ?_⟩, ?_⟩
  · dsimp only [infSquareZeroPro, sqZeroArtin, sqZeroRing] at hx hy ⊢
    rw [hx, hy]
    exact Prod.ext rfl (funext fun _ => rfl)
  · rintro ⟨R, ⟨iso⟩⟩
    let d := R.cotangDim
    let m := d + 1
    obtain ⟨e, _, hspan⟩ := part2_obstruction f2CommRing R infSquareZeroPro iso m
      (infSquareZero_trans_surj m)
      (fun x y hx hy => by
        dsimp only [infSquareZeroPro, sqZeroArtin, sqZeroRing] at hx hy ⊢
        rw [hx, hy]
        exact Prod.ext rfl (funext fun _ => rfl))
    let linMap : (Fin d → Bool) → (Fin m → Bool) := fun c =>
      (finSum (infSquareZeroPro.obj m).ring
        (fun i => (infSquareZeroPro.obj m).ring.mul ((infSquareZeroPro.obj m).structMap.toFun (c i)) (e i))).2
    have hlin_surj : ∀ v : Fin m → Bool, ∃ c : Fin d → Bool, linMap c = v := by
      intro v
      obtain ⟨c, hc⟩ := hspan (false, v) rfl
      refine ⟨c, ?_⟩
      exact (congrArg Prod.snd hc).symm
    let f : Fin (2 ^ d) → Fin (2 ^ m) :=
      fun k => (finVecToFin m).toFun (linMap ((finVecToFin d).invFun k))
    have hf_surj : ∀ y : Fin (2 ^ m), ∃ x : Fin (2 ^ d), f x = y := by
      intro y
      obtain ⟨c, hc⟩ := hlin_surj ((finVecToFin m).invFun y)
      refine ⟨(finVecToFin d).toFun c, ?_⟩
      dsimp only [f]
      rw [(finVecToFin d).left_inv, hc, (finVecToFin m).right_inv]
    have hlt : 2 ^ d < 2 ^ m := by
      dsimp only [m]
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      omega
    exact no_surj_fin (2 ^ d) (2 ^ m) hlt f hf_surj


theorem OMA.solution : type_of% @OMA.S_mo_421133.main := by
  refine ⟨part1_full_faithful, part2_obstruction, part3_positive_witness, part4_negative_witness⟩
