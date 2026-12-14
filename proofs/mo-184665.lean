import OMAStatements.S_mo_184665

namespace OMA.P_mo_184665

open OMA.S_mo_184665

/-! ### Helper Lemmas for Groups, Simplicial Sets, and the Orbit/Fixed-Point Adjunction -/

private lemma mul_right_inv (G : DiscGroup) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  have h1 := G.mul_left_inv (G.inv a)
  have h2 := congrArg (fun z => G.mul z (G.mul a (G.inv a))) h1
  rw [G.one_mul, G.mul_assoc, ← G.mul_assoc (G.inv a) a (G.inv a),
      G.mul_left_inv, G.one_mul, G.mul_left_inv] at h2
  exact h2.symm

private lemma ssetHom_ext {X Y : SSet} {f g : SSetHom X Y}
    (h : ∀ (n : Nat) (x : X.obj n), f.app n x = g.app n x) : f = g := by
  cases f; cases g; congr 1; funext n x; exact h n x

private lemma gssetHom_ext {G : DiscGroup} {X Y : GSSet G} {f g : GSSetHom X Y}
    (h : ∀ (n : Nat) (x : X.toSSet.obj n), f.toSSetHom.app n x = g.toSSetHom.app n x) : f = g := by
  cases f; cases g; congr 1; exact ssetHom_ext h

private lemma simplexHom_ext {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i : Fin (m + 1), f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr 1; funext i; exact h i

/-- Left-to-right map of the adjunction Hom_{sSet^G}((G/H) x K, X) ~= Hom_{sSet}(K, X^H). -/
private def adjTo {G : DiscGroup} (H : DiscSubgroup G) {K : SSet} {X : GSSet G}
    (u : GSSetHom (orbitProd H K) X) : SSetHom K (fixedSSet H X) where
  app := fun n k => ⟨u.toSSetHom.app n (Quotient.mk (cosetSetoid H) G.one, k), fun h hh => by
    rw [← u.equiv n h (Quotient.mk (cosetSetoid H) G.one, k)]
    apply congrArg (u.toSSetHom.app n)
    refine Prod.ext ?_ rfl
    change Quotient.mk (cosetSetoid H) (G.mul h G.one) = Quotient.mk (cosetSetoid H) G.one
    rw [G.mul_one]
    apply Quotient.sound
    change H.mem (G.mul (G.inv h) G.one)
    rw [G.mul_one]
    exact H.inv_mem hh⟩
  nat := fun θ k => by
    dsimp only [fixedSSet]
    congr 1
    exact u.toSSetHom.nat θ (Quotient.mk (cosetSetoid H) G.one, k)

/-- Right-to-left map of the adjunction Hom_{sSet^G}((G/H) x K, X) ~= Hom_{sSet}(K, X^H). -/
private def adjFrom {G : DiscGroup} (H : DiscSubgroup G) {K : SSet} {X : GSSet G}
    (u : SSetHom K (fixedSSet H X)) : GSSetHom (orbitProd H K) X where
  toSSetHom := {
    app := fun n p =>
      Quotient.lift (fun g => X.act n g (u.app n p.2).val) (fun a b hab => by
        have hba : b = G.mul a (G.mul (G.inv a) b) := by
          rw [← G.mul_assoc, mul_right_inv G a, G.one_mul]
        rw [hba, X.act_mul, (u.app n p.2).property (G.mul (G.inv a) b) hab]) p.1
    nat := fun θ p => by
      cases p with
      | mk q k =>
        refine Quotient.inductionOn q (fun g => ?_)
        dsimp only [orbitProd]
        change X.act _ g (u.app _ (K.map θ k)).val = X.toSSet.map θ (X.act _ g (u.app _ k).val)
        rw [X.act_map, u.nat θ k]
        rfl
  }
  equiv := fun n g p => by
    cases p with
    | mk q k =>
      refine Quotient.inductionOn q (fun a => ?_)
      change X.act n (G.mul g a) (u.app n k).val = X.act n g (X.act n a (u.app n k).val)
      exact X.act_mul n g a (u.app n k).val

private lemma adj_left_inv {G : DiscGroup} (H : DiscSubgroup G) {K : SSet} {X : GSSet G}
    (u : GSSetHom (orbitProd H K) X) : adjFrom H (adjTo H u) = u := by
  apply gssetHom_ext
  intro n p
  cases p with
  | mk q k =>
    refine Quotient.inductionOn q (fun g => ?_)
    change X.act n g (u.toSSetHom.app n (Quotient.mk (cosetSetoid H) G.one, k)) =
           u.toSSetHom.app n (Quotient.mk (cosetSetoid H) g, k)
    rw [← u.equiv n g (Quotient.mk (cosetSetoid H) G.one, k)]
    apply congrArg (u.toSSetHom.app n)
    refine Prod.ext ?_ rfl
    change Quotient.mk (cosetSetoid H) (G.mul g G.one) = Quotient.mk (cosetSetoid H) g
    rw [G.mul_one]

private lemma adj_right_inv {G : DiscGroup} (H : DiscSubgroup G) {K : SSet} {X : GSSet G}
    (u : SSetHom K (fixedSSet H X)) : adjTo H (adjFrom H u) = u := by
  apply ssetHom_ext
  intro n k
  apply Subtype.ext
  change X.act n G.one (u.app n k).val = (u.app n k).val
  exact X.act_one n (u.app n k).val

private lemma adjTo_comp_left {G : DiscGroup} (H : DiscSubgroup G) {K L : SSet} {X : GSSet G}
    (i : SSetHom K L) (v : GSSetHom (orbitProd H L) X) :
    adjTo H (gssetComp v (orbitProdMap H i)) = ssetComp (adjTo H v) i := by
  apply ssetHom_ext
  intro n k
  rfl

private lemma adjTo_comp_right {G : DiscGroup} (H : DiscSubgroup G) {K : SSet} {X Y : GSSet G}
    (f : GSSetHom X Y) (u : GSSetHom (orbitProd H K) X) :
    adjTo H (gssetComp f u) = ssetComp (fixedMap H f) (adjTo H u) := by
  apply ssetHom_ext
  intro n k
  rfl

private lemma adjFrom_comp_left {G : DiscGroup} (H : DiscSubgroup G) {K L : SSet} {X : GSSet G}
    (i : SSetHom K L) (v : SSetHom L (fixedSSet H X)) :
    gssetComp (adjFrom H v) (orbitProdMap H i) = adjFrom H (ssetComp v i) := by
  apply gssetHom_ext
  intro n p
  cases p with
  | mk q k =>
    refine Quotient.inductionOn q (fun _ => rfl)

private lemma adjFrom_comp_right {G : DiscGroup} (H : DiscSubgroup G) {K : SSet} {X Y : GSSet G}
    (f : GSSetHom X Y) (u : SSetHom K (fixedSSet H X)) :
    gssetComp f (adjFrom H u) = adjFrom H (ssetComp (fixedMap H f) u) := by
  apply gssetHom_ext
  intro n p
  cases p with
  | mk q k =>
    refine Quotient.inductionOn q (fun g => ?_)
    change f.toSSetHom.app n (X.act n g (u.app n k).val) =
           Y.act n g (f.toSSetHom.app n (u.app n k).val)
    exact f.equiv n g (u.app n k).val

/-- Exact equivalence between RLP against (G/H) x i in sSet^G and RLP against i on H-fixed points. -/
private lemma rlp_orbitProd_iff {G : DiscGroup} (H : DiscSubgroup G) {K L : SSet}
    (i : SSetHom K L) {X Y : GSSet G} (f : GSSetHom X Y) :
    GSSetRLP (orbitProdMap H i) f ↔ SSetRLP i (fixedMap H f) := by
  constructor
  · intro hrlp u v hsq
    have hsq' : gssetComp f (adjFrom H u) = gssetComp (adjFrom H v) (orbitProdMap H i) := by
      rw [adjFrom_comp_right, adjFrom_comp_left, hsq]
    rcases hrlp (adjFrom H u) (adjFrom H v) hsq' with ⟨l, hl1, hl2⟩
    refine ⟨adjTo H l, ?_, ?_⟩
    · rw [← adjTo_comp_left, hl1, adj_right_inv]
    · rw [← adjTo_comp_right, hl2, adj_right_inv]
  · intro hrlp u v hsq
    have hsq' : ssetComp (fixedMap H f) (adjTo H u) = ssetComp (adjTo H v) i := by
      rw [← adjTo_comp_right, ← adjTo_comp_left, hsq]
    rcases hrlp (adjTo H u) (adjTo H v) hsq' with ⟨l, hl1, hl2⟩
    refine ⟨adjFrom H l, ?_, ?_⟩
    · rw [adjFrom_comp_left, hl1, adj_left_inv]
    · rw [adjFrom_comp_right, hl2, adj_left_inv]

private lemma isGMono_orbitProd {G : DiscGroup} (H : DiscSubgroup G) {K L : SSet}
    (i : SSetHom K L) (hinj : ∀ (n : Nat) (x y : K.obj n), i.app n x = i.app n y → x = y) :
    IsGMono (orbitProdMap H i) := by
  intro n p q hpq
  cases p; cases q
  have h1 := Prod.mk.inj hpq
  exact Prod.ext h1.1 (hinj n _ _ h1.2)

/-! ### Part 1: Trivial Fibrations vs. H-Fixed Points -/

private lemma part1 :
    ∀ (G : DiscGroup) (X Y : GSSet G) (f : GSSetHom X Y),
      ((∀ (H : DiscSubgroup G) (n : Nat), GSSetRLP (orbitProdMap H (boundaryIncl n)) f) ↔
        (∀ H : DiscSubgroup G, IsTrivKanFib (fixedMap H f))) ∧
      (IsInjTrivFib f → ∀ H : DiscSubgroup G, IsTrivKanFib (fixedMap H f)) := by
  intro G X Y f
  have hiff : (∀ (H : DiscSubgroup G) (n : Nat), GSSetRLP (orbitProdMap H (boundaryIncl n)) f) ↔
      (∀ H : DiscSubgroup G, IsTrivKanFib (fixedMap H f)) := by
    constructor
    · intro h H n
      exact (rlp_orbitProd_iff H (boundaryIncl n) f).mp (h H n)
    · intro h H n
      exact (rlp_orbitProd_iff H (boundaryIncl n) f).mpr (h H n)
  refine ⟨hiff, ?_⟩
  intro htriv H n
  have hmono : IsGMono (orbitProdMap H (boundaryIncl n)) :=
    isGMono_orbitProd H (boundaryIncl n) (fun _ x y hxy => Subtype.ext hxy)
  exact (rlp_orbitProd_iff H (boundaryIncl n) f).mp (htriv _ _ _ hmono)

/-! ### Part 2: Necessity of H-Fixed-Point Kan Fibrations for Injective Fibrations -/

/-- Transport a SimpHtpyRel along (G/H) x (-). -/
private lemma simpHtpyRel_orbitProd {G : DiscGroup} (H : DiscSubgroup G) {K L : SSet}
    {f g : SSetHom K L} (h : SimpHtpyRel f g) :
    SimpHtpyRel (orbitProdMap H f).toSSetHom (orbitProdMap H g).toSSetHom := by
  induction h with
  | refl f => exact SimpHtpyRel.refl _
  | step hs =>
    rcases hs with ⟨Ht, h0, h1⟩
    apply SimpHtpyRel.step
    refine ⟨{
      app := fun m p => (p.1.1, Ht.app m (p.1.2, p.2))
      nat := fun θ p => Prod.ext rfl (Ht.nat θ (p.1.2, p.2))
    }, ?_, ?_⟩
    · intro m p; exact Prod.ext rfl (h0 m p.2)
    · intro m p; exact Prod.ext rfl (h1 m p.2)
  | symm _ ih => exact SimpHtpyRel.symm ih
  | trans _ _ ih1 ih2 => exact SimpHtpyRel.trans ih1 ih2

private lemma isSimpHtpyEquiv_orbitProd {G : DiscGroup} (H : DiscSubgroup G) {K L : SSet}
    {i : SSetHom K L} (hi : IsSimpHtpyEquiv i) :
    IsSimpHtpyEquiv (orbitProdMap H i).toSSetHom := by
  rcases hi with ⟨r, hri, hir⟩
  refine ⟨(orbitProdMap H r).toSSetHom, ?_, ?_⟩
  · exact simpHtpyRel_orbitProd H hri
  · exact simpHtpyRel_orbitProd H hir

/-- Constant monotone map [m] -> [n] at vertex v. -/
private def constSimplex {n : Nat} (v : Fin (n + 1)) (m : Nat) : SimplexHom m n where
  toFun := fun _ => v
  mono := fun _ _ _ => Nat.le_refl _

/-- Vertex j != k in Fin (n + 2). -/
private def otherVertex {n : Nat} (k : Fin (n + 2)) : { j : Fin (n + 2) // j ≠ k } :=
  if h : k.val = 0 then
    ⟨⟨1, by omega⟩, fun heq => by have h' : (1 : Nat) = k.val := congrArg Fin.val heq; omega⟩
  else
    ⟨⟨0, by omega⟩, fun heq => by have h' : (0 : Nat) = k.val := congrArg Fin.val heq; omega⟩

/-- Monotone map max(θ(i), k) in [n + 1]. -/
private def maxWithK {n m : Nat} (k : Fin (n + 2)) (θ : SimplexHom m (n + 1)) : SimplexHom m (n + 1) where
  toFun := fun i => if (θ.toFun i).val ≤ k.val then k else θ.toFun i
  mono := fun i j hij => by
    have hθ := θ.mono i j hij
    split <;> split <;> omega

/-- Step 1 homotopy on stdSimplex (n + 1): id ~> max(-, k). -/
private def stdHtpy1 (n : Nat) (k : Fin (n + 2)) :
    SSetHom (ssetProd (stdSimplex (n + 1)) (stdSimplex 1)) (stdSimplex (n + 1)) where
  app := fun m p => {
    toFun := fun i =>
      if (p.2.toFun i).val = 0 then p.1.toFun i else (maxWithK k p.1).toFun i
    mono := fun i j hij => by
      have h1 := p.1.mono i j hij
      have h2 := p.2.mono i j hij
      have hm := (maxWithK k p.1).mono i j hij
      have hle : ∀ u : Fin (m + 1), (p.1.toFun u).val ≤ ((maxWithK k p.1).toFun u).val := by
        intro u; dsimp only [maxWithK]; split <;> omega
      have hlej := hle j
      split <;> split <;> omega
  }
  nat := fun _ _ => rfl

/-- Step 2 homotopy on stdSimplex (n + 1): const_k ~> max(-, k). -/
private def stdHtpy2 (n : Nat) (k : Fin (n + 2)) :
    SSetHom (ssetProd (stdSimplex (n + 1)) (stdSimplex 1)) (stdSimplex (n + 1)) where
  app := fun m p => {
    toFun := fun i =>
      if (p.2.toFun i).val = 0 then k else (maxWithK k p.1).toFun i
    mono := fun i j hij => by
      have h2 := p.2.mono i j hij
      have hm := (maxWithK k p.1).mono i j hij
      have hge : ∀ u : Fin (m + 1), k.val ≤ ((maxWithK k p.1).toFun u).val := by
        intro u; dsimp only [maxWithK]; split <;> omega
      have hgej := hge j
      split <;> split <;> omega
  }
  nat := fun _ _ => rfl

/-- Every horn inclusion Lambda^{n+1}_k -> Delta^{n+1} is a simplicial homotopy equivalence. -/
private lemma hornIncl_htpyEquiv (n : Nat) (k : Fin (n + 2)) :
    IsSimpHtpyEquiv (hornIncl (n + 1) k) := by
  let r : SSetHom (stdSimplex (n + 1)) (hornSimplex (n + 1) k) := {
    app := fun m _ => ⟨constSimplex k m,
      ⟨(otherVertex k).val, (otherVertex k).property, fun _ heq => (otherVertex k).property heq.symm⟩⟩
    nat := fun _ _ => rfl
  }
  let maxStd : SSetHom (stdSimplex (n + 1)) (stdSimplex (n + 1)) := {
    app := fun _ θ => maxWithK k θ
    nat := fun _ _ => rfl
  }
  let maxHorn : SSetHom (hornSimplex (n + 1) k) (hornSimplex (n + 1) k) := {
    app := fun _ φ => ⟨maxWithK k φ.val, by
      rcases φ.property with ⟨j, hjk, hj⟩
      refine ⟨j, hjk, fun i => ?_⟩
      dsimp only [maxWithK]
      split
      · exact fun heq => hjk heq.symm
      · exact hj i⟩
    nat := fun _ _ => rfl
  }
  refine ⟨r, ?_, ?_⟩
  · -- r ∘ i ~ id on hornSimplex
    have h1 : OneStepSimpHtpy (ssetId (hornSimplex (n + 1) k)) maxHorn := by
      refine ⟨{
        app := fun m p => ⟨(stdHtpy1 n k).app m (p.1.val, p.2), by
          rcases p.1.property with ⟨j, hjk, hj⟩
          refine ⟨j, hjk, fun i => ?_⟩
          dsimp only [stdHtpy1, maxWithK]
          split
          · exact hj i
          · split
            · exact fun heq => hjk heq.symm
            · exact hj i⟩
        nat := fun _ _ => rfl
      }, ?_, ?_⟩
      · intro m x; apply Subtype.ext; apply simplexHom_ext; intro i; rfl
      · intro m x; apply Subtype.ext; apply simplexHom_ext; intro i; rfl
    have h2 : OneStepSimpHtpy (ssetComp r (hornIncl (n + 1) k)) maxHorn := by
      refine ⟨{
        app := fun m p => ⟨(stdHtpy2 n k).app m (p.1.val, p.2), by
          rcases p.1.property with ⟨j, hjk, hj⟩
          refine ⟨j, hjk, fun i => ?_⟩
          dsimp only [stdHtpy2, maxWithK]
          split
          · exact fun heq => hjk heq.symm
          · split
            · exact fun heq => hjk heq.symm
            · exact hj i⟩
        nat := fun _ _ => rfl
      }, ?_, ?_⟩
      · intro m x; apply Subtype.ext; apply simplexHom_ext; intro i; rfl
      · intro m x; apply Subtype.ext; apply simplexHom_ext; intro i; rfl
    exact SimpHtpyRel.trans (SimpHtpyRel.step h2) (SimpHtpyRel.symm (SimpHtpyRel.step h1))
  · -- i ∘ r ~ id on stdSimplex
    have h1 : OneStepSimpHtpy (ssetId (stdSimplex (n + 1))) maxStd := by
      refine ⟨stdHtpy1 n k, ?_, ?_⟩
      · intro m x; apply simplexHom_ext; intro i; rfl
      · intro m x; apply simplexHom_ext; intro i; rfl
    have h2 : OneStepSimpHtpy (ssetComp (hornIncl (n + 1) k) r) maxStd := by
      refine ⟨stdHtpy2 n k, ?_, ?_⟩
      · intro m x; apply simplexHom_ext; intro i; rfl
      · intro m x; apply simplexHom_ext; intro i; rfl
    exact SimpHtpyRel.trans (SimpHtpyRel.step h2) (SimpHtpyRel.symm (SimpHtpyRel.step h1))

private lemma part2 :
    ∀ (G : DiscGroup) (X Y : GSSet G) (f : GSSetHom X Y),
      IsInjFib f → ∀ H : DiscSubgroup G, IsKanFib (fixedMap H f) := by
  intro G X Y f hfib H n k
  have hmono : IsGMono (orbitProdMap H (hornIncl (n + 1) k)) :=
    isGMono_orbitProd H (hornIncl (n + 1) k) (fun _ x y hxy => Subtype.ext hxy)
  have hhtpy : IsSimpHtpyEquiv (orbitProdMap H (hornIncl (n + 1) k)).toSSetHom :=
    isSimpHtpyEquiv_orbitProd H (hornIncl_htpyEquiv n k)
  exact (rlp_orbitProd_iff H (hornIncl (n + 1) k) f).mp (hfib _ _ _ hmono hhtpy)

/-! ### Part 3: Strict Insufficiency (Charles Rezk Obstruction) -/

/-- Discrete group Z/2Z on Bool. -/
private abbrev z2Group : DiscGroup where
  Carrier := Bool
  one := false
  mul := xor
  inv := id
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  mul_left_inv := fun a => by cases a <;> rfl

/-- Nerve of the indiscrete groupoid on S: E(S)_m = (Fin (m + 1) -> S). -/
private def indiscreteSSet (S : Type) : SSet where
  obj := fun m => Fin (m + 1) → S
  map := fun θ σ i => σ (θ.toFun i)
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Free contractible Z/2Z-simplicial set E(Z/2Z). -/
private def egGSSet : GSSet z2Group where
  toSSet := indiscreteSSet Bool
  act := fun _ g σ i => xor g (σ i)
  act_one := fun _ σ => by funext i; cases σ i <;> rfl
  act_mul := fun _ g h σ => by funext i; dsimp only; cases g <;> cases h <;> cases σ i <;> rfl
  act_map := fun _ _ _ => rfl

/-- E(Z/2Z + {v0}) with Z/2Z fixing v0 = none and acting freely on some b. -/
private def egPlusPtGSSet : GSSet z2Group where
  toSSet := indiscreteSSet (Option Bool)
  act := fun _ g σ i => match σ i with
    | some b => some (xor g b)
    | none => none
  act_one := fun _ σ => by
    funext i; dsimp only; cases σ i with
    | none => rfl
    | some b => cases b <;> rfl
  act_mul := fun _ g h σ => by
    funext i; dsimp only; cases σ i with
    | none => rfl
    | some b => cases g <;> cases h <;> cases b <;> rfl
  act_map := fun _ _ _ => rfl

/-- Canonical Z/2Z-equivariant inclusion E(Z/2Z) -> E(Z/2Z + {v0}). -/
private def egIncl : GSSetHom egGSSet egPlusPtGSSet where
  toSSetHom := {
    app := fun _ σ i => some (σ i)
    nat := fun _ _ => rfl
  }
  equiv := fun _ _ _ => rfl

private lemma egIncl_mono : IsGMono egIncl := by
  intro n σ τ h
  funext i
  exact Option.some.inj (congrFun h i)

private lemma egIncl_htpyEquiv : IsSimpHtpyEquiv egIncl.toSSetHom := by
  let r : SSetHom egPlusPtGSSet.toSSet egGSSet.toSSet := {
    app := fun _ _ _ => false
    nat := fun _ _ => rfl
  }
  refine ⟨r, ?_, ?_⟩
  · apply SimpHtpyRel.step
    refine ⟨{
      app := fun _ p i => if (p.2.toFun i).val = 0 then false else p.1 i
      nat := fun _ _ => rfl
    }, ?_, ?_⟩
    · intro m σ; funext i; rfl
    · intro m σ; funext i; rfl
  · apply SimpHtpyRel.step
    refine ⟨{
      app := fun _ p i => if (p.2.toFun i).val = 0 then some false else p.1 i
      nat := fun _ _ => rfl
    }, ?_, ?_⟩
    · intro m σ; funext i; rfl
    · intro m σ; funext i; rfl

/-- Terminal G-map X -> *. -/
private def termGMap {G : DiscGroup} (X : GSSet G) : GSSetHom X (terminalGSSet G) where
  toSSetHom := {
    app := fun _ _ => ()
    nat := fun _ _ => rfl
  }
  equiv := fun _ _ _ => rfl

/-- Helper: for n >= 2 (i.e. n = n' + 2) and any k, v : Fin (n' + 3), there exists j != k and j != v. -/
private def thirdVertex {n : Nat} (k v : Fin (n + 3)) : { j : Fin (n + 3) // j ≠ k ∧ j ≠ v } :=
  if h0 : (0 : Nat) ≠ k.val ∧ (0 : Nat) ≠ v.val then
    ⟨⟨0, by omega⟩, ⟨fun h => h0.1 (congrArg Fin.val h), fun h => h0.2 (congrArg Fin.val h)⟩⟩
  else if h1 : (1 : Nat) ≠ k.val ∧ (1 : Nat) ≠ v.val then
    ⟨⟨1, by omega⟩, ⟨fun h => h1.1 (congrArg Fin.val h), fun h => h1.2 (congrArg Fin.val h)⟩⟩
  else
    ⟨⟨2, by omega⟩, ⟨fun h => by have h' : (2 : Nat) = k.val := congrArg Fin.val h; omega,
                     fun h => by have h' : (2 : Nat) = v.val := congrArg Fin.val h; omega⟩⟩

/-- Vertex inclusion [0] -> [m] sending 0 |-> i. -/
private def vertexMap {m : Nat} (i : Fin (m + 1)) : SimplexHom 0 m where
  toFun := fun _ => i
  mono := fun _ _ _ => Nat.le_refl _

/-- For every subgroup H <= Z/2Z, (termGMap egGSSet)^H is a Kan fibration (constructively!). -/
private lemma eg_fixed_kan (H : DiscSubgroup z2Group) : IsKanFib (fixedMap H (termGMap egGSSet)) := by
  intro n k u v _
  cases n with
  | zero =>
    -- n + 1 = 1: horn Lambda^1_k contains the vertex constSimplex k 0
    let ck0 : (hornSimplex 1 k).obj 0 :=
      ⟨constSimplex k 0,
        ⟨(otherVertex k).val, (otherVertex k).property, fun _ heq => (otherVertex k).property heq.symm⟩⟩
    let val0 : Bool := (u.app 0 ck0).val ⟨0, by omega⟩
    have hfix : ∀ h : Bool, H.mem h → xor h val0 = val0 := by
      intro h hh
      exact congrFun ((u.app 0 ck0).property h hh) ⟨0, by omega⟩
    refine ⟨{
      app := fun _ _ => ⟨fun _ => val0, fun h hh => by funext _; exact hfix h hh⟩
      nat := fun _ _ => rfl
    }, ?_, ?_⟩
    · apply ssetHom_ext
      intro m φ
      apply Subtype.ext
      funext i
      have hφk : φ.val.toFun i = k := by
        rcases φ.property with ⟨j, hjk, hj⟩
        have hne : φ.val.toFun i ≠ j := hj i
        have hk2 : k.val < 2 := k.isLt
        have hj2 : j.val < 2 := j.isLt
        have hi2 : (φ.val.toFun i).val < 2 := (φ.val.toFun i).isLt
        apply Fin.ext
        have hjk' : j.val ≠ k.val := fun hv => hjk (Fin.ext hv)
        have hne' : (φ.val.toFun i).val ≠ j.val := fun hv => hne (Fin.ext hv)
        omega
      have hcomp : (hornSimplex 1 k).map (vertexMap i) φ = ck0 := by
        apply Subtype.ext
        apply simplexHom_ext
        intro z
        exact hφk
      have hnat := congrArg (fun x => x.val ⟨0, by omega⟩) (u.nat (vertexMap i) φ)
      rw [hcomp] at hnat
      exact hnat
    · apply ssetHom_ext; intro _ _; apply Subtype.ext; rfl
  | succ n' =>
    -- n + 1 = n' + 2 >= 2: every vertex v lies in Lambda^{n'+2}_k
    let cv0 : Fin (n' + 3) → (hornSimplex (n' + 2) k).obj 0 := fun w =>
      ⟨constSimplex w 0,
        ⟨(thirdVertex k w).val, (thirdVertex k w).property.1,
         fun _ heq => (thirdVertex k w).property.2 heq.symm⟩⟩
    let tau : Fin (n' + 3) → Bool := fun w => (u.app 0 (cv0 w)).val ⟨0, by omega⟩
    have hfix : ∀ (w : Fin (n' + 3)) (h : Bool), H.mem h → xor h (tau w) = tau w := by
      intro w h hh
      exact congrFun ((u.app 0 (cv0 w)).property h hh) ⟨0, by omega⟩
    refine ⟨{
      app := fun _ θ => ⟨fun i => tau (θ.toFun i), fun h hh => by funext i; exact hfix (θ.toFun i) h hh⟩
      nat := fun _ _ => rfl
    }, ?_, ?_⟩
    · apply ssetHom_ext
      intro m φ
      apply Subtype.ext
      funext i
      have hcomp : (hornSimplex (n' + 2) k).map (vertexMap i) φ = cv0 (φ.val.toFun i) := by
        apply Subtype.ext
        apply simplexHom_ext
        intro z
        rfl
      have hnat := congrArg (fun x => x.val ⟨0, by omega⟩) (u.nat (vertexMap i) φ)
      rw [hcomp] at hnat
      exact hnat
    · apply ssetHom_ext; intro _ _; apply Subtype.ext; rfl

private lemma eg_not_injFib : ¬ IsInjFib (termGMap egGSSet) := by
  intro hfib
  let idEG : GSSetHom egGSSet egGSSet := {
    toSSetHom := ssetId egGSSet.toSSet
    equiv := fun _ _ _ => rfl
  }
  have hsq : gssetComp (termGMap egGSSet) idEG = gssetComp (termGMap egPlusPtGSSet) egIncl := by
    apply gssetHom_ext; intro _ _; rfl
  rcases hfib egGSSet egPlusPtGSSet egIncl egIncl_mono egIncl_htpyEquiv idEG (termGMap egPlusPtGSSet) hsq with
    ⟨l, _, _⟩
  let v0 : egPlusPtGSSet.toSSet.obj 0 := fun _ => none
  have heq := congrFun (l.equiv 0 true v0) ⟨0, by omega⟩
  have hv0 : egPlusPtGSSet.act 0 true v0 = v0 := rfl
  rw [hv0] at heq
  change l.toSSetHom.app 0 v0 ⟨0, by omega⟩ = xor true (l.toSSetHom.app 0 v0 ⟨0, by omega⟩) at heq
  cases h : l.toSSetHom.app 0 v0 ⟨0, by omega⟩ <;> rw [h] at heq <;> exact Bool.noConfusion heq

private lemma part3 :
    ∃ (G : DiscGroup) (X : GSSet G) (f : GSSetHom X (terminalGSSet G)),
      (∀ H : DiscSubgroup G, IsKanFib (fixedMap H f)) ∧
      ¬ IsInjFib f :=
  ⟨z2Group, egGSSet, termGMap egGSSet, eg_fixed_kan, eg_not_injFib⟩

/-! ### Part 4: Non-Trivial Positive Witness via Cofree G-Simplicial Set Map(Z/2Z, const(Bool)) -/

/-- Constant (discrete) simplicial set on S. -/
private def constSSet (S : Type) : SSet where
  obj := fun _ => S
  map := fun _ s => s
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Any SimpHtpyRel between maps into constSSet S implies strict equality. -/
private lemma simpHtpyRel_const_eq {X : SSet} {S : Type} {f g : SSetHom X (constSSet S)}
    (h : SimpHtpyRel f g) : f = g := by
  induction h with
  | refl _ => rfl
  | @step f1 g1 hs =>
    rcases hs with ⟨Ht, h0, h1⟩
    apply ssetHom_ext
    intro m x
    let v0 : SimplexHom 0 m := vertexMap ⟨0, by omega⟩
    let s0 : SimplexHom 1 0 := {
      toFun := fun _ => ⟨0, by omega⟩
      mono := fun _ _ _ => Nat.le_refl _
    }
    let i0 : SimplexHom 0 1 := constSimplex1 ⟨0, by omega⟩ 0
    let i1 : SimplexHom 0 1 := constSimplex1 ⟨1, by omega⟩ 0
    have hf0 : f1.app m x = f1.app 0 (X.map v0 x) := (f1.nat v0 x).symm
    have hg0 : g1.app m x = g1.app 0 (X.map v0 x) := (g1.nat v0 x).symm
    let x0 : X.obj 0 := X.map v0 x
    have hstep0 : Ht.app 1 (X.map s0 x0, simplexId 1) = f1.app 0 x0 := by
      have hn := Ht.nat i0 (X.map s0 x0, simplexId 1)
      have hsi : simplexComp s0 i0 = simplexId 0 := by apply simplexHom_ext; intro z; cases z with | mk zv hz => apply Fin.ext; omega
      have hx0 : X.map i0 (X.map s0 x0) = x0 := by rw [← X.map_comp, hsi, X.map_id]
      have hd0 : (stdSimplex 1).map i0 (simplexId 1) = constSimplex1 ⟨0, by omega⟩ 0 := by
        apply simplexHom_ext; intro z; rfl
      change Ht.app 0 (X.map i0 (X.map s0 x0), (stdSimplex 1).map i0 (simplexId 1)) =
             Ht.app 1 (X.map s0 x0, simplexId 1) at hn
      rw [hx0, hd0, h0 0 x0] at hn
      exact hn.symm
    have hstep1 : Ht.app 1 (X.map s0 x0, simplexId 1) = g1.app 0 x0 := by
      have hn := Ht.nat i1 (X.map s0 x0, simplexId 1)
      have hsi : simplexComp s0 i1 = simplexId 0 := by apply simplexHom_ext; intro z; cases z with | mk zv hz => apply Fin.ext; omega
      have hx0 : X.map i1 (X.map s0 x0) = x0 := by rw [← X.map_comp, hsi, X.map_id]
      have hd1 : (stdSimplex 1).map i1 (simplexId 1) = constSimplex1 ⟨1, by omega⟩ 0 := by
        apply simplexHom_ext; intro z; rfl
      change Ht.app 0 (X.map i1 (X.map s0 x0), (stdSimplex 1).map i1 (simplexId 1)) =
             Ht.app 1 (X.map s0 x0, simplexId 1) at hn
      rw [hx0, hd1, h1 0 x0] at hn
      exact hn.symm
    rw [hf0, hg0, ← hstep0, hstep1]
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Post-composition preserves SimpHtpyRel. -/
private lemma simpHtpyRel_comp_left {X Y Z : SSet} (u : SSetHom Y Z) {f g : SSetHom X Y}
    (h : SimpHtpyRel f g) : SimpHtpyRel (ssetComp u f) (ssetComp u g) := by
  induction h with
  | refl _ => exact SimpHtpyRel.refl _
  | step hs =>
    rcases hs with ⟨Ht, h0, h1⟩
    apply SimpHtpyRel.step
    refine ⟨ssetComp u Ht, ?_, ?_⟩
    · intro m x; dsimp only [ssetComp]; rw [h0 m x]
    · intro m x; dsimp only [ssetComp]; rw [h1 m x]
  | symm _ ih => exact SimpHtpyRel.symm ih
  | trans _ _ ih1 ih2 => exact SimpHtpyRel.trans ih1 ih2

/-- Cofree Z/2Z-simplicial set Map(Z/2Z, const(Bool)). -/
private def cofreeBoolGSSet : GSSet z2Group where
  toSSet := constSSet (Bool → Bool)
  act := fun _ g φ h => φ (xor h g)
  act_one := fun _ φ => by funext h; cases h <;> rfl
  act_mul := fun _ g1 g2 φ => by funext h; cases g1 <;> cases g2 <;> cases h <;> rfl
  act_map := fun _ _ _ => rfl

/-- Map(Z/2Z, const(Bool)) -> * is a genuine injective fibration! -/
private lemma cofreeBool_isInjFib : IsInjFib (termGMap cofreeBoolGSSet) := by
  intro A B i _ hi_htpy u v _
  rcases hi_htpy with ⟨r, hri, _⟩
  let uFlat : SSetHom A.toSSet (constSSet Bool) := {
    app := fun n a => (u.toSSetHom.app n a) false
    nat := fun θ a => congrFun (u.toSSetHom.nat θ a) false
  }
  have hflat : ssetComp uFlat (ssetComp r i.toSSetHom) = ssetComp uFlat (ssetId A.toSSet) :=
    simpHtpyRel_const_eq (simpHtpyRel_comp_left uFlat hri)
  refine ⟨{
    toSSetHom := {
      app := fun n b g => uFlat.app n (r.app n (B.act n g b))
      nat := fun θ b => by
        funext g
        change uFlat.app _ (r.app _ (B.act _ g (B.toSSet.map θ b))) =
               uFlat.app _ (r.app _ (B.act _ g b))
        rw [← B.act_map θ g b, r.nat θ (B.act _ g b), uFlat.nat θ]
        rfl
    }
    equiv := fun n g b => by
      funext h
      change uFlat.app n (r.app n (B.act n h (B.act n g b))) =
             uFlat.app n (r.app n (B.act n (xor h g) b))
      rw [← B.act_mul n h g b]
  }, ?_, ?_⟩
  · apply gssetHom_ext
    intro n a
    funext g
    change uFlat.app n (r.app n (B.act n g (i.toSSetHom.app n a))) = (u.toSSetHom.app n a) g
    rw [← i.equiv n g a]
    have hcomp := congrFun (congrArg (fun f => f.app n) hflat) (A.act n g a)
    change uFlat.app n (r.app n (i.toSSetHom.app n (A.act n g a))) = uFlat.app n (A.act n g a) at hcomp
    rw [hcomp]
    change (u.toSSetHom.app n (A.act n g a)) false = (u.toSSetHom.app n a) g
    rw [u.equiv n g a]
    change (u.toSSetHom.app n a) (xor false g) = (u.toSSetHom.app n a) g
    cases g <;> rfl
  · apply gssetHom_ext; intro _ _; rfl

/-- Trivial Z/2Z-simplicial set on an underlying simplicial set K. -/
private def trivGSSet (K : SSet) : GSSet z2Group where
  toSSet := K
  act := fun _ _ x => x
  act_one := fun _ _ => rfl
  act_mul := fun _ _ _ _ => rfl
  act_map := fun _ _ _ => rfl

/-- Map(Z/2Z, const(Bool)) -> * is NOT an injective trivial fibration (fails RLP on dDelta^1 -> Delta^1). -/
private lemma cofreeBool_not_injTrivFib : ¬ IsInjTrivFib (termGMap cofreeBoolGSSet) := by
  intro htriv
  let incl1 : GSSetHom (trivGSSet (boundarySimplex 1)) (trivGSSet (stdSimplex 1)) := {
    toSSetHom := boundaryIncl 1
    equiv := fun _ _ _ => rfl
  }
  have hmono : IsGMono incl1 := fun _ x y hxy => Subtype.ext hxy
  let u : GSSetHom (trivGSSet (boundarySimplex 1)) cofreeBoolGSSet := {
    toSSetHom := {
      app := fun _ φ _ => ((φ.val.toFun ⟨0, by omega⟩).val == 1)
      nat := fun θ φ => by
        funext _
        rcases φ.property with ⟨j, hj⟩
        have hconst : φ.val.toFun (θ.toFun ⟨0, by omega⟩) = φ.val.toFun ⟨0, by omega⟩ := by
          have h1 : φ.val.toFun (θ.toFun ⟨0, by omega⟩) ≠ j := hj _
          have h2 : φ.val.toFun ⟨0, by omega⟩ ≠ j := hj _
          have hj2 : j.val < 2 := j.isLt
          have ha2 : (φ.val.toFun (θ.toFun ⟨0, by omega⟩)).val < 2 := (φ.val.toFun _).isLt
          have hb2 : (φ.val.toFun ⟨0, by omega⟩).val < 2 := (φ.val.toFun _).isLt
          apply Fin.ext
          have h1' : (φ.val.toFun (θ.toFun ⟨0, by omega⟩)).val ≠ j.val := fun hv => h1 (Fin.ext hv)
          have h2' : (φ.val.toFun ⟨0, by omega⟩).val ≠ j.val := fun hv => h2 (Fin.ext hv)
          omega
        change ((φ.val.toFun (θ.toFun ⟨0, by omega⟩)).val == 1) =
               ((φ.val.toFun ⟨0, by omega⟩).val == 1)
        rw [hconst]
    }
    equiv := fun _ _ _ => rfl
  }
  have hsq : gssetComp (termGMap cofreeBoolGSSet) u =
             gssetComp (termGMap (trivGSSet (stdSimplex 1))) incl1 := by
    apply gssetHom_ext; intro _ _; rfl
  rcases htriv _ _ incl1 hmono u (termGMap (trivGSSet (stdSimplex 1))) hsq with ⟨l, hl1, _⟩
  let v0 : (boundarySimplex 1).obj 0 :=
    ⟨constSimplex1 ⟨0, by omega⟩ 0, ⟨⟨1, by omega⟩, fun _ heq => by have h' : (0 : Nat) = 1 := congrArg Fin.val heq; omega⟩⟩
  let v1 : (boundarySimplex 1).obj 0 :=
    ⟨constSimplex1 ⟨1, by omega⟩ 0, ⟨⟨0, by omega⟩, fun _ heq => by have h' : (1 : Nat) = 0 := congrArg Fin.val heq; omega⟩⟩
  have h0 : (l.toSSetHom.app 0 v0.val) false = false :=
    congrFun (congrArg (fun f => f.toSSetHom.app 0 v0) hl1) false
  have h1 : (l.toSSetHom.app 0 v1.val) false = true :=
    congrFun (congrArg (fun f => f.toSSetHom.app 0 v1) hl1) false
  have hn0 := congrFun (l.toSSetHom.nat (constSimplex1 ⟨0, by omega⟩ 0) (simplexId 1)) false
  have hn1 := congrFun (l.toSSetHom.nat (constSimplex1 ⟨1, by omega⟩ 0) (simplexId 1)) false
  dsimp only [trivGSSet, cofreeBoolGSSet, constSSet] at hn0 hn1
  have heq0 : (stdSimplex 1).map (constSimplex1 ⟨0, by omega⟩ 0) (simplexId 1) = v0.val := by
    apply simplexHom_ext; intro z; rfl
  have heq1 : (stdSimplex 1).map (constSimplex1 ⟨1, by omega⟩ 0) (simplexId 1) = v1.val := by
    apply simplexHom_ext; intro z; rfl
  rw [heq0, h0] at hn0
  rw [heq1, h1] at hn1
  change false = (l.toSSetHom.app 1 (simplexId 1)) false at hn0
  change true = (l.toSSetHom.app 1 (simplexId 1)) false at hn1
  rw [← hn0] at hn1
  exact Bool.noConfusion hn1

private lemma part4 :
    ∃ (G : DiscGroup) (X : GSSet G) (f : GSSetHom X (terminalGSSet G)),
      IsInjFib f ∧
      ¬ IsInjTrivFib f ∧
      (∃ (g : G.Carrier) (x : X.toSSet.obj 0), X.act 0 g x ≠ x) := by
  refine ⟨z2Group, cofreeBoolGSSet, termGMap cofreeBoolGSSet, cofreeBool_isInjFib,
          cofreeBool_not_injTrivFib, true, id, ?_⟩
  intro h
  have h0 := congrFun h false
  exact Bool.noConfusion h0

theorem main_aux : type_of% @OMA.S_mo_184665.main :=
  ⟨part1, part2, part3, part4⟩

end OMA.P_mo_184665

theorem OMA.solution : type_of% @OMA.S_mo_184665.main :=
  OMA.P_mo_184665.main_aux
