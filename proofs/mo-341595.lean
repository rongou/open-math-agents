import OMAStatements.S_mo_341595

namespace OMA.P_mo_341595

open OMA.S_mo_341595

/-! ## Part 1: Discreteness of Derived-Scheme Points & Reduction Invariance -/

private theorem ringHom_map_pow {A B : CommRingData} (φ : RingHomData A B) (a : A.car) :
    ∀ n : Nat, φ.fn (ringPow A a n) = ringPow B (φ.fn a) n
  | 0 => φ.map_one
  | m + 1 => by
    dsimp only [ringPow]
    rw [φ.map_mul, ringHom_map_pow φ a m]

private theorem domain_pow_eq_zero (K : DomainData) (b : K.car) :
    ∀ n : Nat, ringPow K.toCommRingData b n = K.zero → b = K.zero
  | 0, h => absurd h K.one_ne_zero
  | m + 1, h => by
    dsimp only [ringPow] at h
    rcases K.mul_eq_zero b (ringPow K.toCommRingData b m) h with hb | hpow
    · exact hb
    · exact domain_pow_eq_zero K b m hpow

private theorem ring_add_right_neg (A : CommRingData) (x : A.car) :
    A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ringHom_map_neg {A B : CommRingData} (φ : RingHomData A B) (x : A.car) :
    φ.fn (A.neg x) = B.neg (φ.fn x) := by
  have h1 : B.add (φ.fn (A.neg x)) (φ.fn x) = B.zero := by
    rw [← φ.map_add, A.add_left_neg, φ.map_zero]
  have h2 := congrArg (fun u => B.add u (B.neg (φ.fn x))) h1
  rw [B.add_assoc, ring_add_right_neg B, B.add_zero, B.zero_add] at h2
  exact h2

private theorem ring_sub_eq_zero (A : CommRingData) (x y : A.car)
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  have h1 := congrArg (fun u => A.add u y) h
  rw [A.add_assoc, A.add_left_neg, A.add_zero, A.zero_add] at h1
  exact h1

private theorem part1_proof : part1_derived_scheme_points_discrete_and_reduced := by
  refine ⟨?_, ?_⟩
  · intro D T X n i
    let e := D.adj_equiv T X
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have h1 : e.toFun (n + 1) ((D.Map (D.incl T) X).deg n i x) =
          e.toFun (n + 1) ((D.Map (D.incl T) X).deg n i y) := congrArg (e.toFun (n + 1)) hxy
      rw [e.comm_deg, e.comm_deg] at h1
      have h2 : e.toFun n x = e.toFun n y := h1
      have h3 := congrArg (e.invFun n) h2
      rw [e.left_inv, e.left_inv] at h3
      exact h3
    · intro y
      refine ⟨e.invFun n (e.toFun (n + 1) y), ?_⟩
      have h1 : e.toFun (n + 1) ((D.Map (D.incl T) X).deg n i (e.invFun n (e.toFun (n + 1) y))) =
          e.toFun (n + 1) y := by
        rw [e.comm_deg]
        exact e.right_inv n (e.toFun (n + 1) y)
      have h2 := congrArg (e.invFun (n + 1)) h1
      rw [e.left_inv, e.left_inv] at h2
      exact h2
  · intro A K φ
    have hnil : ∀ a : A.car, IsNilpotent A a → φ.fn a = K.zero := by
      intro a ha
      rcases ha with ⟨n, hn⟩
      apply domain_pow_eq_zero K (φ.fn a) n
      rw [← ringHom_map_pow φ a n, hn, φ.map_zero]
    refine ⟨hnil, ?_⟩
    let ψ : RedQuot A → K.car :=
      Quot.lift φ.fn (fun a b hab => by
        have h0 : φ.fn (A.add a (A.neg b)) = K.zero := hnil (A.add a (A.neg b)) hab
        rw [φ.map_add, ringHom_map_neg φ b] at h0
        exact ring_sub_eq_zero K.toCommRingData (φ.fn a) (φ.fn b) h0)
    refine ⟨ψ, fun _ => rfl, ?_⟩
    intro ψ' hψ'
    funext q
    refine Quot.inductionOn q (fun a => ?_)
    exact hψ' a

/-! ## Part 2: Connective Chain Maps into Discrete Targets Are Rigid -/

private theorem ab_sub_eq_zero (G : AbGrp) (x y : G.car)
    (h : G.add x (G.neg y) = G.zero) : x = y := by
  have h1 := congrArg (fun u => G.add u y) h
  rw [G.add_assoc, G.add_left_neg, G.add_zero, G.zero_add] at h1
  exact h1

private theorem part2_proof : part2_connective_chain_maps_discrete := by
  refine ⟨?_, ?_⟩
  · intro A K hK f g hhtpy n x
    rcases hhtpy with ⟨H⟩
    cases n with
    | zero =>
      have h0 := H.htpy0 x
      have hs0 : (H.s 0).fn x = (K.obj 1).zero := hK 0 ((H.s 0).fn x)
      rw [hs0, (K.d 0).map_zero] at h0
      exact ab_sub_eq_zero (K.obj 0) ((f.level 0).fn x) ((g.level 0).fn x) h0
    | succ m =>
      exact (hK m ((f.level (m + 1)).fn x)).trans (hK m ((g.level (m + 1)).fn x)).symm
  · intro A K hK φ hcocyc
    let f : ConnChainMap A K := {
      level := fun n =>
        match n with
        | 0 => φ
        | m + 1 => {
            fn := fun _ => (K.obj (m + 1)).zero
            map_zero := rfl
            map_add := fun _ _ => ((K.obj (m + 1)).add_zero (K.obj (m + 1)).zero).symm
          }
      comm := fun n x => by
        cases n with
        | zero =>
          dsimp only []
          rw [hcocyc x, (K.d 0).map_zero]
        | succ m =>
          exact (hK m _).trans (hK m _).symm
    }
    refine ⟨f, fun _ => rfl, ?_⟩
    intro g hg n x
    cases n with
    | zero => exact hg x
    | succ m => exact (hK m _).trans (hK m _).symm

/-! ## Part 3: Nontrivial Topology Beyond Connective DG Schemes -/

private def zeroAbGrp : AbGrp where
  car := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl

private def f2AbGrp : AbGrp where
  car := Bool
  zero := false
  add := xor
  neg b := b
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_add b := by cases b <;> rfl
  add_zero b := by cases b <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  add_left_neg b := by cases b <;> rfl

private def zeroAbHom (G H : AbGrp) : AbHom G H where
  fn _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.add_zero H.zero).symm

private def zChainAt (k : Int) : ZChain where
  obj n := if n = k then f2AbGrp else zeroAbGrp
  d n := zeroAbHom (if n + 1 = k then f2AbGrp else zeroAbGrp)
                   (if n = k then f2AbGrp else zeroAbGrp)

private def zShiftSelfHtpy : ZChainSelfHtpy (zChainAt (-1)) (zChainAt 0) where
  s n :=
    if h : n = -1 then
      {
        fn := fun x =>
          have h1 : (zChainAt (-1)).obj n = f2AbGrp := by
            dsimp only [zChainAt]; rw [if_pos h]
          have h2 : (zChainAt 0).obj (n + 1) = f2AbGrp := by
            dsimp only [zChainAt]; subst h; rfl
          h2 ▸ (h1 ▸ x)
        map_zero := by subst h; rfl
        map_add := fun _ _ => by subst h; rfl
      }
    else
      zeroAbHom ((zChainAt (-1)).obj n) ((zChainAt 0).obj (n + 1))
  zero_htpy n _ := by
    have h1 : ∀ y, ((zChainAt 0).d (n + 1)).fn y = ((zChainAt 0).obj (n + 1)).zero := fun _ => rfl
    have h2 : ∀ y, ((zChainAt (-1)).d n).fn y = ((zChainAt (-1)).obj n).zero := fun _ => rfl
    rw [h1, h2, AbHom.map_zero, ((zChainAt 0).obj (n + 1)).add_zero]

private def bgZ2Groupoid : Groupoid where
  Obj := PUnit
  Hom _ _ := Bool
  id _ := false
  comp := xor
  inv b := b
  id_comp b := by cases b <;> rfl
  comp_id b := by cases b <;> rfl
  hom_inv b := by cases b <;> rfl
  inv_hom b := by cases b <;> rfl

private theorem part3_proof : part3_nontrivial_topology_beyond_connective_schemes := by
  refine ⟨?_, ?_⟩
  · refine ⟨zChainAt (-1), zChainAt 0, zShiftSelfHtpy, true, ?_⟩
    exact Bool.noConfusion
  · refine ⟨bgZ2Groupoid, PUnit.unit, true, fun _ => rfl, ?_⟩
    exact Bool.noConfusion

end OMA.P_mo_341595

theorem OMA.solution : type_of% @OMA.S_mo_341595.main :=
  ⟨OMA.P_mo_341595.part1_proof,
   OMA.P_mo_341595.part2_proof,
   OMA.P_mo_341595.part3_proof⟩
