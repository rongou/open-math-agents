import OMAStatements.S_mo_421357

/-!
# Proof of Non-Abelian Group Cohomology and Additional Information (MathOverflow 421357)

Complete proof of all four pillars of `OMA.S_mo_421357.main`:
1. Twisting bijection $H^1(G, M_a) \xrightarrow{\sim} H^1(G, M)$ (Serre Prop. 35 bis).
2. 6-term exact sequence of pointed sets and left $H^0(G, B)$-orbit fiber description
   of $\delta^0 : H^0(G, C) \to H^1(G, A)$ (Serre Prop. 38).
3. Central extension connecting obstruction map $\delta^1 : H^1(G, C) \to H^2(G, A)$
   with exact kernel $\mathrm{im}(\pi_*)$ (Serre Prop. 43).
4. Concrete non-abelian obstruction on $G = \mathbb{Z}/2\mathbb{Z}$ acting trivially on $S_3$.
-/

namespace OMA.P_mo_421357

open OMA.S_mo_421357

/-! ### Basic Group & Quotient Lemmas -/

private theorem grp_mul_left_cancel (G : Grp) {a b c : G.G}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul_cancel, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_mul_right_cancel (G : Grp) {a b c : G.G}
    (h : G.mul a c = G.mul b c) : a = b := by
  have h1 := congrArg (fun x => G.mul x (G.inv c)) h
  rw [G.mul_assoc, G.mul_assoc, G.mul_inv_cancel, G.mul_one, G.mul_one] at h1
  exact h1

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one := by
  apply grp_mul_right_cancel G (c := G.one)
  rw [G.inv_mul_cancel, G.one_mul]

private theorem grp_inv_inv (G : Grp) (a : G.G) : G.inv (G.inv a) = a := by
  apply grp_mul_right_cancel G (c := G.inv a)
  rw [G.inv_mul_cancel, G.mul_inv_cancel]

private theorem grp_inv_mul (G : Grp) (a b : G.G) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_right_cancel G (c := G.mul a b)
  rw [G.inv_mul_cancel, G.mul_assoc, ← G.mul_assoc (G.inv a) a b,
      G.inv_mul_cancel, G.one_mul, G.inv_mul_cancel]

private theorem grp_mul_inv_cancel_left (G : Grp) (a b : G.G) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul]

private theorem grp_inv_mul_cancel_left (G : Grp) (a b : G.G) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul]

private theorem grp_mul_inv_cancel_right (G : Grp) (a b : G.G) :
    G.mul (G.mul a b) (G.inv b) = a := by
  rw [G.mul_assoc, G.mul_inv_cancel, G.mul_one]

private theorem grp_inv_mul_cancel_right (G : Grp) (a b : G.G) :
    G.mul (G.mul a (G.inv b)) b = a := by
  rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one]

private theorem grp_mul_left_comm (G : Grp)
    (hcomm : ∀ x y : G.G, G.mul x y = G.mul y x) (a b c : G.G) :
    G.mul a (G.mul b c) = G.mul b (G.mul a c) := by
  rw [← G.mul_assoc, hcomm a b, G.mul_assoc]

private theorem z1_one {G : Grp} {M : GGroup G} (a : Z1 M) : a.1 G.one = M.M.one := by
  have h := a.2 G.one G.one
  rw [G.one_mul, M.act_one] at h
  apply grp_mul_left_cancel M.M (a := a.1 G.one)
  rw [M.M.mul_one]
  exact h.symm

private theorem quot_eq_iff_of_equiv {α : Type} {r : α → α → Prop}
    (hrefl : ∀ x, r x x) (hsymm : ∀ x y, r x y → r y x)
    (htrans : ∀ x y z, r x y → r y z → r x z) (a b : α) :
    Quot.mk r a = Quot.mk r b ↔ r a b := by
  constructor
  · intro h
    have hprop : Quot.lift (fun x => r a x)
        (fun x y hxy => propext ⟨fun hax => htrans a x y hax hxy,
          fun hay => htrans a y x hay (hsymm x y hxy)⟩) (Quot.mk r b) := by
      rw [← h]
      exact hrefl a
    exact hprop
  · exact Quot.sound

private theorem cohom1_refl {G : Grp} (M : GGroup G) (a : Z1 M) : Cohom1 M a a := by
  refine ⟨M.M.one, fun g => ?_⟩
  rw [grp_inv_one, M.M.one_mul, M.act_id, M.M.mul_one]

private theorem cohom1_symm {G : Grp} (M : GGroup G) {a b : Z1 M}
    (h : Cohom1 M a b) : Cohom1 M b a := by
  rcases h with ⟨m, hm⟩
  refine ⟨M.M.inv m, fun g => ?_⟩
  rw [grp_inv_inv, hm g, M.act_inv]
  rw [M.M.mul_assoc (M.M.inv m), grp_mul_inv_cancel_right, grp_mul_inv_cancel_left]

private theorem cohom1_trans {G : Grp} (M : GGroup G) {a b c : Z1 M}
    (h1 : Cohom1 M a b) (h2 : Cohom1 M b c) : Cohom1 M a c := by
  rcases h1 with ⟨m1, hm1⟩
  rcases h2 with ⟨m2, hm2⟩
  refine ⟨M.M.mul m1 m2, fun g => ?_⟩
  rw [hm2 g, hm1 g, grp_inv_mul, M.act_op]
  simp only [M.M.mul_assoc]

private theorem h1_eq_iff {G : Grp} (M : GGroup G) (a b : Z1 M) :
    Quot.mk (Cohom1 M) a = Quot.mk (Cohom1 M) b ↔ Cohom1 M a b :=
  quot_eq_iff_of_equiv (cohom1_refl M) (fun _ _ => cohom1_symm M)
    (fun _ _ _ => cohom1_trans M) a b

/-! ### Pillar 1: Twisting Bijection (Serre Prop. 35 bis) -/

private def twistGGroup {G : Grp} (M : GGroup G) (a : Z1 M) : GGroup G where
  M := M.M
  act g m := M.M.mul (a.1 g) (M.M.mul (M.act g m) (M.M.inv (a.1 g)))
  act_one m := by
    rw [z1_one a, M.act_one, grp_inv_one, M.M.mul_one, M.M.one_mul]
  act_mul g h m := by
    rw [a.2 g h, M.act_mul, grp_inv_mul, M.act_op, M.act_op, M.act_inv]
    simp only [M.M.mul_assoc]
  act_op g m1 m2 := by
    rw [M.act_op]
    simp only [M.M.mul_assoc]
    rw [grp_inv_mul_cancel_left]
  act_id g := by
    rw [M.act_id, M.M.one_mul, M.M.mul_inv_cancel]
  act_inv g m := by
    rw [M.act_inv, grp_inv_mul, grp_inv_mul, grp_inv_inv]
    simp only [M.M.mul_assoc]

private def twistToZ1 {G : Grp} (M : GGroup G) (a : Z1 M) (c : Z1 (twistGGroup M a)) : Z1 M :=
  ⟨fun g => M.M.mul (c.1 g) (a.1 g), fun g h => by
    let cg : M.M.G := c.1 g
    let ch : M.M.G := c.1 h
    let cgh : M.M.G := c.1 (G.mul g h)
    have hc : cgh = M.M.mul cg (M.M.mul (a.1 g) (M.M.mul (M.act g ch) (M.M.inv (a.1 g)))) :=
      c.2 g h
    change M.M.mul cgh (a.1 (G.mul g h)) =
      M.M.mul (M.M.mul cg (a.1 g)) (M.act g (M.M.mul ch (a.1 h)))
    rw [hc, a.2 g h, M.act_op]
    simp only [M.M.mul_assoc]
    rw [grp_inv_mul_cancel_left]⟩

private def untwistToZ1 {G : Grp} (M : GGroup G) (a : Z1 M) (b : Z1 M) : Z1 (twistGGroup M a) :=
  ⟨fun g => M.M.mul (b.1 g) (M.M.inv (a.1 g)), fun g h => by
    change M.M.mul (b.1 (G.mul g h)) (M.M.inv (a.1 (G.mul g h))) =
      M.M.mul (M.M.mul (b.1 g) (M.M.inv (a.1 g)))
        (M.M.mul (a.1 g) (M.M.mul (M.act g (M.M.mul (b.1 h) (M.M.inv (a.1 h)))) (M.M.inv (a.1 g))))
    rw [b.2 g h, a.2 g h, grp_inv_mul, M.act_op, M.act_inv]
    simp only [M.M.mul_assoc]
    rw [grp_inv_mul_cancel_left]⟩

private theorem pillar1 (G : Grp) (M : GGroup G) (a : Z1 M) :
    ∃ (Ma : GGroup G) (hM : Ma.M = M.M),
      (∀ g (m : M.M.G),
        (congrArg Grp.G hM) ▸ Ma.act g ((congrArg Grp.G hM.symm) ▸ m) =
          M.M.mul (a.1 g) (M.M.mul (M.act g m) (M.M.inv (a.1 g)))) ∧
      ∃ τ : Bijection (H1 Ma) (H1 M),
        τ.toFun (baseH1 Ma) = Quot.mk (Cohom1 M) a := by
  refine ⟨twistGGroup M a, rfl, fun _ _ => rfl, ?_⟩
  let toF : H1 (twistGGroup M a) → H1 M :=
    Quot.lift (fun c => Quot.mk (Cohom1 M) (twistToZ1 M a c)) (by
      intro c1 c2 ⟨m, hm⟩
      let m' : M.M.G := m
      apply Quot.sound
      refine ⟨m', fun g => ?_⟩
      let c1g : M.M.G := c1.1 g
      let c2g : M.M.G := c2.1 g
      have hmg : c2g =
          M.M.mul (M.M.inv m')
            (M.M.mul c1g (M.M.mul (a.1 g) (M.M.mul (M.act g m') (M.M.inv (a.1 g))))) := hm g
      change M.M.mul c2g (a.1 g) =
        M.M.mul (M.M.inv m') (M.M.mul (M.M.mul c1g (a.1 g)) (M.act g m'))
      rw [hmg]
      simp only [M.M.mul_assoc]
      rw [M.M.inv_mul_cancel, M.M.mul_one])
  let invF : H1 M → H1 (twistGGroup M a) :=
    Quot.lift (fun b => Quot.mk (Cohom1 (twistGGroup M a)) (untwistToZ1 M a b)) (by
      intro b1 b2 ⟨m, hm⟩
      apply Quot.sound
      refine ⟨m, fun g => ?_⟩
      change M.M.mul (b2.1 g) (M.M.inv (a.1 g)) =
        M.M.mul (M.M.inv m)
          (M.M.mul (M.M.mul (b1.1 g) (M.M.inv (a.1 g)))
            (M.M.mul (a.1 g) (M.M.mul (M.act g m) (M.M.inv (a.1 g)))))
      rw [hm g]
      simp only [M.M.mul_assoc]
      rw [grp_inv_mul_cancel_left])
  refine ⟨{
    toFun := toF
    invFun := invF
    left_inv := fun x => by
      refine Quot.inductionOn x fun c => ?_
      apply congrArg (Quot.mk (Cohom1 (twistGGroup M a)))
      apply Subtype.ext
      funext g
      exact grp_mul_inv_cancel_right M.M (c.1 g) (a.1 g)
    right_inv := fun y => by
      refine Quot.inductionOn y fun b => ?_
      apply congrArg (Quot.mk (Cohom1 M))
      apply Subtype.ext
      funext g
      exact grp_inv_mul_cancel_right M.M (b.1 g) (a.1 g)
  }, ?_⟩
  apply congrArg (Quot.mk (Cohom1 M))
  apply Subtype.ext
  funext g
  exact M.M.one_mul (a.1 g)

/-! ### Pillar 2: 6-Term Exact Sequence & Left Orbit Fibers (Serre Prop. 38) -/

private theorem delta0Cocycle_exists {G : Grp} {A B C : GGroup G}
    (S : ShortExactGGroup A B C) (c : H0 C) (g : G.G) :
    ∃ a : A.M.G, S.ι.toFun a =
      B.M.mul (B.M.inv (Classical.choose (S.π_surj c.1)))
        (B.act g (Classical.choose (S.π_surj c.1))) := by
  have hb : S.π.toFun (Classical.choose (S.π_surj c.1)) = c.1 :=
    Classical.choose_spec (S.π_surj c.1)
  apply (S.exact _).mp
  rw [S.π.map_mul, S.π.map_inv, S.π.map_act, hb, c.2 g, C.M.inv_mul_cancel]

private noncomputable def delta0Cocycle {G : Grp} {A B C : GGroup G}
    (S : ShortExactGGroup A B C) (c : H0 C) : Z1 A :=
  ⟨fun g => Classical.choose (delta0Cocycle_exists S c g), fun g h => by
    apply S.ι_inj
    rw [Classical.choose_spec (delta0Cocycle_exists S c (G.mul g h)), S.ι.map_mul,
        Classical.choose_spec (delta0Cocycle_exists S c g), S.ι.map_act,
        Classical.choose_spec (delta0Cocycle_exists S c h),
        B.act_op, B.act_inv, B.act_mul]
    simp only [B.M.mul_assoc]
    rw [grp_mul_inv_cancel_left]⟩

private theorem delta0Cocycle_spec {G : Grp} {A B C : GGroup G}
    (S : ShortExactGGroup A B C) (c : H0 C) (g : G.G) :
    S.ι.toFun ((delta0Cocycle S c).1 g) =
      B.M.mul (B.M.inv (Classical.choose (S.π_surj c.1)))
        (B.act g (Classical.choose (S.π_surj c.1))) :=
  Classical.choose_spec (delta0Cocycle_exists S c g)

private theorem pillar2 (G : Grp) (A B C : GGroup G) (S : ShortExactGGroup A B C) :
    ∃ δ0 : H0 C → H1 A,
      (∀ b : H0 B, S.π.toFun b.1 = C.M.one ↔ ∃ a : H0 A, S.ι.toFun a.1 = b.1) ∧
      (∀ c1 c2 : H0 C, δ0 c1 = δ0 c2 ↔ ∃ b : H0 B, c2.1 = C.M.mul (S.π.toFun b.1) c1.1) ∧
      (∀ c : H0 C, δ0 c = baseH1 A ↔ ∃ b : H0 B, S.π.toFun b.1 = c.1) ∧
      (∀ x : H1 A, mapH1 S.ι x = baseH1 B ↔ ∃ c : H0 C, δ0 c = x) ∧
      (∀ y : H1 B, mapH1 S.π y = baseH1 C ↔ ∃ x : H1 A, mapH1 S.ι x = y) := by
  let δ0 : H0 C → H1 A := fun c => Quot.mk (Cohom1 A) (delta0Cocycle S c)
  refine ⟨δ0, ?_, ?_, ?_, ?_, ?_⟩
  · -- Exactness at H^0(G, B)
    intro b
    constructor
    · intro hpi
      rcases (S.exact b.1).mp hpi with ⟨a, ha⟩
      refine ⟨⟨a, fun g => ?_⟩, ha⟩
      apply S.ι_inj
      rw [S.ι.map_act, ha, b.2 g]
    · rintro ⟨a, ha⟩
      exact (S.exact b.1).mpr ⟨a.1, ha⟩
  · -- Left H^0(G, B)-orbit fibers of δ^0
    intro c1 c2
    change Quot.mk (Cohom1 A) (delta0Cocycle S c1) = Quot.mk (Cohom1 A) (delta0Cocycle S c2) ↔ _
    rw [h1_eq_iff]
    let b1 := Classical.choose (S.π_surj c1.1)
    have hb1 : S.π.toFun b1 = c1.1 := Classical.choose_spec (S.π_surj c1.1)
    let b2 := Classical.choose (S.π_surj c2.1)
    have hb2 : S.π.toFun b2 = c2.1 := Classical.choose_spec (S.π_surj c2.1)
    constructor
    · rintro ⟨a, ha⟩
      let u : B.M.G := B.M.mul (B.M.mul b2 (B.M.inv (S.ι.toFun a))) (B.M.inv b1)
      have hu_inv : ∀ g : G.G, B.act g u = u := by
        intro g
        have hι := congrArg S.ι.toFun (ha g)
        rw [delta0Cocycle_spec S c2 g, S.ι.map_mul, S.ι.map_inv, S.ι.map_mul,
            delta0Cocycle_spec S c1 g, S.ι.map_act] at hι
        have hgb2 : B.act g b2 =
            B.M.mul b2 (B.M.mul (B.M.inv (S.ι.toFun a))
              (B.M.mul (B.M.inv b1) (B.M.mul (B.act g b1) (B.act g (S.ι.toFun a))))) := by
          have h1 := congrArg (B.M.mul b2) hι
          rw [grp_mul_inv_cancel_left] at h1
          simpa only [B.M.mul_assoc] using h1
        change B.act g (B.M.mul (B.M.mul b2 (B.M.inv (S.ι.toFun a))) (B.M.inv b1)) =
          B.M.mul (B.M.mul b2 (B.M.inv (S.ι.toFun a))) (B.M.inv b1)
        rw [B.act_op, B.act_op, B.act_inv, B.act_inv, hgb2]
        simp only [B.M.mul_assoc]
        rw [grp_mul_inv_cancel_left, B.M.mul_inv_cancel, B.M.mul_one]
      refine ⟨⟨u, hu_inv⟩, ?_⟩
      have hpi_a : S.π.toFun (S.ι.toFun a) = C.M.one := (S.exact _).mpr ⟨a, rfl⟩
      change c2.1 = C.M.mul (S.π.toFun (B.M.mul (B.M.mul b2 (B.M.inv (S.ι.toFun a))) (B.M.inv b1))) c1.1
      rw [S.π.map_mul, S.π.map_mul, S.π.map_inv, S.π.map_inv, hb2, hb1, hpi_a,
          grp_inv_one, C.M.mul_one, grp_inv_mul_cancel_right]
    · rintro ⟨u, hu⟩
      have hmem : ∃ a : A.M.G, S.ι.toFun a = B.M.mul (B.M.inv (B.M.mul u.1 b1)) b2 := by
        apply (S.exact _).mp
        rw [S.π.map_mul, S.π.map_inv, S.π.map_mul, hb1, hb2, ← hu, C.M.inv_mul_cancel]
      rcases hmem with ⟨a, ha⟩
      refine ⟨a, fun g => ?_⟩
      apply S.ι_inj
      rw [delta0Cocycle_spec S c2 g, S.ι.map_mul, S.ι.map_inv, S.ι.map_mul,
          delta0Cocycle_spec S c1 g, S.ι.map_act, ha]
      dsimp only [b1, b2]
      rw [grp_inv_mul, grp_inv_inv, B.act_op, B.act_inv, B.act_op, u.2 g, grp_inv_mul]
      simp only [B.M.mul_assoc]
      rw [grp_mul_inv_cancel_left, grp_mul_inv_cancel_left, grp_mul_inv_cancel_left]
  · -- Exactness at H^0(G, C)
    intro c
    change Quot.mk (Cohom1 A) (delta0Cocycle S c) = Quot.mk (Cohom1 A) (trivZ1 A) ↔ _
    rw [h1_eq_iff]
    let b := Classical.choose (S.π_surj c.1)
    have hb : S.π.toFun b = c.1 := Classical.choose_spec (S.π_surj c.1)
    constructor
    · rintro ⟨a, ha⟩
      let u : B.M.G := B.M.mul b (S.ι.toFun a)
      have hu_inv : ∀ g : G.G, B.act g u = u := by
        intro g
        have hι : S.ι.toFun A.M.one =
            S.ι.toFun (A.M.mul (A.M.inv a) (A.M.mul ((delta0Cocycle S c).1 g) (A.act g a))) :=
          congrArg S.ι.toFun (ha g)
        rw [S.ι.map_one, S.ι.map_mul, S.ι.map_inv, S.ι.map_mul,
            delta0Cocycle_spec S c g, S.ι.map_act] at hι
        have h1 := congrArg (B.M.mul (S.ι.toFun a)) hι
        rw [B.M.mul_one, grp_mul_inv_cancel_left] at h1
        have h2 := congrArg (B.M.mul b) h1
        dsimp only [b] at h2
        simp only [B.M.mul_assoc] at h2
        rw [grp_mul_inv_cancel_left] at h2
        change B.act g (B.M.mul b (S.ι.toFun a)) = B.M.mul b (S.ι.toFun a)
        rw [B.act_op]
        exact h2.symm
      refine ⟨⟨u, hu_inv⟩, ?_⟩
      change S.π.toFun (B.M.mul b (S.ι.toFun a)) = c.1
      rw [S.π.map_mul, hb, (S.exact _).mpr ⟨a, rfl⟩, C.M.mul_one]
    · rintro ⟨u, hu⟩
      have hmem : ∃ a : A.M.G, S.ι.toFun a = B.M.mul (B.M.inv b) u.1 := by
        apply (S.exact _).mp
        rw [S.π.map_mul, S.π.map_inv, hb, hu, C.M.inv_mul_cancel]
      rcases hmem with ⟨a, ha⟩
      refine ⟨a, fun g => ?_⟩
      apply S.ι_inj
      change S.ι.toFun A.M.one =
        S.ι.toFun (A.M.mul (A.M.inv a) (A.M.mul ((delta0Cocycle S c).1 g) (A.act g a)))
      rw [S.ι.map_one, S.ι.map_mul, S.ι.map_inv, S.ι.map_mul,
          delta0Cocycle_spec S c g, S.ι.map_act, ha]
      dsimp only [b]
      rw [grp_inv_mul, grp_inv_inv, B.act_op, B.act_inv, u.2 g]
      simp only [B.M.mul_assoc]
      rw [grp_mul_inv_cancel_left, grp_mul_inv_cancel_left, B.M.inv_mul_cancel]
  · -- Exactness at H^1(G, A)
    intro x
    refine Quot.inductionOn x fun a => ?_
    change Quot.mk (Cohom1 B) (mapZ1 S.ι a) = Quot.mk (Cohom1 B) (trivZ1 B) ↔ _
    rw [h1_eq_iff]
    constructor
    · rintro ⟨b, hb⟩
      have hgb_inv : ∀ g : G.G,
          B.act g (B.M.inv b) = B.M.mul (B.M.inv b) (S.ι.toFun (a.1 g)) := by
        intro g
        have h1 := hb g
        change B.M.one = B.M.mul (B.M.inv b) (B.M.mul (S.ι.toFun (a.1 g)) (B.act g b)) at h1
        have h2 := congrArg (fun u => B.M.mul u (B.M.inv (B.act g b))) h1
        rw [B.M.one_mul, B.M.mul_assoc, B.M.mul_assoc, B.M.mul_inv_cancel, B.M.mul_one] at h2
        rw [B.act_inv]
        exact h2
      let c : H0 C := ⟨S.π.toFun (B.M.inv b), fun g => by
        rw [← S.π.map_act, hgb_inv g, S.π.map_mul, (S.exact _).mpr ⟨a.1 g, rfl⟩, C.M.mul_one]⟩
      refine ⟨c, ?_⟩
      change Quot.mk (Cohom1 A) (delta0Cocycle S c) = Quot.mk (Cohom1 A) a
      rw [h1_eq_iff]
      let b0 := Classical.choose (S.π_surj c.1)
      have hb0 : S.π.toFun b0 = c.1 := Classical.choose_spec (S.π_surj c.1)
      have hmem : ∃ a0 : A.M.G, S.ι.toFun a0 = B.M.mul (B.M.inv b0) (B.M.inv b) := by
        apply (S.exact _).mp
        rw [S.π.map_mul, S.π.map_inv, hb0]
        exact C.M.inv_mul_cancel (S.π.toFun (B.M.inv b))
      rcases hmem with ⟨a0, ha0⟩
      refine ⟨a0, fun g => ?_⟩
      apply S.ι_inj
      rw [S.ι.map_mul, S.ι.map_inv, S.ι.map_mul, delta0Cocycle_spec S c g, S.ι.map_act, ha0]
      dsimp only [b0]
      rw [grp_inv_mul, grp_inv_inv, grp_inv_inv, B.act_op, B.act_inv, hgb_inv g]
      simp only [B.M.mul_assoc]
      rw [grp_mul_inv_cancel_left, grp_mul_inv_cancel_left, grp_mul_inv_cancel_left]
    · rintro ⟨c, hc⟩
      change Quot.mk (Cohom1 A) (delta0Cocycle S c) = Quot.mk (Cohom1 A) a at hc
      rw [h1_eq_iff] at hc
      rcases hc with ⟨a0, ha0⟩
      let b0 := Classical.choose (S.π_surj c.1)
      refine ⟨B.M.inv (B.M.mul b0 (S.ι.toFun a0)), fun g => ?_⟩
      change B.M.one =
        B.M.mul (B.M.inv (B.M.inv (B.M.mul b0 (S.ι.toFun a0))))
          (B.M.mul (S.ι.toFun (a.1 g)) (B.act g (B.M.inv (B.M.mul b0 (S.ι.toFun a0)))))
      have hι := congrArg S.ι.toFun (ha0 g)
      rw [S.ι.map_mul, S.ι.map_inv, S.ι.map_mul, delta0Cocycle_spec S c g, S.ι.map_act] at hι
      rw [hι, grp_inv_inv, B.act_inv, B.act_op, grp_inv_mul]
      dsimp only [b0]
      simp only [B.M.mul_assoc]
      rw [grp_mul_inv_cancel_left, grp_mul_inv_cancel_left, grp_mul_inv_cancel_left,
          B.M.mul_inv_cancel]
  · -- Exactness at H^1(G, B)
    intro y
    refine Quot.inductionOn y fun b => ?_
    change Quot.mk (Cohom1 C) (mapZ1 S.π b) = Quot.mk (Cohom1 C) (trivZ1 C) ↔ _
    rw [h1_eq_iff]
    constructor
    · rintro ⟨c, hc⟩
      rcases S.π_surj c with ⟨w, hw⟩
      have hmem : ∀ g : G.G,
          ∃ a : A.M.G, S.ι.toFun a = B.M.mul (B.M.inv w) (B.M.mul (b.1 g) (B.act g w)) := by
        intro g
        apply (S.exact _).mp
        rw [S.π.map_mul, S.π.map_inv, S.π.map_mul, S.π.map_act, hw]
        exact (hc g).symm
      let a : Z1 A := ⟨fun g => Classical.choose (hmem g), fun g h => by
        apply S.ι_inj
        rw [Classical.choose_spec (hmem (G.mul g h)), S.ι.map_mul,
            Classical.choose_spec (hmem g), S.ι.map_act, Classical.choose_spec (hmem h),
            b.2 g h, B.act_op, B.act_op, B.act_inv, B.act_mul]
        simp only [B.M.mul_assoc]
        rw [grp_mul_inv_cancel_left]⟩
      refine ⟨Quot.mk (Cohom1 A) a, ?_⟩
      change Quot.mk (Cohom1 B) (mapZ1 S.ι a) = Quot.mk (Cohom1 B) b
      rw [h1_eq_iff]
      apply cohom1_symm B
      exact ⟨w, fun g => Classical.choose_spec (hmem g)⟩
    · rintro ⟨x, hx⟩
      refine Quot.inductionOn x (fun a hx => ?_) hx
      change Quot.mk (Cohom1 B) (mapZ1 S.ι a) = Quot.mk (Cohom1 B) b at hx
      have hpi : mapH1 S.π (Quot.mk (Cohom1 B) (mapZ1 S.ι a)) =
          mapH1 S.π (Quot.mk (Cohom1 B) b) := congrArg (mapH1 S.π) hx
      have htriv : mapZ1 S.π (mapZ1 S.ι a) = trivZ1 C := by
        apply Subtype.ext
        funext g
        exact (S.exact _).mpr ⟨a.1 g, rfl⟩
      have hbase : Quot.mk (Cohom1 C) (mapZ1 S.π b) = Quot.mk (Cohom1 C) (trivZ1 C) := by
        change Quot.mk (Cohom1 C) (mapZ1 S.π (mapZ1 S.ι a)) =
          Quot.mk (Cohom1 C) (mapZ1 S.π b) at hpi
        rw [htriv] at hpi
        exact hpi.symm
      exact (h1_eq_iff C (mapZ1 S.π b) (trivZ1 C)).mp hbase

/-! ### Pillar 3: Central Extension 7th Term δ¹ : H¹(G, C) → H²(G, A) (Serre Prop. 43) -/

private theorem central_a_comm {G : Grp} {A B C : GGroup G}
    {S : ShortExactGGroup A B C} (hcent : IsCentralExt S) (a1 a2 : A.M.G) :
    A.M.mul a1 a2 = A.M.mul a2 a1 := by
  apply S.ι_inj
  rw [S.ι.map_mul, S.ι.map_mul]
  exact hcent a1 (S.ι.toFun a2)

private theorem cohom2_refl {G : Grp} (A : GGroup G) (f : Z2 A) : Cohom2 A f f := by
  refine ⟨fun _ => A.M.one, fun g h => ?_⟩
  rw [A.act_id, grp_inv_one, A.M.one_mul, A.M.one_mul, A.M.one_mul]

private theorem cohom2_symm_of_comm {G : Grp} (A : GGroup G)
    (hcomm : ∀ x y : A.M.G, A.M.mul x y = A.M.mul y x) {f1 f2 : Z2 A}
    (h : Cohom2 A f1 f2) : Cohom2 A f2 f1 := by
  rcases h with ⟨u, hu⟩
  refine ⟨fun g => A.M.inv (u g), fun g h => ?_⟩
  rw [hu g h, A.act_inv, grp_inv_inv]
  have hcancel : A.M.mul
      (A.M.mul (A.M.inv (u g)) (A.M.mul (A.M.inv (A.act g (u h))) (u (G.mul g h))))
      (A.M.mul (u g) (A.M.mul (A.act g (u h)) (A.M.inv (u (G.mul g h))))) = A.M.one := by
    rw [hcomm (A.M.inv (u g)), A.M.mul_assoc (A.M.mul (A.M.inv (A.act g (u h))) (u (G.mul g h)))]
    rw [grp_inv_mul_cancel_left]
    rw [A.M.mul_assoc, hcomm (u (G.mul g h)), A.M.mul_assoc,
        grp_inv_mul_cancel_left, A.M.inv_mul_cancel]
  rw [← A.M.mul_assoc, hcancel, A.M.one_mul]

private theorem cohom2_trans_of_comm {G : Grp} (A : GGroup G)
    (hcomm : ∀ x y : A.M.G, A.M.mul x y = A.M.mul y x) {f1 f2 f3 : Z2 A}
    (h12 : Cohom2 A f1 f2) (h23 : Cohom2 A f2 f3) : Cohom2 A f1 f3 := by
  rcases h12 with ⟨u1, hu1⟩
  rcases h23 with ⟨u2, hu2⟩
  refine ⟨fun g => A.M.mul (u1 g) (u2 g), fun g h => ?_⟩
  rw [hu2 g h, hu1 g h, A.act_op, grp_inv_mul, ← A.M.mul_assoc]
  congr 1
  let x1 := u1 g
  let x2 := u2 g
  let y1 := A.act g (u1 h)
  let y2 := A.act g (u2 h)
  let z1 := A.M.inv (u1 (G.mul g h))
  let z2 := A.M.inv (u2 (G.mul g h))
  change A.M.mul (A.M.mul x2 (A.M.mul y2 z2)) (A.M.mul x1 (A.M.mul y1 z1)) =
    A.M.mul (A.M.mul x1 x2) (A.M.mul (A.M.mul y1 y2) (A.M.mul z2 z1))
  have lcomm := grp_mul_left_comm A.M hcomm
  simp only [A.M.mul_assoc]
  rw [lcomm z2 x1, lcomm y2 x1, lcomm x2 x1]
  rw [lcomm z2 y1, lcomm y2 y1]

private theorem h2_eq_iff_of_comm {G : Grp} (A : GGroup G)
    (hcomm : ∀ x y : A.M.G, A.M.mul x y = A.M.mul y x) (f1 f2 : Z2 A) :
    Quot.mk (Cohom2 A) f1 = Quot.mk (Cohom2 A) f2 ↔ Cohom2 A f1 f2 :=
  quot_eq_iff_of_equiv (cohom2_refl A) (fun _ _ => cohom2_symm_of_comm A hcomm)
    (fun _ _ _ => cohom2_trans_of_comm A hcomm) f1 f2

private theorem defectZ2_exists {G : Grp} {A B C : GGroup G}
    (S : ShortExactGGroup A B C)
    (c : Z1 C) (b : G.G → B.M.G) (hb : ∀ g, S.π.toFun (b g) = c.1 g) (g h : G.G) :
    ∃ a : A.M.G, S.ι.toFun a =
      B.M.mul (B.M.mul (b g) (B.act g (b h))) (B.M.inv (b (G.mul g h))) := by
  apply (S.exact _).mp
  rw [S.π.map_mul, S.π.map_mul, S.π.map_inv, S.π.map_act, hb g, hb h, hb (G.mul g h),
      ← c.2 g h, C.M.mul_inv_cancel]

private noncomputable def defectZ2 {G : Grp} {A B C : GGroup G}
    (S : ShortExactGGroup A B C) (hcent : IsCentralExt S)
    (c : Z1 C) (b : G.G → B.M.G) (hb : ∀ g, S.π.toFun (b g) = c.1 g) : Z2 A :=
  ⟨fun g h => Classical.choose (defectZ2_exists S c b hb g h), fun g h k => by
    have hf : ∀ x y : G.G,
        B.M.mul (b x) (B.act x (b y)) =
          B.M.mul (S.ι.toFun (Classical.choose (defectZ2_exists S c b hb x y)))
            (b (G.mul x y)) := by
      intro x y
      rw [Classical.choose_spec (defectZ2_exists S c b hb x y), grp_inv_mul_cancel_right]
    apply S.ι_inj
    apply grp_mul_right_cancel B.M (c := b (G.mul g (G.mul h k)))
    have hway1 :
        B.M.mul (B.M.mul (S.ι.toFun (A.act g (Classical.choose (defectZ2_exists S c b hb h k))))
          (S.ι.toFun (Classical.choose (defectZ2_exists S c b hb g (G.mul h k)))))
          (b (G.mul g (G.mul h k))) =
        B.M.mul (b g) (B.M.mul (B.act g (b h)) (B.act (G.mul g h) (b k))) := by
      rw [B.M.mul_assoc, ← hf g (G.mul h k)]
      rw [← B.M.mul_assoc,
          hcent (A.act g (Classical.choose (defectZ2_exists S c b hb h k))) (b g),
          B.M.mul_assoc]
      rw [S.ι.map_act, ← B.act_op, ← hf h k, B.act_op, B.act_mul]
    have hway2 :
        B.M.mul (B.M.mul (S.ι.toFun (Classical.choose (defectZ2_exists S c b hb (G.mul g h) k)))
          (S.ι.toFun (Classical.choose (defectZ2_exists S c b hb g h))))
          (b (G.mul g (G.mul h k))) =
        B.M.mul (b g) (B.M.mul (B.act g (b h)) (B.act (G.mul g h) (b k))) := by
      rw [hcent (Classical.choose (defectZ2_exists S c b hb (G.mul g h) k))
          (S.ι.toFun (Classical.choose (defectZ2_exists S c b hb g h)))]
      rw [← G.mul_assoc g h k, B.M.mul_assoc, ← hf (G.mul g h) k]
      rw [← B.M.mul_assoc, ← hf g h, B.M.mul_assoc]
    rw [S.ι.map_mul, S.ι.map_mul, hway1, hway2]⟩

private theorem defectZ2_spec {G : Grp} {A B C : GGroup G}
    (S : ShortExactGGroup A B C) (hcent : IsCentralExt S)
    (c : Z1 C) (b : G.G → B.M.G) (hb : ∀ g, S.π.toFun (b g) = c.1 g) (g h : G.G) :
    S.ι.toFun ((defectZ2 S hcent c b hb).1 g h) =
      B.M.mul (B.M.mul (b g) (B.act g (b h))) (B.M.inv (b (G.mul g h))) :=
  Classical.choose_spec (defectZ2_exists S c b hb g h)

private theorem defectZ2_cohom_lift {G : Grp} {A B C : GGroup G}
    (S : ShortExactGGroup A B C) (hcent : IsCentralExt S)
    (c : Z1 C) (b1 b2 : G.G → B.M.G)
    (hb1 : ∀ g, S.π.toFun (b1 g) = c.1 g) (hb2 : ∀ g, S.π.toFun (b2 g) = c.1 g) :
    Cohom2 A (defectZ2 S hcent c b1 hb1) (defectZ2 S hcent c b2 hb2) := by
  have hu_ex : ∀ g : G.G, ∃ u : A.M.G, S.ι.toFun u = B.M.mul (b2 g) (B.M.inv (b1 g)) := by
    intro g
    apply (S.exact _).mp
    rw [S.π.map_mul, S.π.map_inv, hb2 g, hb1 g, C.M.mul_inv_cancel]
  let u : G.G → A.M.G := fun g => Classical.choose (hu_ex g)
  have hu : ∀ g : G.G, b2 g = B.M.mul (S.ι.toFun (u g)) (b1 g) := by
    intro g
    have h1 := Classical.choose_spec (hu_ex g)
    exact (grp_inv_mul_cancel_right B.M (b2 g) (b1 g)).symm.trans
      (congrArg (fun x => B.M.mul x (b1 g)) h1.symm)
  refine ⟨u, fun g h => ?_⟩
  apply S.ι_inj
  apply grp_mul_right_cancel B.M (c := b2 (G.mul g h))
  rw [defectZ2_spec S hcent c b2 hb2 g h, grp_inv_mul_cancel_right]
  rw [hu g, hu h, hu (G.mul g h), B.act_op]
  rw [S.ι.map_mul, S.ι.map_mul, S.ι.map_mul, S.ι.map_act]
  rw [B.M.mul_assoc (S.ι.toFun (u g)) (b1 g),
      ← B.M.mul_assoc (b1 g) (B.act g (S.ι.toFun (u h))),
      ← S.ι.map_act g (u h),
      ← hcent (A.act g (u h)) (b1 g),
      B.M.mul_assoc (S.ι.toFun (A.act g (u h))) (b1 g) (B.act g (b1 h))]
  have hf1 : B.M.mul (b1 g) (B.act g (b1 h)) =
      B.M.mul (S.ι.toFun ((defectZ2 S hcent c b1 hb1).1 g h)) (b1 (G.mul g h)) := by
    rw [defectZ2_spec S hcent c b1 hb1 g h, grp_inv_mul_cancel_right]
  rw [hf1]
  simp only [B.M.mul_assoc]
  congr 1
  congr 1
  rw [← B.M.mul_assoc (S.ι.toFun (A.M.inv (u (G.mul g h)))),
      hcent (A.M.inv (u (G.mul g h))) (S.ι.toFun ((defectZ2 S hcent c b1 hb1).1 g h)),
      S.ι.map_inv]
  simp only [B.M.mul_assoc]
  rw [grp_inv_mul_cancel_left]

private theorem pillar3 (G : Grp) (A B C : GGroup G) (S : ShortExactGGroup A B C)
    (hcent : IsCentralExt S) :
    ∃ δ1 : H1 C → H2 A,
      ∀ z : H1 C, δ1 z = baseH2 A ↔ ∃ y : H1 B, mapH1 S.π y = z := by
  let liftC : Z1 C → G.G → B.M.G := fun c g => Classical.choose (S.π_surj (c.1 g))
  have hliftC : ∀ (c : Z1 C) (g : G.G), S.π.toFun (liftC c g) = c.1 g :=
    fun c g => Classical.choose_spec (S.π_surj (c.1 g))
  let δ1 : H1 C → H2 A :=
    Quot.lift (fun c => Quot.mk (Cohom2 A) (defectZ2 S hcent c (liftC c) (hliftC c))) (by
      intro c1 c2 ⟨w, hw⟩
      rcases S.π_surj w with ⟨wB, hwB⟩
      let b2' : G.G → B.M.G :=
        fun g => B.M.mul (B.M.inv wB) (B.M.mul (liftC c1 g) (B.act g wB))
      have hb2' : ∀ g, S.π.toFun (b2' g) = c2.1 g := by
        intro g
        rw [S.π.map_mul, S.π.map_inv, S.π.map_mul, S.π.map_act, hwB, hliftC c1 g, hw g]
      have heq : defectZ2 S hcent c2 b2' hb2' = defectZ2 S hcent c1 (liftC c1) (hliftC c1) := by
        apply Subtype.ext
        funext g h
        apply S.ι_inj
        rw [defectZ2_spec S hcent c2 b2' hb2' g h]
        change B.M.mul
            (B.M.mul (B.M.mul (B.M.inv wB) (B.M.mul (liftC c1 g) (B.act g wB)))
              (B.act g (B.M.mul (B.M.inv wB) (B.M.mul (liftC c1 h) (B.act h wB)))))
            (B.M.inv (B.M.mul (B.M.inv wB) (B.M.mul (liftC c1 (G.mul g h)) (B.act (G.mul g h) wB)))) =
          S.ι.toFun ((defectZ2 S hcent c1 (liftC c1) (hliftC c1)).1 g h)
        rw [B.act_op, B.act_op, B.act_inv, B.act_mul, grp_inv_mul, grp_inv_mul, grp_inv_inv]
        simp only [B.M.mul_assoc]
        rw [grp_mul_inv_cancel_left, grp_mul_inv_cancel_left]
        have hdef := defectZ2_spec S hcent c1 (liftC c1) (hliftC c1) g h
        have hstep :
            B.M.mul (liftC c1 g) (B.M.mul (B.act g (liftC c1 h))
              (B.M.mul (B.M.inv (liftC c1 (G.mul g h))) wB)) =
            B.M.mul (S.ι.toFun ((defectZ2 S hcent c1 (liftC c1) (hliftC c1)).1 g h)) wB := by
          rw [hdef]
          simp only [B.M.mul_assoc]
        rw [hstep, hcent _ wB, grp_inv_mul_cancel_left]
      apply Quot.sound
      rw [← heq]
      exact defectZ2_cohom_lift S hcent c2 b2' (liftC c2) hb2' (hliftC c2))
  refine ⟨δ1, fun z => ?_⟩
  refine Quot.inductionOn z fun c => ?_
  change Quot.mk (Cohom2 A) (defectZ2 S hcent c (liftC c) (hliftC c)) =
    Quot.mk (Cohom2 A) (trivZ2 A) ↔ _
  rw [h2_eq_iff_of_comm A (central_a_comm hcent)]
  constructor
  · rintro ⟨u, hu⟩
    let b' : G.G → B.M.G := fun g => B.M.mul (S.ι.toFun (u g)) (liftC c g)
    have hb'_z1 : ∀ g h : G.G, b' (G.mul g h) = B.M.mul (b' g) (B.act g (b' h)) := by
      intro g h
      change B.M.mul (S.ι.toFun (u (G.mul g h))) (liftC c (G.mul g h)) =
        B.M.mul (B.M.mul (S.ι.toFun (u g)) (liftC c g))
          (B.act g (B.M.mul (S.ι.toFun (u h)) (liftC c h)))
      rw [B.act_op, ← S.ι.map_act g (u h)]
      rw [B.M.mul_assoc (S.ι.toFun (u g)) (liftC c g),
          ← B.M.mul_assoc (liftC c g) (S.ι.toFun (A.act g (u h))),
          ← hcent (A.act g (u h)) (liftC c g),
          B.M.mul_assoc (S.ι.toFun (A.act g (u h))) (liftC c g) (B.act g (liftC c h))]
      have hf : B.M.mul (liftC c g) (B.act g (liftC c h)) =
          B.M.mul (S.ι.toFun ((defectZ2 S hcent c (liftC c) (hliftC c)).1 g h))
            (liftC c (G.mul g h)) := by
        rw [defectZ2_spec S hcent c (liftC c) (hliftC c) g h, grp_inv_mul_cancel_right]
      rw [hf]
      have hugh : u (G.mul g h) =
          A.M.mul (u g) (A.M.mul (A.act g (u h))
            ((defectZ2 S hcent c (liftC c) (hliftC c)).1 g h)) := by
        have h1 := hu g h
        change A.M.one =
          A.M.mul (A.M.mul (u g) (A.M.mul (A.act g (u h)) (A.M.inv (u (G.mul g h)))))
            ((defectZ2 S hcent c (liftC c) (hliftC c)).1 g h) at h1
        have h2 := congrArg (A.M.mul (u (G.mul g h))) h1
        rw [A.M.mul_one] at h2
        rw [h2]
        have lcomm := grp_mul_left_comm A.M (central_a_comm hcent)
        simp only [A.M.mul_assoc]
        rw [lcomm (u (G.mul g h)) (u g), lcomm (u (G.mul g h)) (A.act g (u h)),
            grp_mul_inv_cancel_left]
      rw [hugh, S.ι.map_mul, S.ι.map_mul]
      simp only [B.M.mul_assoc]
    refine ⟨Quot.mk (Cohom1 B) ⟨b', hb'_z1⟩, ?_⟩
    change Quot.mk (Cohom1 C) (mapZ1 S.π ⟨b', hb'_z1⟩) = Quot.mk (Cohom1 C) c
    apply congrArg (Quot.mk (Cohom1 C))
    apply Subtype.ext
    funext g
    change S.π.toFun (B.M.mul (S.ι.toFun (u g)) (liftC c g)) = c.1 g
    rw [S.π.map_mul, (S.exact _).mpr ⟨u g, rfl⟩, C.M.one_mul, hliftC c g]
  · rintro ⟨y, hy⟩
    refine Quot.inductionOn y (fun b hy => ?_) hy
    have hδ : δ1 (Quot.mk (Cohom1 C) (mapZ1 S.π b)) = δ1 (Quot.mk (Cohom1 C) c) :=
      congrArg δ1 hy
    have htriv : defectZ2 S hcent (mapZ1 S.π b) b.1 (fun _ => rfl) = trivZ2 A := by
      apply Subtype.ext
      funext g h
      apply S.ι_inj
      change S.ι.toFun ((defectZ2 S hcent (mapZ1 S.π b) b.1 (fun _ => rfl)).1 g h) =
        S.ι.toFun A.M.one
      rw [defectZ2_spec S hcent (mapZ1 S.π b) b.1 (fun _ => rfl) g h, ← b.2 g h,
          B.M.mul_inv_cancel, S.ι.map_one]
    have hbase : δ1 (Quot.mk (Cohom1 C) (mapZ1 S.π b)) = Quot.mk (Cohom2 A) (trivZ2 A) := by
      change Quot.mk (Cohom2 A)
        (defectZ2 S hcent (mapZ1 S.π b) (liftC (mapZ1 S.π b)) (hliftC (mapZ1 S.π b))) =
        Quot.mk (Cohom2 A) (trivZ2 A)
      rw [← htriv]
      apply Quot.sound
      exact cohom2_symm_of_comm A (central_a_comm hcent)
        (defectZ2_cohom_lift S hcent (mapZ1 S.π b) b.1
          (liftC (mapZ1 S.π b)) (fun _ => rfl) (hliftC (mapZ1 S.π b)))
    have hbase_c : Quot.mk (Cohom2 A) (defectZ2 S hcent c (liftC c) (hliftC c)) =
        Quot.mk (Cohom2 A) (trivZ2 A) :=
      hδ.symm.trans hbase
    exact (h2_eq_iff_of_comm A (central_a_comm hcent) _ _).mp hbase_c

/-! ### Pillar 4: Concrete Non-Abelian Obstruction ($G = \mathbb{Z}/2\mathbb{Z}$, $M = S_3$) -/

private def z2Grp : Grp where
  G := Bool
  mul := xor
  one := false
  inv := id
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

private inductive S3Elem where
  | e | r | r2 | s | sr | sr2

private def s3Mul : S3Elem → S3Elem → S3Elem
  | .e, x => x
  | x, .e => x
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r, .s => .sr2
  | .r, .sr => .s
  | .r, .sr2 => .sr
  | .r2, .r => .e
  | .r2, .r2 => .r
  | .r2, .s => .sr
  | .r2, .sr => .sr2
  | .r2, .sr2 => .s
  | .s, .r => .sr
  | .s, .r2 => .sr2
  | .s, .s => .e
  | .s, .sr => .r
  | .s, .sr2 => .r2
  | .sr, .r => .sr2
  | .sr, .r2 => .s
  | .sr, .s => .r2
  | .sr, .sr => .e
  | .sr, .sr2 => .r
  | .sr2, .r => .s
  | .sr2, .r2 => .sr
  | .sr2, .s => .r
  | .sr2, .sr => .r2
  | .sr2, .sr2 => .e

private def s3Inv : S3Elem → S3Elem
  | .e => .e
  | .r => .r2
  | .r2 => .r
  | .s => .s
  | .sr => .sr
  | .sr2 => .sr2

private def s3Grp : Grp where
  G := S3Elem
  mul := s3Mul
  one := .e
  inv := s3Inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl
  mul_inv_cancel a := by cases a <;> rfl

private def s3TrivGGroup : GGroup z2Grp where
  M := s3Grp
  act _ m := m
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_op _ _ _ := rfl
  act_id _ := rfl
  act_inv _ _ := rfl

private theorem pillar4 :
    ∃ (G : Grp) (M : GGroup G) (a b : Z1 M),
      ¬ ∀ g h : G.G,
        M.M.mul (a.1 (G.mul g h)) (b.1 (G.mul g h)) =
          M.M.mul (M.M.mul (a.1 g) (b.1 g)) (M.act g (M.M.mul (a.1 h) (b.1 h))) := by
  let a : Z1 s3TrivGGroup :=
    ⟨fun g => cond g .s .e, fun g h => by cases g <;> cases h <;> rfl⟩
  let b : Z1 s3TrivGGroup :=
    ⟨fun g => cond g .sr .e, fun g h => by cases g <;> cases h <;> rfl⟩
  refine ⟨z2Grp, s3TrivGGroup, a, b, ?_⟩
  intro h
  have hff := h true true
  change S3Elem.e = S3Elem.r2 at hff
  cases hff

end OMA.P_mo_421357

theorem OMA.solution : type_of% @OMA.S_mo_421357.main :=
  ⟨OMA.P_mo_421357.pillar1,
   OMA.P_mo_421357.pillar2,
   OMA.P_mo_421357.pillar3,
   OMA.P_mo_421357.pillar4⟩
