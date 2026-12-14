import OMAStatements.S_mo_159084

namespace OMA.S_mo_159084

/-! ### 1. Basic group and transport lemmas -/

private theorem grp_cancel_left (G : Grp) (a b c : G.Carrier)
    (h : G.mul a b = G.mul a c) : b = c :=
  calc
    b = G.mul G.one b := (G.one_mul b).symm
    _ = G.mul (G.mul (G.inv a) a) b := by rw [G.inv_mul]
    _ = G.mul (G.inv a) (G.mul a b) := G.mul_assoc _ _ _
    _ = G.mul (G.inv a) (G.mul a c) := by rw [h]
    _ = G.mul (G.mul (G.inv a) a) c := (G.mul_assoc _ _ _).symm
    _ = G.mul G.one c := by rw [G.inv_mul]
    _ = c := G.one_mul c

private theorem grp_inv_one (G : Grp) : G.inv G.one = G.one :=
  grp_cancel_left G G.one (G.inv G.one) G.one (by rw [G.mul_inv, G.mul_one])

private theorem grp_inv_inv (G : Grp) (a : G.Carrier) : G.inv (G.inv a) = a :=
  grp_cancel_left G (G.inv a) (G.inv (G.inv a)) a (by rw [G.mul_inv, G.inv_mul])

private theorem grp_inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) :=
  grp_cancel_left G (G.mul a b) (G.inv (G.mul a b)) (G.mul (G.inv b) (G.inv a)) (by
    rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv])

private theorem eqRec_trans {α : Type} {P : α → Type} {a b c : α}
    (h₁ : a = b) (h₂ : b = c) (v : P a) :
    h₂ ▸ (h₁ ▸ v) = (h₁.trans h₂) ▸ v := by
  cases h₁
  cases h₂
  rfl

private theorem theta_congr_g_target {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) {g₁ g₂ : G.Carrier} (hg : g₁ = g₂)
    (x y : X.Carrier) (v : F x)
    (h₁ : X.act (G.inv g₁) x = y) (h₂ : X.act (G.inv g₂) x = y) :
    h₁ ▸ θ.theta g₁ x v = h₂ ▸ θ.theta g₂ x v := by
  cases hg
  rfl

private theorem theta_congr_gx {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) {g₁ g₂ : G.Carrier} (hg : g₁ = g₂)
    {x₁ x₂ : X.Carrier} (hx : x₁ = x₂) (v : F x₁)
    (hres : X.act (G.inv g₁) x₁ = X.act (G.inv g₂) x₂) :
    hres ▸ θ.theta g₁ x₁ v = θ.theta g₂ x₂ (hx ▸ v) := by
  cases hg
  cases hx
  rfl

private theorem lift_congr_g_target {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) {g₁ g₂ : G.Carrier} (hg : g₁ = g₂)
    (x y : X.Carrier) (v : F x)
    (h₁ : X.act g₁ x = y) (h₂ : X.act g₂ x = y) :
    h₁ ▸ α.lift g₁ x v = h₂ ▸ α.lift g₂ x v := by
  cases hg
  rfl

/-! ### 2. Part 1: Simplicial identities on `X_• = G^• × X` -/

private theorem part1_simplicial (G : Grp) (X : GAction G) :
    (∀ x, d10 X (s0 X x) = x ∧ d11 X (s0 X x) = x) ∧
    (∀ p, d10 X (d21 X p) = d10 X (d20 X p) ∧
          d10 X (d22 X p) = d11 X (d20 X p) ∧
          d11 X (d22 X p) = d11 X (d21 X p)) ∧
    (∀ p, d20 X (d31 X p) = d20 X (d30 X p) ∧
          d20 X (d32 X p) = d21 X (d30 X p) ∧
          d20 X (d33 X p) = d22 X (d30 X p) ∧
          d21 X (d32 X p) = d21 X (d31 X p) ∧
          d21 X (d33 X p) = d22 X (d31 X p) ∧
          d22 X (d33 X p) = d22 X (d32 X p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    refine ⟨?_, rfl⟩
    dsimp [d10, s0]
    rw [grp_inv_one, X.act_one]
  · intro p
    refine ⟨?_, rfl, rfl⟩
    dsimp [d10, d21, d20]
    rw [grp_inv_mul, X.act_mul]
  · intro p
    refine ⟨?_, rfl, rfl, ?_, rfl, rfl⟩
    · dsimp [d20, d31, d30]
      rw [grp_inv_mul, X.act_mul]
    · dsimp [d21, d32, d31]
      rw [G.mul_assoc]

/-! ### 3. Part 2: Fiberwise invertibility and `EquivCocycle X F ≃ EquivBundleAction X F` -/

private theorem cocycle_inv_left {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (x : X.Carrier) (v : F x)
    (h₁ : X.act (G.inv (G.inv g)) (X.act (G.inv g) x) = x) :
    h₁ ▸ θ.theta (G.inv g) (X.act (G.inv g) x) (θ.theta g x v) = v := by
  have hstep : X.act (G.inv (G.mul g (G.inv g))) x =
      X.act (G.inv (G.inv g)) (X.act (G.inv g) x) := by
    rw [grp_inv_mul, X.act_mul]
  have hone : X.act (G.inv G.one) x = x := by
    rw [grp_inv_one, X.act_one]
  rw [θ.cocycle g (G.inv g) x v hstep, eqRec_trans]
  rw [theta_congr_g_target θ (G.mul_inv g) x x v (hstep.trans h₁) hone]
  exact θ.norm x v hone

private theorem cocycle_inv_right {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) (g : G.Carrier) (x : X.Carrier) (v : F x)
    (h₂ : X.act (G.inv g) (X.act (G.inv (G.inv g)) x) = x) :
    h₂ ▸ θ.theta g (X.act (G.inv (G.inv g)) x) (θ.theta (G.inv g) x v) = v := by
  have hstep : X.act (G.inv (G.mul (G.inv g) g)) x =
      X.act (G.inv g) (X.act (G.inv (G.inv g)) x) := by
    rw [grp_inv_mul, X.act_mul]
  have hone : X.act (G.inv G.one) x = x := by
    rw [grp_inv_one, X.act_one]
  rw [θ.cocycle (G.inv g) g x v hstep, eqRec_trans]
  rw [theta_congr_g_target θ (G.inv_mul g) x x v (hstep.trans h₂) hone]
  exact θ.norm x v hone

private def cocycleToAct {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) : EquivBundleAction X F where
  lift g x v :=
    (congrArg (fun k => X.act k x) (grp_inv_inv G g)) ▸ θ.theta (G.inv g) x v
  lift_one x v := by
    rw [eqRec_trans]
    have hone : X.act (G.inv G.one) x = x := by
      rw [grp_inv_one, X.act_one]
    rw [theta_congr_g_target θ (grp_inv_one G) x x v _ hone]
    exact θ.norm x v hone
  lift_mul g₁ g₂ x v := by
    have hx : X.act (G.inv (G.inv g₂)) x = X.act g₂ x :=
      congrArg (fun k => X.act k x) (grp_inv_inv G g₂)
    have hres : X.act (G.inv (G.inv g₁)) (X.act (G.inv (G.inv g₂)) x) =
        X.act (G.inv (G.inv g₁)) (X.act g₂ x) :=
      congrArg (X.act (G.inv (G.inv g₁))) hx
    have hcoc : X.act (G.inv (G.mul (G.inv g₂) (G.inv g₁))) x =
        X.act (G.inv (G.inv g₁)) (X.act (G.inv (G.inv g₂)) x) := by
      rw [grp_inv_mul, X.act_mul]
    rw [← theta_congr_gx θ rfl hx (θ.theta (G.inv g₂) x v) hres]
    rw [θ.cocycle (G.inv g₂) (G.inv g₁) x v hcoc]
    rw [eqRec_trans, eqRec_trans, eqRec_trans]
    exact theta_congr_g_target θ (grp_inv_mul G g₁ g₂) x (X.act (G.mul g₁ g₂) x) v _ _

private def actToCocycle {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) : EquivCocycle X F where
  theta g x v := α.lift (G.inv g) x v
  cocycle g₁ g₂ x v h := by
    have hm := α.lift_mul (G.inv g₂) (G.inv g₁) x v
    have hm' : (X.act_mul (G.inv g₂) (G.inv g₁) x) ▸ α.lift (G.mul (G.inv g₂) (G.inv g₁)) x v =
        α.lift (G.inv g₂) (X.act (G.inv g₁) x) (α.lift (G.inv g₁) x v) := by
      rw [hm, eqRec_trans]
    rw [← hm']
    exact lift_congr_g_target α (grp_inv_mul G g₁ g₂).symm x
      (X.act (G.inv g₂) (X.act (G.inv g₁) x)) v _ h
  norm x v h := by
    rw [lift_congr_g_target α (grp_inv_one G) x x v h (X.act_one x)]
    exact α.lift_one x v

private theorem actToCocycle_cocycleToAct {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (θ : EquivCocycle X F) : actToCocycle (cocycleToAct θ) = θ := by
  cases θ with
  | mk theta cocycle norm =>
    have hfun : (actToCocycle (cocycleToAct ⟨theta, cocycle, norm⟩)).theta = theta := by
      funext g x v
      dsimp [actToCocycle, cocycleToAct]
      exact theta_congr_g_target ⟨theta, cocycle, norm⟩ (grp_inv_inv G g) x
        (X.act (G.inv g) x) v _ rfl
    dsimp [actToCocycle, cocycleToAct] at hfun ⊢
    congr

private theorem cocycleToAct_actToCocycle {G : Grp} {X : GAction G} {F : X.Carrier → Type}
    (α : EquivBundleAction X F) : cocycleToAct (actToCocycle α) = α := by
  cases α with
  | mk lift lift_one lift_mul =>
    have hfun : (cocycleToAct (actToCocycle ⟨lift, lift_one, lift_mul⟩)).lift = lift := by
      funext g x v
      dsimp [cocycleToAct, actToCocycle]
      exact lift_congr_g_target ⟨lift, lift_one, lift_mul⟩ (grp_inv_inv G g) x
        (X.act g x) v _ rfl
    dsimp [cocycleToAct, actToCocycle] at hfun ⊢
    congr

/-! ### 4. Part 3: Non-abelian `1`-cocycles `Z¹(G, A)` and `H¹(G, A)` over `BG` -/

private theorem ggroup_act_inv {G : Grp} (A : GGroup G) (g : G.Carrier) (a : A.grp.Carrier) :
    A.act g (A.grp.inv a) = A.grp.inv (A.act g a) :=
  grp_cancel_left A.grp (A.act g a) (A.act g (A.grp.inv a)) (A.grp.inv (A.act g a)) (by
    rw [← A.act_hom_mul, A.grp.mul_inv, A.act_hom_one, A.grp.mul_inv])

private theorem cocycle1_one {G : Grp} {A : GGroup G} (α : Cocycle1 A) :
    α.val G.one = A.grp.one := by
  have h := α.cocycle G.one G.one
  rw [G.one_mul, A.act_one] at h
  exact (grp_cancel_left A.grp (α.val G.one) A.grp.one (α.val G.one) (by
    rw [A.grp.mul_one, ← h])).symm

private theorem cohomologous_refl {G : Grp} {A : GGroup G} (α : Cocycle1 A) :
    Cohomologous α α := by
  refine ⟨A.grp.one, fun g => ?_⟩
  rw [grp_inv_one, A.act_hom_one, A.grp.mul_one, A.grp.one_mul]

private theorem cohomologous_symm {G : Grp} {A : GGroup G} {α β : Cocycle1 A}
    (h : Cohomologous α β) : Cohomologous β α := by
  rcases h with ⟨a, ha⟩
  refine ⟨A.grp.inv a, fun g => ?_⟩
  rw [ha g, grp_inv_inv, ggroup_act_inv, ← A.grp.mul_assoc,
      ← A.grp.mul_assoc a (A.grp.inv a), A.grp.mul_inv, A.grp.one_mul,
      A.grp.mul_assoc, A.grp.mul_inv, A.grp.mul_one]

private theorem cohomologous_trans {G : Grp} {A : GGroup G} {α β γ : Cocycle1 A}
    (h₁ : Cohomologous α β) (h₂ : Cohomologous β γ) : Cohomologous α γ := by
  rcases h₁ with ⟨a, ha⟩
  rcases h₂ with ⟨b, hb⟩
  refine ⟨A.grp.mul a b, fun g => ?_⟩
  rw [hb g, ha g, grp_inv_mul, A.act_hom_mul]
  rw [A.grp.mul_assoc (A.grp.inv b), A.grp.mul_assoc (A.grp.inv a),
      ← A.grp.mul_assoc (α.val g), ← A.grp.mul_assoc (A.grp.inv a)]

/-! ### 5. Part 4: Abelian `G`-module bar cochain complex `δ¹ ∘ δ⁰ = 0` and `δ² ∘ δ¹ = 0` -/

private theorem ab_add_zero {G : Grp} (A : AbGMod G) (a : A.Carrier) :
    A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_neg_add {G : Grp} (A : AbGMod G) (a : A.Carrier) :
    A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_neg_neg {G : Grp} (A : AbGMod G) (a : A.Carrier) :
    A.neg (A.neg a) = a := by
  calc
    A.neg (A.neg a) = A.add A.zero (A.neg (A.neg a)) := (A.zero_add _).symm
    _ = A.add (A.add a (A.neg a)) (A.neg (A.neg a)) := by rw [A.add_neg]
    _ = A.add a (A.add (A.neg a) (A.neg (A.neg a))) := A.add_assoc _ _ _
    _ = A.add a A.zero := by rw [A.add_neg]
    _ = a := ab_add_zero A a

private theorem ab_neg_add_distrib {G : Grp} (A : AbGMod G) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have hsum : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc b, A.add_comm b (A.neg a),
        A.add_assoc (A.neg a), A.add_neg, ab_add_zero, A.add_neg]
  calc
    A.neg (A.add a b) = A.add (A.neg (A.add a b)) A.zero := (ab_add_zero A _).symm
    _ = A.add (A.neg (A.add a b)) (A.add (A.add a b) (A.add (A.neg a) (A.neg b))) := by rw [hsum]
    _ = A.add (A.add (A.neg (A.add a b)) (A.add a b)) (A.add (A.neg a) (A.neg b)) :=
      (A.add_assoc _ _ _).symm
    _ = A.add A.zero (A.add (A.neg a) (A.neg b)) := by rw [ab_neg_add]
    _ = A.add (A.neg a) (A.neg b) := A.zero_add _

private theorem ab_cancel3 {G : Grp} (A : AbGMod G) (x y z : A.Carrier) :
    A.add (A.add (A.add x (A.neg y)) (A.add (A.neg x) z)) (A.add y (A.neg z)) = A.zero := by
  have h1 : A.add (A.add x (A.neg y)) (A.add (A.neg x) z) = A.add (A.neg y) z := by
    rw [A.add_comm x (A.neg y), A.add_assoc (A.neg y), ← A.add_assoc x,
        A.add_neg, A.zero_add]
  rw [h1, A.add_assoc (A.neg y), A.add_comm z, A.add_assoc y, ab_neg_add,
      ab_add_zero, ab_neg_add]

private theorem ab_cancel6 {G : Grp} (A : AbGMod G) (t1 t2 t3 t4 t5 t6 : A.Carrier) :
    A.add (A.add (A.add
      (A.add (A.add t1 (A.neg t2)) t3)
      (A.add (A.add (A.neg t1) t4) (A.neg t5)))
      (A.add (A.add t2 (A.neg t4)) t6))
      (A.add (A.add (A.neg t3) t5) (A.neg t6)) = A.zero := by
  have h12 : A.add (A.add (A.add t1 (A.neg t2)) t3)
      (A.add (A.add (A.neg t1) t4) (A.neg t5)) =
      A.add (A.add (A.neg t2) t3) (A.add t4 (A.neg t5)) := by
    have hpair : A.add (A.add t1 (A.neg t2)) (A.add (A.neg t1) t4) =
        A.add (A.neg t2) t4 := by
      rw [A.add_comm t1 (A.neg t2), A.add_assoc (A.neg t2),
          ← A.add_assoc t1, A.add_neg, A.zero_add]
    calc
      A.add (A.add (A.add t1 (A.neg t2)) t3) (A.add (A.add (A.neg t1) t4) (A.neg t5))
        = A.add (A.add (A.add t1 (A.neg t2)) (A.add (A.neg t1) t4)) (A.add t3 (A.neg t5)) := by
            rw [A.add_assoc (A.add t1 (A.neg t2)),
                ← A.add_assoc t3 (A.add (A.neg t1) t4),
                A.add_comm t3 (A.add (A.neg t1) t4),
                A.add_assoc (A.add (A.neg t1) t4),
                ← A.add_assoc (A.add t1 (A.neg t2))]
      _ = A.add (A.add (A.neg t2) t4) (A.add t3 (A.neg t5)) := by rw [hpair]
      _ = A.add (A.add (A.neg t2) t3) (A.add t4 (A.neg t5)) := by
            rw [A.add_assoc (A.neg t2), ← A.add_assoc t4 t3,
                A.add_comm t4 t3, A.add_assoc t3, ← A.add_assoc (A.neg t2)]
  have h34 : A.add (A.add (A.add t2 (A.neg t4)) t6)
      (A.add (A.add (A.neg t3) t5) (A.neg t6)) =
      A.add (A.add t2 (A.neg t4)) (A.add (A.neg t3) t5) := by
    rw [A.add_assoc (A.add t2 (A.neg t4)), A.add_comm t6,
        A.add_assoc (A.add (A.neg t3) t5), A.add_comm (A.neg t6) t6,
        A.add_neg, ab_add_zero]
  rw [A.add_assoc, h12, A.add_comm (A.add (A.add (A.neg t2) t3) (A.add t4 (A.neg t5)))]
  rw [← A.add_assoc, h34]
  have s1 : A.add (A.add t2 (A.neg t4)) (A.add (A.neg t2) t3) = A.add (A.neg t4) t3 := by
    rw [A.add_comm t2 (A.neg t4), A.add_assoc (A.neg t4), ← A.add_assoc t2,
        A.add_neg, A.zero_add]
  have s2 : A.add (A.add (A.neg t3) t5) (A.add t4 (A.neg t5)) = A.add (A.neg t3) t4 := by
    rw [A.add_assoc (A.neg t3), A.add_comm t5, A.add_assoc t4, A.add_comm (A.neg t5) t5,
        A.add_neg, ab_add_zero]
  rw [A.add_assoc (A.add (A.add t2 (A.neg t4)) (A.add (A.neg t3) t5)),
      A.add_assoc (A.add t2 (A.neg t4)),
      ← A.add_assoc (A.add (A.neg t3) t5) (A.add (A.neg t2) t3),
      A.add_comm (A.add (A.neg t3) t5) (A.add (A.neg t2) t3),
      A.add_assoc (A.add (A.neg t2) t3),
      ← A.add_assoc (A.add t2 (A.neg t4)) (A.add (A.neg t2) t3),
      s1, s2, A.add_assoc (A.neg t4), ← A.add_assoc t3, A.add_neg, A.zero_add, ab_neg_add]

private theorem delta1_delta0 {G : Grp} (A : AbGMod G) (a : A.Carrier) (g₁ g₂ : G.Carrier) :
    delta1 A (delta0 A a) g₁ g₂ = A.zero := by
  dsimp [delta1, delta0]
  rw [A.act_add, A.act_neg, ← A.act_mul, ab_neg_add_distrib, ab_neg_neg]
  exact ab_cancel3 A (A.act (G.mul g₁ g₂) a) (A.act g₁ a) a

private theorem delta2_delta1 {G : Grp} (A : AbGMod G) (f : G.Carrier → A.Carrier)
    (g₁ g₂ g₃ : G.Carrier) :
    delta2 A (delta1 A f) g₁ g₂ g₃ = A.zero := by
  dsimp [delta2, delta1]
  rw [A.act_add, A.act_add, A.act_neg, ← A.act_mul,
      ab_neg_add_distrib, ab_neg_add_distrib, ab_neg_neg,
      ab_neg_add_distrib, ab_neg_add_distrib, ab_neg_neg,
      G.mul_assoc]
  exact ab_cancel6 A
    (A.act (G.mul g₁ g₂) (f g₃))
    (A.act g₁ (f (G.mul g₂ g₃)))
    (A.act g₁ (f g₂))
    (f (G.mul g₁ (G.mul g₂ g₃)))
    (f (G.mul g₁ g₂))
    (f g₁)

private theorem delta1_eq_zero_iff {G : Grp} (A : AbGMod G) (f : G.Carrier → A.Carrier) :
    (∀ g₁ g₂, delta1 A f g₁ g₂ = A.zero) ↔
    (∀ g₁ g₂, f (G.mul g₁ g₂) = A.add (f g₁) (A.act g₁ (f g₂))) := by
  constructor
  · intro h g₁ g₂
    have h0 := h g₁ g₂
    dsimp [delta1] at h0
    have h1 : A.add (A.add (f g₁) (A.act g₁ (f g₂))) (A.neg (f (G.mul g₁ g₂))) = A.zero := by
      rw [A.add_comm (f g₁), A.add_assoc, A.add_comm (f g₁), ← A.add_assoc]
      exact h0
    calc
      f (G.mul g₁ g₂) = A.add A.zero (f (G.mul g₁ g₂)) := (A.zero_add _).symm
      _ = A.add (A.add (A.add (f g₁) (A.act g₁ (f g₂))) (A.neg (f (G.mul g₁ g₂))))
          (f (G.mul g₁ g₂)) := by rw [h1]
      _ = A.add (A.add (f g₁) (A.act g₁ (f g₂)))
          (A.add (A.neg (f (G.mul g₁ g₂))) (f (G.mul g₁ g₂))) := A.add_assoc _ _ _
      _ = A.add (A.add (f g₁) (A.act g₁ (f g₂))) A.zero := by rw [ab_neg_add]
      _ = A.add (f g₁) (A.act g₁ (f g₂)) := ab_add_zero A _
  · intro h g₁ g₂
    dsimp [delta1]
    rw [h g₁ g₂, ab_neg_add_distrib, A.add_assoc,
        A.add_comm (A.neg (f g₁)), ← A.add_assoc (A.act g₁ (f g₂)),
        ← A.add_assoc (A.act g₁ (f g₂)), A.add_neg, A.zero_add, ab_neg_add]

end OMA.S_mo_159084

/-! ### 6. Main theorem -/

theorem OMA.solution : type_of% @OMA.S_mo_159084.main := by
  refine ⟨OMA.S_mo_159084.part1_simplicial, ?_, ?_, ?_⟩
  · intro G X F
    refine ⟨fun θ g x v h₁ h₂ =>
        ⟨OMA.S_mo_159084.cocycle_inv_left θ g x v h₁,
         OMA.S_mo_159084.cocycle_inv_right θ g x v h₂⟩,
      OMA.S_mo_159084.cocycleToAct, OMA.S_mo_159084.actToCocycle,
      OMA.S_mo_159084.actToCocycle_cocycleToAct, OMA.S_mo_159084.cocycleToAct_actToCocycle⟩
  · intro G A
    exact ⟨OMA.S_mo_159084.cocycle1_one, OMA.S_mo_159084.cohomologous_refl,
      fun _ _ => OMA.S_mo_159084.cohomologous_symm,
      fun _ _ _ => OMA.S_mo_159084.cohomologous_trans⟩
  · intro G A
    exact ⟨OMA.S_mo_159084.delta1_delta0 A, OMA.S_mo_159084.delta2_delta1 A,
      OMA.S_mo_159084.delta1_eq_zero_iff A⟩
