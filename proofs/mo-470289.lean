import OMAStatements.S_mo_470289

open OMA.S_mo_470289

private theorem grp_mul_right_cancel {D : Type} (RD : GroupData D) {a b c : D}
    (h : RD.mul a c = RD.mul b c) : a = b := by
  have h1 := congrArg (fun x => RD.mul x (RD.inv c)) h
  simp only [RD.mul_assoc, RD.mul_right_inv, RD.mul_one] at h1
  exact h1

private theorem ab_inv_mul {A : Type} (RA : AbGroupData A) (a b : A) :
    RA.inv (RA.mul a b) = RA.mul (RA.inv a) (RA.inv b) := by
  apply grp_mul_right_cancel RA.toGroupData (c := RA.mul a b)
  rw [RA.mul_left_inv]
  symm
  calc
    RA.mul (RA.mul (RA.inv a) (RA.inv b)) (RA.mul a b)
      = RA.mul (RA.mul (RA.inv a) a) (RA.mul (RA.inv b) b) := by
        rw [RA.mul_assoc, ← RA.mul_assoc (RA.inv b) a b, RA.mul_comm (RA.inv b) a,
            RA.mul_assoc a (RA.inv b) b, ← RA.mul_assoc (RA.inv a) a]
    _ = RA.one := by rw [RA.mul_left_inv, RA.mul_left_inv, RA.one_mul]

private theorem ab_act_inv {G A : Type} {RG : GroupData G} {RA : AbGroupData A}
    (M : GModuleData RG RA) (g : G) (a : A) :
    M.act g (RA.inv a) = RA.inv (M.act g a) := by
  apply grp_mul_right_cancel RA.toGroupData (c := M.act g a)
  rw [← M.act_prod, RA.mul_left_inv, RA.mul_left_inv]
  apply grp_mul_right_cancel RA.toGroupData (c := M.act g RA.one)
  rw [← M.act_prod, RA.one_mul, RA.one_mul]

private theorem d2_inv {G A : Type} {RG : GroupData G} {RA : AbGroupData A}
    (M : GModuleData RG RA) (c : G -> G -> A) (g h k : G) :
    RA.mul (d2 M c g h k) (d2 M (fun x y => RA.inv (c x y)) g h k) = RA.one := by
  unfold d2
  rw [ab_act_inv]
  have hinv_inv : forall x : A, RA.inv (RA.inv x) = x := by
    intro x
    apply grp_mul_right_cancel RA.toGroupData (c := RA.inv x)
    rw [RA.mul_left_inv, RA.mul_right_inv]
  rw [hinv_inv, hinv_inv]
  -- Pair each element with its inverse using commutativity and associativity
  have pair4 : forall w x y z : A,
      RA.mul (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z)))
             (RA.mul (RA.mul (RA.inv w) x) (RA.mul (RA.inv y) z)) = RA.one := by
    intro w x y z
    have p1 : RA.mul (RA.mul w (RA.inv x)) (RA.mul (RA.inv w) x) = RA.one := by
      calc
        RA.mul (RA.mul w (RA.inv x)) (RA.mul (RA.inv w) x)
          = RA.mul (RA.mul w (RA.inv w)) (RA.mul (RA.inv x) x) := by
            rw [RA.mul_assoc, ← RA.mul_assoc (RA.inv x) (RA.inv w) x,
                RA.mul_comm (RA.inv x) (RA.inv w), RA.mul_assoc (RA.inv w) (RA.inv x) x,
                ← RA.mul_assoc w (RA.inv w)]
        _ = RA.one := by rw [RA.mul_right_inv, RA.mul_left_inv, RA.one_mul]
    have p2 : RA.mul (RA.mul y (RA.inv z)) (RA.mul (RA.inv y) z) = RA.one := by
      calc
        RA.mul (RA.mul y (RA.inv z)) (RA.mul (RA.inv y) z)
          = RA.mul (RA.mul y (RA.inv y)) (RA.mul (RA.inv z) z) := by
            rw [RA.mul_assoc, ← RA.mul_assoc (RA.inv z) (RA.inv y) z,
                RA.mul_comm (RA.inv z) (RA.inv y), RA.mul_assoc (RA.inv y) (RA.inv z) z,
                ← RA.mul_assoc y (RA.inv y)]
        _ = RA.one := by rw [RA.mul_right_inv, RA.mul_left_inv, RA.one_mul]
    calc
      RA.mul (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z)))
             (RA.mul (RA.mul (RA.inv w) x) (RA.mul (RA.inv y) z))
        = RA.mul (RA.mul (RA.mul w (RA.inv x)) (RA.mul (RA.inv w) x))
                 (RA.mul (RA.mul y (RA.inv z)) (RA.mul (RA.inv y) z)) := by
          rw [RA.mul_assoc,
              ← RA.mul_assoc (RA.mul y (RA.inv z)) (RA.mul (RA.inv w) x),
              RA.mul_comm (RA.mul y (RA.inv z)) (RA.mul (RA.inv w) x),
              RA.mul_assoc (RA.mul (RA.inv w) x) (RA.mul y (RA.inv z)),
              ← RA.mul_assoc (RA.mul w (RA.inv x)) (RA.mul (RA.inv w) x)]
      _ = RA.one := by rw [p1, p2, RA.one_mul]
  exact pair4 (M.act g (c h k)) (c (RG.mul g h) k) (c g (RG.mul h k)) (c g h)

private theorem teichmuller_is_cocycle3 {G A D : Type}
    (RG : GroupData G) (RA : AbGroupData A) (RD : GroupData D)
    (M : GModuleData RG RA) (TD : TeichmullerData RG RA RD M) :
    IsCocycle3 M TD.t := by
  intro g h k l
  -- Compute phi g (phi h (u k l)) * phi g (u h (k*l)) * u g (h*(k*l)) in two ways
  have way1 :
      RD.mul (RD.mul (TD.phi g (TD.phi h (TD.u k l))) (TD.phi g (TD.u h (RG.mul k l))))
             (TD.u g (RG.mul h (RG.mul k l))) =
      RD.mul (TD.iota (RA.mul (RA.mul (M.act g (TD.t h k l)) (TD.t g (RG.mul h k) l)) (TD.t g h k)))
             (RD.mul (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) (TD.u (RG.mul (RG.mul g h) k) l)) := by
    calc
      RD.mul (RD.mul (TD.phi g (TD.phi h (TD.u k l))) (TD.phi g (TD.u h (RG.mul k l))))
             (TD.u g (RG.mul h (RG.mul k l)))
        = RD.mul (TD.phi g (RD.mul (TD.phi h (TD.u k l)) (TD.u h (RG.mul k l))))
                 (TD.u g (RG.mul h (RG.mul k l))) := by rw [← TD.phi_mul]
      _ = RD.mul (TD.phi g (RD.mul (RD.mul (TD.iota (TD.t h k l)) (TD.u h k)) (TD.u (RG.mul h k) l)))
                 (TD.u g (RG.mul h (RG.mul k l))) := by rw [TD.t_spec h k l]
      _ = RD.mul (RD.mul (RD.mul (TD.iota (M.act g (TD.t h k l))) (TD.phi g (TD.u h k)))
                         (TD.phi g (TD.u (RG.mul h k) l)))
                 (TD.u g (RG.mul (RG.mul h k) l)) := by
          rw [TD.phi_mul, TD.phi_mul, TD.phi_iota, RG.mul_assoc]
      _ = RD.mul (RD.mul (TD.iota (M.act g (TD.t h k l))) (TD.phi g (TD.u h k)))
                 (RD.mul (TD.phi g (TD.u (RG.mul h k) l)) (TD.u g (RG.mul (RG.mul h k) l))) := by
          rw [RD.mul_assoc]
      _ = RD.mul (RD.mul (TD.iota (M.act g (TD.t h k l))) (TD.phi g (TD.u h k)))
                 (RD.mul (RD.mul (TD.iota (TD.t g (RG.mul h k) l)) (TD.u g (RG.mul h k)))
                         (TD.u (RG.mul g (RG.mul h k)) l)) := by
          rw [TD.t_spec g (RG.mul h k) l]
      _ = RD.mul (RD.mul (TD.iota (M.act g (TD.t h k l)))
                         (RD.mul (TD.iota (TD.t g (RG.mul h k) l))
                                 (RD.mul (TD.phi g (TD.u h k)) (TD.u g (RG.mul h k)))))
                 (TD.u (RG.mul (RG.mul g h) k) l) := by
          rw [← RD.mul_assoc (RD.mul (TD.iota (M.act g (TD.t h k l))) (TD.phi g (TD.u h k))),
              RD.mul_assoc (TD.iota (M.act g (TD.t h k l))) (TD.phi g (TD.u h k)),
              ← RD.mul_assoc (TD.phi g (TD.u h k)) (TD.iota (TD.t g (RG.mul h k) l)),
              ← TD.iota_central (TD.t g (RG.mul h k) l) (TD.phi g (TD.u h k)),
              RD.mul_assoc (TD.iota (TD.t g (RG.mul h k) l)) (TD.phi g (TD.u h k)),
              RG.mul_assoc g h k]
      _ = RD.mul (RD.mul (TD.iota (M.act g (TD.t h k l)))
                         (RD.mul (TD.iota (TD.t g (RG.mul h k) l))
                                 (RD.mul (RD.mul (TD.iota (TD.t g h k)) (TD.u g h)) (TD.u (RG.mul g h) k))))
                 (TD.u (RG.mul (RG.mul g h) k) l) := by
          rw [TD.t_spec g h k]
      _ = RD.mul (TD.iota (RA.mul (RA.mul (M.act g (TD.t h k l)) (TD.t g (RG.mul h k) l)) (TD.t g h k)))
                 (RD.mul (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) (TD.u (RG.mul (RG.mul g h) k) l)) := by
          simp only [TD.iota_mul, RD.mul_assoc]
  have way2 :
      RD.mul (RD.mul (TD.phi g (TD.phi h (TD.u k l))) (TD.phi g (TD.u h (RG.mul k l))))
             (TD.u g (RG.mul h (RG.mul k l))) =
      RD.mul (TD.iota (RA.mul (TD.t g h (RG.mul k l)) (TD.t (RG.mul g h) k l)))
             (RD.mul (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) (TD.u (RG.mul (RG.mul g h) k) l)) := by
    calc
      RD.mul (RD.mul (TD.phi g (TD.phi h (TD.u k l))) (TD.phi g (TD.u h (RG.mul k l))))
             (TD.u g (RG.mul h (RG.mul k l)))
        = RD.mul (TD.phi g (TD.phi h (TD.u k l)))
                 (RD.mul (TD.phi g (TD.u h (RG.mul k l))) (TD.u g (RG.mul h (RG.mul k l)))) := by
          rw [RD.mul_assoc]
      _ = RD.mul (RD.mul (RD.mul (TD.u g h) (TD.phi (RG.mul g h) (TD.u k l))) (RD.inv (TD.u g h)))
                 (RD.mul (RD.mul (TD.iota (TD.t g h (RG.mul k l))) (TD.u g h)) (TD.u (RG.mul g h) (RG.mul k l))) := by
          rw [TD.phi_comp g h (TD.u k l), TD.t_spec g h (RG.mul k l)]
      _ = RD.mul (TD.iota (TD.t g h (RG.mul k l)))
                 (RD.mul (TD.u g h)
                         (RD.mul (TD.phi (RG.mul g h) (TD.u k l)) (TD.u (RG.mul g h) (RG.mul k l)))) := by
          -- Move central iota to the front, then cancel inv (u g h) * u g h
          rw [RD.mul_assoc (TD.iota (TD.t g h (RG.mul k l))) (TD.u g h) (TD.u (RG.mul g h) (RG.mul k l)),
              ← RD.mul_assoc _ (TD.iota (TD.t g h (RG.mul k l))),
              ← TD.iota_central (TD.t g h (RG.mul k l)),
              RD.mul_assoc (TD.iota (TD.t g h (RG.mul k l)))]
          congr 1
          rw [RD.mul_assoc (RD.mul (TD.u g h) (TD.phi (RG.mul g h) (TD.u k l))) (RD.inv (TD.u g h)),
              ← RD.mul_assoc (RD.inv (TD.u g h)) (TD.u g h),
              RD.mul_left_inv, RD.one_mul, RD.mul_assoc]
      _ = RD.mul (TD.iota (TD.t g h (RG.mul k l)))
                 (RD.mul (TD.u g h)
                         (RD.mul (RD.mul (TD.iota (TD.t (RG.mul g h) k l)) (TD.u (RG.mul g h) k))
                                 (TD.u (RG.mul (RG.mul g h) k) l))) := by
          rw [TD.t_spec (RG.mul g h) k l]
      _ = RD.mul (TD.iota (RA.mul (TD.t g h (RG.mul k l)) (TD.t (RG.mul g h) k l)))
                 (RD.mul (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) (TD.u (RG.mul (RG.mul g h) k) l)) := by
          rw [← RD.mul_assoc (TD.u g h) (RD.mul (TD.iota (TD.t (RG.mul g h) k l)) (TD.u (RG.mul g h) k)),
              ← RD.mul_assoc (TD.u g h) (TD.iota (TD.t (RG.mul g h) k l)),
              ← TD.iota_central (TD.t (RG.mul g h) k l) (TD.u g h),
              TD.iota_mul]
          simp only [RD.mul_assoc]
  have heq_iota := grp_mul_right_cancel RD (way1.symm.trans way2)
  have heq := TD.iota_inj _ _ heq_iota
  -- heq : (g.t(h,k,l) * t(g,hk,l)) * t(g,h,k) = t(g,h,kl) * t(gh,k,l)
  unfold d3
  have rearr :
      RA.mul
        (RA.mul
          (RA.mul (M.act g (TD.t h k l)) (RA.inv (TD.t (RG.mul g h) k l)))
          (RA.mul (TD.t g (RG.mul h k) l) (RA.inv (TD.t g h (RG.mul k l)))))
        (TD.t g h k) =
      RA.mul
        (RA.mul (RA.mul (M.act g (TD.t h k l)) (TD.t g (RG.mul h k) l)) (TD.t g h k))
        (RA.inv (RA.mul (TD.t g h (RG.mul k l)) (TD.t (RG.mul g h) k l))) := by
    rw [ab_inv_mul]
    -- Reorder abelian product
    have step : forall a b c d e : A,
        RA.mul (RA.mul (RA.mul a b) (RA.mul c d)) e =
        RA.mul (RA.mul (RA.mul a c) e) (RA.mul d b) := by
      intro a b c d e
      calc
        RA.mul (RA.mul (RA.mul a b) (RA.mul c d)) e
          = RA.mul (RA.mul (RA.mul a c) (RA.mul d b)) e := by
            congr 1
            rw [RA.mul_assoc a b (RA.mul c d),
                ← RA.mul_assoc b c d, RA.mul_comm b c, RA.mul_assoc c b d,
                RA.mul_comm b d, ← RA.mul_assoc a c (RA.mul d b)]
        _ = RA.mul (RA.mul (RA.mul a c) e) (RA.mul d b) := by
            rw [RA.mul_assoc, RA.mul_comm (RA.mul d b) e, ← RA.mul_assoc]
    exact step (M.act g (TD.t h k l)) (RA.inv (TD.t (RG.mul g h) k l))
               (TD.t g (RG.mul h k) l) (RA.inv (TD.t g h (RG.mul k l))) (TD.t g h k)
  rw [rearr, heq, RA.mul_right_inv]

private theorem teichmuller_rescale {G A D : Type}
    (RG : GroupData G) (RA : AbGroupData A) (RD : GroupData D)
    (M : GModuleData RG RA) (TD : TeichmullerData RG RA RD M)
    (c : G -> G -> A) (t' : G -> G -> G -> A)
    (ht' : forall g h k,
      RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
             (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
      RD.mul (RD.mul (TD.iota (t' g h k))
                     (RD.mul (TD.iota (c g h)) (TD.u g h)))
             (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))) :
    forall g h k, t' g h k = RA.mul (TD.t g h k) (d2 M c g h k) := by
  intro g h k
  have h1 := ht' g h k
  -- Simplify LHS to iota (M.act g (c h k) * c g (h*k) * t g h k) * (u g h * u (gh) k)
  have hlhs :
      RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
             (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
      RD.mul (TD.iota (RA.mul (TD.t g h k) (RA.mul (M.act g (c h k)) (c g (RG.mul h k)))))
             (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
    rw [TD.phi_mul, TD.phi_iota]
    calc
      RD.mul (RD.mul (TD.iota (M.act g (c h k))) (TD.phi g (TD.u h k)))
             (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k)))
        = RD.mul (RD.mul (TD.iota (M.act g (c h k))) (TD.iota (c g (RG.mul h k))))
                 (RD.mul (TD.phi g (TD.u h k)) (TD.u g (RG.mul h k))) := by
          rw [RD.mul_assoc (TD.iota (M.act g (c h k))),
              ← RD.mul_assoc (TD.phi g (TD.u h k)) (TD.iota (c g (RG.mul h k))),
              ← TD.iota_central (c g (RG.mul h k)) (TD.phi g (TD.u h k)),
              RD.mul_assoc (TD.iota (c g (RG.mul h k))) (TD.phi g (TD.u h k)),
              ← RD.mul_assoc (TD.iota (M.act g (c h k))) (TD.iota (c g (RG.mul h k)))]
      _ = RD.mul (TD.iota (RA.mul (M.act g (c h k)) (c g (RG.mul h k))))
                 (RD.mul (RD.mul (TD.iota (TD.t g h k)) (TD.u g h)) (TD.u (RG.mul g h) k)) := by
          rw [← TD.iota_mul, TD.t_spec g h k]
      _ = RD.mul (TD.iota (RA.mul (TD.t g h k) (RA.mul (M.act g (c h k)) (c g (RG.mul h k)))))
                 (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
          rw [RA.mul_comm (TD.t g h k)]
          simp only [TD.iota_mul, RD.mul_assoc]
  have hrhs :
      RD.mul (RD.mul (TD.iota (t' g h k))
                     (RD.mul (TD.iota (c g h)) (TD.u g h)))
             (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k)) =
      RD.mul (TD.iota (RA.mul (t' g h k) (RA.mul (c g h) (c (RG.mul g h) k))))
             (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
    calc
      RD.mul (RD.mul (TD.iota (t' g h k)) (RD.mul (TD.iota (c g h)) (TD.u g h)))
             (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))
        = RD.mul (RD.mul (TD.iota (t' g h k)) (TD.iota (c g h)))
                 (RD.mul (TD.u g h) (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (RD.mul (TD.iota (t' g h k)) (TD.iota (c g h)))
                 (RD.mul (TD.iota (c (RG.mul g h) k)) (RD.mul (TD.u g h) (TD.u (RG.mul g h) k))) := by
          rw [← RD.mul_assoc (TD.u g h) (TD.iota (c (RG.mul g h) k)),
              ← TD.iota_central (c (RG.mul g h) k) (TD.u g h),
              RD.mul_assoc (TD.iota (c (RG.mul g h) k))]
      _ = RD.mul (TD.iota (RA.mul (t' g h k) (RA.mul (c g h) (c (RG.mul g h) k))))
                 (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
          simp only [TD.iota_mul, RD.mul_assoc]
  rw [hlhs, hrhs] at h1
  have h2 := TD.iota_inj _ _ (grp_mul_right_cancel RD h1)
  -- h2 : t * (g.c(h,k) * c(g,hk)) = t' * (c(g,h) * c(gh,k))
  apply grp_mul_right_cancel RA.toGroupData (c := RA.mul (c g h) (c (RG.mul g h) k))
  rw [← h2]
  unfold d2
  have rearr : forall t0 w x y z : A,
      RA.mul t0 (RA.mul w y) =
      RA.mul (RA.mul t0 (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z)))) (RA.mul z x) := by
    intro t0 w x y z
    symm
    calc
      RA.mul (RA.mul t0 (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z)))) (RA.mul z x)
        = RA.mul t0 (RA.mul (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z))) (RA.mul z x)) := by
          rw [RA.mul_assoc]
      _ = RA.mul t0 (RA.mul w y) := by
          congr 1
          calc
            RA.mul (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z))) (RA.mul z x)
              = RA.mul (RA.mul (RA.mul w y) (RA.mul (RA.inv z) (RA.inv x))) (RA.mul z x) := by
                congr 1
                rw [RA.mul_assoc w (RA.inv x), ← RA.mul_assoc (RA.inv x) y (RA.inv z),
                    RA.mul_comm (RA.inv x) y, RA.mul_assoc y (RA.inv x) (RA.inv z),
                    RA.mul_comm (RA.inv x) (RA.inv z), ← RA.mul_assoc w y]
            _ = RA.mul (RA.mul w y) (RA.mul (RA.mul (RA.inv z) (RA.inv x)) (RA.mul z x)) := by
                rw [RA.mul_assoc]
            _ = RA.mul (RA.mul w y) RA.one := by
                congr 1
                rw [← ab_inv_mul, RA.mul_left_inv]
            _ = RA.mul w y := RA.mul_one _
  exact rearr (TD.t g h k) (M.act g (c h k)) (c (RG.mul g h) k) (c g (RG.mul h k)) (c g h)

private theorem teichmuller_rescale_eq {G A D : Type}
    (RG : GroupData G) (RA : AbGroupData A) (RD : GroupData D)
    (M : GModuleData RG RA) (TD : TeichmullerData RG RA RD M)
    (c : G -> G -> A) (g h k : G) :
    RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
           (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
    RD.mul (RD.mul (TD.iota (RA.mul (TD.t g h k) (d2 M c g h k)))
                   (RD.mul (TD.iota (c g h)) (TD.u g h)))
           (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k)) := by
  have hlhs :
      RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
             (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
      RD.mul (TD.iota (RA.mul (TD.t g h k) (RA.mul (M.act g (c h k)) (c g (RG.mul h k)))))
             (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
    rw [TD.phi_mul, TD.phi_iota]
    calc
      RD.mul (RD.mul (TD.iota (M.act g (c h k))) (TD.phi g (TD.u h k)))
             (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k)))
        = RD.mul (RD.mul (TD.iota (M.act g (c h k))) (TD.iota (c g (RG.mul h k))))
                 (RD.mul (TD.phi g (TD.u h k)) (TD.u g (RG.mul h k))) := by
          rw [RD.mul_assoc (TD.iota (M.act g (c h k))),
              ← RD.mul_assoc (TD.phi g (TD.u h k)) (TD.iota (c g (RG.mul h k))),
              ← TD.iota_central (c g (RG.mul h k)) (TD.phi g (TD.u h k)),
              RD.mul_assoc (TD.iota (c g (RG.mul h k))) (TD.phi g (TD.u h k)),
              ← RD.mul_assoc (TD.iota (M.act g (c h k))) (TD.iota (c g (RG.mul h k)))]
      _ = RD.mul (TD.iota (RA.mul (M.act g (c h k)) (c g (RG.mul h k))))
                 (RD.mul (RD.mul (TD.iota (TD.t g h k)) (TD.u g h)) (TD.u (RG.mul g h) k)) := by
          rw [← TD.iota_mul, TD.t_spec g h k]
      _ = RD.mul (TD.iota (RA.mul (TD.t g h k) (RA.mul (M.act g (c h k)) (c g (RG.mul h k)))))
                 (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
          rw [RA.mul_comm (TD.t g h k)]
          simp only [TD.iota_mul, RD.mul_assoc]
  have hrhs :
      RD.mul (RD.mul (TD.iota (RA.mul (TD.t g h k) (d2 M c g h k)))
                     (RD.mul (TD.iota (c g h)) (TD.u g h)))
             (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k)) =
      RD.mul (TD.iota (RA.mul (RA.mul (TD.t g h k) (d2 M c g h k)) (RA.mul (c g h) (c (RG.mul g h) k))))
             (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
    calc
      RD.mul (RD.mul (TD.iota (RA.mul (TD.t g h k) (d2 M c g h k))) (RD.mul (TD.iota (c g h)) (TD.u g h)))
             (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))
        = RD.mul (RD.mul (TD.iota (RA.mul (TD.t g h k) (d2 M c g h k))) (TD.iota (c g h)))
                 (RD.mul (TD.u g h) (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k))) := by
          simp only [RD.mul_assoc]
      _ = RD.mul (RD.mul (TD.iota (RA.mul (TD.t g h k) (d2 M c g h k))) (TD.iota (c g h)))
                 (RD.mul (TD.iota (c (RG.mul g h) k)) (RD.mul (TD.u g h) (TD.u (RG.mul g h) k))) := by
          rw [← RD.mul_assoc (TD.u g h) (TD.iota (c (RG.mul g h) k)),
              ← TD.iota_central (c (RG.mul g h) k) (TD.u g h),
              RD.mul_assoc (TD.iota (c (RG.mul g h) k))]
      _ = RD.mul (TD.iota (RA.mul (RA.mul (TD.t g h k) (d2 M c g h k)) (RA.mul (c g h) (c (RG.mul g h) k))))
                 (RD.mul (TD.u g h) (TD.u (RG.mul g h) k)) := by
          simp only [TD.iota_mul, RD.mul_assoc]
  rw [hlhs, hrhs]
  congr 2
  unfold d2
  have rearr : forall t0 w x y z : A,
      RA.mul t0 (RA.mul w y) =
      RA.mul (RA.mul t0 (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z)))) (RA.mul z x) := by
    intro t0 w x y z
    symm
    calc
      RA.mul (RA.mul t0 (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z)))) (RA.mul z x)
        = RA.mul t0 (RA.mul (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z))) (RA.mul z x)) := by
          rw [RA.mul_assoc]
      _ = RA.mul t0 (RA.mul w y) := by
          congr 1
          calc
            RA.mul (RA.mul (RA.mul w (RA.inv x)) (RA.mul y (RA.inv z))) (RA.mul z x)
              = RA.mul (RA.mul (RA.mul w y) (RA.mul (RA.inv z) (RA.inv x))) (RA.mul z x) := by
                congr 1
                rw [RA.mul_assoc w (RA.inv x), ← RA.mul_assoc (RA.inv x) y (RA.inv z),
                    RA.mul_comm (RA.inv x) y, RA.mul_assoc y (RA.inv x) (RA.inv z),
                    RA.mul_comm (RA.inv x) (RA.inv z), ← RA.mul_assoc w y]
            _ = RA.mul (RA.mul w y) (RA.mul (RA.mul (RA.inv z) (RA.inv x)) (RA.mul z x)) := by
                rw [RA.mul_assoc]
            _ = RA.mul (RA.mul w y) RA.one := by
                congr 1
                rw [← ab_inv_mul, RA.mul_left_inv]
            _ = RA.mul w y := RA.mul_one _
  exact rearr (TD.t g h k) (M.act g (c h k)) (c (RG.mul g h) k) (c g (RG.mul h k)) (c g h)

private theorem iota_one {G A D : Type}
    {RG : GroupData G} {RA : AbGroupData A} {RD : GroupData D}
    {M : GModuleData RG RA} (TD : TeichmullerData RG RA RD M) :
    TD.iota RA.one = RD.one := by
  apply grp_mul_right_cancel RD (c := TD.iota RA.one)
  rw [← TD.iota_mul, RA.one_mul, RD.one_mul]

private theorem teichmuller_vanishing_iff {G A D : Type}
    (RG : GroupData G) (RA : AbGroupData A) (RD : GroupData D)
    (M : GModuleData RG RA) (TD : TeichmullerData RG RA RD M) :
    Cohomologous3 M TD.t (fun _ _ _ => RA.one) <->
      exists c : G -> G -> A, forall g h k,
        RD.mul (TD.phi g (RD.mul (TD.iota (c h k)) (TD.u h k)))
               (RD.mul (TD.iota (c g (RG.mul h k))) (TD.u g (RG.mul h k))) =
        RD.mul (RD.mul (TD.iota (c g h)) (TD.u g h))
               (RD.mul (TD.iota (c (RG.mul g h) k)) (TD.u (RG.mul g h) k)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun x y => RA.inv (c x y), ?_⟩
    intro g h k
    have h1 := teichmuller_rescale_eq RG RA RD M TD (fun x y => RA.inv (c x y)) g h k
    have h2 : RA.mul (TD.t g h k) (d2 M (fun x y => RA.inv (c x y)) g h k) = RA.one := by
      rw [hc g h k, RA.one_mul]
      exact d2_inv M c g h k
    rw [h2, iota_one TD, RD.one_mul] at h1
    exact h1
  · rintro ⟨c, hc⟩
    have ht1 : forall g h k, RA.one = RA.mul (TD.t g h k) (d2 M c g h k) := by
      apply teichmuller_rescale RG RA RD M TD c (fun _ _ _ => RA.one)
      intro g h k
      rw [iota_one TD, RD.one_mul]
      exact hc g h k
    refine ⟨fun x y => RA.inv (c x y), ?_⟩
    intro g h k
    rw [RA.one_mul]
    apply grp_mul_right_cancel RA.toGroupData (c := d2 M c g h k)
    rw [← ht1 g h k, RA.mul_comm (d2 M (fun x y => RA.inv (c x y)) g h k), d2_inv M c g h k]

private theorem inf3_preserves_cocycle_and_cohom {G Q A : Type}
    (RG : GroupData G) (RQ : GroupData Q) (RA : AbGroupData A)
    (pi : GroupHom RG RQ) (M : GModuleData RQ RA) :
    (forall f, IsCocycle3 M f -> IsCocycle3 (pullbackMod pi M) (inf3 pi f)) /\
    (forall f1 f2, Cohomologous3 M f1 f2 ->
      Cohomologous3 (pullbackMod pi M) (inf3 pi f1) (inf3 pi f2)) := by
  constructor
  · intro f hf g h k l
    unfold d3 inf3 pullbackMod
    simp only [pi.map_mul]
    exact hf (pi.toFun g) (pi.toFun h) (pi.toFun k) (pi.toFun l)
  · rintro f1 f2 ⟨c, hc⟩
    refine ⟨fun x y => c (pi.toFun x) (pi.toFun y), ?_⟩
    intro g h k
    unfold d2 inf3 pullbackMod
    simp only [pi.map_mul]
    exact hc (pi.toFun g) (pi.toFun h) (pi.toFun k)

private theorem z2_gen_is_cocycle3 :
    IsCocycle3 trivialZ2Mod z2GenCocycle3 := by
  intro a b c d
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem z2_gen_not_coboundary :
    ¬ Cohomologous3 trivialZ2Mod z2GenCocycle3 (fun _ _ _ => z2Group.one) := by
  rintro ⟨c, hc⟩
  have h1 := hc true true true
  have h2 := hc false false true
  have h3 := hc true false false
  unfold z2GenCocycle3 d2 trivialZ2Mod z2Group at h1 h2 h3
  dsimp only at h1 h2 h3
  change true = xor false (xor (xor (c true true) (c false true)) (xor (c true false) (c true true))) at h1
  change false = xor false (xor (xor (c false true) (c false true)) (xor (c false true) (c false false))) at h2
  change false = xor false (xor (xor (c false false) (c true false)) (xor (c true false) (c true false))) at h3
  generalize c false false = b00 at h1 h2 h3
  generalize c false true = b01 at h1 h2 h3
  generalize c true false = b10 at h1 h2 h3
  generalize c true true = b11 at h1 h2 h3
  cases b00 <;> cases b01 <;> cases b10 <;> cases b11 <;>
    first | exact Bool.noConfusion h1 | exact Bool.noConfusion h2 | exact Bool.noConfusion h3

private def witnessC (x y : Fin 4) : Bool :=
  (x.val / 2 == 1) && (y.val % 2 == 1)

private theorem inf_z2_gen_is_coboundary :
    Cohomologous3 (pullbackMod z4ToZ2 trivialZ2Mod) (inf3 z4ToZ2 z2GenCocycle3)
      (fun _ _ _ => z2Group.one) :=
  ⟨witnessC, by decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_470289.main :=
  ⟨fun RG RA RD M TD =>
     ⟨teichmuller_is_cocycle3 RG RA RD M TD,
      teichmuller_rescale RG RA RD M TD,
      teichmuller_vanishing_iff RG RA RD M TD⟩,
   fun RG RQ RA pi M => inf3_preserves_cocycle_and_cohom RG RQ RA pi M,
   ⟨z2_gen_is_cocycle3, z2_gen_not_coboundary, inf_z2_gen_is_coboundary⟩⟩
