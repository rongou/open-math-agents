import OMAStatements.S_mo_137251

/-!
Constructive proof of MathOverflow 137251:
Structure of fundamental groups arising from smooth projective morphisms.

Zero extra imports; pure constructive (`[propext, Quot.sound]`, zero `Classical.choice`).
-/

namespace OMA.P_mo_137251

open OMA.S_mo_137251

/-! ### 1. Group Homomorphism Helper -/

private theorem grpHom_map_inv {G H : Grp} (φ : GrpHom G H) (a : G.Carrier) :
    φ.toFun (G.inv a) = H.inv (φ.toFun a) := by
  have h1 : H.mul (φ.toFun (G.inv a)) (φ.toFun a) = H.one := by
    rw [← φ.map_mul, G.inv_mul, φ.map_one]
  calc φ.toFun (G.inv a)
      = H.mul (φ.toFun (G.inv a)) H.one := (H.mul_one _).symm
    _ = H.mul (φ.toFun (G.inv a)) (H.mul (φ.toFun a) (H.inv (φ.toFun a))) := by
        rw [H.mul_inv]
    _ = H.mul (H.mul (φ.toFun (G.inv a)) (φ.toFun a)) (H.inv (φ.toFun a)) :=
        (H.mul_assoc _ _ _).symm
    _ = H.mul H.one (H.inv (φ.toFun a)) := by rw [h1]
    _ = H.inv (φ.toFun a) := H.one_mul _

/-! ### 2. Part 1: Finite Index `[π₁(B) : im(f_*)] = |π₀(F)|` -/

private theorem part1_exact_index (M : SmoothProjMorphism) :
    HasExactIndex M.fStar M.fiberCompCount := by
  refine ⟨M.liftComp, ?_, ?_⟩
  · intro h
    let c : Fin M.fiberCompCount := M.monodromy h M.baseComp
    let γ : M.pi1B.Carrier := M.liftComp c
    have hstab : M.monodromy (M.pi1B.mul (M.pi1B.inv γ) h) M.baseComp = M.baseComp := by
      calc M.monodromy (M.pi1B.mul (M.pi1B.inv γ) h) M.baseComp
          = M.monodromy (M.pi1B.inv γ) (M.monodromy h M.baseComp) := M.act_mul _ _ _
        _ = M.monodromy (M.pi1B.inv γ) (M.monodromy γ M.baseComp) := by
            rw [M.h_liftComp c]
        _ = M.monodromy (M.pi1B.mul (M.pi1B.inv γ) γ) M.baseComp := (M.act_mul _ _ _).symm
        _ = M.monodromy M.pi1B.one M.baseComp := by rw [M.pi1B.inv_mul]
        _ = M.baseComp := M.act_one _
    rcases (M.exact_at_pi1B _).mpr hstab with ⟨x, hx⟩
    refine ⟨c, x, ?_⟩
    calc M.pi1B.mul γ (M.fStar.toFun x)
        = M.pi1B.mul γ (M.pi1B.mul (M.pi1B.inv γ) h) := by rw [hx]
      _ = M.pi1B.mul (M.pi1B.mul γ (M.pi1B.inv γ)) h := (M.pi1B.mul_assoc _ _ _).symm
      _ = M.pi1B.mul M.pi1B.one h := by rw [M.pi1B.mul_inv]
      _ = h := M.pi1B.one_mul h
  · intro j k ⟨x, hx⟩
    have hstab : M.monodromy (M.pi1B.mul (M.pi1B.inv (M.liftComp j)) (M.liftComp k)) M.baseComp =
        M.baseComp := (M.exact_at_pi1B _).mp ⟨x, hx.symm⟩
    calc j
        = M.monodromy (M.liftComp j) M.baseComp := (M.h_liftComp j).symm
      _ = M.monodromy (M.liftComp j)
            (M.monodromy (M.pi1B.mul (M.pi1B.inv (M.liftComp j)) (M.liftComp k)) M.baseComp) := by
          rw [hstab]
      _ = M.monodromy (M.pi1B.mul (M.liftComp j)
            (M.pi1B.mul (M.pi1B.inv (M.liftComp j)) (M.liftComp k))) M.baseComp :=
          (M.act_mul _ _ _).symm
      _ = M.monodromy (M.pi1B.mul (M.pi1B.mul (M.liftComp j)
            (M.pi1B.inv (M.liftComp j))) (M.liftComp k)) M.baseComp := by
          rw [M.pi1B.mul_assoc]
      _ = M.monodromy (M.pi1B.mul M.pi1B.one (M.liftComp k)) M.baseComp := by
          rw [M.pi1B.mul_inv]
      _ = M.monodromy (M.liftComp k) M.baseComp := by rw [M.pi1B.one_mul]
      _ = k := M.h_liftComp k

/-! ### 3. Part 2: Surjectivity `↔` Connected Fibers -/

private theorem part2_surj_iff_connected (M : SmoothProjMorphism) :
    IsSurjective M.fStar ↔ M.fiberCompCount = 1 := by
  constructor
  · intro hsurj
    have hall : ∀ c : Fin M.fiberCompCount, c = M.baseComp := by
      intro c
      rcases hsurj (M.liftComp c) with ⟨x, hx⟩
      have hstab := (M.exact_at_pi1B (M.liftComp c)).mp ⟨x, hx⟩
      rw [M.h_liftComp c] at hstab
      exact hstab
    have hpos := M.h_comp_pos
    by_cases h1 : M.fiberCompCount = 1
    · exact h1
    · exfalso
      have hge2 : 2 ≤ M.fiberCompCount := by omega
      have h0 : (⟨0, by omega⟩ : Fin M.fiberCompCount) = M.baseComp := hall ⟨0, by omega⟩
      have h1' : (⟨1, by omega⟩ : Fin M.fiberCompCount) = M.baseComp := hall ⟨1, by omega⟩
      have heq : (⟨0, by omega⟩ : Fin M.fiberCompCount) = ⟨1, by omega⟩ := h0.trans h1'.symm
      have hval : (0 : Nat) = 1 := congrArg Fin.val heq
      omega
  · intro h1 γ
    apply (M.exact_at_pi1B γ).mpr
    apply Fin.ext
    have hlt1 := (M.monodromy γ M.baseComp).isLt
    have hlt2 := M.baseComp.isLt
    omega

/-! ### 4. Part 3: Section Splitting -/

private theorem part3_section_splitting (M : SmoothProjMorphism)
    (sStar : GrpHom M.pi1B M.pi1X)
    (hsec : ∀ γ : M.pi1B.Carrier, M.fStar.toFun (sStar.toFun γ) = γ) :
    IsSurjective M.fStar ∧ M.fiberCompCount = 1 ∧
    ∀ x : M.pi1X.Carrier, ∃ y : M.pi1F.Carrier,
      M.pi1X.mul (M.iStar.toFun y) (sStar.toFun (M.fStar.toFun x)) = x := by
  have hsurj : IsSurjective M.fStar := fun γ => ⟨sStar.toFun γ, hsec γ⟩
  have hconn : M.fiberCompCount = 1 := (part2_surj_iff_connected M).mp hsurj
  refine ⟨hsurj, hconn, fun x => ?_⟩
  let z : M.pi1X.Carrier := M.pi1X.mul x (M.pi1X.inv (sStar.toFun (M.fStar.toFun x)))
  have hz_ker : M.fStar.toFun z = M.pi1B.one := by
    calc M.fStar.toFun z
        = M.pi1B.mul (M.fStar.toFun x)
            (M.fStar.toFun (M.pi1X.inv (sStar.toFun (M.fStar.toFun x)))) := M.fStar.map_mul _ _
      _ = M.pi1B.mul (M.fStar.toFun x)
            (M.pi1B.inv (M.fStar.toFun (sStar.toFun (M.fStar.toFun x)))) := by
          rw [grpHom_map_inv]
      _ = M.pi1B.mul (M.fStar.toFun x) (M.pi1B.inv (M.fStar.toFun x)) := by rw [hsec]
      _ = M.pi1B.one := M.pi1B.mul_inv _
  rcases (M.exact_at_pi1X z).mp hz_ker with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  calc M.pi1X.mul (M.iStar.toFun y) (sStar.toFun (M.fStar.toFun x))
      = M.pi1X.mul (M.pi1X.mul x (M.pi1X.inv (sStar.toFun (M.fStar.toFun x))))
          (sStar.toFun (M.fStar.toFun x)) := by rw [hy]
    _ = M.pi1X.mul x (M.pi1X.mul (M.pi1X.inv (sStar.toFun (M.fStar.toFun x)))
          (sStar.toFun (M.fStar.toFun x))) := M.pi1X.mul_assoc _ _ _
    _ = M.pi1X.mul x M.pi1X.one := by rw [M.pi1X.inv_mul]
    _ = x := M.pi1X.mul_one x

/-! ### 5. Part 4: Stein Factorization -/

private theorem isSurjective_cast {G H₁ H₂ : Grp} (e : H₁ = H₂) (f : GrpHom G H₁)
    (hf : IsSurjective f) : IsSurjective (e ▸ f) := by
  cases e
  exact hf

private theorem part4_stein_factorization (g h : SmoothProjMorphism)
    (heq : g.pi1B = h.pi1X) (hg_conn : g.fiberCompCount = 1) :
    let fStar := grpHomComp h.fStar (heq ▸ g.fStar)
    (∀ γ : h.pi1B.Carrier,
      (∃ x : g.pi1X.Carrier, fStar.toFun x = γ) ↔ (∃ b : h.pi1X.Carrier, h.fStar.toFun b = γ)) ∧
    HasExactIndex fStar h.fiberCompCount := by
  have hg_surj : IsSurjective (heq ▸ g.fStar : GrpHom g.pi1X h.pi1X) :=
    isSurjective_cast heq g.fStar ((part2_surj_iff_connected g).mpr hg_conn)
  let fStar := grpHomComp h.fStar (heq ▸ g.fStar)
  have him : ∀ γ : h.pi1B.Carrier,
      (∃ x : g.pi1X.Carrier, fStar.toFun x = γ) ↔ (∃ b : h.pi1X.Carrier, h.fStar.toFun b = γ) := by
    intro γ
    constructor
    · rintro ⟨x, hx⟩
      change h.fStar.toFun ((heq ▸ g.fStar).toFun x) = γ at hx
      exact ⟨(heq ▸ g.fStar).toFun x, hx⟩
    · rintro ⟨b, hb⟩
      rcases hg_surj b with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change h.fStar.toFun ((heq ▸ g.fStar).toFun x) = γ
      rw [hx, hb]
  refine ⟨him, ?_⟩
  rcases part1_exact_index h with ⟨reps, hcov, hdisj⟩
  refine ⟨reps, ?_, ?_⟩
  · intro γ
    rcases hcov γ with ⟨j, b, hb⟩
    rcases hg_surj b with ⟨x, hx⟩
    refine ⟨j, x, ?_⟩
    change h.pi1B.mul (reps j) (h.fStar.toFun ((heq ▸ g.fStar).toFun x)) = γ
    rw [hx, hb]
  · intro j k ⟨x, hx⟩
    change h.pi1B.mul (h.pi1B.inv (reps j)) (reps k) =
      h.fStar.toFun ((heq ▸ g.fStar).toFun x) at hx
    exact hdisj j k ⟨(heq ▸ g.fStar).toFun x, hx⟩

/-! ### 6. Part 5: Explicit Non-Surjective Counterexample for Every `(n, d)` with `d ≥ 2` -/

private def intAddGrp : Grp where
  Carrier := Int
  one := 0
  mul a b := a + b
  inv a := -a
  mul_assoc a b c := Int.add_assoc a b c
  one_mul a := Int.zero_add a
  mul_one a := Int.add_zero a
  inv_mul a := Int.add_left_neg a
  mul_inv a := Int.add_right_neg a

private def intProdGrp : Grp where
  Carrier := Int × Int
  one := (0, 0)
  mul p q := (p.1 + q.1, p.2 + q.2)
  inv p := (-p.1, -p.2)
  mul_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  mul_one a := Prod.ext (Int.add_zero a.1) (Int.add_zero a.2)
  inv_mul a := Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)
  mul_inv a := Prod.ext (Int.add_right_neg a.1) (Int.add_right_neg a.2)

private def finModAction (d : Nat) (hd : 0 < d) (γ : Int) (c : Fin d) : Fin d :=
  ⟨((γ + (c.val : Int)) % (d : Int)).toNat, by
    have hdZ : (0 : Int) < (d : Int) := by omega
    have hnn : 0 ≤ (γ + (c.val : Int)) % (d : Int) := Int.emod_nonneg _ (by omega)
    have hlt : (γ + (c.val : Int)) % (d : Int) < (d : Int) := Int.emod_lt_of_pos _ hdZ
    omega⟩

private theorem finModAction_zero (d : Nat) (hd : 0 < d) (c : Fin d) :
    finModAction d hd 0 c = c := by
  apply Fin.ext
  simp only [finModAction, Int.zero_add]
  have hlt : (c.val : Int) < (d : Int) := by omega
  have hnn : (0 : Int) ≤ (c.val : Int) := by omega
  rw [Int.emod_eq_of_lt hnn hlt]
  omega

private theorem finModAction_add (d : Nat) (hd : 0 < d) (γ₁ γ₂ : Int) (c : Fin d) :
    finModAction d hd (γ₁ + γ₂) c = finModAction d hd γ₁ (finModAction d hd γ₂ c) := by
  apply Fin.ext
  simp only [finModAction]
  have hnn : 0 ≤ (γ₂ + (c.val : Int)) % (d : Int) := Int.emod_nonneg _ (by omega)
  have hcast : (((γ₂ + (c.val : Int)) % (d : Int)).toNat : Int) = (γ₂ + (c.val : Int)) % (d : Int) :=
    Int.toNat_of_nonneg hnn
  rw [hcast]
  have hmod : (γ₁ + (γ₂ + (c.val : Int)) % (d : Int)) % (d : Int) =
      (γ₁ + γ₂ + (c.val : Int)) % (d : Int) := by
    rw [Int.add_emod, Int.emod_emod, ← Int.add_emod, Int.add_assoc]
  rw [hmod]

private theorem part5_non_surjective_counterexample (n d : Nat) (hd : 2 ≤ d) :
    ∃ M : SmoothProjMorphism,
      M.relDim = n ∧ M.fiberCompCount = d ∧
      ¬ IsSurjective M.fStar ∧ HasExactIndex M.fStar d := by
  have hd_pos : 0 < d := by omega
  let iHom : GrpHom intAddGrp intProdGrp := {
    toFun := fun a => (0, a)
    map_one := rfl
    map_mul := fun a b => Prod.ext (Int.zero_add 0).symm rfl
  }
  let fHom : GrpHom intProdGrp intAddGrp := {
    toFun := fun p => (d : Int) * p.1
    map_one := Int.mul_zero (d : Int)
    map_mul := fun p q => Int.mul_add (d : Int) p.1 q.1
  }
  let M : SmoothProjMorphism := {
    relDim := n
    pi1F := intAddGrp
    pi1X := intProdGrp
    pi1B := intAddGrp
    iStar := iHom
    fStar := fHom
    fiberCompCount := d
    h_comp_pos := hd_pos
    baseComp := ⟨0, hd_pos⟩
    monodromy := finModAction d hd_pos
    act_one := finModAction_zero d hd_pos
    act_mul := finModAction_add d hd_pos
    liftComp := fun c => (c.val : Int)
    h_liftComp := fun c => by
      apply Fin.ext
      simp only [finModAction, Int.ofNat_zero, Int.add_zero]
      rw [Int.emod_eq_of_lt (by omega) (by omega)]
      omega
    exact_at_pi1X := fun p => by
      constructor
      · intro h0
        have hm0 : p.1 = 0 := by
          have hd0 : (d : Int) ≠ 0 := by omega
          rcases Int.mul_eq_zero.mp h0 with h1 | h2
          · exact False.elim (hd0 h1)
          · exact h2
        exact ⟨p.2, Prod.ext hm0.symm rfl⟩
      · rintro ⟨a, ha⟩
        have hm0 : p.1 = 0 := (congrArg Prod.fst ha).symm
        change (d : Int) * p.1 = 0
        rw [hm0, Int.mul_zero]
    exact_at_pi1B := fun (γ : Int) => by
      constructor
      · rintro ⟨p, hp⟩
        apply Fin.ext
        simp only [finModAction, Int.ofNat_zero, Int.add_zero]
        have h0 : γ = (d : Int) * p.1 := hp.symm
        rw [h0, Int.mul_emod_right]
        rfl
      · intro hstab
        have hval : ((γ + (0 : Int)) % (d : Int)).toNat = 0 := by
          simpa only [finModAction, Int.ofNat_zero] using congrArg Fin.val hstab
        have hnn : 0 ≤ (γ + (0 : Int)) % (d : Int) := Int.emod_nonneg _ (by omega)
        have hmod0 : γ % (d : Int) = 0 := by
          have h1 : (γ + (0 : Int)) % (d : Int) = 0 := by omega
          rwa [Int.add_zero] at h1
        refine ⟨(γ / (d : Int), 0), ?_⟩
        change (d : Int) * (γ / (d : Int)) = γ
        have hdiv := Int.mul_ediv_add_emod γ (d : Int)
        rw [hmod0, Int.add_zero] at hdiv
        exact hdiv
  }
  refine ⟨M, rfl, rfl, ?_, part1_exact_index M⟩
  intro hsurj
  have h1 : M.fiberCompCount = 1 := (part2_surj_iff_connected M).mp hsurj
  change d = 1 at h1
  omega

end OMA.P_mo_137251

/-- Verified constructive solution to MathOverflow 137251. -/
theorem OMA.solution : type_of% @OMA.S_mo_137251.main :=
  ⟨OMA.P_mo_137251.part1_exact_index,
   OMA.P_mo_137251.part2_surj_iff_connected,
   OMA.P_mo_137251.part3_section_splitting,
   OMA.P_mo_137251.part4_stein_factorization,
   OMA.P_mo_137251.part5_non_surjective_counterexample⟩
