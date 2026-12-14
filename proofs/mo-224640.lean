import OMAStatements.S_mo_224640

namespace OMA.S_mo_224640.Proof

open OMA.S_mo_224640

private lemma nsmul_neg_eq {G : Type} [AddCommGroup G] (k : ℕ) (z : G) :
    k • (-z) = -(k • z) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]

private lemma nsmul_sub_eq {G : Type} [AddCommGroup G] (k : ℕ) (u v : G) :
    k • (u - v) = k • u - k • v := by
  rw [sub_eq_add_neg, nsmul_add, nsmul_neg_eq, ← sub_eq_add_neg]

private lemma bocksteinLift_eq {C : IntCochainComplex} {p : ℕ} (hp : p ≠ 0) {n : ℕ}
    (x : ModCocycle C p n) (y : C.obj (n + 1)) (hy : C.d n x.1 = p • y) :
    (bocksteinLift C p hp n x).1 = y := by
  have hspec : C.d n x.1 = p • (bocksteinLift C p hp n x).1 := Classical.choose_spec x.2
  have hdiff : p • ((bocksteinLift C p hp n x).1 - y) = 0 := by
    rw [nsmul_sub_eq, ← hspec, hy, sub_self]
  exact sub_eq_zero.mp (C.torsionFree (n + 1) p hp _ hdiff)

/-! ### Part 1: Exactness of the Bockstein long exact sequence -/

private lemma part1_exactness :
    ∀ (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ),
      (∀ z : ModCohom C p n,
        bockstein C p hp n z = 0 ↔ ∃ x : ModCohom C (p * p) n, redMap C p n x = z) ∧
      (∀ z : ModCohom C p (n + 1),
        mulPMap C p (n + 1) z = 0 ↔ ∃ y : ModCohom C p n, bockstein C p hp n y = z) := by
  intro C p hp n
  constructor
  · intro z
    refine QuotientAddGroup.induction_on z (fun a => ?_)
    constructor
    · intro hbeta
      change QuotientAddGroup.mk (bocksteinLift C p hp n a) = (0 : ModCohom C p (n + 1)) at hbeta
      rw [QuotientAddGroup.eq_zero_iff] at hbeta
      rcases hbeta with ⟨y, u, ⟨w, hw⟩, hlift⟩
      have ha : C.d n a.1 = p • (bocksteinLift C p hp n a).1 := Classical.choose_spec a.2
      let a' : ModCocycle C (p * p) n :=
        ⟨a.1 - p • w, ⟨u, by
          rw [map_sub, map_nsmul, ha, hlift, ← hw, nsmul_add, add_sub_cancel_left, mul_nsmul]⟩⟩
      refine ⟨QuotientAddGroup.mk a', ?_⟩
      change QuotientAddGroup.mk (⟨a'.1, _⟩ : ModCocycle C p n) = QuotientAddGroup.mk a
      rw [QuotientAddGroup.eq]
      refine ⟨0, w, by cases n with | zero => rfl | succ k => exact ⟨0, map_zero _⟩, ?_⟩
      change -(a.1 - p • w) + a.1 = 0 + p • w
      rw [neg_sub, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add]
    · rintro ⟨x, hx⟩
      refine QuotientAddGroup.induction_on x (fun b hb => ?_) hx
      rw [← hb]
      change QuotientAddGroup.mk (bocksteinLift C p hp n ⟨b.1, _⟩) = (0 : ModCohom C p (n + 1))
      rw [QuotientAddGroup.eq_zero_iff]
      rcases b.2 with ⟨y, hy⟩
      have hval : (bocksteinLift C p hp n ⟨b.1, ⟨p • y, by rw [hy, mul_nsmul]⟩⟩).1 = p • y :=
        bocksteinLift_eq hp _ (p • y) (by rw [hy, mul_nsmul])
      exact ⟨0, y, ⟨0, map_zero _⟩, by rw [hval, zero_add]⟩
  · intro z
    refine QuotientAddGroup.induction_on z (fun a => ?_)
    constructor
    · intro hmul
      change QuotientAddGroup.mk (⟨p • a.1, _⟩ : ModCocycle C (p * p) (n + 1)) =
        (0 : ModCohom C (p * p) (n + 1)) at hmul
      rw [QuotientAddGroup.eq_zero_iff] at hmul
      rcases hmul with ⟨y, u, ⟨w, hw⟩, hpa⟩
      have hdw : C.d n w = p • (a.1 - p • u) := by
        rw [nsmul_sub_eq, ← mul_nsmul, hw]
        exact eq_sub_of_add_eq hpa.symm
      let wc : ModCocycle C p n := ⟨w, ⟨a.1 - p • u, hdw⟩⟩
      refine ⟨QuotientAddGroup.mk wc, ?_⟩
      change QuotientAddGroup.mk (bocksteinLift C p hp n wc) = QuotientAddGroup.mk a
      rw [QuotientAddGroup.eq]
      have hval : (bocksteinLift C p hp n wc).1 = a.1 - p • u :=
        bocksteinLift_eq hp wc (a.1 - p • u) hdw
      refine ⟨0, u, ⟨0, map_zero _⟩, ?_⟩
      change -(bocksteinLift C p hp n wc).1 + a.1 = 0 + p • u
      rw [hval, neg_sub, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, zero_add]
    · rintro ⟨y, hy⟩
      refine QuotientAddGroup.induction_on y (fun b hb => ?_) hy
      rw [← hb]
      change QuotientAddGroup.mk (⟨p • (bocksteinLift C p hp n b).1, _⟩ : ModCocycle C (p * p) (n + 1)) =
        (0 : ModCohom C (p * p) (n + 1))
      rw [QuotientAddGroup.eq_zero_iff]
      have hspec : C.d n b.1 = p • (bocksteinLift C p hp n b).1 := Classical.choose_spec b.2
      exact ⟨C.d n b.1, 0, ⟨b.1, rfl⟩, by change p • (bocksteinLift C p hp n b).1 = C.d n b.1 + (p * p) • 0; rw [← hspec, nsmul_zero, add_zero]⟩

/-! ### Part 2: `β ∘ β = 0` -/

private lemma part2_bockstein_comp_bockstein :
    ∀ (C : IntCochainComplex) (p : ℕ) (hp : p ≠ 0) (n : ℕ) (x : ModCohom C p n),
      bockstein C p hp (n + 1) (bockstein C p hp n x) = 0 := by
  intro C p hp n x
  refine QuotientAddGroup.induction_on x (fun a => ?_)
  change QuotientAddGroup.mk (bocksteinLift C p hp (n + 1) (bocksteinLift C p hp n a)) =
    (0 : ModCohom C p (n + 1 + 1))
  rw [QuotientAddGroup.eq_zero_iff]
  have hy : C.d n a.1 = p • (bocksteinLift C p hp n a).1 := Classical.choose_spec a.2
  have hd0 : C.d (n + 1) (bocksteinLift C p hp n a).1 = p • (0 : C.obj (n + 1 + 1)) := by
    have h0 : p • C.d (n + 1) (bocksteinLift C p hp n a).1 = 0 := by
      rw [← map_nsmul, ← hy, C.d_comp]
    rw [C.torsionFree (n + 1 + 1) p hp _ h0, nsmul_zero]
  have hval : (bocksteinLift C p hp (n + 1) (bocksteinLift C p hp n a)).1 = 0 :=
    bocksteinLift_eq hp (bocksteinLift C p hp n a) 0 hd0
  exact ⟨0, 0, ⟨0, map_zero _⟩, by rw [hval, nsmul_zero, add_zero]⟩

/-! ### Part 3: Graded Leibniz rule for `β` on a torsion-free DGA -/

private lemma dga_mul_zero_l (A : IntDGAlgebra) {r s : ℕ} (v : A.obj s) :
    A.mul (0 : A.obj r) v = 0 := by
  have h := A.mul_add_left (0 : A.obj r) 0 v
  rw [add_zero] at h
  exact add_left_cancel (a := A.mul 0 v) (by rw [add_zero]; exact h.symm)

private lemma dga_mul_zero_r (A : IntDGAlgebra) {r s : ℕ} (u : A.obj r) :
    A.mul u (0 : A.obj s) = 0 := by
  have h := A.mul_add_right u (0 : A.obj s) 0
  rw [add_zero] at h
  exact add_left_cancel (a := A.mul u 0) (by rw [add_zero]; exact h.symm)

private lemma dga_mul_nsmul_l (A : IntDGAlgebra) {r s : ℕ} (k : ℕ) (u : A.obj r) (v : A.obj s) :
    A.mul (k • u) v = k • A.mul u v := by
  induction k with
  | zero => simp [dga_mul_zero_l]
  | succ k ih => rw [succ_nsmul, succ_nsmul, A.mul_add_left, ih]

private lemma dga_mul_nsmul_r (A : IntDGAlgebra) {r s : ℕ} (k : ℕ) (u : A.obj r) (v : A.obj s) :
    A.mul u (k • v) = k • A.mul u v := by
  induction k with
  | zero => simp [dga_mul_zero_r]
  | succ k ih => rw [succ_nsmul, succ_nsmul, A.mul_add_right, ih]

private lemma dga_cast_nsmul (A : IntDGAlgebra) {r s : ℕ} (h : r = s) (k : ℕ) (z : A.obj r) :
    (h ▸ (k • z)) = k • (h ▸ z) := by
  cases h; rfl

private lemma cast_mk_modCohom (C : IntCochainComplex) (p : ℕ) {r s : ℕ} (h : r = s)
    (z : ModCocycle C p r) :
    (h ▸ (QuotientAddGroup.mk z : ModCohom C p r)) =
      (QuotientAddGroup.mk (⟨h ▸ z.1, by cases h; exact z.2⟩ : ModCocycle C p s) : ModCohom C p s) := by
  cases h; rfl

private lemma part3_leibniz :
    ∀ (A : IntDGAlgebra) (p : ℕ) (hp : p ≠ 0) (i j : ℕ)
      (x : ModCohom A.toIntCochainComplex p i) (y : ModCohom A.toIntCochainComplex p j),
      bockstein A.toIntCochainComplex p hp (i + j) (modCup A p x y) =
        (Nat.add_right_comm i 1 j ▸ modCup A p (bockstein A.toIntCochainComplex p hp i x) y) +
        (if i % 2 = 0 then modCup A p x (bockstein A.toIntCochainComplex p hp j y)
         else -(modCup A p x (bockstein A.toIntCochainComplex p hp j y))) := by
  intro A p hp i j x y
  refine QuotientAddGroup.induction_on x (fun a => ?_)
  refine QuotientAddGroup.induction_on y (fun b => ?_)
  let C := A.toIntCochainComplex
  let ua := bocksteinLift C p hp i a
  let ub := bocksteinLift C p hp j b
  have hua : A.d i a.1 = p • ua.1 := Classical.choose_spec a.2
  have hub : A.d j b.1 = p • ub.1 := Classical.choose_spec b.2
  have hd_mul : A.d (i + j) (A.mul a.1 b.1) =
      p • ((Nat.add_right_comm i 1 j ▸ A.mul ua.1 b.1) +
        (if i % 2 = 0 then A.mul a.1 ub.1 else -(A.mul a.1 ub.1))) := by
    rw [A.leibniz, hua, hub, dga_mul_nsmul_l, dga_mul_nsmul_r, dga_cast_nsmul, nsmul_add]
    split_ifs
    · rfl
    · rw [nsmul_neg_eq]
  have hcast_eq :
      (Nat.add_right_comm i 1 j ▸
        modCup A p (bockstein C p hp i (QuotientAddGroup.mk a)) (QuotientAddGroup.mk b)) =
      (QuotientAddGroup.mk
        (⟨Nat.add_right_comm i 1 j ▸ A.mul ua.1 b.1, by
          have hmem : A.mul ua.1 b.1 ∈ ModCocycle C p (i + 1 + j) := by
            rcases ua.2 with ⟨uua, huua⟩
            rcases b.2 with ⟨ub', hub'⟩
            refine ⟨(Nat.add_right_comm (i + 1) 1 j ▸ A.mul uua b.1) +
              (if (i + 1) % 2 = 0 then A.mul ua.1 ub' else -(A.mul ua.1 ub')), ?_⟩
            rw [A.leibniz, huua, hub', dga_mul_nsmul_l, dga_mul_nsmul_r, dga_cast_nsmul, nsmul_add]
            split_ifs
            · rfl
            · rw [nsmul_neg_eq]
          have hcm : ∀ {r s : ℕ} (h : r = s) (z : A.obj r), z ∈ ModCocycle C p r → (h ▸ z) ∈ ModCocycle C p s := by
            intro r s h z hz; cases h; exact hz
          exact hcm (Nat.add_right_comm i 1 j) _ hmem⟩ : ModCocycle C p (i + j + 1)) : ModCohom C p (i + j + 1)) := by
    exact cast_mk_modCohom C p (Nat.add_right_comm i 1 j) _
  rw [hcast_eq]
  have hval : ∀ (hmem : A.mul a.1 b.1 ∈ ModCocycle C p (i + j)),
      (bocksteinLift C p hp (i + j) ⟨A.mul a.1 b.1, hmem⟩).1 =
        (Nat.add_right_comm i 1 j ▸ A.mul ua.1 b.1) +
          (if i % 2 = 0 then A.mul a.1 ub.1 else -(A.mul a.1 ub.1)) := fun hmem =>
    bocksteinLift_eq hp ⟨A.mul a.1 b.1, hmem⟩ _ hd_mul
  by_cases hpar : i % 2 = 0
  · rw [if_pos hpar]
    change QuotientAddGroup.mk (bocksteinLift C p hp (i + j) ⟨A.mul a.1 b.1, _⟩) =
      QuotientAddGroup.mk _ + QuotientAddGroup.mk _
    rw [← QuotientAddGroup.mk_add]
    congr 1
    ext
    simpa [hpar] using hval _
  · rw [if_neg hpar]
    change QuotientAddGroup.mk (bocksteinLift C p hp (i + j) ⟨A.mul a.1 b.1, _⟩) =
      QuotientAddGroup.mk _ + -(QuotientAddGroup.mk _)
    rw [← QuotientAddGroup.mk_neg, ← QuotientAddGroup.mk_add]
    congr 1
    ext
    simpa [hpar] using hval _

/-! ### Part 4: Separation regimes via explicit two-term and mixed torsion-free complexes -/

private lemma int_nsmul_eq_mul (k : ℕ) (x : ℤ) : k • x = (k : ℤ) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ih]
    push_cast
    rw [add_mul, one_mul]

private lemma int_not_dvd_one {p : ℕ} (hp2 : 2 ≤ p) (u : ℤ) : (1 : ℤ) ≠ p • u := by
  intro h
  rw [int_nsmul_eq_mul] at h
  have hdvd : (p : ℤ) ∣ 1 := ⟨u, h⟩
  have habs : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
  have hle : p ≤ 1 := Nat.le_of_dvd (by decide) habs
  omega

private abbrev punitAddCommGroup : AddCommGroup PUnit where
  add _ _ := ()
  zero := ()
  neg _ := ()
  nsmul _ _ := ()
  zsmul _ _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  neg_add_cancel _ := rfl
  add_comm _ _ := rfl

private abbrev twoTermComplex (k : ℕ) : IntCochainComplex where
  obj
    | 0 => ℤ
    | 1 => ℤ
    | _ + 2 => PUnit
  addCommGroup
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => punitAddCommGroup
  d
    | 0 =>
      { toFun := fun x => (k : ℤ) * x
        map_zero' := mul_zero _
        map_add' := fun x y => mul_add _ x y }
    | 1 => 0
    | _ + 2 => 0
  d_comp
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  torsionFree
    | 0, m, hm, x, hx => by
      rw [int_nsmul_eq_mul] at hx
      rcases mul_eq_zero.mp hx with hm0 | hx0
      · exact absurd (Int.natCast_eq_zero.mp hm0) hm
      · exact hx0
    | 1, m, hm, x, hx => by
      rw [int_nsmul_eq_mul] at hx
      rcases mul_eq_zero.mp hx with hm0 | hx0
      · exact absurd (Int.natCast_eq_zero.mp hm0) hm
      · exact hx0
    | _ + 2, _, _, x, _ => by cases x; rfl

private abbrev mixedComplex (p : ℕ) : IntCochainComplex where
  obj
    | 0 => ℤ × ℤ
    | 1 => ℤ
    | _ + 2 => PUnit
  addCommGroup
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => punitAddCommGroup
  d
    | 0 =>
      { toFun := fun x => (p : ℤ) * x.2
        map_zero' := mul_zero _
        map_add' := fun x y => mul_add _ x.2 y.2 }
    | 1 => 0
    | _ + 2 => 0
  d_comp
    | 0, _ => rfl
    | 1, _ => rfl
    | _ + 2, _ => rfl
  torsionFree
    | 0, m, hm, x, hx => by
      rcases x with ⟨a, b⟩
      have ha : m • a = 0 := congrArg Prod.fst hx
      have hb : m • b = 0 := congrArg Prod.snd hx
      rw [int_nsmul_eq_mul] at ha hb
      have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm
      exact Prod.ext ((mul_eq_zero.mp ha).resolve_left hmZ) ((mul_eq_zero.mp hb).resolve_left hmZ)
    | 1, m, hm, x, hx => by
      rw [int_nsmul_eq_mul] at hx
      have hmZ : (m : ℤ) ≠ 0 := by exact_mod_cast hm
      exact (mul_eq_zero.mp hx).resolve_left hmZ
    | _ + 2, _, _, x, _ => by cases x; rfl

private lemma part4_regimes :
    ∀ (p : ℕ) (hp2 : 2 ≤ p),
      let hp : p ≠ 0 := by omega
      (∃ C₁ : IntCochainComplex,
        Nontrivial (ModCohom C₁ p 0) ∧
        Nontrivial (ModCohom C₁ p 1) ∧
        Function.Bijective (bockstein C₁ p hp 0) ∧
        ∀ n, Subsingleton (BocksteinCohom C₁ p hp n)) ∧
      (∃ C₂ : IntCochainComplex,
        (∀ n x, bockstein C₂ p hp n x = 0) ∧
        Nontrivial (BocksteinCohom C₂ p hp 0) ∧
        Nontrivial (BocksteinCohom C₂ p hp 1)) ∧
      (∃ C₃ : IntCochainComplex,
        (∃ x, bockstein C₃ p hp 0 x ≠ 0) ∧
        Nontrivial (BocksteinCohom C₃ p hp 0)) := by
  intro p hp2
  dsimp only
  have hp : p ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · -- Regime (a): pure `p`-torsion complex `twoTermComplex p`
    refine ⟨twoTermComplex p, ?_, ?_, ?_, ?_⟩
    · -- Nontrivial H^0
      let one0 : ModCocycle (twoTermComplex p) p 0 :=
        ⟨(1 : ℤ), ⟨(1 : ℤ), by change (p : ℤ) * 1 = p • (1 : ℤ); rw [int_nsmul_eq_mul]⟩⟩
      refine ⟨⟨QuotientAddGroup.mk one0, 0, ?_⟩⟩
      intro h0
      rw [QuotientAddGroup.eq_zero_iff] at h0
      rcases h0 with ⟨y, u, hy, h1⟩
      change y = 0 at hy
      rw [hy, zero_add] at h1
      exact int_not_dvd_one hp2 u h1
    · -- Nontrivial H^1
      let one1 : ModCocycle (twoTermComplex p) p 1 := ⟨(1 : ℤ), ⟨(), rfl⟩⟩
      refine ⟨⟨QuotientAddGroup.mk one1, 0, ?_⟩⟩
      intro h0
      rw [QuotientAddGroup.eq_zero_iff] at h0
      rcases h0 with ⟨y, u, ⟨w, hw⟩, h1⟩
      change (p : ℤ) * w = y at hw
      change (1 : ℤ) = y + p • (u : ℤ) at h1
      rw [← hw, int_nsmul_eq_mul, ← mul_add, ← int_nsmul_eq_mul] at h1
      exact int_not_dvd_one hp2 (w + u) h1
    · -- Bijective β^0
      have hbeta_val : ∀ (a : ModCocycle (twoTermComplex p) p 0),
          (bocksteinLift (twoTermComplex p) p hp 0 a).1 = (a.1 : ℤ) := fun a =>
        bocksteinLift_eq hp a (a.1 : ℤ) (by change (p : ℤ) * (a.1 : ℤ) = p • (a.1 : ℤ); rw [int_nsmul_eq_mul])
      constructor
      · intro x₁ x₂ h
        refine QuotientAddGroup.induction_on x₁ (fun a h => ?_) h
        refine QuotientAddGroup.induction_on x₂ (fun b hab => ?_) h
        change QuotientAddGroup.mk (bocksteinLift (twoTermComplex p) p hp 0 a) =
          QuotientAddGroup.mk (bocksteinLift (twoTermComplex p) p hp 0 b) at hab
        rw [QuotientAddGroup.eq] at hab ⊢
        rcases hab with ⟨y, u, ⟨w, hw⟩, heq⟩
        change (p : ℤ) * w = y at hw
        change -((bocksteinLift (twoTermComplex p) p hp 0 a).1 : ℤ) +
          ((bocksteinLift (twoTermComplex p) p hp 0 b).1 : ℤ) = (y : ℤ) + p • (u : ℤ) at heq
        rw [hbeta_val a, hbeta_val b, ← hw, int_nsmul_eq_mul, ← mul_add, ← int_nsmul_eq_mul] at heq
        exact ⟨0, (w : ℤ) + (u : ℤ), rfl, by
          change -(a.1 : ℤ) + (b.1 : ℤ) = 0 + p • ((w : ℤ) + (u : ℤ))
          rw [zero_add]; exact heq⟩
      · intro z
        refine QuotientAddGroup.induction_on z (fun b => ?_)
        let a : ModCocycle (twoTermComplex p) p 0 :=
          ⟨(b.1 : ℤ), ⟨(b.1 : ℤ), by change (p : ℤ) * (b.1 : ℤ) = p • (b.1 : ℤ); rw [int_nsmul_eq_mul]⟩⟩
        refine ⟨QuotientAddGroup.mk a, ?_⟩
        change QuotientAddGroup.mk (bocksteinLift (twoTermComplex p) p hp 0 a) = QuotientAddGroup.mk b
        congr 1
        ext
        exact hbeta_val a
    · -- Vanishing Bockstein cohomology in all degrees
      have hbeta_val : ∀ (a : ModCocycle (twoTermComplex p) p 0),
          (bocksteinLift (twoTermComplex p) p hp 0 a).1 = (a.1 : ℤ) := fun a =>
        bocksteinLift_eq hp a (a.1 : ℤ) (by change (p : ℤ) * (a.1 : ℤ) = p • (a.1 : ℤ); rw [int_nsmul_eq_mul])
      intro n
      cases n with
      | zero =>
        refine ⟨fun x y => ?_⟩
        apply Subtype.ext
        have hker : ∀ z : (bockstein (twoTermComplex p) p hp 0).ker, z.1 = 0 := by
          rintro ⟨z, hz⟩
          refine QuotientAddGroup.induction_on z (fun a ha => ?_) hz
          rw [AddMonoidHom.mem_ker] at ha
          change QuotientAddGroup.mk (bocksteinLift (twoTermComplex p) p hp 0 a) =
            (0 : ModCohom (twoTermComplex p) p 1) at ha
          rw [QuotientAddGroup.eq_zero_iff] at ha ⊢
          rcases ha with ⟨y, u, ⟨w, hw⟩, heq⟩
          change (p : ℤ) * w = y at hw
          change ((bocksteinLift (twoTermComplex p) p hp 0 a).1 : ℤ) = (y : ℤ) + p • (u : ℤ) at heq
          rw [hbeta_val a, ← hw, int_nsmul_eq_mul, ← mul_add, ← int_nsmul_eq_mul] at heq
          exact ⟨0, (w : ℤ) + (u : ℤ), rfl, by
            change (a.1 : ℤ) = 0 + p • ((w : ℤ) + (u : ℤ))
            rw [zero_add]; exact heq⟩
        rw [hker x, hker y]
      | succ k =>
        cases k with
        | zero =>
          refine ⟨fun x y => ?_⟩
          refine QuotientAddGroup.induction_on x (fun u => ?_)
          refine QuotientAddGroup.induction_on y (fun v => ?_)
          change QuotientAddGroup.mk u = QuotientAddGroup.mk v
          rw [QuotientAddGroup.eq]
          have hsurj : ∀ z : ModCohom (twoTermComplex p) p 1,
              ∃ w : ModCohom (twoTermComplex p) p 0, bockstein (twoTermComplex p) p hp 0 w = z := by
            intro z
            refine QuotientAddGroup.induction_on z (fun b => ?_)
            let a : ModCocycle (twoTermComplex p) p 0 :=
              ⟨(b.1 : ℤ), ⟨(b.1 : ℤ), by change (p : ℤ) * (b.1 : ℤ) = p • (b.1 : ℤ); rw [int_nsmul_eq_mul]⟩⟩
            refine ⟨QuotientAddGroup.mk a, ?_⟩
            change QuotientAddGroup.mk (bocksteinLift (twoTermComplex p) p hp 0 a) = QuotientAddGroup.mk b
            congr 1; ext; exact hbeta_val a
          exact hsurj (-u + v).1
        | succ m =>
          refine ⟨fun x y => ?_⟩
          refine QuotientAddGroup.induction_on x (fun u => ?_)
          refine QuotientAddGroup.induction_on y (fun v => ?_)
          have hsub : Subsingleton (ModCohom (twoTermComplex p) p (m + 2)) := by
            refine ⟨fun a b => ?_⟩
            refine QuotientAddGroup.induction_on a (fun a' => ?_)
            refine QuotientAddGroup.induction_on b (fun b' => ?_)
            congr 1
            ext
          have huv : u = v := Subtype.ext (Subsingleton.elim _ _)
          rw [huv]
  · -- Regime (b): `p²`-torsion complex `twoTermComplex (p * p)`
    have hbeta0 : ∀ n x, bockstein (twoTermComplex (p * p)) p hp n x = 0 := by
      intro n x
      refine QuotientAddGroup.induction_on x (fun a => ?_)
      change QuotientAddGroup.mk (bocksteinLift (twoTermComplex (p * p)) p hp n a) =
        (0 : ModCohom (twoTermComplex (p * p)) p (n + 1))
      rw [QuotientAddGroup.eq_zero_iff]
      cases n with
      | zero =>
        have hval : (bocksteinLift (twoTermComplex (p * p)) p hp 0 a).1 = p • (a.1 : ℤ) := by
          refine bocksteinLift_eq hp a (p • (a.1 : ℤ)) ?_
          change ((p * p : ℕ) : ℤ) * (a.1 : ℤ) = p • (p • (a.1 : ℤ))
          rw [← mul_nsmul, int_nsmul_eq_mul]
        exact ⟨(0 : ℤ), (a.1 : ℤ), ⟨(0 : ℤ), map_zero _⟩, by
          change ((bocksteinLift (twoTermComplex (p * p)) p hp 0 a).1 : ℤ) = (0 : ℤ) + p • (a.1 : ℤ)
          rw [hval, zero_add (p • (a.1 : ℤ))]⟩
      | succ k =>
        exact ⟨(), (), by cases k with | zero => exact ⟨(0 : ℤ), rfl⟩ | succ _ => exact ⟨(), rfl⟩, rfl⟩
    refine ⟨twoTermComplex (p * p), hbeta0, ?_, ?_⟩
    · -- Nontrivial H^0_β
      let one0 : ModCocycle (twoTermComplex (p * p)) p 0 :=
        ⟨(1 : ℤ), ⟨p • (1 : ℤ), by
          change ((p * p : ℕ) : ℤ) * 1 = p • (p • (1 : ℤ))
          rw [← mul_nsmul, int_nsmul_eq_mul]⟩⟩
      let cls0 : (bockstein (twoTermComplex (p * p)) p hp 0).ker := ⟨QuotientAddGroup.mk one0, hbeta0 0 _⟩
      refine ⟨⟨cls0, (0 : (bockstein (twoTermComplex (p * p)) p hp 0).ker), ?_⟩⟩
      intro h0
      have h0' : (QuotientAddGroup.mk one0 : ModCohom (twoTermComplex (p * p)) p 0) = 0 :=
        congrArg Subtype.val h0
      rw [QuotientAddGroup.eq_zero_iff] at h0'
      rcases h0' with ⟨y, u, hy, h1⟩
      change y = 0 at hy
      rw [hy, zero_add] at h1
      exact int_not_dvd_one hp2 u h1
    · -- Nontrivial H^1_β
      let one1 : ModCocycle (twoTermComplex (p * p)) p 1 := ⟨(1 : ℤ), ⟨(), rfl⟩⟩
      let ker1 : (bockstein (twoTermComplex (p * p)) p hp 1).ker := ⟨QuotientAddGroup.mk one1, hbeta0 1 _⟩
      refine ⟨⟨QuotientAddGroup.mk ker1,
        (0 : (bockstein (twoTermComplex (p * p)) p hp 1).ker ⧸ bocksteinImage (twoTermComplex (p * p)) p hp 0), ?_⟩⟩
      intro h0
      change (QuotientAddGroup.mk ker1 :
        (bockstein (twoTermComplex (p * p)) p hp 1).ker ⧸ bocksteinImage (twoTermComplex (p * p)) p hp 0) = 0 at h0
      rw [QuotientAddGroup.eq_zero_iff] at h0
      rcases h0 with ⟨w, hw⟩
      rw [hbeta0 0 w] at hw
      have h1 : (QuotientAddGroup.mk one1 : ModCohom (twoTermComplex (p * p)) p 1) = 0 := hw.symm
      rw [QuotientAddGroup.eq_zero_iff] at h1
      rcases h1 with ⟨y, u, ⟨w', hw'⟩, hEq⟩
      change ((p * p : ℕ) : ℤ) * (w' : ℤ) = (y : ℤ) at hw'
      change (1 : ℤ) = (y : ℤ) + p • (u : ℤ) at hEq
      rw [← hw', int_nsmul_eq_mul] at hEq
      push_cast at hEq
      rw [mul_assoc, ← mul_add, ← int_nsmul_eq_mul] at hEq
      exact int_not_dvd_one hp2 ((p : ℤ) * (w' : ℤ) + (u : ℤ)) hEq
  · -- Regime (c): mixed complex `mixedComplex p`
    refine ⟨mixedComplex p, ?_, ?_⟩
    · -- ∃ x, β^0 x ≠ 0
      let e2 : ModCocycle (mixedComplex p) p 0 :=
        ⟨((0 : ℤ), (1 : ℤ)), ⟨(1 : ℤ), by change (p : ℤ) * 1 = p • (1 : ℤ); rw [int_nsmul_eq_mul]⟩⟩
      refine ⟨QuotientAddGroup.mk e2, ?_⟩
      intro h0
      change QuotientAddGroup.mk (bocksteinLift (mixedComplex p) p hp 0 e2) =
        (0 : ModCohom (mixedComplex p) p 1) at h0
      rw [QuotientAddGroup.eq_zero_iff] at h0
      have hval : ((bocksteinLift (mixedComplex p) p hp 0 e2).1 : ℤ) = (1 : ℤ) :=
        bocksteinLift_eq hp e2 (1 : ℤ) (by change (p : ℤ) * 1 = p • (1 : ℤ); rw [int_nsmul_eq_mul])
      rcases h0 with ⟨y, u, ⟨w, hw⟩, h1⟩
      change (p : ℤ) * (w : ℤ × ℤ).2 = (y : ℤ) at hw
      change ((bocksteinLift (mixedComplex p) p hp 0 e2).1 : ℤ) = (y : ℤ) + p • (u : ℤ) at h1
      rw [hval, ← hw, int_nsmul_eq_mul, ← mul_add, ← int_nsmul_eq_mul] at h1
      exact int_not_dvd_one hp2 ((w : ℤ × ℤ).2 + (u : ℤ)) h1
    · -- Nontrivial H^0_β
      let e1 : ModCocycle (mixedComplex p) p 0 :=
        ⟨((1 : ℤ), (0 : ℤ)), ⟨(0 : ℤ), by change (p : ℤ) * 0 = p • (0 : ℤ); simp⟩⟩
      have he1_ker : bockstein (mixedComplex p) p hp 0 (QuotientAddGroup.mk e1) = 0 := by
        change QuotientAddGroup.mk (bocksteinLift (mixedComplex p) p hp 0 e1) =
          (0 : ModCohom (mixedComplex p) p 1)
        rw [QuotientAddGroup.eq_zero_iff]
        have hval : ((bocksteinLift (mixedComplex p) p hp 0 e1).1 : ℤ) = (0 : ℤ) :=
          bocksteinLift_eq hp e1 (0 : ℤ) (by change (p : ℤ) * 0 = p • (0 : ℤ); simp)
        exact ⟨(0 : ℤ), (0 : ℤ), ⟨((0 : ℤ), (0 : ℤ)), map_zero _⟩, by
          change ((bocksteinLift (mixedComplex p) p hp 0 e1).1 : ℤ) = (0 : ℤ) + p • (0 : ℤ)
          rw [hval, nsmul_zero, add_zero]⟩
      let cls1 : (bockstein (mixedComplex p) p hp 0).ker := ⟨QuotientAddGroup.mk e1, he1_ker⟩
      refine ⟨⟨cls1, (0 : (bockstein (mixedComplex p) p hp 0).ker), ?_⟩⟩
      intro h0
      have h0' : (QuotientAddGroup.mk e1 : ModCohom (mixedComplex p) p 0) = 0 :=
        congrArg Subtype.val h0
      rw [QuotientAddGroup.eq_zero_iff] at h0'
      rcases h0' with ⟨y, u, hy, h1⟩
      change y = 0 at hy
      rw [hy, zero_add] at h1
      have hfst : (1 : ℤ) = p • (u : ℤ × ℤ).1 := congrArg Prod.fst h1
      exact int_not_dvd_one hp2 (u : ℤ × ℤ).1 hfst

end OMA.S_mo_224640.Proof

theorem OMA.solution : type_of% @OMA.S_mo_224640.main :=
  ⟨OMA.S_mo_224640.Proof.part1_exactness,
   OMA.S_mo_224640.Proof.part2_bockstein_comp_bockstein,
   OMA.S_mo_224640.Proof.part3_leibniz,
   OMA.S_mo_224640.Proof.part4_regimes⟩
