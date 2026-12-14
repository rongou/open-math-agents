import OMAStatements.S_mo_397995

namespace OMA.P_mo_397995

open OMA.S_mo_397995

/-! ### Helper Lemmas -/

private lemma nsmul_neg_eq {M : Type*} [AddCommGroup M] (n : ℕ) (a : M) :
    n • (-a) = -(n • a) := by
  induction n with
  | zero => rw [zero_nsmul, zero_nsmul, neg_zero]
  | succ n ih => rw [succ_nsmul, succ_nsmul, ih, neg_add]

private lemma nsmul_sub_eq {M : Type*} [AddCommGroup M] (n : ℕ) (a b : M) :
    n • (a - b) = n • a - n • b := by
  rw [sub_eq_add_neg, nsmul_add, nsmul_neg_eq, ← sub_eq_add_neg]

private lemma int_nsmul_eq_mul (n : ℕ) (z : ℤ) : n • z = (n : ℤ) * z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih, Int.natCast_succ, Int.add_mul, Int.one_mul]

/-! ### Part 1: Exactness and Kernel Identification for `M → M ⊗ ℚ → H²` -/

private lemma ker_toRat {G : Type*} [Group G] (M : GModule G) (m : M.carrier) :
    (toRat M).toAddHom m = 0 ↔ ∃ n : PosNat, n.1 • m = 0 := by
  constructor
  · intro h
    change Quotient.mk (ratSetoid M) (m, ⟨1, Nat.zero_lt_one⟩) =
      Quotient.mk (ratSetoid M) (0, ⟨1, Nat.zero_lt_one⟩) at h
    rcases Quotient.exact h with ⟨k, hk⟩
    dsimp only at hk
    rw [Nat.mul_one, nsmul_zero] at hk
    exact ⟨k, hk⟩
  · rintro ⟨n, hn⟩
    apply Quotient.sound
    refine ⟨n, ?_⟩
    dsimp only
    rw [Nat.mul_one, nsmul_zero]
    exact hn

private lemma ker_toFree {G : Type*} [Group G] (M : GModule G) (m : M.carrier) :
    (toFree M).toAddHom m = 0 ↔ ∃ n : PosNat, n.1 • m = 0 := by
  constructor
  · intro h
    change Quotient.mk (freeSetoid M) m = Quotient.mk (freeSetoid M) 0 at h
    rcases Quotient.exact h with ⟨n, hn⟩
    rw [sub_zero] at hn
    exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    apply Quotient.sound
    refine ⟨n, ?_⟩
    rw [sub_zero]
    exact hn

private lemma surjective_toFree {G : Type*} [Group G] (M : GModule G) :
    Function.Surjective (toFree M).toAddHom := by
  intro y
  induction y using Quotient.ind with | _ m =>
  exact ⟨m, rfl⟩

private lemma bijective_freeToKer {G : Type*} [Group G] (M H2 : GModule G)
    (δ : GHom (ratGMod M) H2) (hδ : ExactAt (toRat M) δ)
    (hcomp : ∀ m : M.carrier, δ.toAddHom ((toRat M).toAddHom m) = 0) :
    Function.Bijective (freeToKer M H2 δ hcomp).toAddHom := by
  constructor
  · intro a b hab
    induction a using Quotient.ind with | _ x =>
    induction b using Quotient.ind with | _ y =>
    have hval : (toRat M).toAddHom x = (toRat M).toAddHom y := congrArg Subtype.val hab
    change Quotient.mk (ratSetoid M) (x, ⟨1, Nat.zero_lt_one⟩) =
      Quotient.mk (ratSetoid M) (y, ⟨1, Nat.zero_lt_one⟩) at hval
    rcases Quotient.exact hval with ⟨k, hk⟩
    dsimp only at hk
    rw [Nat.mul_one] at hk
    apply Quotient.sound
    refine ⟨k, ?_⟩
    rw [nsmul_sub_eq, hk, sub_self]
  · rintro ⟨q, hq⟩
    rcases (hδ q).mp hq with ⟨m, hm⟩
    exact ⟨Quotient.mk (freeSetoid M) m, Subtype.ext hm⟩

lemma part1_kummer {G : Type*} [Group G] (H1 M H2 : GModule G)
    (β : GHom H1 M) (δ : GHom (ratGMod M) H2)
    (hβ : ExactAt β (toRat M)) (hδ : ExactAt (toRat M) δ) :
    (∀ m : M.carrier, (toRat M).toAddHom m = 0 ↔ ∃ n : PosNat, n.1 • m = 0) ∧
    (∀ hcomp : ∀ m : M.carrier, δ.toAddHom ((toRat M).toAddHom m) = 0,
      Function.Bijective (freeToKer M H2 δ hcomp).toAddHom) ∧
    ExactAt β (toFree M) ∧
    Function.Surjective (toFree M).toAddHom := by
  refine ⟨ker_toRat M, fun hcomp => bijective_freeToKer M H2 δ hδ hcomp, ?_, surjective_toFree M⟩
  intro m
  rw [ker_toFree, ← ker_toRat, hβ m]

/-! ### Part 2: Refutation of `H² = 0` and `Pic ⊗ ℚ ≅ Pic_free` for `M = ℤ` -/

private lemma ratGMod_two_divisible {G : Type*} [Group G] (M : GModule G)
    (q : (ratGMod M).carrier) :
    ∃ r : (ratGMod M).carrier, r + r = q := by
  induction q using Quotient.ind with | _ p =>
  refine ⟨Quotient.mk (ratSetoid M) (p.1, ⟨2 * p.2.1, Nat.mul_pos (by omega) p.2.2⟩), ?_⟩
  apply Quotient.sound
  refine ⟨⟨1, Nat.zero_lt_one⟩, ?_⟩
  dsimp only
  rw [Nat.one_mul, Nat.one_mul, nsmul_add, ← mul_nsmul, ← add_nsmul]
  congr 1
  rw [Nat.two_mul, Nat.mul_add, Nat.add_mul]

lemma part2_counterexample (G : Type*) [Group G] :
    (¬ ∃ φ : (ratGMod (intTrivGMod G)).carrier →+ (freeGMod (intTrivGMod G)).carrier,
        Function.Bijective φ) ∧
    (∀ (H2 : GModule G) (δ : GHom (ratGMod (intTrivGMod G)) H2),
      ExactAt (toRat (intTrivGMod G)) δ → ∃ y : H2.carrier, y ≠ 0) := by
  constructor
  · rintro ⟨φ, _, hφ_surj⟩
    rcases hφ_surj (Quotient.mk (freeSetoid (intTrivGMod G)) (1 : ℤ)) with ⟨q, hq⟩
    rcases ratGMod_two_divisible (intTrivGMod G) q with ⟨r, hr⟩
    have hsum : φ r + φ r = Quotient.mk (freeSetoid (intTrivGMod G)) (1 : ℤ) := by
      rw [← map_add, hr, hq]
    rcases Quotient.exists_rep (φ r) with ⟨k, hk⟩
    rw [← hk] at hsum
    change Quotient.mk (freeSetoid (intTrivGMod G)) (k + k) =
      Quotient.mk (freeSetoid (intTrivGMod G)) (1 : ℤ) at hsum
    rcases Quotient.exact hsum with ⟨n, hn⟩
    let k' : ℤ := k
    change n.1 • (k' + k' - (1 : ℤ)) = (0 : ℤ) at hn
    rw [int_nsmul_eq_mul] at hn
    rcases Int.mul_eq_zero.mp hn with hzero | hodd
    · have hpos : (0 : ℤ) < (n.1 : ℤ) := Int.natCast_pos.mpr n.2
      omega
    · omega
  · intro H2 δ hδ
    let q : (ratGMod (intTrivGMod G)).carrier :=
      Quotient.mk (ratSetoid (intTrivGMod G)) ((1 : ℤ), ⟨2, by omega⟩)
    refine ⟨δ.toAddHom q, ?_⟩
    intro hy
    rcases (hδ q).mp hy with ⟨m, hm⟩
    change Quotient.mk (ratSetoid (intTrivGMod G)) (m, ⟨1, Nat.zero_lt_one⟩) =
      Quotient.mk (ratSetoid (intTrivGMod G)) ((1 : ℤ), ⟨2, by omega⟩) at hm
    rcases Quotient.exact hm with ⟨k, hk⟩
    dsimp only at hk
    let m' : ℤ := m
    change (k.1 * 2) • m' = (k.1 * 1) • (1 : ℤ) at hk
    rw [int_nsmul_eq_mul, int_nsmul_eq_mul, Int.mul_one] at hk
    have hmul : (k.1 : ℤ) * (2 * m' - 1) = 0 := by
      have h1 : ((k.1 * 2 : ℕ) : ℤ) * m' = (k.1 : ℤ) * (2 * m') := by
        rw [Int.natCast_mul, Int.mul_assoc]; rfl
      have h2 : ((k.1 * 1 : ℕ) : ℤ) = (k.1 : ℤ) := by
        rw [Nat.mul_one]
      rw [h1, h2] at hk
      rw [Int.mul_sub, Int.mul_one, hk, sub_self]
    rcases Int.mul_eq_zero.mp hmul with hzero | hodd
    · have hpos : (0 : ℤ) < (k.1 : ℤ) := Int.natCast_pos.mpr k.2
      omega
    · omega

/-! ### Part 3: Mapping Cone of Canonical Truncation `D = Cone(τ_{≤ 1} f)` -/

private lemma coneProjNeg1_inj {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    Function.Injective (coneProjNeg1 f).toAddHom := by
  intro x y h
  have hv := congrArg Subtype.val h
  exact Subtype.ext hv

private lemma exact_projNeg1_cohom0 {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    ExactAt (coneProjNeg1 f) (cohomMap0 f) := by
  intro a
  constructor
  · intro ha
    have hf0 : (f.f 0).toAddHom a.1 = 0 := congrArg Subtype.val ha
    have hd : (coneDNeg1 f).toAddHom a.1 = 0 := Prod.ext hf0 (by
      show -((A.d 0).toAddHom a.1) = 0
      rw [a.2, neg_zero])
    exact ⟨⟨a.1, hd⟩, Subtype.ext rfl⟩
  · rintro ⟨x, rfl⟩
    have hf0 : (f.f 0).toAddHom x.1 = 0 := congrArg Prod.fst x.2
    exact Subtype.ext hf0

private lemma exact_cohom0_incl0 {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    ExactAt (cohomMap0 f) (coneIncl0 f) := by
  intro b
  constructor
  · intro hb
    change Quotient.mk (coneCohom0Setoid f) _ = Quotient.mk (coneCohom0Setoid f) 0 at hb
    rcases Quotient.exact hb with ⟨a, ha⟩
    have hfst : (f.f 0).toAddHom a = b.1 := by
      have h : (f.f 0).toAddHom a = b.1 - 0 := congrArg Prod.fst ha
      rw [sub_zero] at h
      exact h
    have hsnd : (A.d 0).toAddHom a = 0 := by
      have h : -((A.d 0).toAddHom a) = 0 - 0 := congrArg Prod.snd ha
      rw [sub_self] at h
      exact neg_eq_zero.mp h
    exact ⟨⟨a, hsnd⟩, Subtype.ext hfst⟩
  · rintro ⟨a, rfl⟩
    apply Quotient.sound
    refine ⟨a.1, Prod.ext ?_ ?_⟩
    · show (f.f 0).toAddHom a.1 = (f.f 0).toAddHom a.1 - 0
      rw [sub_zero]
    · show -((A.d 0).toAddHom a.1) = 0 - 0
      rw [a.2, neg_zero, sub_self]

private lemma exact_incl0_proj0 {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    ExactAt (coneIncl0 f) (coneProj0 f) := by
  intro c
  induction c using Quotient.ind with | _ p =>
  constructor
  · intro hp
    change Quotient.mk (cohomSuccSetoid A 0) _ = Quotient.mk (cohomSuccSetoid A 0) 0 at hp
    rcases Quotient.exact hp with ⟨a, ha⟩
    change (A.d 0).toAddHom a = p.1.2 - 0 at ha
    rw [sub_zero] at ha
    have hp1 : (B.d 0).toAddHom p.1.1 + (f.f 1).toAddHom p.1.2 = 0 := congrArg Prod.fst p.2
    have hb0 : (B.d 0).toAddHom (p.1.1 + (f.f 0).toAddHom a) = 0 := by
      rw [map_add, f.comm 0 a, ha, hp1]
    refine ⟨⟨p.1.1 + (f.f 0).toAddHom a, hb0⟩, ?_⟩
    apply Quotient.sound
    refine ⟨a, Prod.ext ?_ ?_⟩
    · show (f.f 0).toAddHom a = (p.1.1 + (f.f 0).toAddHom a) - p.1.1
      rw [add_sub_cancel_left]
    · show -((A.d 0).toAddHom a) = 0 - p.1.2
      rw [ha, zero_sub]
  · rintro ⟨b, hb⟩
    rw [← hb]
    exact congrArg (Quotient.mk (cohomSuccSetoid A 0)) (Subtype.ext rfl)

private lemma exact_proj0_cohom1 {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    ExactAt (coneProj0 f) (cohomMapSucc f 0) := by
  intro x
  induction x using Quotient.ind with | _ a =>
  constructor
  · intro ha
    change Quotient.mk (cohomSuccSetoid B 0) _ = Quotient.mk (cohomSuccSetoid B 0) 0 at ha
    rcases Quotient.exact ha with ⟨b, hb⟩
    change (B.d 0).toAddHom b = (f.f 1).toAddHom a.1 - 0 at hb
    rw [sub_zero] at hb
    have hp_cocycle : ((coneNonneg f).d 0).toAddHom (-b, a.1) = 0 := Prod.ext
      (by
        show (B.d 0).toAddHom (-b) + (f.f 1).toAddHom a.1 = 0
        rw [map_neg, hb, neg_add_cancel])
      (by
        show -((A.d 1).toAddHom a.1) = 0
        rw [a.2, neg_zero])
    refine ⟨Quotient.mk (coneCohom0Setoid f) ⟨(-b, a.1), hp_cocycle⟩, ?_⟩
    exact congrArg (Quotient.mk (cohomSuccSetoid A 0)) (Subtype.ext rfl)
  · rintro ⟨c, hc⟩
    induction c using Quotient.ind with | _ p =>
    change Quotient.mk (cohomSuccSetoid A 0) _ = Quotient.mk (cohomSuccSetoid A 0) a at hc
    rcases Quotient.exact hc with ⟨u, hu⟩
    change (A.d 0).toAddHom u = p.1.2 - a.1 at hu
    have hp1 : (B.d 0).toAddHom p.1.1 + (f.f 1).toAddHom p.1.2 = 0 := congrArg Prod.fst p.2
    apply Quotient.sound
    refine ⟨-(p.1.1 + (f.f 0).toAddHom u), ?_⟩
    change (B.d 0).toAddHom (-(p.1.1 + (f.f 0).toAddHom u)) = (f.f 1).toAddHom a.1 - 0
    rw [sub_zero, map_neg, map_add, f.comm 0 u, hu, map_sub, neg_add, neg_sub]
    calc -((B.d 0).toAddHom p.1.1) + ((f.f 1).toAddHom a.1 - (f.f 1).toAddHom p.1.2)
        = (f.f 1).toAddHom a.1 - ((B.d 0).toAddHom p.1.1 + (f.f 1).toAddHom p.1.2) := by
          rw [sub_eq_add_neg, sub_eq_add_neg, neg_add]
          rw [add_left_comm, add_comm (-((B.d 0).toAddHom p.1.1))]
      _ = (f.f 1).toAddHom a.1 := by rw [hp1, sub_zero]

private lemma exact_cohom1_incl1 {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    ExactAt (cohomMapSucc f 0) (coneIncl1 f) := by
  intro y
  induction y using Quotient.ind with | _ b =>
  constructor
  · intro hb
    change Quotient.mk (cohomSuccSetoid (coneNonneg f) 0) _ =
      Quotient.mk (cohomSuccSetoid (coneNonneg f) 0) 0 at hb
    rcases Quotient.exact hb with ⟨w, hw⟩
    have hfst : (B.d 0).toAddHom w.1 + (f.f 1).toAddHom w.2 = b.1 := by
      have h : (B.d 0).toAddHom w.1 + (f.f 1).toAddHom w.2 = b.1 - 0 := congrArg Prod.fst hw
      rw [sub_zero] at h
      exact h
    have hsnd : (A.d 1).toAddHom w.2 = 0 := by
      have h : -((A.d 1).toAddHom w.2) = 0 - 0 := congrArg Prod.snd hw
      rw [sub_self] at h
      exact neg_eq_zero.mp h
    refine ⟨Quotient.mk (cohomSuccSetoid A 0) ⟨w.2, hsnd⟩, ?_⟩
    apply Quotient.sound
    refine ⟨-w.1, ?_⟩
    change (B.d 0).toAddHom (-w.1) = (f.f 1).toAddHom w.2 - b.1
    rw [map_neg, ← hfst, add_comm ((B.d 0).toAddHom w.1), sub_add_eq_sub_sub, sub_self, zero_sub]
  · rintro ⟨x, hx⟩
    induction x using Quotient.ind with | _ a =>
    rw [← hx]
    apply Quotient.sound
    refine ⟨(0, a.1), Prod.ext ?_ ?_⟩
    · show (B.d 0).toAddHom 0 + (f.f 1).toAddHom a.1 = (f.f 1).toAddHom a.1 - 0
      rw [map_zero, zero_add, sub_zero]
    · show -((A.d 1).toAddHom a.1) = 0 - 0
      rw [a.2, neg_zero, sub_self]

private lemma coneIncl1_trunc_surj {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    Function.Surjective (coneIncl1 (truncLe1Map f)).toAddHom := by
  intro z
  induction z using Quotient.ind with | _ p =>
  refine ⟨Quotient.mk (cohomSuccSetoid (truncLe1 B) 0) ⟨p.1.1, rfl⟩, ?_⟩
  exact congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg (truncLe1Map f)) 0))
    (Subtype.ext (Prod.ext rfl rfl))

private lemma coneCohom_trunc_vanish {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) (n : ℕ) (x : (coneCohomSucc (truncLe1Map f) (n + 1)).carrier) :
    x = 0 := by
  induction x using Quotient.ind with | _ p =>
  exact congrArg (Quotient.mk (cohomSuccSetoid (coneNonneg (truncLe1Map f)) (n + 1)))
    (Subtype.ext (Prod.ext rfl rfl))

private lemma truncCohom0_bij {G : Type*} [Group G] (A : NonnegComplex G) :
    Function.Bijective (truncCohom0 A).toAddHom := by
  constructor
  · intro x y h
    have hv := congrArg Subtype.val h
    exact Subtype.ext hv
  · intro a
    exact ⟨⟨a.1, Subtype.ext a.2⟩, Subtype.ext rfl⟩

private lemma truncCohom1_bij {G : Type*} [Group G] (A : NonnegComplex G) :
    Function.Bijective (truncCohom1 A).toAddHom := by
  constructor
  · intro x y h
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    rcases Quotient.exact h with ⟨w, hw⟩
    apply Quotient.sound
    exact ⟨w, Subtype.ext hw⟩
  · intro y
    induction y using Quotient.ind with | _ a =>
    exact ⟨Quotient.mk (cohomSuccSetoid (truncLe1 A) 0) ⟨a, rfl⟩,
      congrArg (Quotient.mk (cohomSuccSetoid A 0)) (Subtype.ext rfl)⟩

private lemma coneTruncComp0_bij {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    Function.Bijective (coneTruncComp0 f).toAddHom := by
  constructor
  · intro x y h
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    rcases Quotient.exact h with ⟨a, ha⟩
    have hfst := congrArg Prod.fst ha
    apply Quotient.sound
    refine ⟨a, Prod.ext hfst (Subtype.ext ?_)⟩
    have hsnd := congrArg Prod.snd ha
    dsimp [coneDNeg1] at hsnd
    exact hsnd
  · intro c
    induction c using Quotient.ind with | _ r =>
    have ha1 : (A.d 1).toAddHom r.1.2 = 0 := by
      have h := congrArg Prod.snd r.2
      dsimp [coneNonneg] at h
      exact neg_eq_zero.mp h
    have hp_cocycle : ((coneNonneg (truncLe1Map f)).d 0).toAddHom (r.1.1, ⟨r.1.2, ha1⟩) = 0 :=
      Prod.ext
        (Subtype.ext (congrArg Prod.fst r.2))
        rfl
    refine ⟨Quotient.mk (coneCohom0Setoid (truncLe1Map f)) ⟨(r.1.1, ⟨r.1.2, ha1⟩), hp_cocycle⟩, ?_⟩
    exact congrArg (Quotient.mk (coneCohom0Setoid f)) (Subtype.ext (Prod.ext rfl rfl))

private lemma coneTruncComp1ToKer_bij {G : Type*} [Group G] {A B : NonnegComplex G}
    (f : CochainMap A B) :
    Function.Bijective (coneTruncComp1ToKer f).toAddHom := by
  constructor
  · intro x y h
    induction x using Quotient.ind with | _ p =>
    induction y using Quotient.ind with | _ q =>
    have hval := congrArg Subtype.val h
    rcases Quotient.exact hval with ⟨w, hw⟩
    have hfst : (B.d 0).toAddHom w.1 + (f.f 1).toAddHom w.2 = p.1.1.1 - q.1.1.1 :=
      congrArg Prod.fst hw
    have hsnd : (A.d 1).toAddHom w.2 = 0 := by
      have h2 : -((A.d 1).toAddHom w.2) = 0 - 0 := congrArg Prod.snd hw
      rw [sub_self] at h2
      exact neg_eq_zero.mp h2
    apply Quotient.sound
    exact ⟨(w.1, ⟨w.2, hsnd⟩), Prod.ext (Subtype.ext hfst) rfl⟩
  · rintro ⟨c, hc⟩
    induction c using Quotient.ind with | _ r =>
    change Quotient.mk (cohomSuccSetoid A 1) _ = Quotient.mk (cohomSuccSetoid A 1) 0 at hc
    rcases Quotient.exact hc with ⟨u, hu⟩
    change (A.d 1).toAddHom u = r.1.2 - 0 at hu
    rw [sub_zero] at hu
    have hr1 : (B.d 1).toAddHom r.1.1 + (f.f 2).toAddHom r.1.2 = 0 := congrArg Prod.fst r.2
    have hb1 : (B.d 1).toAddHom (r.1.1 + (f.f 1).toAddHom u) = 0 := by
      rw [map_add, f.comm 1 u, hu, hr1]
    let p : (KerGMod ((coneNonneg (truncLe1Map f)).d 1)).carrier :=
      ⟨(⟨r.1.1 + (f.f 1).toAddHom u, hb1⟩, PUnit.unit), Prod.ext rfl rfl⟩
    refine ⟨Quotient.mk (cohomSuccSetoid (coneNonneg (truncLe1Map f)) 0) p, Subtype.ext ?_⟩
    apply Quotient.sound
    refine ⟨(0, u), Prod.ext ?_ ?_⟩
    · show (B.d 0).toAddHom 0 + (f.f 1).toAddHom u = (r.1.1 + (f.f 1).toAddHom u) - r.1.1
      rw [map_zero, zero_add, add_sub_cancel_left]
    · show -((A.d 1).toAddHom u) = 0 - r.1.2
      rw [hu, zero_sub]

lemma part3_mapping_cone_trunc {G : Type*} [Group G] (A B : NonnegComplex G)
    (f : CochainMap A B) :
    Function.Injective (coneProjNeg1 (truncLe1Map f)).toAddHom ∧
    ExactAt (coneProjNeg1 (truncLe1Map f)) (cohomMap0 (truncLe1Map f)) ∧
    ExactAt (cohomMap0 (truncLe1Map f)) (coneIncl0 (truncLe1Map f)) ∧
    ExactAt (coneIncl0 (truncLe1Map f)) (coneProj0 (truncLe1Map f)) ∧
    ExactAt (coneProj0 (truncLe1Map f)) (cohomMapSucc (truncLe1Map f) 0) ∧
    ExactAt (cohomMapSucc (truncLe1Map f) 0) (coneIncl1 (truncLe1Map f)) ∧
    Function.Surjective (coneIncl1 (truncLe1Map f)).toAddHom ∧
    (∀ n : ℕ, ∀ x : (coneCohomSucc (truncLe1Map f) (n + 1)).carrier, x = 0) ∧
    Function.Bijective (truncCohom0 A).toAddHom ∧
    Function.Bijective (truncCohom1 A).toAddHom ∧
    Function.Bijective (coneTruncComp0 f).toAddHom ∧
    Function.Bijective (coneTruncComp1ToKer f).toAddHom :=
  ⟨coneProjNeg1_inj (truncLe1Map f),
   exact_projNeg1_cohom0 (truncLe1Map f),
   exact_cohom0_incl0 (truncLe1Map f),
   exact_incl0_proj0 (truncLe1Map f),
   exact_proj0_cohom1 (truncLe1Map f),
   exact_cohom1_incl1 (truncLe1Map f),
   coneIncl1_trunc_surj f,
   coneCohom_trunc_vanish f,
   truncCohom0_bij A,
   truncCohom1_bij A,
   coneTruncComp0_bij f,
   coneTruncComp1ToKer_bij f⟩

/-! ### Part 4: Synthesis — Recovering the 6-Term Sequence from `D = Cone(τ_{≤ 1} f)` -/

lemma part4_synthesis {G : Type*} [Group G] (A B : NonnegComplex G)
    (f : CochainMap A B)
    (e₀ : GHom (coneCohom0 f) (ratGMod (cohom0 B)))
    (e₁ : GHom (coneCohomSucc f 0) (ratGMod (cohomSucc B 0)))
    (hf0_inj : Function.Injective (cohomMap0 f).toAddHom)
    (he₀_bij : Function.Bijective e₀.toAddHom)
    (he₀_comm : ∀ b : (cohom0 B).carrier,
      e₀.toAddHom ((coneIncl0 f).toAddHom b) = (toRat (cohom0 B)).toAddHom b)
    (he₁_bij : Function.Bijective e₁.toAddHom)
    (he₁_comm : ∀ b : (cohomSucc B 0).carrier,
      e₁.toAddHom ((coneIncl1 f).toAddHom b) = (toRat (cohomSucc B 0)).toAddHom b) :
    (∀ x : (coneCohomNeg1 (truncLe1Map f)).carrier, x = 0) ∧
    Function.Bijective (e₀.comp (coneTruncComp0 f)).toAddHom ∧
    (∀ he₁_comm' : ∀ b : (cohomSucc B 0).carrier,
        e₁.toAddHom ((coneIncl1 f).toAddHom b) = (toRat (cohomSucc B 0)).toAddHom b,
      Function.Bijective (coneTruncToFree f e₁ he₁_comm').toAddHom) ∧
    ExactAt (cohomMap0 f) (toRat (cohom0 B)) ∧
    ExactAt (cohomMapSucc f 0) (toFree (cohomSucc B 0)) ∧
    Function.Surjective (toFree (cohomSucc B 0)).toAddHom := by
  refine ⟨?_, he₀_bij.comp (coneTruncComp0_bij f), ?_, ?_, ?_, surjective_toFree (cohomSucc B 0)⟩
  · -- H⁻¹(D) = 0
    intro x
    have h0 : (cohomMap0 (truncLe1Map f)).toAddHom ((coneProjNeg1 (truncLe1Map f)).toAddHom x) = 0 :=
      (exact_projNeg1_cohom0 (truncLe1Map f) _).mpr ⟨x, rfl⟩
    have hf0 : (cohomMap0 f).toAddHom
        ((truncCohom0 A).toAddHom ((coneProjNeg1 (truncLe1Map f)).toAddHom x)) = 0 := by
      have hv := congrArg Subtype.val h0
      exact Subtype.ext hv
    have ha0 : (truncCohom0 A).toAddHom ((coneProjNeg1 (truncLe1Map f)).toAddHom x) = 0 :=
      hf0_inj (by rw [hf0, map_zero])
    have hx0 : (coneProjNeg1 (truncLe1Map f)).toAddHom x = 0 :=
      (truncCohom0_bij A).1 (by rw [ha0, map_zero])
    exact coneProjNeg1_inj (truncLe1Map f) (by rw [hx0, map_zero])
  · -- Bijective (coneTruncToFree f e₁ he₁_comm')
    intro he₁_comm'
    constructor
    · intro x y hxy
      induction x using Quotient.ind with | _ p =>
      induction y using Quotient.ind with | _ q =>
      let bp : (cohomSucc B 0).carrier := Quotient.mk (cohomSuccSetoid B 0) p.1.1
      let bq : (cohomSucc B 0).carrier := Quotient.mk (cohomSuccSetoid B 0) q.1.1
      have hfree0 : (toFree (cohomSucc B 0)).toAddHom (bp - bq) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hxy
      have hrat0 : (toRat (cohomSucc B 0)).toAddHom (bp - bq) = 0 :=
        (ker_toRat _ _).mpr ((ker_toFree _ _).mp hfree0)
      have he1_0 : e₁.toAddHom ((coneIncl1 f).toAddHom (bp - bq)) = 0 := by
        rw [he₁_comm', hrat0]
      have hcone_sub : (coneIncl1 f).toAddHom (bp - bq) = 0 :=
        he₁_bij.1 (by rw [he1_0, map_zero])
      have hcone_eq : (coneIncl1 f).toAddHom bp = (coneIncl1 f).toAddHom bq :=
        sub_eq_zero.mp (by rw [← map_sub, hcone_sub])
      have hker_eq : (coneTruncComp1ToKer f).toAddHom
            (Quotient.mk (cohomSuccSetoid (coneNonneg (truncLe1Map f)) 0) p) =
          (coneTruncComp1ToKer f).toAddHom
            (Quotient.mk (cohomSuccSetoid (coneNonneg (truncLe1Map f)) 0) q) :=
        Subtype.ext hcone_eq
      exact (coneTruncComp1ToKer_bij f).1 hker_eq
    · intro z
      induction z using Quotient.ind with | _ y =>
      induction y using Quotient.ind with | _ b =>
      let p : (KerGMod ((coneNonneg (truncLe1Map f)).d 1)).carrier :=
        ⟨(b, PUnit.unit), Prod.ext rfl rfl⟩
      exact ⟨Quotient.mk (cohomSuccSetoid (coneNonneg (truncLe1Map f)) 0) p, rfl⟩
  · -- ExactAt (cohomMap0 f) (toRat (cohom0 B))
    intro b
    have h1 : (toRat (cohom0 B)).toAddHom b = 0 ↔ (coneIncl0 f).toAddHom b = 0 := by
      constructor
      · intro h
        exact he₀_bij.1 (by rw [he₀_comm, h, map_zero])
      · intro h
        rw [← he₀_comm, h, map_zero]
    rw [h1, exact_cohom0_incl0 f b]
  · -- ExactAt (cohomMapSucc f 0) (toFree (cohomSucc B 0))
    intro y
    have h1 : (toFree (cohomSucc B 0)).toAddHom y = 0 ↔ (coneIncl1 f).toAddHom y = 0 := by
      constructor
      · intro h
        have hr : (toRat (cohomSucc B 0)).toAddHom y = 0 :=
          (ker_toRat _ _).mpr ((ker_toFree _ _).mp h)
        exact he₁_bij.1 (by rw [he₁_comm, hr, map_zero])
      · intro h
        have hr : (toRat (cohomSucc B 0)).toAddHom y = 0 := by
          rw [← he₁_comm, h, map_zero]
        exact (ker_toFree _ _).mpr ((ker_toRat _ _).mp hr)
    rw [h1, exact_cohom1_incl1 f y]

end OMA.P_mo_397995

theorem OMA.solution : type_of% @OMA.S_mo_397995.main :=
  ⟨fun _ _ H1 M H2 β δ hβ hδ => OMA.P_mo_397995.part1_kummer H1 M H2 β δ hβ hδ,
   fun G _ => OMA.P_mo_397995.part2_counterexample G,
   fun _ _ A B f => OMA.P_mo_397995.part3_mapping_cone_trunc A B f,
   fun _ _ A B f e₀ e₁ hf0 he₀ h0c he₁ h1c => OMA.P_mo_397995.part4_synthesis A B f e₀ e₁ hf0 he₀ h0c he₁ h1c⟩
