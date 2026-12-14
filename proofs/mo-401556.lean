import OMAStatements.S_mo_401556

namespace OMA.P_mo_401556

open OMA.S_mo_401556

/-! ### Helper Lemmas -/

private lemma torsion_of_exact {A B C : AbGroup}
    (f : A.carrier →+ B.carrier) (g : B.carrier →+ C.carrier)
    (hex : ExactAt f g) (hA : IsTorsion A) (hC : IsTorsion C) : IsTorsion B := by
  intro b
  rcases hC (g b) with ⟨n, hn⟩
  have hgn : g (n.1 • b) = 0 := by rw [map_nsmul, hn]
  rcases (hex (n.1 • b)).mp hgn with ⟨a, ha⟩
  rcases hA a with ⟨m, hm⟩
  refine ⟨⟨m.1 * n.1, Nat.mul_pos m.2 n.2⟩, ?_⟩
  dsimp only
  rw [Nat.mul_comm, mul_nsmul, ← ha, ← map_nsmul, hm, map_zero]

/-! ### Part 1: Long Exact Sequence of `Γ'_Z = Ker(r)` -/

private lemma kerIncl_cohom0_inj {A B : NonnegComplex} (r : CochainMap A B) :
    Function.Injective (cohomMap0 (kerIncl r)) := by
  intro x y h
  have hv := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext hv)

private lemma exact_ker0_r0 {A B : NonnegComplex} (r : CochainMap A B) :
    ExactAt (cohomMap0 (kerIncl r)) (cohomMap0 r) := by
  intro a
  constructor
  · intro ha
    have hr0 : r.f 0 a.1 = 0 := congrArg Subtype.val ha
    exact ⟨⟨⟨a.1, hr0⟩, Subtype.ext a.2⟩, Subtype.ext rfl⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext x.1.2

private lemma exact_r0_conn0 {A B : NonnegComplex} (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) :
    ExactAt (cohomMap0 r) (connHom0 r hsurj) := by
  intro b
  constructor
  · intro hb
    let a := Classical.choose (hsurj 0 b.1)
    have ha : r.f 0 a = b.1 := Classical.choose_spec (hsurj 0 b.1)
    change Quotient.mk (cohomSuccSetoid (kerComplex r) 0)
        ⟨⟨A.d 0 a, _⟩, _⟩ = Quotient.mk (cohomSuccSetoid (kerComplex r) 0) 0 at hb
    rcases Quotient.exact hb with ⟨k, hk⟩
    have hdk : A.d 0 k.1 = A.d 0 a := by
      have h : A.d 0 k.1 = A.d 0 a - 0 := congrArg Subtype.val hk
      rw [sub_zero] at h
      exact h
    refine ⟨⟨a - k.1, by rw [map_sub, hdk, sub_self]⟩, Subtype.ext ?_⟩
    show r.f 0 (a - k.1) = b.1
    rw [map_sub, ha, k.2, sub_zero]
  · rintro ⟨x, rfl⟩
    let a := Classical.choose (hsurj 0 (r.f 0 x.1))
    have ha : r.f 0 a = r.f 0 x.1 := Classical.choose_spec (hsurj 0 (r.f 0 x.1))
    apply Quotient.sound
    refine ⟨⟨a - x.1, by rw [map_sub, ha, sub_self]⟩, Subtype.ext ?_⟩
    show A.d 0 (a - x.1) = A.d 0 a - 0
    rw [map_sub, x.2, sub_zero]

private lemma exact_conn0_ker1 {A B : NonnegComplex} (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) :
    ExactAt (connHom0 r hsurj) (cohomMapSucc (kerIncl r) 0) := by
  intro z
  induction z using Quotient.ind with | _ k =>
  constructor
  · intro hk
    change Quotient.mk (cohomSuccSetoid A 0) _ = Quotient.mk (cohomSuccSetoid A 0) 0 at hk
    rcases Quotient.exact hk with ⟨a, ha⟩
    change A.d 0 a = k.1.1 - 0 at ha
    rw [sub_zero] at ha
    have hb : B.d 0 (r.f 0 a) = 0 := by rw [r.comm 0 a, ha, k.1.2]
    refine ⟨⟨r.f 0 a, hb⟩, ?_⟩
    let a' := Classical.choose (hsurj 0 (r.f 0 a))
    have ha' : r.f 0 a' = r.f 0 a := Classical.choose_spec (hsurj 0 (r.f 0 a))
    apply Quotient.sound
    refine ⟨⟨a' - a, by rw [map_sub, ha', sub_self]⟩, Subtype.ext ?_⟩
    show A.d 0 (a' - a) = A.d 0 a' - k.1.1
    rw [map_sub, ha]
  · rintro ⟨b, hb⟩
    rw [← hb]
    let a := Classical.choose (hsurj 0 b.1)
    apply Quotient.sound
    refine ⟨a, ?_⟩
    show A.d 0 a = A.d 0 a - 0
    rw [sub_zero]

private lemma exact_kerSucc_rSucc {A B : NonnegComplex} (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (n : ℕ) :
    ExactAt (cohomMapSucc (kerIncl r) n) (cohomMapSucc r n) := by
  intro x
  induction x using Quotient.ind with | _ a =>
  constructor
  · intro ha
    change Quotient.mk (cohomSuccSetoid B n) _ = Quotient.mk (cohomSuccSetoid B n) 0 at ha
    rcases Quotient.exact ha with ⟨w, hw⟩
    change B.d n w = r.f (n + 1) a.1 - 0 at hw
    rw [sub_zero] at hw
    rcases hsurj n w with ⟨u, hu⟩
    have hrk : r.f (n + 1) (a.1 - A.d n u) = 0 := by
      rw [map_sub, ← r.comm n u, hu, hw, sub_self]
    have hdk : (kerComplex r).d (n + 1) ⟨a.1 - A.d n u, hrk⟩ = 0 :=
      Subtype.ext (by
        show A.d (n + 1) (a.1 - A.d n u) = 0
        rw [map_sub, a.2, A.d_comp_d n u, sub_self])
    refine ⟨Quotient.mk (cohomSuccSetoid (kerComplex r) n) ⟨⟨a.1 - A.d n u, hrk⟩, hdk⟩, ?_⟩
    apply Quotient.sound
    refine ⟨-u, ?_⟩
    show A.d n (-u) = (a.1 - A.d n u) - a.1
    rw [map_neg, sub_sub_cancel_left]
  · rintro ⟨z, hz⟩
    induction z using Quotient.ind with | _ k =>
    rw [← hz]
    exact congrArg (Quotient.mk (cohomSuccSetoid B n)) (Subtype.ext k.1.2)

private lemma exact_rSucc_connSucc {A B : NonnegComplex} (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (n : ℕ) :
    ExactAt (cohomMapSucc r n) (connHomSucc r hsurj n) := by
  intro y
  induction y using Quotient.ind with | _ b =>
  constructor
  · intro hb
    let a := Classical.choose (hsurj (n + 1) b.1)
    have ha : r.f (n + 1) a = b.1 := Classical.choose_spec (hsurj (n + 1) b.1)
    change Quotient.mk (cohomSuccSetoid (kerComplex r) (n + 1))
        ⟨⟨A.d (n + 1) a, _⟩, _⟩ = Quotient.mk (cohomSuccSetoid (kerComplex r) (n + 1)) 0 at hb
    rcases Quotient.exact hb with ⟨k, hk⟩
    have hdk : A.d (n + 1) k.1 = A.d (n + 1) a := by
      have h : A.d (n + 1) k.1 = A.d (n + 1) a - 0 := congrArg Subtype.val hk
      rw [sub_zero] at h
      exact h
    refine ⟨Quotient.mk (cohomSuccSetoid A n)
      ⟨a - k.1, by rw [map_sub, hdk, sub_self]⟩, ?_⟩
    exact congrArg (Quotient.mk (cohomSuccSetoid B n)) (Subtype.ext (by
      show r.f (n + 1) (a - k.1) = b.1
      rw [map_sub, ha, k.2, sub_zero]))
  · rintro ⟨x, hx⟩
    induction x using Quotient.ind with | _ a =>
    rw [← hx]
    let a' := Classical.choose (hsurj (n + 1) (r.f (n + 1) a.1))
    have ha' : r.f (n + 1) a' = r.f (n + 1) a.1 :=
      Classical.choose_spec (hsurj (n + 1) (r.f (n + 1) a.1))
    apply Quotient.sound
    refine ⟨⟨a' - a.1, by rw [map_sub, ha', sub_self]⟩, Subtype.ext ?_⟩
    show A.d (n + 1) (a' - a.1) = A.d (n + 1) a' - 0
    rw [map_sub, a.2, sub_zero]

private lemma exact_connSucc_kerSucc {A B : NonnegComplex} (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (n : ℕ) :
    ExactAt (connHomSucc r hsurj n) (cohomMapSucc (kerIncl r) (n + 1)) := by
  intro z
  induction z using Quotient.ind with | _ k =>
  constructor
  · intro hk
    change Quotient.mk (cohomSuccSetoid A (n + 1)) _ =
      Quotient.mk (cohomSuccSetoid A (n + 1)) 0 at hk
    rcases Quotient.exact hk with ⟨a, ha⟩
    change A.d (n + 1) a = k.1.1 - 0 at ha
    rw [sub_zero] at ha
    have hb : B.d (n + 1) (r.f (n + 1) a) = 0 := by rw [r.comm (n + 1) a, ha, k.1.2]
    refine ⟨Quotient.mk (cohomSuccSetoid B n) ⟨r.f (n + 1) a, hb⟩, ?_⟩
    let a' := Classical.choose (hsurj (n + 1) (r.f (n + 1) a))
    have ha' : r.f (n + 1) a' = r.f (n + 1) a :=
      Classical.choose_spec (hsurj (n + 1) (r.f (n + 1) a))
    apply Quotient.sound
    refine ⟨⟨a' - a, by rw [map_sub, ha', sub_self]⟩, Subtype.ext ?_⟩
    show A.d (n + 1) (a' - a) = A.d (n + 1) a' - k.1.1
    rw [map_sub, ha]
  · rintro ⟨y, hy⟩
    induction y using Quotient.ind with | _ b =>
    rw [← hy]
    let a := Classical.choose (hsurj (n + 1) b.1)
    apply Quotient.sound
    refine ⟨a, ?_⟩
    show A.d (n + 1) a = A.d (n + 1) a - 0
    rw [sub_zero]

lemma part1_les (A B : NonnegComplex) (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) :
    Function.Injective (cohomMap0 (kerIncl r)) ∧
    ExactAt (cohomMap0 (kerIncl r)) (cohomMap0 r) ∧
    ExactAt (cohomMap0 r) (connHom0 r hsurj) ∧
    ExactAt (connHom0 r hsurj) (cohomMapSucc (kerIncl r) 0) ∧
    (∀ n : ℕ,
      ExactAt (cohomMapSucc (kerIncl r) n) (cohomMapSucc r n) ∧
      ExactAt (cohomMapSucc r n) (connHomSucc r hsurj n) ∧
      ExactAt (connHomSucc r hsurj n) (cohomMapSucc (kerIncl r) (n + 1))) :=
  ⟨kerIncl_cohom0_inj r,
   exact_ker0_r0 r,
   exact_r0_conn0 r hsurj,
   exact_conn0_ker1 r hsurj,
   fun n => ⟨exact_kerSucc_rSucc r hsurj n,
             exact_rSucc_connSucc r hsurj n,
             exact_connSucc_kerSucc r hsurj n⟩⟩

/-! ### Part 2: Quasi-Isomorphism `Ker(r) ≃_qis Cone(r)[-1]` -/

lemma part2_shiftCone_qis (A B : NonnegComplex) (r : CochainMap A B)
    (hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) :
    Function.Bijective (cohomMap0 (kerToShiftCone r)) ∧
    (∀ n : ℕ, Function.Bijective (cohomMapSucc (kerToShiftCone r) n)) := by
  constructor
  · constructor
    · intro x y h
      have hv := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext hv)
    · intro a
      have hd : A.d 0 a.1 = 0 := congrArg Prod.fst a.2
      have hr : r.f 0 a.1 = 0 := congrArg Prod.snd a.2
      exact ⟨⟨⟨a.1, hr⟩, Subtype.ext hd⟩, Subtype.ext rfl⟩
  · intro n
    cases n with
    | zero =>
      constructor
      · intro x y hxy
        induction x using Quotient.ind with | _ k₁ =>
        induction y using Quotient.ind with | _ k₂ =>
        rcases Quotient.exact hxy with ⟨a, ha⟩
        have hfst : A.d 0 a = k₁.1.1 - k₂.1.1 := congrArg Prod.fst ha
        have hsnd : r.f 0 a = 0 := by
          have h : r.f 0 a = 0 - 0 := congrArg Prod.snd ha
          rw [sub_self] at h
          exact h
        apply Quotient.sound
        exact ⟨⟨a, hsnd⟩, Subtype.ext hfst⟩
      · intro z
        induction z using Quotient.ind with | _ p =>
        rcases hsurj 0 p.1.2 with ⟨a₀, ha₀⟩
        have hp1 : A.d 1 p.1.1 = 0 := congrArg Prod.fst p.2
        have hp2 : r.f 1 p.1.1 - B.d 0 p.1.2 = 0 := congrArg Prod.snd p.2
        have hrk : r.f 1 (p.1.1 - A.d 0 a₀) = 0 := by
          rw [map_sub, ← r.comm 0 a₀, ha₀, hp2]
        have hdk : (kerComplex r).d 1 ⟨p.1.1 - A.d 0 a₀, hrk⟩ = 0 :=
          Subtype.ext (by
            show A.d 1 (p.1.1 - A.d 0 a₀) = 0
            rw [map_sub, hp1, A.d_comp_d 0 a₀, sub_self])
        refine ⟨Quotient.mk (cohomSuccSetoid (kerComplex r) 0)
          ⟨⟨p.1.1 - A.d 0 a₀, hrk⟩, hdk⟩, ?_⟩
        apply Quotient.sound
        refine ⟨-a₀, Prod.ext ?_ ?_⟩
        · show A.d 0 (-a₀) = (p.1.1 - A.d 0 a₀) - p.1.1
          rw [map_neg, sub_sub_cancel_left]
        · show r.f 0 (-a₀) = 0 - p.1.2
          rw [map_neg, ha₀, zero_sub]
    | succ m =>
      constructor
      · intro x y hxy
        induction x using Quotient.ind with | _ k₁ =>
        induction y using Quotient.ind with | _ k₂ =>
        rcases Quotient.exact hxy with ⟨w, hw⟩
        have hfst : A.d (m + 1) w.1 = k₁.1.1 - k₂.1.1 := congrArg Prod.fst hw
        have hsnd : r.f (m + 1) w.1 - B.d m w.2 = 0 := by
          have h : r.f (m + 1) w.1 - B.d m w.2 = 0 - 0 := congrArg Prod.snd hw
          rw [sub_self] at h
          exact h
        rcases hsurj m w.2 with ⟨u, hu⟩
        have hru : r.f (m + 1) (w.1 - A.d m u) = 0 := by
          rw [map_sub, ← r.comm m u, hu, hsnd]
        apply Quotient.sound
        refine ⟨⟨w.1 - A.d m u, hru⟩, Subtype.ext ?_⟩
        show A.d (m + 1) (w.1 - A.d m u) = k₁.1.1 - k₂.1.1
        rw [map_sub, hfst, A.d_comp_d m u, sub_zero]
      · intro z
        induction z using Quotient.ind with | _ p =>
        rcases hsurj (m + 1) p.1.2 with ⟨u, hu⟩
        have hp1 : A.d (m + 2) p.1.1 = 0 := congrArg Prod.fst p.2
        have hp2 : r.f (m + 2) p.1.1 - B.d (m + 1) p.1.2 = 0 := congrArg Prod.snd p.2
        have hrk : r.f (m + 2) (p.1.1 - A.d (m + 1) u) = 0 := by
          rw [map_sub, ← r.comm (m + 1) u, hu, hp2]
        have hdk : (kerComplex r).d (m + 2) ⟨p.1.1 - A.d (m + 1) u, hrk⟩ = 0 :=
          Subtype.ext (by
            show A.d (m + 2) (p.1.1 - A.d (m + 1) u) = 0
            rw [map_sub, hp1, A.d_comp_d (m + 1) u, sub_self])
        refine ⟨Quotient.mk (cohomSuccSetoid (kerComplex r) (m + 1))
          ⟨⟨p.1.1 - A.d (m + 1) u, hrk⟩, hdk⟩, ?_⟩
        apply Quotient.sound
        refine ⟨(-u, 0), Prod.ext ?_ ?_⟩
        · show A.d (m + 1) (-u) = (p.1.1 - A.d (m + 1) u) - p.1.1
          rw [map_neg, sub_sub_cancel_left]
        · show r.f (m + 1) (-u) - B.d m 0 = 0 - p.1.2
          rw [map_neg, hu, map_zero, sub_zero, zero_sub]

/-! ### Part 3: Torsion Preservation, Boundary Criterion, and Mayer-Vietoris Shift -/

lemma part3_torsion :
    (∀ (A B : NonnegComplex) (r : CochainMap A B)
      (_hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (m : ℕ),
      (∀ k : ℕ, m ≤ k → IsTorsion (cohomSucc A k)) →
      (∀ k : ℕ, m ≤ k → IsTorsion (cohomSucc B k)) →
      (∀ k : ℕ, m + 1 ≤ k → IsTorsion (cohomSucc (kerComplex r) k))) ∧
    (∀ (A B : NonnegComplex) (r : CochainMap A B)
      (_hsurj : ∀ n : ℕ, Function.Surjective (r.f n)),
      IsTorsion (cohomSucc A 0) →
      (IsTorsion (cohomSucc (kerComplex r) 0) ↔
        ∀ y : (cohom0 B).carrier, ∃ d : PosNat, ∃ x : (cohom0 A).carrier,
          cohomMap0 r x = d.1 • y)) ∧
    (∀ (A B : NonnegComplex) (r : CochainMap A B)
      (_hsurj : ∀ n : ℕ, Function.Surjective (r.f n)) (m : ℕ),
      IsTorsion (cohomSucc A (m + 1)) →
      (IsTorsion (cohomSucc (kerComplex r) (m + 1)) ↔
        ∀ y : (cohomSucc B m).carrier, ∃ d : PosNat, ∃ x : (cohomSucc A m).carrier,
          cohomMapSucc r m x = d.1 • y)) ∧
    (∀ (C M D₁ D₂ : AbGroup)
      (f : C.carrier →+ M.carrier) (g : M.carrier →+ (ProdAb D₁ D₂).carrier),
      ExactAt f g → IsTorsion C → IsTorsion D₁ → IsTorsion D₂ → IsTorsion M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A B r hsurj m hA hB k hk
    cases k with
    | zero => omega
    | succ k' =>
      have hk' : m ≤ k' := by omega
      exact torsion_of_exact (connHomSucc r hsurj k') (cohomMapSucc (kerIncl r) (k' + 1))
        (exact_connSucc_kerSucc r hsurj k') (hB k' hk') (hA (k' + 1) (by omega))
  · intro A B r hsurj hA
    constructor
    · intro hK y
      rcases hK (connHom0 r hsurj y) with ⟨d, hd⟩
      have hdy : connHom0 r hsurj (d.1 • y) = 0 := by rw [map_nsmul, hd]
      rcases (exact_r0_conn0 r hsurj (d.1 • y)).mp hdy with ⟨x, hx⟩
      exact ⟨d, x, hx⟩
    · intro hcok z
      rcases hA (cohomMapSucc (kerIncl r) 0 z) with ⟨n, hn⟩
      have hnz : cohomMapSucc (kerIncl r) 0 (n.1 • z) = 0 := by rw [map_nsmul, hn]
      rcases (exact_conn0_ker1 r hsurj (n.1 • z)).mp hnz with ⟨y, hy⟩
      rcases hcok y with ⟨d, x, hx⟩
      refine ⟨⟨d.1 * n.1, Nat.mul_pos d.2 n.2⟩, ?_⟩
      dsimp only
      rw [Nat.mul_comm, mul_nsmul, ← hy, ← map_nsmul, ← hx]
      exact (exact_r0_conn0 r hsurj (cohomMap0 r x)).mpr ⟨x, rfl⟩
  · intro A B r hsurj m hA
    constructor
    · intro hK y
      rcases hK (connHomSucc r hsurj m y) with ⟨d, hd⟩
      have hdy : connHomSucc r hsurj m (d.1 • y) = 0 := by rw [map_nsmul, hd]
      rcases (exact_rSucc_connSucc r hsurj m (d.1 • y)).mp hdy with ⟨x, hx⟩
      exact ⟨d, x, hx⟩
    · intro hcok z
      rcases hA (cohomMapSucc (kerIncl r) (m + 1) z) with ⟨n, hn⟩
      have hnz : cohomMapSucc (kerIncl r) (m + 1) (n.1 • z) = 0 := by rw [map_nsmul, hn]
      rcases (exact_connSucc_kerSucc r hsurj m (n.1 • z)).mp hnz with ⟨y, hy⟩
      rcases hcok y with ⟨d, x, hx⟩
      refine ⟨⟨d.1 * n.1, Nat.mul_pos d.2 n.2⟩, ?_⟩
      dsimp only
      rw [Nat.mul_comm, mul_nsmul, ← hy, ← map_nsmul, ← hx]
      exact (exact_rSucc_connSucc r hsurj m (cohomMapSucc r m x)).mpr ⟨x, rfl⟩
  · intro C M D₁ D₂ f g hex hC hD₁ hD₂
    have hProd : IsTorsion (ProdAb D₁ D₂) := by
      intro p
      rcases hD₁ p.1 with ⟨n₁, hn₁⟩
      rcases hD₂ p.2 with ⟨n₂, hn₂⟩
      refine ⟨⟨n₁.1 * n₂.1, Nat.mul_pos n₁.2 n₂.2⟩, ?_⟩
      have hnsmul : ∀ (k : ℕ) (q : (ProdAb D₁ D₂).carrier), k • q = (k • q.1, k • q.2) := by
        intro k q
        induction k with
        | zero =>
          rw [zero_nsmul, zero_nsmul, zero_nsmul]
          rfl
        | succ k ih =>
          rw [succ_nsmul, ih, succ_nsmul, succ_nsmul]
          rfl
      dsimp only
      rw [hnsmul]
      refine Prod.ext ?_ ?_
      · show (n₁.1 * n₂.1) • p.1 = 0
        rw [mul_nsmul, hn₁, nsmul_zero]
      · show (n₁.1 * n₂.1) • p.2 = 0
        rw [Nat.mul_comm, mul_nsmul, hn₂, nsmul_zero]
    exact torsion_of_exact f g hex hC hProd

/-! ### Part 4: Explicit Boundary Counterexample at Degree `m + 1` -/

private lemma counterexA_d_pos (m k : ℕ) (h : k = m) (x : ((counterexA m).obj k).carrier) :
    ((counterexA m).d k x).1 = x.1 := by
  dsimp only [counterexA]
  rw [dif_pos h]
  rfl

private lemma counterexA_d_neg (m k : ℕ) (h : k ≠ m) (x : ((counterexA m).obj k).carrier) :
    ((counterexA m).d k x).1 = 0 := by
  dsimp only [counterexA]
  rw [dif_neg h]
  rfl

private lemma counterexMap_f_pos (m k : ℕ) (h : k = m) (x : ((counterexA m).obj k).carrier) :
    ((counterexMap m).f k x).1 = x.1 := by
  dsimp only [counterexMap]
  rw [dif_pos h]
  rfl

private lemma counterexMap_f_neg (m k : ℕ) (h : k ≠ m) (x : ((counterexA m).obj k).carrier) :
    ((counterexMap m).f k x).1 = 0 := by
  dsimp only [counterexMap]
  rw [dif_neg h]
  rfl

lemma part4_counterexample (m : ℕ) :
    (∀ k : ℕ, Function.Surjective ((counterexMap m).f k)) ∧
    (∀ x : (cohom0 (counterexA m)).carrier, x = 0) ∧
    (∀ k : ℕ, ∀ x : (cohomSucc (counterexA m) k).carrier, x = 0) ∧
    (∀ k : ℕ, m ≤ k → ∀ x : (cohomSucc (counterexB m) k).carrier, x = 0) ∧
    ¬ IsTorsion (cohomSucc (kerComplex (counterexMap m)) m) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity of counterexMap m in every degree k
    intro k y
    by_cases h : k = m
    · refine ⟨⟨y.1, Or.inl (Or.inl h)⟩, Subtype.ext ?_⟩
      exact counterexMap_f_pos m k h ⟨y.1, Or.inl (Or.inl h)⟩
    · have hy0 : y = 0 := Subtype.ext (by
        rcases y.2 with h1 | h2
        · exact absurd h1 h
        · exact h2)
      refine ⟨0, ?_⟩
      rw [hy0, map_zero]
  · -- H⁰(counterexA m) = 0
    intro x
    by_cases h : 0 = m
    · have hd : ((counterexA m).d 0 x.1).1 = 0 := congrArg Subtype.val x.2
      rw [counterexA_d_pos m 0 h x.1] at hd
      exact Subtype.ext (Subtype.ext hd)
    · have hx0 : x.1.1 = 0 := by
        rcases x.1.2 with (h1 | h2) | h3
        · exact absurd h1 h
        · omega
        · exact h3
      exact Subtype.ext (Subtype.ext hx0)
  · -- H^{k+1}(counterexA m) = 0 for all k
    intro k x
    induction x using Quotient.ind with | _ a =>
    by_cases h1 : k + 1 = m
    · have hd : ((counterexA m).d (k + 1) a.1).1 = 0 := congrArg Subtype.val a.2
      rw [counterexA_d_pos m (k + 1) h1 a.1] at hd
      exact congrArg (Quotient.mk (cohomSuccSetoid (counterexA m) k)) (Subtype.ext (Subtype.ext hd))
    · by_cases h2 : k = m
      · apply Quotient.sound
        refine ⟨⟨a.1.1, Or.inl (Or.inl h2)⟩, Subtype.ext ?_⟩
        rw [counterexA_d_pos m k h2 ⟨a.1.1, Or.inl (Or.inl h2)⟩]
        show a.1.1 = a.1.1 - 0
        rw [sub_zero]
      · have ha0 : a.1.1 = 0 := by
          rcases a.1.2 with (ha1 | ha2) | ha3
          · exact absurd ha1 h1
          · exact absurd (by omega : k = m) h2
          · exact ha3
        exact congrArg (Quotient.mk (cohomSuccSetoid (counterexA m) k)) (Subtype.ext (Subtype.ext ha0))
  · -- H^{k+1}(counterexB m) = 0 for all k ≥ m
    intro k hk x
    induction x using Quotient.ind with | _ b =>
    have hb0 : b.1.1 = 0 := by
      rcases b.1.2 with h1 | h2
      · omega
      · exact h2
    exact congrArg (Quotient.mk (cohomSuccSetoid (counterexB m) k)) (Subtype.ext (Subtype.ext hb0))
  · -- H^{m+1}(Ker(counterexMap m)) is not torsion
    intro htors
    have hm1 : m + 1 ≠ m := by omega
    have hrm1 : (counterexMap m).f (m + 1) ⟨(1 : ℤ), Or.inl (Or.inr rfl)⟩ = 0 :=
      Subtype.ext (counterexMap_f_neg m (m + 1) hm1 _)
    have hdm1 : (kerComplex (counterexMap m)).d (m + 1)
        ⟨⟨(1 : ℤ), Or.inl (Or.inr rfl)⟩, hrm1⟩ = 0 :=
      Subtype.ext (Subtype.ext (counterexA_d_neg m (m + 1) hm1 _))
    let z : (cohomSucc (kerComplex (counterexMap m)) m).carrier :=
      Quotient.mk (cohomSuccSetoid (kerComplex (counterexMap m)) m)
        ⟨⟨⟨(1 : ℤ), Or.inl (Or.inr rfl)⟩, hrm1⟩, hdm1⟩
    rcases htors z with ⟨n, hn⟩
    have hnsmul_z : ∀ d : ℕ, d • z =
        Quotient.mk (cohomSuccSetoid (kerComplex (counterexMap m)) m)
          ⟨⟨⟨(d : ℤ), Or.inl (Or.inr rfl)⟩, Subtype.ext (counterexMap_f_neg m (m + 1) hm1 _)⟩,
            Subtype.ext (Subtype.ext (counterexA_d_neg m (m + 1) hm1 _))⟩ := by
      intro d
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [succ_nsmul, ih]
        apply congrArg (Quotient.mk (cohomSuccSetoid (kerComplex (counterexMap m)) m))
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        show (d : ℤ) + 1 = ((d + 1 : ℕ) : ℤ)
        rw [Int.natCast_succ]
    rw [hnsmul_z n.1] at hn
    change Quotient.mk (cohomSuccSetoid (kerComplex (counterexMap m)) m) _ =
      Quotient.mk (cohomSuccSetoid (kerComplex (counterexMap m)) m) 0 at hn
    rcases Quotient.exact hn with ⟨w, hw⟩
    have hw_zero : w.1.1 = 0 := by
      have hrm : ((counterexMap m).f m w.1).1 = 0 := congrArg Subtype.val w.2
      rw [counterexMap_f_pos m m rfl w.1] at hrm
      exact hrm
    have hdw : ((counterexA m).d m w.1).1 = (n.1 : ℤ) - 0 := congrArg (fun t => t.1.1) hw
    rw [counterexA_d_pos m m rfl w.1, hw_zero, sub_zero] at hdw
    have hpos : (0 : ℤ) < (n.1 : ℤ) := Int.natCast_pos.mpr n.2
    omega

end OMA.P_mo_401556

theorem OMA.solution : type_of% @OMA.S_mo_401556.main :=
  ⟨fun A B r hsurj => OMA.P_mo_401556.part1_les A B r hsurj,
   fun A B r hsurj => OMA.P_mo_401556.part2_shiftCone_qis A B r hsurj,
   OMA.P_mo_401556.part3_torsion,
   fun m => OMA.P_mo_401556.part4_counterexample m⟩
