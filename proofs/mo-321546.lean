import OMAStatements.S_mo_321546
import Mathlib
-- Credit: @pankajarm

namespace X187w1B
open OMA.S_mo_321546

theorem trans_eq (D : SeqDirSys) (i j : Nat) (h : i ≤ j) (x : D.obj i) (d : Nat)
    (e : i + d = j) : OMA.S_mo_321546.trans D i j h x = e ▸ iterStep D i d x := by
  have key : ∀ (d1 d2 : Nat) (hd : d1 = d2) (e1 : i + d1 = j) (e2 : i + d2 = j),
      (e1 ▸ iterStep D i d1 x : D.obj j) = e2 ▸ iterStep D i d2 x := by
    intro d1 d2 hd e1 e2; subst hd; rfl
  unfold OMA.S_mo_321546.trans
  exact key _ _ (by omega) _ _

theorem trans_iter (D : SeqDirSys) (i d : Nat) (h : i ≤ i + d) (x : D.obj i) :
    OMA.S_mo_321546.trans D i (i + d) h x = iterStep D i d x :=
  trans_eq D i (i + d) h x d rfl

theorem trans_self (D : SeqDirSys) (i : Nat) (h : i ≤ i) (x : D.obj i) :
    OMA.S_mo_321546.trans D i i h x = x :=
  trans_iter D i 0 h x

theorem trans_succ (D : SeqDirSys) (i j : Nat) (h : i ≤ j + 1) (h' : i ≤ j) (x : D.obj i) :
    OMA.S_mo_321546.trans D i (j + 1) h x = D.step j (OMA.S_mo_321546.trans D i j h' x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h'
  rw [trans_iter D i d h' x]
  exact trans_iter D i (d + 1) h x

theorem trans_trans (D : SeqDirSys) (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) (x : D.obj i) :
    OMA.S_mo_321546.trans D j k hjk (OMA.S_mo_321546.trans D i j hij x) =
      OMA.S_mo_321546.trans D i k (Nat.le_trans hij hjk) x := by
  induction k, hjk using Nat.le_induction with
  | base => exact trans_self D j _ _
  | succ k hk ih =>
    rw [trans_succ D j k _ hk, ih, trans_succ D i k _ (Nat.le_trans hij hk)]

theorem rel_mono (D : SeqDirSys) (a b : Sigma D.obj) (k k' : Nat) (ha : a.1 ≤ k) (hb : b.1 ≤ k)
    (hk : k ≤ k')
    (h : OMA.S_mo_321546.trans D a.1 k ha a.2 = OMA.S_mo_321546.trans D b.1 k hb b.2) :
    OMA.S_mo_321546.trans D a.1 k' (Nat.le_trans ha hk) a.2 =
      OMA.S_mo_321546.trans D b.1 k' (Nat.le_trans hb hk) b.2 := by
  rw [← trans_trans D a.1 k k' ha hk, h, trans_trans]

theorem rel_equiv (D : SeqDirSys) : Equivalence (ColimRel D) where
  refl a := ⟨a.1, Nat.le_refl _, Nat.le_refl _, rfl⟩
  symm := fun ⟨k, ha, hb, h⟩ => ⟨k, hb, ha, h.symm⟩
  trans := by
    intro a b c ⟨k1, ha, hb, h1⟩ ⟨k2, hb', hc, h2⟩
    refine ⟨max k1 k2, Nat.le_trans ha (Nat.le_max_left _ _),
      Nat.le_trans hc (Nat.le_max_right _ _), ?_⟩
    rw [rel_mono D a b k1 _ ha hb (Nat.le_max_left _ _) h1]
    exact rel_mono D b c k2 _ hb' hc (Nat.le_max_right _ _) h2

theorem colim_exact (D : SeqDirSys) (a b : Sigma D.obj)
    (h : Quot.mk (ColimRel D) a = Quot.mk (ColimRel D) b) : ColimRel D a b :=
  (Equivalence.eqvGen_iff (rel_equiv D)).1 (Quot.eqvGen_exact h)

theorem phi_mono (φ : CofinalSeq) (j k : Nat) (h : j ≤ k) : φ.fn j ≤ φ.fn k := by
  induction k, h using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ k _ ih => exact Nat.le_trans ih (φ.mono k)

theorem trans_sub (D : SeqDirSys) (φ : CofinalSeq) (j k : Nat) (h : j ≤ k)
    (x : (subDirSys D φ).obj j) :
    OMA.S_mo_321546.trans (subDirSys D φ) j k h x =
      OMA.S_mo_321546.trans D (φ.fn j) (φ.fn k) (phi_mono φ j k h) x := by
  induction k, h using Nat.le_induction with
  | base => exact (trans_self _ _ _ x).trans (trans_self D _ _ x).symm
  | succ k hk ih =>
    rw [trans_succ _ j k _ hk, ih]
    exact trans_trans D _ _ _ _ (φ.mono k) x

theorem part2b (D : SeqDirSys) (φ : CofinalSeq) :
    ∃ (toColim : Colim (subDirSys D φ) → Colim D)
          (fromColim : Colim D → Colim (subDirSys D φ)),
          (∀ j x, toColim (colimIn (subDirSys D φ) j x) = colimIn D (φ.fn j) x) ∧
          (∀ y, toColim (fromColim y) = y) ∧
          (∀ x, fromColim (toColim x) = x) := by
  let c := φ.cofinalIdx
  let toC : Colim (subDirSys D φ) → Colim D :=
    Quot.lift (fun a => colimIn D (φ.fn a.1) a.2) (by
      intro a b ⟨k, ha, hb, h⟩
      apply Quot.sound
      refine ⟨φ.fn k, phi_mono φ _ _ ha, phi_mono φ _ _ hb, ?_⟩
      rw [trans_sub, trans_sub] at h
      exact h)
  let fromC : Colim D → Colim (subDirSys D φ) :=
    Quot.lift (fun a => colimIn (subDirSys D φ) (c a.1)
        (OMA.S_mo_321546.trans D a.1 (φ.fn (c a.1)) (φ.cofinal_le a.1) a.2)) (by
      intro a b ⟨k, ha, hb, h⟩
      apply Quot.sound
      let j := max (max (c a.1) (c b.1)) (c k)
      have h1 : c a.1 ≤ j := by omega
      have h2 : c b.1 ≤ j := by omega
      have h3 : c k ≤ j := by omega
      have hk : k ≤ φ.fn j := Nat.le_trans (φ.cofinal_le k) (phi_mono φ _ _ h3)
      refine ⟨j, h1, h2, ?_⟩
      show OMA.S_mo_321546.trans (subDirSys D φ) (c a.1) j h1 _ =
        OMA.S_mo_321546.trans (subDirSys D φ) (c b.1) j h2 _
      rw [trans_sub, trans_sub, trans_trans, trans_trans]
      rw [← trans_trans D a.1 k (φ.fn j) ha hk, h, trans_trans])
  refine ⟨toC, fromC, fun j x => rfl, ?_, ?_⟩
  · intro y
    induction y using Quot.ind with
    | mk a =>
      apply Quot.sound
      refine ⟨φ.fn (c a.1), Nat.le_refl _, φ.cofinal_le a.1, ?_⟩
      exact trans_self D _ _ _
  · intro x
    induction x using Quot.ind with
    | mk a =>
      apply Quot.sound
      let k := max a.1 (c (φ.fn a.1))
      refine ⟨k, Nat.le_max_right _ _, Nat.le_max_left _ _, ?_⟩
      show OMA.S_mo_321546.trans (subDirSys D φ) _ k _ _ =
        OMA.S_mo_321546.trans (subDirSys D φ) a.1 k _ a.2
      rw [trans_sub, trans_sub, trans_trans]

/-! group lemmas -/

theorem inv_inv' {G : Type} (gG : Grp G) (g : G) : gG.inv (gG.inv g) = g := by
  calc gG.inv (gG.inv g) = gG.mul (gG.inv (gG.inv g)) gG.one := (gG.mul_one _).symm
    _ = gG.mul (gG.inv (gG.inv g)) (gG.mul (gG.inv g) g) := by rw [gG.inv_mul]
    _ = gG.mul (gG.mul (gG.inv (gG.inv g)) (gG.inv g)) g := (gG.mul_assoc _ _ _).symm
    _ = g := by rw [gG.inv_mul, gG.one_mul]

theorem mem_mono {G : Type} {gG : Grp G} (S : NormalDescSystem gG) (i k : Nat) (h : i ≤ k)
    (g : G) (hm : S.mem k g) : S.mem i g := by
  induction k, h using Nat.le_induction with
  | base => exact hm
  | succ k _ ih => exact ih (S.desc k hm)

theorem part1 (G M : Type) (gG : Grp G) (mM : GMod gG M) (S : NormalDescSystem gG) :
      IsGSubmod mM (IsSmooth mM S) ∧
      (∀ (N : Type) (mN : GMod gG N) (φ : GModHom mN mM),
        (∀ n : N, IsSmooth mN S n) → ∀ n : N, IsSmooth mM S (φ.toFun n)) ∧
      (∀ (A B C : Type) (mA : GMod gG A) (mB : GMod gG B) (mC : GMod gG C)
          (f : GModHom mA mB) (g : GModHom mB mC),
        (∀ a₁ a₂, f.toFun a₁ = f.toFun a₂ → a₁ = a₂) →
        (∀ b, g.toFun b = mC.ab.zero ↔ ∃ a, f.toFun a = b) →
        (∀ a, IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a)) ∧
        (∀ b, IsSmooth mB S b →
          (g.toFun b = mC.ab.zero ↔ ∃ a, IsSmooth mA S a ∧ f.toFun a = b))) := by
  refine ⟨⟨⟨0, fun h _ => mM.act_zero h⟩, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro x y ⟨i, hx⟩ ⟨j, hy⟩
    refine ⟨i + j, fun h hm => ?_⟩
    rw [mM.act_add, hx h (mem_mono S i _ (by omega) h hm), hy h (mem_mono S j _ (by omega) h hm)]
  · rintro x ⟨i, hx⟩
    exact ⟨i, fun h hm => by rw [mM.act_neg, hx h hm]⟩
  · rintro g x ⟨i, hx⟩
    refine ⟨i, fun h hm => ?_⟩
    have hm' := S.normal i (gG.inv g) hm
    rw [inv_inv'] at hm'
    have e : gG.mul h g = gG.mul g (gG.mul (gG.mul (gG.inv g) h) g) := by
      rw [← gG.mul_assoc, ← gG.mul_assoc, gG.mul_inv, gG.one_mul]
    rw [← mM.act_mul, e, mM.act_mul, hx _ hm']
  · intro N mN φ hN n
    obtain ⟨i, hi⟩ := hN n
    exact ⟨i, fun h hm => by rw [← φ.map_act, hi h hm]⟩
  · intro A B C mA mB mC f g hinj hex
    have hiff : ∀ a, IsSmooth mA S a ↔ IsSmooth mB S (f.toFun a) := by
      intro a
      constructor
      · rintro ⟨i, hi⟩
        exact ⟨i, fun h hm => by rw [← f.map_act, hi h hm]⟩
      · rintro ⟨i, hi⟩
        exact ⟨i, fun h hm => hinj _ _ (by rw [f.map_act, hi h hm])⟩
    refine ⟨hiff, fun b hb => ⟨fun hg => ?_, fun ⟨a, _, ha⟩ => (hex b).2 ⟨a, ha⟩⟩⟩
    obtain ⟨a, rfl⟩ := (hex b).1 hg
    exact ⟨a, (hiff a).2 hb, rfl⟩

theorem part2a (G M : Type) (gG : Grp G) (mM : GMod gG M) (S T : NormalDescSystem gG)
    (h : CofinalSystems S T) (m : M) : IsSmooth mM S m ↔ IsSmooth mM T m := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := h.1 i
    exact ⟨j, fun g hg => hi g (hj g hg)⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := h.2 j
    exact ⟨i, fun g hg => hj g (hi g hg)⟩

/-! mulP system -/

theorem iterFn_comm {X : Type} (f : X → X) (n : Nat) (x : X) :
    iterFn f n (f x) = f (iterFn f n x) := by
  induction n with
  | zero => rfl
  | succ n ih => show f (iterFn f n (f x)) = f (f (iterFn f n x)); rw [ih]

theorem iterFn_inj {X : Type} (f : X → X) (hf : ∀ a b, f a = f b → a = b) (n : Nat) (a b : X)
    (h : iterFn f n a = iterFn f n b) : a = b := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (hf _ _ h)

theorem trans_mulP {M : Type} (ab : AbGrp M) (p : Nat) (i j : Nat) (h : i ≤ j) (x : M) :
    OMA.S_mo_321546.trans (mulPDirSys ab p) i j h x = iterFn (nsmul ab p) (j - i) x := by
  induction j, h using Nat.le_induction with
  | base => exact (trans_self (mulPDirSys ab p) i _ x).trans (by rw [Nat.sub_self]; rfl)
  | succ j hj ih =>
    refine (trans_succ (mulPDirSys ab p) i j _ hj x).trans ?_
    rw [ih, Nat.succ_sub hj]
    rfl

theorem mk_eq_iff {M : Type} (ab : AbGrp M) (p : Nat) (i j : Nat) (a b : M) :
    colimIn (mulPDirSys ab p) i a = colimIn (mulPDirSys ab p) j b ↔
      ∃ k, i ≤ k ∧ j ≤ k ∧ iterFn (nsmul ab p) (k - i) a = iterFn (nsmul ab p) (k - j) b := by
  constructor
  · intro h
    obtain ⟨k, hi, hj, e⟩ := colim_exact _ _ _ h
    exact ⟨k, hi, hj, (trans_mulP ab p _ _ hi a).symm.trans (e.trans (trans_mulP ab p _ _ hj b))⟩
  · rintro ⟨k, hi, hj, e⟩
    apply Quot.sound
    refine ⟨k, hi, hj, ?_⟩
    show OMA.S_mo_321546.trans (mulPDirSys ab p) i k hi a =
      OMA.S_mo_321546.trans (mulPDirSys ab p) j k hj b
    rw [trans_mulP, trans_mulP]
    exact e

theorem nsmul_zero' {M : Type} (ab : AbGrp M) (p : Nat) : nsmul ab p ab.zero = ab.zero :=
  (mulPDirSys ab p).step_zero 0

theorem iter_zero {M : Type} (ab : AbGrp M) (p n : Nat) :
    iterFn (nsmul ab p) n ab.zero = ab.zero := by
  induction n with
  | zero => rfl
  | succ n ih => show nsmul ab p _ = _; rw [ih, nsmul_zero']

theorem torsion_triv (M : Type) (ab : AbGrp M) (p : Nat) (hp : ∀ m : M, nsmul ab p m = ab.zero) :
    ∀ x y : Colim (mulPDirSys ab p), x = y := by
  have key : ∀ x : Colim (mulPDirSys ab p), x = colimIn (mulPDirSys ab p) 0 ab.zero := by
    intro x
    induction x using Quot.ind with
    | mk a =>
      obtain ⟨i, m⟩ := a
      refine (mk_eq_iff ab p i 0 m ab.zero).2 ⟨i + 1, by omega, by omega, ?_⟩
      rw [iter_zero, show i + 1 - i = 1 by omega]
      exact hp m
  intro x y
  rw [key x, key y]

theorem tf_part (M : Type) (ab : AbGrp M) (p : Nat)
    (hinj : ∀ m₁ m₂ : M, nsmul ab p m₁ = nsmul ab p m₂ → m₁ = m₂) :
        (∀ m₁ m₂ : M, colimIn (mulPDirSys ab p) 0 m₁ = colimIn (mulPDirSys ab p) 0 m₂ →
          m₁ = m₂) ∧
        (∃ mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p),
          (∀ i m, mulP (colimIn (mulPDirSys ab p) i m) =
            colimIn (mulPDirSys ab p) i (nsmul ab p m)) ∧
          (∀ z₁ z₂, mulP z₁ = mulP z₂ → z₁ = z₂) ∧
          (∀ z, ∃ w, mulP w = z) ∧
          (∀ z, ∃ (k : Nat) (m : M), iterFn mulP k z = colimIn (mulPDirSys ab p) 0 m)) := by
  refine ⟨fun m₁ m₂ h => ?_, ?_⟩
  · obtain ⟨k, _, _, e⟩ := (mk_eq_iff ab p 0 0 m₁ m₂).1 h
    exact iterFn_inj _ hinj _ _ _ e
  let mulP : Colim (mulPDirSys ab p) → Colim (mulPDirSys ab p) :=
    Quot.lift (fun a => colimIn (mulPDirSys ab p) a.1 (nsmul ab p a.2)) (by
      intro a b h
      obtain ⟨k, ha, hb, e⟩ := h
      refine (mk_eq_iff ab p _ _ _ _).2 ⟨k, ha, hb, ?_⟩
      have e' : iterFn (nsmul ab p) (k - a.1) a.2 = iterFn (nsmul ab p) (k - b.1) b.2 :=
        (trans_mulP ab p _ _ ha a.2).symm.trans (e.trans (trans_mulP ab p _ _ hb b.2))
      exact (iterFn_comm _ _ _).trans ((congrArg (nsmul ab p) e').trans (iterFn_comm _ _ _).symm))
  have hmk : ∀ i m, mulP (colimIn (mulPDirSys ab p) i m) =
      colimIn (mulPDirSys ab p) i (nsmul ab p m) := fun _ _ => rfl
  refine ⟨mulP, hmk, ?_, ?_, ?_⟩
  · intro z₁ z₂
    induction z₁ using Quot.ind with
    | mk a =>
    induction z₂ using Quot.ind with
    | mk b =>
      intro h
      obtain ⟨k, ha, hb, e⟩ := (mk_eq_iff ab p _ _ _ _).1 h
      exact (mk_eq_iff ab p _ _ _ _).2 ⟨k, ha, hb,
        hinj _ _ ((iterFn_comm _ _ _).symm.trans (e.trans (iterFn_comm _ _ _)))⟩
  · intro z
    induction z using Quot.ind with
    | mk a =>
      refine ⟨colimIn (mulPDirSys ab p) (a.1 + 1) a.2, ?_⟩
      refine (hmk _ _).trans ?_
      refine (mk_eq_iff ab p _ _ _ _).2 ⟨a.1 + 1, by omega, by omega, ?_⟩
      rw [Nat.sub_self, show a.1 + 1 - a.1 = 1 by omega]
      rfl
  · intro z
    induction z using Quot.ind with
    | mk a =>
      obtain ⟨i, m⟩ := a
      have hit : ∀ n, iterFn mulP n (colimIn (mulPDirSys ab p) i m) =
          colimIn (mulPDirSys ab p) i (iterFn (nsmul ab p) n m) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => show mulP _ = _; rw [ih]; rfl
      refine ⟨i, m, ?_⟩
      show iterFn mulP i (colimIn (mulPDirSys ab p) i m) = _
      rw [hit]
      refine (mk_eq_iff ab p _ _ _ _).2 ⟨i, by omega, by omega, ?_⟩
      rw [Nat.sub_self, Nat.sub_zero]
      rfl

theorem part3a (M : Type) (ab : AbGrp M) (p : Nat) (f : SubgroupZHom ab) :
    (resZHom ab p f).toFun 1 = nsmul ab p (f.toFun 1) := by
  show f.toFun ((p : Int) * 1) = _
  rw [Int.mul_one]
  induction p with
  | zero =>
    show f.toFun 0 = ab.zero
    have h := f.map_add 0 0
    simp only [Int.add_zero] at h
    have h2 : ab.add (f.toFun 0) (ab.neg (f.toFun 0)) =
        ab.add (ab.add (f.toFun 0) (f.toFun 0)) (ab.neg (f.toFun 0)) := by rw [← h]
    rw [ab.add_neg, ab.add_assoc, ab.add_neg, ab.add_comm, ab.zero_add] at h2
    exact h2.symm
  | succ k ih =>
    show f.toFun ((k : Int) + 1) = ab.add (nsmul ab k (f.toFun 1)) (f.toFun 1)
    rw [f.map_add, ih]

theorem nsmul_int (n : Nat) (m : Int) : nsmul intAb n m = (n : Int) * m := by
  induction n with
  | zero => show (0 : Int) = _; simp
  | succ n ih =>
    show Int.add (nsmul intAb n m) m = _
    rw [ih]; push_cast; show (n : Int) * m + m = _; ring

theorem nsmul_fin (p : Nat) (hp : 0 < p) (n : Nat) (m : Fin p) :
    (nsmul (finModAb p hp) n m).val = (n * m.val) % p := by
  induction n with
  | zero => show 0 = _; simp
  | succ n ih =>
    show ((nsmul (finModAb p hp) n m).val + m.val) % p = _
    rw [ih, Nat.mod_add_mod, Nat.succ_mul]

theorem part4 (p : Nat) (hp : 2 ≤ p) :
      (∀ a b : Int, colimIn (mulPDirSys intAb p) 0 a = colimIn (mulPDirSys intAb p) 0 b → a = b) ∧
      (colimIn (mulPDirSys intAb p) 0 (1 : Int) ≠ colimIn (mulPDirSys intAb p) 0 (0 : Int)) ∧
      (∀ x y : Colim (mulPDirSys (finModAb p (by omega)) p), x = y) := by
  have hinj : ∀ a b : Int, nsmul intAb p a = nsmul intAb p b → a = b := by
    intro a b h
    rw [nsmul_int, nsmul_int] at h
    have : (p : Int) ≠ 0 := by omega
    exact Int.eq_of_mul_eq_mul_left this h
  have h1 := (tf_part Int intAb p hinj).1
  refine ⟨h1, fun h => absurd (h1 _ _ h) (by decide), ?_⟩
  apply torsion_triv
  intro m
  apply Fin.ext
  rw [nsmul_fin]
  show p * m.val % p = 0
  exact Nat.mul_mod_right _ _

end X187w1B

theorem OMA.solution : type_of% @OMA.S_mo_321546.main :=
  ⟨fun G M gG mM S => X187w1B.part1 G M gG mM S,
   ⟨fun G M gG mM S T h m => X187w1B.part2a G M gG mM S T h m, X187w1B.part2b⟩,
   ⟨X187w1B.part3a, X187w1B.torsion_triv, X187w1B.tf_part⟩,
   X187w1B.part4⟩
