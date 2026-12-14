import OMAStatements.S_oeis_a058129

-- Reduction oeis-a058129.R1 of A058129: Number of nonisomorphic monoids (semigroups with identity) of order n.
-- Credit: @Ethant35
-- For order n write L for the number of labeled monoids. Burnside counts
-- n! times the isomorphism classes as L plus the marked symmetries. The
-- same argument applies to semigroups, including after adjoining a unit.
-- The part of the symmetry count excluded from H2 is at most L/n. All
-- estimates used to discard these permutations are unconditional.
-- Koubek and Rödl, Comment. Math. Univ. Carol. 26 (1985), Theorem 2
-- https://dml.cz/handle/10338.dmlcz/106370

namespace OMA.R_oeis_a058129_R1
open OMA.S_oeis_a058129 Asymptotics Filter Equiv

/-- Burnside with the identity term separated off. The error counts marked
tables, marking one nonidentity automorphism at a time. -/
lemma marked_count (n : ℕ) (P : (Fin n → Fin n → Fin n) → Prop)
    (hP : ∀ f g, Iso f g → P f → P g) :
    Nat.card (Quot (fun f g : {f // P f} => Iso f.1 g.1)) * n.factorial =
      Nat.card {f // P f} +
      Nat.card {z : Perm (Fin n) × (Fin n → Fin n → Fin n) //
        P z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)} := by
  classical
  let G := Perm (Fin n)
  let X := {f // P f}
  let act : G → X → X := fun p f =>
    ⟨fun x y => p (f.1 (p.symm x) (p.symm y)),
      hP _ _ ⟨p, fun x y => by simp⟩ f.2⟩
  let : MulAction G X := {
    smul := act
    one_smul := by intro f; apply Subtype.ext; rfl
    mul_smul := by intro p q f; apply Subtype.ext; rfl }
  have he (p : Perm (Fin n)) (f g : X) : p • f = g ↔
      ∀ x y, p (f.1 x y) = g.1 (p x) (p y) := by
    change act p f = g ↔ _
    constructor
    · rintro rfl x y
      simp [act]
    · intro h
      apply Subtype.ext
      funext x y
      simpa [act] using h (p.symm x) (p.symm y)
  have hr : (fun f g : X => Iso f.1 g.1) = (MulAction.orbitRel G X).r := by
    funext f g
    apply propext
    refine Iff.trans ?_ (@Setoid.comm X (MulAction.orbitRel G X) g f)
    change (∃ p : G, _) ↔ (∃ p : G, p • f = g)
    exact exists_congr fun p => (he p f g).symm
  let Y := {z : G × (Fin n → Fin n → Fin n) //
    P z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)}
  let pack : X ⊕ Y → {a : G × X // a.1 • a.2 = a.2} :=
    Sum.elim (fun f => ⟨(1, f), one_smul G f⟩)
      (fun z => ⟨(z.1.1, ⟨z.1.2, z.2.1⟩), (he _ _ _).2 z.2.2.2⟩)
  have hp : Function.Bijective pack := by
    constructor
    · rintro (f|⟨⟨p,f⟩,hf,hp,hf'⟩) (g|⟨⟨q,g⟩,hg,hq,hg'⟩) h
      · exact congrArg Sum.inl (congrArg (fun a => a.val.2) h)
      · exact (hq (congrArg (fun a => a.val.1) h).symm).elim
      · exact (hp (congrArg (fun a => a.val.1) h)).elim
      · exact congrArg Sum.inr (Subtype.ext (congrArg (fun a => (a.val.1, a.val.2.val)) h))
    · rintro ⟨⟨p,f⟩, h⟩
      by_cases hp : p = 1
      · subst p
        exact ⟨Sum.inl f, rfl⟩
      · exact ⟨Sum.inr ⟨(p, f.1), f.2, hp, (he p f f).1 h⟩, rfl⟩
  have hb := Nat.card_congr (((Equiv.ofBijective pack hp).trans
    (Equiv.subtypeProdEquivSigmaSubtype (fun (p : G) (f : X) => p • f = f))).trans
    (MulAction.sigmaFixedByEquivOrbitsProdGroup G X))
  have hg : Nat.card G = n.factorial := by
    simp [G, Nat.card_eq_fintype_card, Fintype.card_perm]
  rw [Nat.card_sum, Nat.card_prod, hg] at hb
  rw [hr]
  exact hb.symm

lemma semigroup_iso {n : ℕ} (f g : Fin n → Fin n → Fin n)
    (h : Iso f g) (hf : IsSemigroupTable f) : IsSemigroupTable g := by
  obtain ⟨p,hp⟩ := h
  intro a b c
  obtain ⟨x,rfl⟩ := p.surjective a
  obtain ⟨y,rfl⟩ := p.surjective b
  obtain ⟨z,rfl⟩ := p.surjective c
  rw [← hp, ← hp, ← hp, ← hp, hf]

lemma monoid_iso {n : ℕ} (f g : Fin n → Fin n → Fin n)
    (h : Iso f g) (hf : IsMonoidTable f) : IsMonoidTable g := by
  refine ⟨semigroup_iso f g h hf.1, ?_⟩
  obtain ⟨p,hp⟩ := h
  obtain ⟨e,he⟩ := hf.2
  refine ⟨p e, fun a => ?_⟩
  obtain ⟨x,rfl⟩ := p.surjective a
  rw [← hp, ← hp, (he x).1, (he x).2]
  exact ⟨rfl,rfl⟩

/-- Adjoin a new identity at a specified label. Both the original table and
a marked automorphism can be read back by deleting that label. -/
lemma extension_bounds (n : ℕ) :
    (n + 1) * Nat.card {f : Fin n → Fin n → Fin n // IsSemigroupTable f} ≤
        labeledMonoids (n+1) ∧
    (n + 1) * Nat.card {z : Perm (Fin n) × (Fin n → Fin n → Fin n) //
        IsSemigroupTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)} ≤
      Nat.card {z : Perm (Fin (n+1)) × (Fin (n+1) → Fin (n+1) → Fin (n+1)) //
        IsMonoidTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)} := by
  classical
  let T := Fin n → Fin n → Fin n
  let op : T → Option (Fin n) → Option (Fin n) → Option (Fin n) :=
    fun f a b => match a, b with
      | none, c => c
      | some x, none => some x
      | some x, some y => some (f x y)
  let E := fun e : Fin (n+1) => (finSuccEquiv' e).symm
  let F := fun (e : Fin (n+1)) (f : T) (x y : Fin (n+1)) =>
    E e (op f ((E e).symm x) ((E e).symm y))
  have he (e : Fin (n+1)) : E e none = e := finSuccEquiv'_symm_none e
  have hf (e : Fin (n+1)) (f : T) (x y : Option (Fin n)) :
      F e f (E e x) (E e y) = E e (op f x y) := by simp [F]
  have hu (e : Fin (n+1)) (f : T) (x : Fin (n+1)) :
      F e f e x = x ∧ F e f x e = x := by
    obtain ⟨a,rfl⟩ := (E e).surjective x
    have l := hf e f none a
    have r := hf e f a none
    rw [he] at l r
    rw [l,r]
    cases a <;> exact ⟨rfl,rfl⟩
  have hm (e : Fin (n+1)) (f : T) (h : IsSemigroupTable f) : IsMonoidTable (F e f) := by
    refine ⟨?_, e, hu e f⟩
    intro a b c
    obtain ⟨x,rfl⟩ := (E e).surjective a
    obtain ⟨y,rfl⟩ := (E e).surjective b
    obtain ⟨z,rfl⟩ := (E e).surjective c
    simp only [hf]
    cases x <;> cases y <;> cases z <;> simp [op,h _ _ _]
  have hinj {e d : Fin (n+1)} {f g : T} (h : F e f = F d g) : e = d ∧ f = g := by
    have hed : e = d := (hu d g e).2.symm.trans (by rw [← h, (hu e f d).1])
    subst d
    refine ⟨rfl, ?_⟩
    funext x y
    have hv := congrFun (congrFun h (E e (some x))) (E e (some y))
    rw [hf,hf] at hv
    exact Option.some.inj ((E e).injective hv)
  constructor
  · let ext : Fin (n+1) × {f : T // IsSemigroupTable f} →
        {g : Fin (n+1) → Fin (n+1) → Fin (n+1) // IsMonoidTable g} :=
      fun a => ⟨F a.1 a.2.1, hm _ _ a.2.2⟩
    have hin : Function.Injective ext := by
      rintro ⟨e,⟨f,hf⟩⟩ ⟨d,⟨g,hg⟩⟩ h
      obtain ⟨rfl,rfl⟩ := hinj (show F e f = F d g from congrArg Subtype.val h)
      rfl
    simpa only [Nat.card_prod, Nat.card_fin, labeledMonoids] using
      Nat.card_le_card_of_injective ext hin
  · let U := fun (e : Fin (n+1)) (p : Perm (Fin n)) =>
      (E e).symm.trans ((Equiv.optionCongr p).trans (E e))
    have hU e p x : U e p (E e x) = E e (Equiv.optionCongr p x) := by simp [U]
    have uinj (e : Fin (n+1)) {p q : Perm (Fin n)} (h : U e p = U e q) : p = q := by
      apply Equiv.ext; intro x
      have hx := DFunLike.congr_fun h (E e (some x))
      rw [hU,hU] at hx
      exact Option.some.inj ((E e).injective hx)
    have une (e : Fin (n+1)) {p : Perm (Fin n)} (hp : p ≠ 1) : U e p ≠ 1 := by
      intro h
      apply hp
      apply uinj e
      rw [h]
      ext a
      obtain ⟨x,rfl⟩ := (E e).surjective a
      rw [hU]
      cases x <;> rfl
    have uauto (e : Fin (n+1)) (p : Perm (Fin n)) (f : T)
        (h : ∀ x y, p (f x y) = f (p x) (p y)) :
        ∀ a b, U e p (F e f a b) = F e f (U e p a) (U e p b) := by
      intro a b
      obtain ⟨x,rfl⟩ := (E e).surjective a
      obtain ⟨y,rfl⟩ := (E e).surjective b
      rw [hf,hU,hU,hU,hf]
      cases x <;> cases y <;> simp [op,h]
    let ext : Fin (n+1) × {z : Perm (Fin n) × T //
        IsSemigroupTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)} →
        {z : Perm (Fin (n+1)) × (Fin (n+1) → Fin (n+1) → Fin (n+1)) //
          IsMonoidTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)} :=
      fun a => ⟨(U a.1 a.2.1.1, F a.1 a.2.1.2), hm _ _ a.2.2.1, une _ a.2.2.2.1,
        uauto _ _ _ a.2.2.2.2⟩
    have hin : Function.Injective ext := by
      rintro ⟨e,⟨⟨p,f⟩,ha⟩⟩ ⟨d,⟨⟨q,g⟩,hb⟩⟩ h
      have h' : (U e p, F e f) = (U d q, F d g) := congrArg Subtype.val h
      obtain ⟨rfl,rfl⟩ := hinj (congrArg Prod.snd h')
      obtain rfl := uinj e (congrArg Prod.fst h')
      rfl
    simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective ext hin

/-- The products of m generators can independently take any of b disjoint
values. All triple products have the same value. -/
lemma table_lower (n m b : ℕ) (hb : 0 < b) (hm : m + b ≤ n) :
    b ^ (m * m) ≤ labeledMonoids (n+1) := by
  let out : Fin b → Fin n := fun i => ⟨m + i.val, by omega⟩
  let zero : Fin n := ⟨m, by omega⟩
  let F := fun (a : Fin m → Fin m → Fin b) (x y : Fin n) =>
    if h : x.val < m ∧ y.val < m then out (a ⟨x,h.1⟩ ⟨y,h.2⟩) else zero
  have hs (a : Fin m → Fin m → Fin b) (x y : Fin n) : m ≤ (F a x y).val := by
    unfold F
    split <;> simp [out,zero]
  have ha (a : Fin m → Fin m → Fin b) : IsSemigroupTable (F a) := by
    intro x y z
    have hxy := not_lt.mpr (hs a x y)
    have hyz := not_lt.mpr (hs a y z)
    exact (dif_neg (fun h => hxy h.1) : F a (F a x y) z = zero).trans
      (dif_neg (fun h => hyz h.2) : F a x (F a y z) = zero).symm
  let φ : (Fin m → Fin m → Fin b) → {f : Fin n → Fin n → Fin n // IsSemigroupTable f} :=
    fun a => ⟨F a, ha a⟩
  have hinj : Function.Injective φ := by
    intro a c h
    funext x y
    let i : Fin n := ⟨x, by omega⟩
    let j : Fin n := ⟨y, by omega⟩
    have hij : i.val < m ∧ j.val < m := ⟨x.isLt,y.isLt⟩
    have heq : F a i j = F c i j := congrFun (congrFun (congrArg Subtype.val h) i) j
    unfold F at heq
    rw [dif_pos hij, dif_pos hij] at heq
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val heq : m + (a x y).val = m + (c x y).val)
  have h := Nat.card_le_card_of_injective φ hinj
  simp only [Nat.card_fun, Nat.card_fin, ← pow_mul] at h
  exact h.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (extension_bounds n).1)

/-- A row moving strictly downhill is recoverable from the next row.
Choose either order on the labels so at least half the moved rows descend. -/
lemma row_bound (n : ℕ) (hn : 1 ≤ n) (p : Perm (Fin n)) :
    Nat.card {f : Fin n → Fin n → Fin n // ∀ x y, p (f x y) = f (p x) (p y)} ≤
      n ^ ((n - (p.support.card + 1) / 2) * n) := by
  classical
  let A := Finset.univ.filter (fun x => p x < x)
  let B := Finset.univ.filter (fun x => x < p x)
  have hu : p.support = A ∪ B := by
    ext x
    simp [A,B]
  obtain ⟨D, μ, hD, hμ⟩ : ∃ D : Finset (Fin n), ∃ μ : Fin n → ℕ,
      (p.support.card + 1) / 2 ≤ D.card ∧ ∀ x ∈ D, μ (p x) < μ x := by
    have hc : p.support.card ≤ A.card + B.card := hu ▸ Finset.card_union_le A B
    by_cases h : (p.support.card + 1) / 2 ≤ A.card
    · refine ⟨A, Fin.val, h, ?_⟩
      exact fun _ hx => (Finset.mem_filter.mp hx).2
    · refine ⟨B, fun x => n - x.val, by omega, ?_⟩
      intro x hx
      have hx' : x < p x := (Finset.mem_filter.mp hx).2
      change n - (p x).val < n - x.val
      omega
  let X := {f : Fin n → Fin n → Fin n // ∀ x y, p (f x y) = f (p x) (p y)}
  let code : X → (↥(Dᶜ) → Fin n → Fin n) := fun f x y => f.1 x.1 y
  have hinj : Function.Injective code := by
    intro f g h
    apply Subtype.ext
    funext x
    induction x using (measure μ).wf.induction with
    | h x ih =>
      by_cases hx : x ∈ D
      · have he : f.1 (p x) = g.1 (p x) := ih (p x) (hμ x hx)
        funext y
        apply p.injective
        rw [f.2, g.2, he]
      · exact congrFun h ⟨x,Finset.mem_compl.mpr hx⟩
  have hc := Nat.card_le_card_of_injective code hinj
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, @Nat.card_eq_fintype_card (↥(Dᶜ)) _, Fintype.card_coe,
    Finset.card_compl, Fintype.card_fin, mul_comm n] at hc
  exact hc.trans (Nat.pow_le_pow_right hn (Nat.mul_le_mul_right n (Nat.sub_le_sub_left hD n)))

/-- A quantitative cutoff, uniform even when k grows with n. -/
lemma power_saving (n k r : ℕ) (hk : 1 ≤ k) (hs : (64*k)^(4*k+1) ≤ n)
    (hr : n ≤ 2*k*r) (hrn : r ≤ n) :
    n * n.factorial * n ^ ((n-r)*n) ≤ labeledMonoids n := by
  let b := n / (32*k)
  let m := n - 1 - b
  let t := (n-r)*n + n + 1
  have hp : 0 < (64*k)^(4*k) := by positivity
  rw [pow_succ] at hs
  have hkn : 64*k ≤ n := (Nat.le_mul_of_pos_left _ hp).trans hs
  have hb : (64*k)^(4*k) ≤ b := (Nat.le_div_iff_mul_le (by omega : 0 < 32*k)).2
    ((Nat.mul_le_mul_left _ (by omega : 32*k ≤ 64*k)).trans hs)
  have hbn : 32*k*b ≤ n := Nat.mul_div_le n (32*k)
  have hnb : n ≤ 64*k*b := by
    have h : n < 32*k*(b+1) := Nat.lt_mul_div_succ n (by omega)
    nlinarith only [h, hkn]
  have hbm : 16*k*(b+1) ≤ n := by nlinarith only [hbn,hkn]
  have hm : m + (b+1) = n := by
    have hb' := (Nat.le_mul_of_pos_left (b+1) (show 0 < 16*k by omega)).trans hbm
    unfold m
    omega
  have ht : t + r*n = n*n + (n+1) := by
    unfold t
    nlinarith only [congrArg (fun x => x*n) (Nat.sub_add_cancel hrn)]
  have hn : n*n ≤ 2*k*r*n := Nat.mul_le_mul_right _ hr
  have he : 8*k*(n+1) ≤ n*n := by
    nlinarith only [Nat.mul_le_mul_right (n+1) hkn, hkn, hk, Nat.zero_le (n*n)]
  have hm2 : n*n ≤ m*m + 2*(b+1)*n := by
    nlinarith only [congrArg (fun x => x*x) hm, congrArg (fun x => x*(b+1)) hm,
      Nat.zero_le ((b+1)*(b+1))]
  have htm : t + 4*k*t ≤ 4*k*(m*m) := by
    nlinarith only [ht, congrArg (fun x => 4*k*x) ht, hn, he,
      Nat.mul_le_mul_left (16*k) hm2, Nat.mul_le_mul_right n hbm,
      Nat.mul_le_mul_right (n+1) hk, Nat.zero_le (n*n)]
  have hle : t ≤ m*m := by
    by_contra! h
    have := Nat.mul_le_mul_left (4*k) h.le
    omega
  have hd : t ≤ 4*k*(m*m-t) := by
    rw [Nat.mul_sub]
    omega
  have hlow : b^(m*m) ≤ labeledMonoids n := by
    have h := table_lower (n-1) m b (hp.trans_le hb) (by omega)
    rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
  calc
    n * n.factorial * n ^ ((n-r)*n)
        ≤ n * n^n * n ^ ((n-r)*n) := by gcongr; exact Nat.factorial_le_pow n
    _ = n^t := by rw [show t = ((n-r)*n + n) + 1 from rfl, pow_succ, pow_add]; ring
    _ ≤ (64*k*b)^t := Nat.pow_le_pow_left hnb _
    _ = (64*k)^t * b^t := mul_pow _ _ _
    _ ≤ (64*k)^(4*k*(m*m-t)) * b^t := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hd)
    _ ≤ b^(m*m-t) * b^t := by rw [pow_mul]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
    _ = b^(m*m) := by rw [← pow_add, Nat.sub_add_cancel hle]
    _ ≤ _ := hlow

lemma split_card {α : Type} [Finite α] (P Q : α → Prop) :
    Nat.card {x // P x} = Nat.card {x // P x ∧ Q x} + Nat.card {x // P x ∧ ¬ Q x} := by
  classical
  have h := Nat.card_congr (Equiv.sumCompl (fun x : {x // P x} => Q x.1))
  rw [Nat.card_sum, Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P Q),
    Nat.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter P (fun x => ¬ Q x))] at h
  exact h.symm

/-- The contribution discarded by the cutoff is at most a 1/n fraction of
the labeled count, even if we allow arbitrary tables in the row bound. -/
lemma discarded (n : ℕ) (hn : 1 ≤ n) :
    n * Nat.card {z : Perm (Fin n) × (Fin n → Fin n → Fin n) //
      (IsMonoidTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)) ∧
      ¬ (∀ k : ℕ, 1 ≤ k → (64*k)^(4*k+1) ≤ n → k*z.1.support.card < n)} ≤
      labeledMonoids n := by
  classical
  let P := fun (p : Perm (Fin n)) (f : Fin n → Fin n → Fin n) =>
    (IsMonoidTable f ∧ p ≠ 1 ∧ ∀ x y, p (f x y) = f (p x) (p y)) ∧
      ¬ (∀ k : ℕ, 1 ≤ k → (64*k)^(4*k+1) ≤ n → k*p.support.card < n)
  let C := fun p => Nat.card {f // P p f}
  have hc (p : Perm (Fin n)) : n * n.factorial * C p ≤ labeledMonoids n := by
    by_cases h : Nonempty {f // P p f}
    · obtain ⟨⟨_,_,h⟩⟩ := h
      push Not at h
      obtain ⟨k,hk,hs,hr⟩ := h
      have hcard : p.support.card ≤ n := by
        simpa only [Fintype.card_fin] using Finset.card_le_univ p.support
      have hcode : C p ≤ n ^ ((n - (p.support.card + 1) / 2) * n) := by
        apply le_trans _ (row_bound n hn p)
        exact Nat.card_le_card_of_injective
          (fun a : {f // P p f} => ⟨a.1,a.2.1.2.2⟩) (by
            intro a b hh
            have heq := congrArg Subtype.val hh
            exact Subtype.ext heq)
      have hr' : n ≤ 2*k*((p.support.card + 1) / 2) := by
        have h' : p.support.card ≤ 2*((p.support.card+1)/2) := by omega
        exact hr.trans (by simpa only [mul_left_comm k 2, mul_assoc] using Nat.mul_le_mul_left k h')
      exact (Nat.mul_le_mul_left _ hcode).trans (power_saving n k _ hk hs hr' (by omega))
    · have : IsEmpty {f // P p f} := not_nonempty_iff.mp h
      simp [C]
  rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype P), Nat.card_sigma]
  change n * ∑ p, C p ≤ labeledMonoids n
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos n)
  rw [← mul_assoc, mul_comm n.factorial, Finset.mul_sum]
  have hsum := Finset.sum_le_card_nsmul Finset.univ
    (fun p => n * n.factorial * C p) (labeledMonoids n) (fun p _ => hc p)
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul] using hsum

lemma small_of_le {u v w : ℕ → ℝ} (hv : v =o[atTop] w)
    (h : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ v n) : u =o[atTop] w := by
  apply IsLittleO.of_bound
  intro c hc
  filter_upwards [h, hv.bound hc] with n hn he
  exact le_trans (by rw [Real.norm_of_nonneg hn.1, Real.norm_of_nonneg (hn.1.trans hn.2)]
                     exact hn.2) he

lemma compare_counts (M S L B C D F : ℕ → ℝ) (hf : ∀ n, 0 < F n)
    (h : ∀ᶠ n in atTop, 0 ≤ L n ∧ 0 ≤ C n ∧ 0 ≤ D n ∧ B n ≤ L n ∧
      M n * F n = L n + (C n + D n) ∧ B n ≤ S n * F n ∧
      S n * F n ≤ B n + (C n + D n) ∧ (n : ℝ) * D n ≤ L n) :
    (M ~[atTop] S ∧ M ~[atTop] (L / F)) ↔
      (L ~[atTop] B ∧ C =o[atTop] L) := by
  have scale (U : ℕ → ℝ) : U ~[atTop] (L / F) ↔ (U * F) ~[atTop] L := by
    constructor
    · intro hu
      apply (hu.mul (IsEquivalent.refl (u := F))).congr_right
      exact Eventually.of_forall fun n => div_mul_cancel₀ (L n) (hf n).ne'
    · intro hu
      apply (hu.div (IsEquivalent.refl (u := F))).congr_left
      exact Eventually.of_forall fun n => mul_div_cancel_right₀ (U n) (hf n).ne'
  have hd : D =o[atTop] L := by
    apply IsLittleO.of_bound
    intro c hc
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / c)
    filter_upwards [h,eventually_ge_atTop N] with n hh hn
    obtain ⟨hl,_,hd,_,_,_,_,he⟩ := hh
    rw [Real.norm_of_nonneg hd, Real.norm_of_nonneg hl]
    have hc' := (div_lt_iff₀ hc).mp (hN.trans_le (Nat.cast_le.mpr hn))
    exact (by nlinarith only [mul_le_mul_of_nonneg_right hc'.le hd,
      mul_le_mul_of_nonneg_left he hc.le])
  constructor
  · rintro ⟨hms,hm⟩
    have hs := ((scale S).mp (hms.symm.trans hm)).isLittleO
    have hm' := ((scale M).mp hm).isLittleO
    refine ⟨IsEquivalent.symm ?_, small_of_le hm' ?_⟩
    · change (B - L) =o[atTop] L
      have hsmall : (L - B) =o[atTop] L := by
        apply small_of_le (hm'.sub hs)
        filter_upwards [h] with n hn
        obtain ⟨_,_,_,hbl,hm,_,hs,_⟩ := hn
        simp only [Pi.sub_apply, Pi.mul_apply]
        constructor <;> linarith
      exact hsmall.symm
    · filter_upwards [h] with n hn
      obtain ⟨_,hc,hd,_,hm,_,_,_⟩ := hn
      exact ⟨hc, by simp only [Pi.sub_apply, Pi.mul_apply]; linarith⟩
  · rintro ⟨hbl,hc⟩
    have he := hc.add hd
    have hm : M ~[atTop] (L / F) := by
      apply (scale M).mpr
      apply ((IsEquivalent.refl (u := L)).add_isLittleO he).congr_left
      filter_upwards [h] with n hn
      exact hn.2.2.2.2.1.symm
    have hs : S ~[atTop] (L / F) := by
      apply (scale S).mpr
      have he' : (S * F - B) =o[atTop] L := by
        apply small_of_le he
        filter_upwards [h] with n hn
        obtain ⟨_,_,_,_,_,h1,h2,_⟩ := hn
        simp only [Pi.sub_apply, Pi.mul_apply]
        constructor <;> linarith
      apply (hbl.symm.add_isLittleO he').congr_left
      exact Eventually.of_forall fun n => add_sub_cancel _ _
    exact ⟨hm.trans hs.symm,hm⟩

/-- The labeled asymptotic of Koubek and Rödl, Theorem 2, in table form. -/
def H1 : Prop :=
  (fun n => (labeledMonoids n : ℝ)) ~[atTop]
    (fun n : ℕ => (n : ℝ) *
      (Nat.card {f : Fin (n-1) → Fin (n-1) → Fin (n-1) // IsSemigroupTable f} : ℝ))

/-- Only permutations of small support remain. For each fixed positive k,
the displayed support is eventually less than n/k. Count each marked
automorphism separately, even if a table has many. -/
def H2 : Prop :=
  (fun n : ℕ => (Nat.card {z : Perm (Fin n) × (Fin n → Fin n → Fin n) //
      (IsMonoidTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)) ∧
      ∀ k : ℕ, 1 ≤ k → (64*k)^(4*k+1) ≤ n → k*z.1.support.card < n} : ℝ)) =o[atTop]
    (fun n => (labeledMonoids n : ℝ))

/-- Both remaining estimates are also necessary. -/
theorem criterion :
    ((fun n => (monoids n : ℝ)) ~[atTop] (fun n => (semigroups (n - 1) : ℝ)) ∧
      (fun n => (monoids n : ℝ)) ~[atTop]
        (fun n => (labeledMonoids n : ℝ) / (n.factorial : ℝ))) ↔ H1 ∧ H2 := by
  let A := fun (n : ℕ) (z : Perm (Fin n) × (Fin n → Fin n → Fin n)) =>
    IsMonoidTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)
  let Q := fun (n : ℕ) (z : Perm (Fin n) × (Fin n → Fin n → Fin n)) =>
    ∀ k : ℕ, 1 ≤ k → (64*k)^(4*k+1) ≤ n → k*z.1.support.card < n
  let C := fun n => Nat.card {z // A n z ∧ Q n z}
  let D := fun n => Nat.card {z // A n z ∧ ¬ Q n z}
  let T := fun (n : ℕ) => Nat.card {f : Fin n → Fin n → Fin n // IsSemigroupTable f}
  apply compare_counts (fun n => (monoids n : ℝ)) (fun n => (semigroups (n-1) : ℝ))
    (fun n => (labeledMonoids n : ℝ)) (fun n => (n : ℝ) * T (n-1))
    (fun n => (C n : ℝ)) (fun n => (D n : ℝ)) (fun n => (n.factorial : ℝ))
  · intro n
    exact_mod_cast Nat.factorial_pos n
  filter_upwards [eventually_ge_atTop 1] with i hi
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have hsplit : Nat.card {z // A (n+1) z} = C (n+1) + D (n+1) := split_card _ _
  have hm : monoids (n+1) * (n+1).factorial =
      labeledMonoids (n+1) + (C (n+1) + D (n+1)) := by
    rw [← hsplit]
    exact marked_count _ _ monoid_iso
  have hs := marked_count n _ semigroup_iso
  let R := Nat.card {z : Perm (Fin n) × (Fin n → Fin n → Fin n) //
    IsSemigroupTable z.2 ∧ z.1 ≠ 1 ∧ ∀ x y, z.1 (z.2 x y) = z.2 (z.1 x) (z.1 y)}
  change semigroups n * n.factorial = T n + R at hs
  have hs' : semigroups n * (n+1).factorial = (n+1)*T n + (n+1)*R := by
    rw [Nat.factorial_succ, mul_left_comm, hs, mul_add]
  have hL : (n+1)*T n ≤ labeledMonoids (n+1) := (extension_bounds n).1
  have hR : (n+1)*R ≤ C (n+1) + D (n+1) := hsplit ▸ (extension_bounds n).2
  have hD : (n+1)*D (n+1) ≤ labeledMonoids (n+1) := discarded _ hi
  have hlo : (n+1)*T n ≤ semigroups n * (n+1).factorial :=
    hs'.symm ▸ Nat.le_add_right _ _
  have hhi : semigroups n * (n+1).factorial ≤ (n+1)*T n + (C (n+1) + D (n+1)) :=
    hs'.le.trans (Nat.add_le_add_left hR _)
  simp only [Nat.succ_sub_one]
  refine ⟨by positivity,by positivity,by positivity,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hL
  · exact_mod_cast hm
  · exact_mod_cast hlo
  · exact_mod_cast hhi
  · exact_mod_cast hD

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a058129.main := by
  exact fun h₁ h₂ => criterion.mpr ⟨h₁,h₂⟩

end OMA.R_oeis_a058129_R1
