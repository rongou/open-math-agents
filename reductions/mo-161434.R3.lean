import OMAStatements.S_mo_161434
import Mathlib.Computability.PartrecCode
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Constructions
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.PiLex
import Mathlib.Logic.Equiv.Set
-- Reduction mo-161434.R3 of Do all linear orders in this class have computable copies?
-- Credit: @shalunov
-- Source: https://mathoverflow.net/questions/161434
-- A hypothetical counterexample already occurs on one side of a computable
-- spine, as a countable sequence of individually presentable sibling cones.
namespace OMA.R_mo_161434_R3
open Set OMA.S_mo_161434


private theorem pac_paths_countable {T : Set (List Bool)} (h : IsPAC T) :
    {p | IsPath T p}.Countable := by
  let F : {p // IsPath T p} → {f : ℕ → ℕ // Computable f} :=
    fun p => ⟨fun n => Encodable.encode (p.val n), Computable.encode.comp (h.2.2.2 _ p.property)⟩
  apply Function.Injective.countable (f := F)
  intro p q he
  apply Subtype.ext
  funext n
  apply Encodable.encode_injective
  exact congrArg (fun g : {f : ℕ → ℕ // Computable f} => g.val n) he

private theorem isolated_member_of_closed_countable {B : Set (ℕ → Bool)}
    (hb : IsClosed B) (hc : B.Countable) (hn : B.Nonempty) :
    ∃ p ∈ B, ∃ n : ℕ, ∀ q ∈ B, (∀ i < n, q i = p i) → q = p := by
  classical
  letI : Countable B := hc
  letI : Nonempty B := hn.to_subtype
  letI : LocallyCompactSpace B := hb.locallyCompactSpace
  obtain ⟨p, q, hq⟩ := nonempty_interior_of_iUnion_of_closed
    (X := B) (f := fun p : B => ({p} : Set B)) (fun _ => isClosed_singleton)
    (by
      apply Set.eq_univ_of_forall
      intro y
      exact Set.mem_iUnion.mpr ⟨y, Set.mem_singleton y⟩)
  have hqp : q = p := Set.mem_singleton_iff.mp (interior_subset hq)
  subst q
  obtain ⟨U, hU, hpre⟩ := isOpen_induced_iff.mp (isOpen_interior (s := ({p} : Set B)))
  have hpU : p.val ∈ U := by
    change p ∈ Subtype.val ⁻¹' U
    rw [hpre]
    exact hq
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hU p.val hpU
  refine ⟨p.val, p.property, I.sup id + 1, ?_⟩
  intro q hqB agree
  have hqU : q ∈ U := hsub (fun i hi => by
    rw [agree i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    exact (hu i hi).2)
  have hqint : (⟨q, hqB⟩ : B) ∈ interior ({p} : Set B) := by
    rw [← hpre]
    exact hqU
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp (interior_subset hqint))


private theorem lex_asymm₃ {p q : ℕ → Bool} (hp : LexLess p q) : ¬ LexLess q p := by
  have hh (a b : ℕ → Bool) : LexLess a b ↔ toLex a < toLex b := by
    change (∃ n, (∀ i < n, a i = b i) ∧ a n = false ∧ b n = true) ↔
      ∃ n, (∀ i < n, a i = b i) ∧ a n < b n
    simp only [Bool.lt_iff]
  exact fun hq => ((hh p q).mp hp).asymm ((hh q p).mp hq)

private theorem finite_concat :
  let G := fun A : Set (ℕ → Bool) =>
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val,(e q).val)
  ∀ A B : Set (ℕ → Bool), (∀ p ∈ A, ∀ q ∈ B, LexLess p q) →
    G A → G B → G (A ∪ B) := by
  classical
  intro G A B sep cpA cpB
  obtain ⟨D, rA, hD, hrA, eA, hEA⟩ := cpA
  obtain ⟨E, rB, hE, hrB, eB, hEB⟩ := cpB
  have hd : Disjoint A B :=
    Set.disjoint_left.mpr (fun _ hp hq => lex_asymm₃ (sep _ hp _ hq) (sep _ hp _ hq))
  let u := Equiv.Set.union hd
  let pool : Set ℕ := {n | if n.bodd then n.div2 ∈ E else n.div2 ∈ D}
  let rel : ℕ × ℕ → Prop := fun z =>
    if z.1.bodd then
      if z.2.bodd then rB (z.1.div2, z.2.div2) else False
    else if z.2.bodd then True else rA (z.1.div2, z.2.div2)
  have hpool : ComputablePred (fun n => n ∈ pool) := by
    apply ComputablePred.computable_iff.mpr
    refine ⟨fun n : ℕ => cond n.bodd (decide (n.div2 ∈ E)) (decide (n.div2 ∈ D)),
      Primrec.nat_bodd.to_comp.cond (hE.decide.comp Primrec.nat_div2.to_comp)
        (hD.decide.comp Primrec.nat_div2.to_comp), ?_⟩
    funext n
    apply propext
    cases hb : n.bodd <;> simp [pool, hb]
  have hrel : ComputablePred rel := by
    let v := fun z : ℕ × ℕ => (z.1.div2, z.2.div2)
    have hv : Computable v := (Primrec.nat_div2.to_comp.comp Computable.fst).pair
      (Primrec.nat_div2.to_comp.comp Computable.snd)
    have hfst := Primrec.nat_bodd.to_comp.comp (Computable.fst (α := ℕ) (β := ℕ))
    have hsnd := Primrec.nat_bodd.to_comp.comp (Computable.snd (α := ℕ) (β := ℕ))
    apply ComputablePred.computable_iff.mpr
    refine ⟨fun z : ℕ × ℕ => cond z.1.bodd
      (cond z.2.bodd (decide (rB (v z))) false) (cond z.2.bodd true (decide (rA (v z)))),
      hfst.cond (hsnd.cond (hrB.decide.comp hv) (Computable.const false))
        (hsnd.cond (Computable.const true) (hrA.decide.comp hv)), ?_⟩
    funext z
    apply propext
    cases hl : z.1.bodd <;> cases hr : z.2.bodd <;> simp [rel, v, hl, hr]
  let code : A ⊕ B → ℕ := Sum.elim (fun a => Nat.bit false (eA a).val)
    (fun b => Nat.bit true (eB b).val)
  have hcode (s : A ⊕ B) : code s ∈ pool := by
    rcases s with a | b
    · simpa [pool, code, Nat.bodd_bit, Nat.div2_bit] using (eA a).property
    · simpa [pool, code, Nat.bodd_bit, Nat.div2_bit] using (eB b).property
  let pack : A ⊕ B → pool := fun s => ⟨code s, hcode s⟩
  have hinj : Function.Injective pack := by
    intro s t he
    have eq : code s = code t := congrArg Subtype.val he
    rcases s with a | b <;> rcases t with a' | b'
    · apply congrArg Sum.inl
      apply eA.injective
      apply Subtype.ext
      simpa [code, Nat.div2_bit] using congrArg Nat.div2 eq
    · simpa [code, Nat.bodd_bit] using congrArg Nat.bodd eq
    · simpa [code, Nat.bodd_bit] using congrArg Nat.bodd eq
    · apply congrArg Sum.inr
      apply eB.injective
      apply Subtype.ext
      simpa [code, Nat.div2_bit] using congrArg Nat.div2 eq
  have hsurj : Function.Surjective pack := by
    rintro ⟨n, hn⟩
    cases hb : n.bodd with
    | false =>
      have hn' : n.div2 ∈ D := by simpa [pool, hb] using hn
      refine ⟨Sum.inl (eA.symm ⟨n.div2, hn'⟩), Subtype.ext ?_⟩
      simpa [pack, code, hb] using Nat.bit_bodd_div2 n
    | true =>
      have hn' : n.div2 ∈ E := by simpa [pool, hb] using hn
      refine ⟨Sum.inr (eB.symm ⟨n.div2, hn'⟩), Subtype.ext ?_⟩
      simpa [pack, code, hb] using Nat.bit_bodd_div2 n
  have law (s t : A ⊕ B) :
      LexLess (u.symm s).val (u.symm t).val ↔ rel (code s, code t) := by
    rcases s with a | b <;> rcases t with a' | b'
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using hEA a a'
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using sep _ a.property _ b'.property
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using lex_asymm₃ (sep _ a'.property _ b.property)
    · simpa [u, code, rel, Nat.bodd_bit, Nat.div2_bit] using hEB b b'
  refine ⟨pool, rel, hpool, hrel, u.trans (Equiv.ofBijective pack ⟨hinj, hsurj⟩), ?_⟩
  intro p q
  change LexLess p.val q.val ↔ rel (code (u p), code (u q))
  simpa using law (u p) (u q)


private theorem small_copy (A : Set (ℕ → Bool)) (h : A.Subsingleton) :
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop),
      ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val, (e q).val) := by
  classical
  have hc {α : Type} [Primcodable α] : ComputablePred (fun _ : α => False) :=
    (show PrimrecPred (fun _ : α => False) from
      ⟨inferInstance, Primrec.const false⟩).computablePred
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · refine ⟨∅, fun _ => False, hc, hc, Equiv.equivOfIsEmpty _ _, ?_⟩
    exact fun p => isEmptyElim p
  · let e : A ≃ ({0} : Set ℕ) :=
      { toFun := fun _ => ⟨0, rfl⟩
        invFun := fun _ => ⟨a, ha⟩
        left_inv := fun p => Subtype.ext (h ha p.property)
        right_inv := fun n => Subtype.ext (Set.mem_singleton_iff.mp n.property).symm }
    have hD : ComputablePred (fun n : ℕ => n = 0) :=
      (Primrec.eq.comp Primrec.id (Primrec.const 0)).computablePred
    refine ⟨{0}, fun _ => False, hD, hc, e, ?_⟩
    intro p q
    refine ⟨?_, False.elim⟩
    rintro ⟨n, _, h₀, h₁⟩
    rw [h p.property q.property] at h₀
    exact Bool.noConfusion (h₀.symm.trans h₁)


private theorem finite_test_closed (n : ℕ) (S : Set (ℕ → Bool))
    (localize : ∀ p q : ℕ → Bool, (∀ i < n, p i = q i) → p ∈ S → q ∈ S) :
    IsClosed S := by
  let sample := fun p : ℕ → Bool => fun i : Fin n => p i
  have continuous_sample : Continuous sample := continuous_pi (fun i => continuous_apply (i : ℕ))
  have eq : S = sample ⁻¹' (sample '' S) := by
    ext p
    constructor
    · intro hp
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, eq⟩
      exact localize q p (fun i hi => congrFun eq (⟨i,hi⟩ : Fin n)) hq
  rw [eq]
  exact (isClosed_discrete _).preimage continuous_sample

/-- An indefinitely extensible property of finite prefixes has a branch. All
ancestors of the starting prefix are required to satisfy the property. -/
private theorem extend_bad_prefix (B : ℕ → (ℕ → Bool) → Prop)
    (hloc : ∀ n p q, (∀ i < n, p i = q i) → (B n p ↔ B n q))
    (hnext : ∀ n p, B n p → ∃ q, (∀ i < n, q i = p i) ∧ B (n+1) q)
    (m : ℕ) (p : ℕ → Bool) (hp : ∀ k ≤ m, B k p) :
    ∃ q, (∀ i < m, q i = p i) ∧ ∀ k, B k q := by
  let F := fun k : ℕ => {q : ℕ → Bool | (∀ i < m, q i = p i) ∧ ∀ j ≤ k, B j q}
  have cls (k : ℕ) : IsClosed (F k) := by
    apply finite_test_closed (max m k)
    intro a b agr ha
    refine ⟨fun i hi => (agr i (hi.trans_le (le_max_left m k))).symm.trans (ha.1 i hi), ?_⟩
    exact fun j hj => (hloc j a b (fun i hi => agr i (hi.trans_le (hj.trans (le_max_right m k))))).mp (ha.2 j hj)
  have nonempty (k : ℕ) : (F (m+k)).Nonempty := by
    induction k with
    | zero => exact ⟨p, fun _ _ => rfl, by simpa using hp⟩
    | succ k ih =>
      obtain ⟨r, hr, hb⟩ := ih
      obtain ⟨s, hs, hbnext⟩ := hnext (m+k) r (hb _ le_rfl)
      refine ⟨s, fun i hi => (hs i (by omega)).trans (hr i hi), ?_⟩
      intro j hj
      rcases Nat.eq_or_lt_of_le hj with eq | lt
      · simpa only [eq, Nat.add_assoc] using hbnext
      · have le : j ≤ m+k := by omega
        exact (hloc j s r (fun i hi => hs i (hi.trans_le le))).mpr (hb j le)
  have allne (k : ℕ) : (F k).Nonempty := by
    obtain ⟨q, aff, h⟩ := nonempty k
    exact ⟨q, aff, fun j hj => h j (by omega)⟩
  obtain ⟨q, hq⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
    (fun i _ h => ⟨h.1, fun j hj => h.2 j (Nat.le_succ_of_le hj)⟩) allne (cls 0).isCompact cls
  have all := Set.mem_iInter.mp hq
  exact ⟨q, (all 0).1, fun k => (all k).2 k le_rfl⟩


/-- A one-sided arm of a PAC tree in which every principal final segment is
well-founded. Equivalently, it omits the order type one plus reverse omega. -/
def H1 : Prop :=
  let G := fun A : Set (ℕ → Bool) =>
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val,(e q).val)
  ∀ (T : Set (List Bool)), IsPAC T → ∀ p : ℕ → Bool, IsPath T p → ∀ (m : ℕ) (b : Bool),
    let S := {q | IsIsolatedPath T q ∧ (∀ i < m, q i = p i) ∧
      (if b then LexLess p q else LexLess q p)}
    ¬ (∃ a : S, ∃ f : ℕ → S, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n+1)).val (f n).val) → G S

/-- In the remaining case the arm has a descending sequence with a strict
lower bound. Its sibling cones all have computably presentable isolated-path
orders; their presentations need not be uniformly obtainable. -/
def H2 : Prop :=
  let G := fun A : Set (ℕ → Bool) =>
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val,(e q).val)
  ∀ (T : Set (List Bool)), IsPAC T → ∀ p : ℕ → Bool, IsPath T p → ∀ (m : ℕ) (b : Bool),
    let S := {q | IsIsolatedPath T q ∧ (∀ i < m, q i = p i) ∧
      (if b then LexLess p q else LexLess q p)}
    (∃ a : S, ∃ f : ℕ → S, (∀ n, LexLess a.val (f n).val) ∧
      ∀ n, LexLess (f (n+1)).val (f n).val) →
    (∀ n ≥ m, p n ≠ b →
      G {q | IsIsolatedPath T q ∧ (∀ i < n, q i = p i) ∧ q n = b}) →
    G S


private theorem lex_order {p q : ℕ → Bool} : LexLess p q ↔ toLex p < toLex q := by
  change (∃ n, (∀ i < n, p i = q i) ∧ p n = false ∧ q n = true) ↔
    ∃ n, (∀ i < n, p i = q i) ∧ p n < q n
  simp only [Bool.lt_iff]

theorem main : H1 → H2 → type_of% @OMA.S_mo_161434.main := by
  intro h1 h2 T hT
  classical
  let G := fun A : Set (ℕ → Bool) =>
    ∃ (D : Set ℕ) (r : ℕ × ℕ → Prop), ComputablePred (fun n => n ∈ D) ∧ ComputablePred r ∧
      ∃ e : A ≃ D, ∀ p q, LexLess p.val q.val ↔ r ((e p).val,(e q).val)
  let A : Set (ℕ → Bool) := {q | IsIsolatedPath T q}
  let cone := fun (n : ℕ) (p : ℕ → Bool) => {q : ℕ → Bool | q ∈ A ∧ ∀ i < n, q i = p i}
  let B := fun n p => ¬ G (cone n p)
  let br := fun (p : ℕ → Bool) (n : ℕ) (b : Bool) (i : ℕ) => if i = n then b else p i
  have prior (p : ℕ → Bool) (n : ℕ) (b : Bool) (i : ℕ) (hi : i < n) : br p n b i = p i :=
    if_neg (Nat.ne_of_lt hi)
  have loc (n : ℕ) (p q : ℕ → Bool) (agree : ∀ i < n, p i = q i) : B n p ↔ B n q := by
    have eq : cone n p = cone n q := by
      ext r
      exact and_congr_right fun _ => ⟨fun h i hi => (h i hi).trans (agree i hi),
        fun h i hi => (h i hi).trans (agree i hi).symm⟩
    change (¬ G (cone n p)) ↔ ¬ G (cone n q)
    rw [eq]
  have child (n : ℕ) (p : ℕ → Bool) (b : Bool) (q : ℕ → Bool) :
      q ∈ cone (n+1) (br p n b) ↔ q ∈ cone n p ∧ q n = b := by
    constructor
    · rintro ⟨hq, agr⟩
      exact ⟨⟨hq, fun i hi => (agr i (by omega)).trans (prior p n b i hi)⟩,
        by simpa [br] using agr n (Nat.lt_succ_self n)⟩
    · rintro ⟨⟨hq, agr⟩, atn⟩
      refine ⟨hq, ?_⟩
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · simpa [br] using atn
      · exact (agr i hlt).trans (prior p n b i hlt).symm
  have grow (n : ℕ) (p : ℕ → Bool) (bad : B n p) :
      ∃ q, (∀ i < n, q i = p i) ∧ B (n+1) q := by
    by_cases l : G (cone (n+1) (br p n false))
    · by_cases r : G (cone (n+1) (br p n true))
      · exfalso
        apply bad
        have eq : cone n p = cone (n+1) (br p n false) ∪ cone (n+1) (br p n true) := by
          ext q
          simp only [Set.mem_union, child]
          cases q n <;> simp
        rw [eq]
        apply finite_concat _ _ _ l r
        intro q hq z hz
        obtain ⟨⟨_, cq⟩, bq⟩ := (child n p false q).mp hq
        obtain ⟨⟨_, cz⟩, bz⟩ := (child n p true z).mp hz
        exact ⟨n, fun i hi => (cq i hi).trans (cz i hi).symm, bq, bz⟩
      · exact ⟨br p n true, prior p n true, r⟩
    · exact ⟨br p n false, prior p n false, l⟩
  change G A
  by_contra fail
  let K := {p : ℕ → Bool | ∀ n, B n p}
  have nonempty : K.Nonempty := by
    let p : ℕ → Bool := fun _ => false
    have root : cone 0 p = A := by ext q; simp [cone]
    have hb0 : B 0 p := by change ¬ G (cone 0 p); rwa [root]
    obtain ⟨q, _, hq⟩ := extend_bad_prefix B loc grow 0 p (fun k hk => by
      obtain rfl := Nat.eq_zero_of_le_zero hk; exact hb0)
    exact ⟨q,hq⟩
  have closed : IsClosed K := by
    change IsClosed {p | ∀ n, B n p}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun n => finite_test_closed n _ (fun p q agr => (loc n p q agr).mp)
  have paths : K ⊆ {p | IsPath T p} := by
    intro p hp n
    have ne : (cone n p).Nonempty := by
      by_contra none
      exact hp n (small_copy _ (by rw [Set.not_nonempty_iff_eq_empty.mp none]; exact Set.subsingleton_empty))
    obtain ⟨q,hq,agr⟩ := ne
    have eq : (fun i : Fin n => q i.val) = (fun i : Fin n => p i.val) :=
      funext (fun i : Fin n => agr i.val i.isLt)
    exact (congrArg (fun g : Fin n → Bool => List.ofFn g ∈ T) eq).mp ((show IsPath T q from hq.1) n)
  obtain ⟨p,hp,m,isol⟩ := isolated_member_of_closed_countable closed
    ((pac_paths_countable hT).mono paths) nonempty
  have spine := paths hp
  let side := fun b : Bool => {q : ℕ → Bool | q ∈ A ∧ (∀ i < m, q i = p i) ∧
    (if b then LexLess p q else LexLess q p)}
  have sides (b : Bool) : G (side b) := by
    by_cases pat : ∃ a : side b, ∃ f : ℕ → side b,
        (∀ n, LexLess a.val (f n).val) ∧ ∀ n, LexLess (f (n+1)).val (f n).val
    · apply h2 T hT p spine m b pat
      intro n hmn hdiff
      have eq : {q | IsIsolatedPath T q ∧ (∀ i < n, q i = p i) ∧ q n = b} =
          cone (n+1) (br p n b) := by
        ext q
        rw [child]
        exact and_assoc.symm
      rw [eq]
      by_contra bad
      have all : ∀ j ≤ n+1, B j (br p n b) := by
        intro j hj
        rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · exact bad
        · exact (loc j (br p n b) p (fun i hi => prior p n b i (by omega))).mpr (hp j)
      obtain ⟨r,agr,hr⟩ := extend_bad_prefix B loc grow (n+1) (br p n b) all
      have same : r = p := isol r hr (fun i hi => (agr i (by omega)).trans (prior p n b i (by omega)))
      have rb : r n = b := by simpa [br] using agr n (Nat.lt_succ_self n)
      exact hdiff (same ▸ rb)
    · exact h1 T hT p spine m b pat
  let mid := {q : ℕ → Bool | q ∈ cone m p ∧ q = p}
  have center : G mid := small_copy _ (fun _ ha _ hb => ha.2.trans hb.2.symm)
  have LI {q} (h : q ∈ side false) : LexLess q p := by simpa [side] using h.2.2
  have RI {q} (h : q ∈ side true) : LexLess p q := by simpa [side] using h.2.2
  have total : cone m p = side false ∪ (mid ∪ side true) := by
    ext q
    constructor
    · intro h
      rcases lt_trichotomy (toLex q) (toLex p) with lt | eql | gt
      · exact Or.inl ⟨h.1,h.2,lex_order.mpr lt⟩
      · exact Or.inr (Or.inl ⟨h,congrArg ofLex eql⟩)
      · exact Or.inr (Or.inr ⟨h.1,h.2,lex_order.mpr gt⟩)
    · rintro (l | midq | r)
      · exact ⟨l.1,l.2.1⟩
      · exact midq.1
      · exact ⟨r.1,r.2.1⟩
  apply hp m
  rw [total]
  apply finite_concat _ _ _ (sides false)
  · apply finite_concat _ _ _ center (sides true)
    intro q hq z hz
    exact hq.2.symm ▸ RI hz
  · intro q hq z hz
    rcases hz with middle | r
    · exact middle.2.symm ▸ LI hq
    · exact lex_order.mpr ((lex_order.mp (LI hq)).trans (lex_order.mp (RI r)))


end OMA.R_mo_161434_R3
